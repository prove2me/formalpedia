-- Prove2me | solution 1 for IncoherentPurity.Adaptive.vector_martingale_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:46.839803+00:00
-- url     : https://prove2.me/submissions/a9a01d99-b218-419b-a3f1-6e6d546f06e0

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

theorem aux_vmm_int {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs]; exact hC x))

theorem aux_vmm_coord_le {m : ℕ} (w : Vec m) (δ : ℝ) (h : normSq w ≤ δ ^ 2) (i : Fin m) :
    |w i| ≤ |δ| := by
  have h1 : w i ^ 2 ≤ normSq w := by
    unfold normSq dot
    have := Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
      (Finset.mem_univ i)
    simpa [pow_two] using this
  exact sq_le_sq.mp (h1.trans h)

theorem aux_vmm_normSq_nonneg {m : ℕ} (w : Vec m) : 0 ≤ normSq w := by
  unfold normSq dot; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

theorem solution {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace X) (hF : ∀ t, F t ≤ mX) (hmono : Monotone F)
    (m N : ℕ) (a : ℕ → X → Vec m) (δ : ℝ)
    (ham : ∀ t i, Measurable[F (t + 1)] (fun x => a t x i))
    (hbdd : ∀ t x, normSq (a t x) ≤ δ ^ 2)
    (hmean : ∀ t, t < N → ∀ i, condExp (F t) μ (fun x => a t x i) =ᵐ[μ] 0)
    (lam : ℝ) (hlam : 0 < lam) :
  μ {x | ∃ t ≤ N, lam ^ 2 < normSq (∑ s ∈ Finset.range t, a s x)} ≤
    ENNReal.ofReal ((N : ℝ) * δ ^ 2 / lam ^ 2) := by
  let ℱ : Filtration ℕ mX := ⟨F, hmono, hF⟩
  -- truncated increments
  set b : ℕ → X → Vec m := fun t x => if t < N then a t x else 0 with hbdef
  have hbm : ∀ t i, Measurable[F (t + 1)] (fun x => b t x i) := by
    intro t i
    by_cases ht : t < N
    · simpa [hbdef, ht] using ham t i
    · simp only [hbdef, ht, if_false, Pi.zero_apply]; exact measurable_const
  have hbsq : ∀ t x, normSq (b t x) ≤ δ ^ 2 := by
    intro t x
    by_cases ht : t < N
    · simpa [hbdef, ht] using hbdd t x
    · simp only [hbdef, ht, if_false]; simp [normSq, dot]; positivity
  have hbabs : ∀ t x i, |b t x i| ≤ |δ| := fun t x i => aux_vmm_coord_le _ δ (hbsq t x) i
  have hbmX : ∀ t i, Measurable (fun x => b t x i) := fun t i => (hbm t i).mono (hF _) le_rfl
  have hbint : ∀ t i, Integrable (fun x => b t x i) μ :=
    fun t i => aux_vmm_int (hbmX t i) _ (hbabs t · i)
  have hbmean : ∀ t i, μ[fun x => b t x i | F t] =ᵐ[μ] 0 := by
    intro t i
    by_cases ht : t < N
    · simpa [hbdef, ht] using hmean t ht i
    · simp only [hbdef, ht, if_false, Pi.zero_apply]
      rw [show (fun _ : X => (0 : ℝ)) = 0 from rfl, condExp_zero]
  -- partial sums
  set K : ℕ → X → Vec m := fun t x i => ∑ s ∈ Finset.range t, b s x i with hKdef
  have hKm : ∀ t i, Measurable[F t] (fun x => K t x i) := by
    intro t i
    refine Finset.measurable_sum _ (fun s hs => ?_)
    have : s + 1 ≤ t := Finset.mem_range.mp hs
    exact (hbm s i).mono (hmono this) le_rfl
  have hKabs : ∀ t x i, |K t x i| ≤ t * |δ| := by
    intro t x i
    calc |K t x i| ≤ ∑ s ∈ Finset.range t, |b s x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.range t, |δ| := Finset.sum_le_sum (fun s _ => hbabs s x i)
      _ = t * |δ| := by simp
  have hKmX : ∀ t i, Measurable (fun x => K t x i) := fun t i => (hKm t i).mono (hF _) le_rfl
  set f : ℕ → X → ℝ := fun t x => normSq (K t x) with hfdef
  set Dc : ℕ → X → ℝ := fun t x => ∑ i, K t x i * b t x i with hDcdef
  have hfstep : ∀ t x, f (t + 1) x = f t x + 2 * Dc t x + normSq (b t x) := by
    intro t x
    have hKs : ∀ i, K (t + 1) x i = K t x i + b t x i := fun i => Finset.sum_range_succ _ _
    change ∑ i, K (t + 1) x i * K (t + 1) x i = ∑ i, K t x i * K t x i +
      2 * ∑ i, K t x i * b t x i + ∑ i, b t x i * b t x i
    simp_rw [hKs]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hfm : ∀ t, Measurable[F t] (f t) := by
    intro t
    simp only [hfdef, normSq, dot]
    exact Finset.measurable_sum _ (fun i _ => (hKm t i).mul (hKm t i))
  have hfmX : ∀ t, Measurable (f t) := fun t => (hfm t).mono (hF _) le_rfl
  have hf0 : ∀ t x, 0 ≤ f t x := fun t x => by
    change 0 ≤ ∑ i, K t x i * K t x i
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hfint : ∀ t, Integrable (f t) μ := by
    intro t
    refine aux_vmm_int (hfmX t) (m * (t * |δ|) ^ 2) (fun x => ?_)
    rw [abs_of_nonneg (hf0 t x)]
    simp only [hfdef, normSq, dot]
    calc ∑ i, K t x i * K t x i ≤ ∑ _i : Fin m, (t * |δ|) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← pow_two, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hKabs t x i) 2
      _ = m * (t * |δ|) ^ 2 := by simp
  have hDcm : ∀ t, Measurable (Dc t) := by
    intro t
    exact Finset.measurable_sum _ (fun i _ => (hKmX t i).mul (hbmX t i))
  have hprodint : ∀ t i, Integrable (fun x => K t x i * b t x i) μ := by
    intro t i
    refine aux_vmm_int ((hKmX t i).mul (hbmX t i)) (t * |δ| * |δ|) (fun x => ?_)
    rw [abs_mul]
    exact mul_le_mul (hKabs t x i) (hbabs t x i) (abs_nonneg _) (by positivity)
  have hDcint : ∀ t, Integrable (Dc t) μ := by
    intro t
    exact integrable_finsetSum Finset.univ (fun i _ => hprodint t i)
  have hDc : ∀ t, μ[Dc t | F t] =ᵐ[μ] 0 := by
    intro t
    have : Dc t = ∑ i, (fun x => K t x i * b t x i) := by
      funext x; simp [hDcdef, Finset.sum_apply]
    rw [this]
    refine (condExp_finsetSum (fun i _ => hprodint t i) _).trans ?_
    have hterm : ∀ i, μ[fun x => K t x i * b t x i | F t] =ᵐ[μ] 0 := by
      intro i
      have h1 := condExp_stronglyMeasurable_mul_of_bound (hF t) (μ := μ)
        (hKm t i).stronglyMeasurable (hbint t i) (t * |δ|)
        (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hKabs t x i))
      refine h1.trans ?_
      filter_upwards [hbmean t i] with x hx
      simp [hx]
    have hall : ∀ᵐ x ∂μ, ∀ i, μ[fun x => K t x i * b t x i | F t] x = 0 :=
      ae_all_iff.mpr (fun i => hterm i)
    filter_upwards [hall] with x hx
    simp [Finset.sum_apply, hx]
  -- submartingale
  have hsub : Submartingale f ℱ μ := by
    refine submartingale_of_condExp_sub_nonneg_nat
      (fun t => (hfm t).stronglyMeasurable) hfint (fun t => ?_)
    have hle : (fun x => 2 * Dc t x) ≤ᵐ[μ] f (t + 1) - f t := by
      refine ae_of_all _ (fun x => ?_)
      simp only [Pi.sub_apply, hfstep t x]
      have : 0 ≤ normSq (b t x) := aux_vmm_normSq_nonneg _
      linarith
    have h2 := condExp_mono (m := F t) ((hDcint t).const_mul 2)
      ((hfint (t + 1)).sub (hfint t)) hle
    have h3 : μ[fun x => 2 * Dc t x | F t] =ᵐ[μ] 0 := by
      have := condExp_smul (μ := μ) (2 : ℝ) (Dc t) (F t)
      refine this.trans ?_
      filter_upwards [hDc t] with x hx
      simp [hx]
    filter_upwards [h2, h3] with x hx1 hx2
    rw [Pi.zero_apply]; rw [hx2] at hx1; exact hx1
  -- second moment
  have hmom : ∀ t, ∫ x, f t x ∂μ ≤ t * δ ^ 2 := by
    intro t
    induction t with
    | zero => simp [hfdef, hKdef, normSq, dot]
    | succ t ih =>
      have hDc0 : ∫ x, Dc t x ∂μ = 0 := by
        rw [← integral_condExp (hF t)]
        rw [integral_congr_ae (hDc t)]; simp
      have hb2int : Integrable (fun x => normSq (b t x)) μ := by
        refine aux_vmm_int ?_ (δ ^ 2) (fun x => ?_)
        · simp only [normSq, dot]
          exact Finset.measurable_sum _ (fun i _ => (hbmX t i).mul (hbmX t i))
        · rw [abs_of_nonneg (aux_vmm_normSq_nonneg _)]
          exact hbsq t x
      have hb2 : ∫ x, normSq (b t x) ∂μ ≤ δ ^ 2 := by
        have := integral_mono hb2int (integrable_const (δ ^ 2)) (fun x => hbsq t x)
        simpa using this
      have e : ∫ x, f (t + 1) x ∂μ = ∫ x, f t x ∂μ + 2 * ∫ x, Dc t x ∂μ +
          ∫ x, normSq (b t x) ∂μ := by
        simp_rw [hfstep]
        rw [integral_add (show Integrable (fun x => f t x + 2 * Dc t x) μ from
            (hfint t).add ((hDcint t).const_mul 2)) hb2int,
          integral_add (hfint t) (show Integrable (fun x => 2 * Dc t x) μ from
            (hDcint t).const_mul 2), integral_const_mul]
      rw [e, hDc0]
      push_cast
      linarith
  -- Doob's maximal inequality
  set ε : NNReal := Real.toNNReal (lam ^ 2) with hε
  have hεr : (ε : ℝ) = lam ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hmax := maximal_ineq hsub (fun t x => hf0 t x) (ε := ε) N
  set S := {x | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    fun k => f k x} with hS
  have hsubset : {x | ∃ t ≤ N, lam ^ 2 < normSq (∑ s ∈ Finset.range t, a s x)} ⊆ S := by
    intro x hx
    obtain ⟨t, htN, ht⟩ := hx
    simp only [hS, Set.mem_ofPred_eq]
    have hKt : (∑ s ∈ Finset.range t, a s x) = K t x := by
      funext i
      simp only [hKdef, hbdef, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have : s < N := lt_of_lt_of_le (Finset.mem_range.mp hs) htN
      simp [this]
    rw [hKt] at ht
    refine le_trans ?_ (Finset.le_sup' (fun k => f k x) (b := t) (Finset.mem_range.mpr (by omega)))
    rw [hεr]; exact ht.le
  have hint_le : ∫ x in S, f N x ∂μ ≤ N * δ ^ 2 :=
    (setIntegral_le_integral (hfint N) (ae_of_all _ (hf0 N))).trans (hmom N)
  have h1 : (ε : ℝ≥0∞) * μ S ≤ ENNReal.ofReal (N * δ ^ 2) :=
    hmax.trans (ENNReal.ofReal_le_ofReal hint_le)
  have hεpos : (0 : ℝ) < lam ^ 2 := by positivity
  have hεe : (ε : ℝ≥0∞) = ENNReal.ofReal (lam ^ 2) := by rw [hε]; rfl
  rw [hεe] at h1
  have hne : ENNReal.ofReal (lam ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hεpos).ne'
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hεpos] at h1
  exact (measure_mono hsubset).trans h1
