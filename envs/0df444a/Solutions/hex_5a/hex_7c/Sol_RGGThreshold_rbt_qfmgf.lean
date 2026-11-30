-- Prove2me | solution 1 for RGGThreshold.rbt_qfmgf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:29.134132+00:00
-- url     : https://prove2.me/submissions/66f41c1b-a044-491a-b069-8d16827ae744

import Mathlib

open MeasureTheory



namespace RBQ

/-! ## Basic helpers -/

lemma ae_box {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) : ∀ᵐ y ∂(Measure.pi ν), ∀ i, |y i| ≤ β := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hb i)

lemma integrable_box {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) (F : (Fin m → ℝ) → ℝ) (hF : Continuous F) :
    Integrable F (Measure.pi ν) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin m => Set.Icc (-β) β) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [ae_box ν β hb] with y hy
  exact hC y (fun i _ => abs_le.mp (hy i))

lemma integrable_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (β : ℝ) (hb : ∀ᵐ y ∂ν, |y| ≤ β)
    (F : ℝ → ℝ) (hF : Continuous F) : Integrable F ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -β) (b := β)).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [hb] with y hy
  exact hC y (abs_le.mp hy)

lemma exp_le_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 / 2 * (1 + |x|) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have hs : ∑ i ∈ Finset.range 3, x ^ i / (Nat.factorial i : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at h
  have h' : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (2 / 9) := by
    refine le_trans h (le_of_eq ?_)
    norm_num [Nat.factorial]
  clear h
  have h := h'
  have hx3 : |x| ^ 3 = x ^ 2 * |x| := by rw [pow_succ, sq_abs]
  have := (abs_le.mp h).2
  have hxa : 0 ≤ x ^ 2 * |x| := by positivity
  nlinarith

/-- One-dimensional MGF bound for a centred variable with `|y| ≤ β`. -/
lemma mgf_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ) (hb : ∀ᵐ y ∂ν, |y| ≤ β)
    (h0 : ∫ y, y ∂ν = 0) (t : ℝ) (ht : |t| * β ≤ 1) :
    ∫ y, Real.exp (t * y) ∂ν ≤ Real.exp ((1 + |t| * β) * (t ^ 2 * ∫ y, y ^ 2 ∂ν) / 2) := by
  have hβ : 0 ≤ β := by
    obtain ⟨y, hy⟩ := hb.exists
    exact le_trans (abs_nonneg _) hy
  have hpt : ∀ᵐ y ∂ν, Real.exp (t * y) ≤ 1 + t * y + (1 + |t| * β) / 2 * t ^ 2 * y ^ 2 := by
    filter_upwards [hb] with y hy
    have hty : |t * y| ≤ |t| * β := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    have h1 := exp_le_quad (t * y) (le_trans hty ht)
    have h2 : (t * y) ^ 2 / 2 * (1 + |t * y|) ≤ (1 + |t| * β) / 2 * t ^ 2 * y ^ 2 := by
      have : (t * y) ^ 2 / 2 * (1 + |t * y|) = (1 + |t * y|) / 2 * t ^ 2 * y ^ 2 := by ring
      rw [this]
      have hp : 0 ≤ t ^ 2 * y ^ 2 := by positivity
      nlinarith
    linarith
  have hi1 : Integrable (fun y => Real.exp (t * y)) ν := integrable_one β hb _ (by fun_prop)
  have hi2 : Integrable (fun y => 1 + t * y + (1 + |t| * β) / 2 * t ^ 2 * y ^ 2) ν :=
    integrable_one β hb _ (by fun_prop)
  have hy1 : Integrable (fun y : ℝ => y) ν := integrable_one β hb _ continuous_id
  have hy2 : Integrable (fun y : ℝ => y ^ 2) ν := integrable_one β hb _ (by fun_prop)
  have hle := integral_mono_ae hi1 hi2 hpt
  have hcalc : ∫ y, (1 + t * y + (1 + |t| * β) / 2 * t ^ 2 * y ^ 2) ∂ν =
      1 + (1 + |t| * β) * (t ^ 2 * ∫ y, y ^ 2 ∂ν) / 2 := by
    have j1 : Integrable (fun y : ℝ => t * y) ν := hy1.const_mul t
    have j2 : Integrable (fun y : ℝ => 1 + t * y) ν := (integrable_const 1).add j1
    have j3 : Integrable (fun y : ℝ => (1 + |t| * β) / 2 * t ^ 2 * y ^ 2) ν := hy2.const_mul _
    rw [integral_add j2 j3, integral_add (integrable_const 1) j1, integral_const_mul,
      integral_const_mul, h0]
    simp; ring
  rw [hcalc] at hle
  exact le_trans hle (by linarith [Real.add_one_le_exp ((1 + |t| * β) * (t ^ 2 * ∫ y, y ^ 2 ∂ν) / 2)])

lemma mgf_one' (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ℓ : ℝ) (hb : ∀ᵐ y ∂ν, |y| ≤ β)
    (h0 : ∫ y, y ∂ν = 0) (hℓ : ℓ * β ≤ 1) (t : ℝ) (ht : |t| ≤ ℓ) :
    ∫ y, Real.exp (t * y - (1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂ν) * t ^ 2) ∂ν ≤ 1 := by
  have hβ : 0 ≤ β := by
    obtain ⟨y, hy⟩ := hb.exists
    exact le_trans (abs_nonneg _) hy
  have hσ : 0 ≤ ∫ y, y ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg y
  have htβ : |t| * β ≤ 1 := le_trans (mul_le_mul_of_nonneg_right ht hβ) hℓ
  have e : ∀ y, Real.exp (t * y - (1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂ν) * t ^ 2) =
      Real.exp (-((1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂ν) * t ^ 2)) * Real.exp (t * y) := by
    intro y; rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul]
  have h1 := mgf_one ν β hb h0 t htβ
  calc Real.exp (-((1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂ν) * t ^ 2)) * ∫ y, Real.exp (t * y) ∂ν
      ≤ Real.exp (-((1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂ν) * t ^ 2)) *
        Real.exp ((1 + |t| * β) * (t ^ 2 * ∫ y, y ^ 2 ∂ν) / 2) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-((1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂ν) * t ^ 2) +
        (1 + |t| * β) * (t ^ 2 * ∫ y, y ^ 2 ∂ν) / 2) := by rw [← Real.exp_add]
    _ ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : |t| * β ≤ ℓ * β := mul_le_mul_of_nonneg_right ht hβ
        have hp : 0 ≤ t ^ 2 * ∫ y, y ^ 2 ∂ν := by positivity
        nlinarith

/-! ## Sequential (supermartingale) bound -/

/-- The predictable coefficient `L_i(y) = a_i + ∑_{j > i} N_ij y_j`. -/
def Lc {m : ℕ} (a : Fin m → ℝ) (N : Fin m → Fin m → ℝ) (i : Fin m) (y : Fin m → ℝ) : ℝ :=
  a i + ∑ j, if i < j then N i j * y j else 0

lemma Lc_cont {m : ℕ} (a : Fin m → ℝ) (N : Fin m → Fin m → ℝ) (i : Fin m) :
    Continuous (Lc a N i) := by
  unfold Lc
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  split_ifs
  · exact continuous_const.mul (continuous_apply j)
  · exact continuous_const

theorem seq_mgf : ∀ (m : ℕ) (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ),
    (∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) → (∀ i, ∫ y, y ∂(ν i) = 0) →
    ∀ (a : Fin m → ℝ) (N : Fin m → Fin m → ℝ) (ℓ : ℝ),
    (∀ i, |a i| + β * ∑ j, (if i < j then |N i j| else 0) ≤ ℓ) → ℓ * β ≤ 1 →
    ∫ y, Real.exp (∑ i, (y i * Lc a N i y -
      (1 + ℓ * β) / 2 * (∫ x, x ^ 2 ∂(ν i)) * Lc a N i y ^ 2)) ∂(Measure.pi ν) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro ν _ β _ _ a N ℓ _ _
    simp
  | succ m ih =>
    intro ν hν β hb h0 a N ℓ hℓ hℓβ
    have hβ : 0 ≤ β := by
      obtain ⟨y, hy⟩ := (hb 0).exists
      exact le_trans (abs_nonneg _) hy
    set c := (1 + ℓ * β) / 2 with hc
    set σ2 : Fin (m + 1) → ℝ := fun i => ∫ x, x ^ 2 ∂(ν i) with hσ2
    set F : (Fin (m + 1) → ℝ) → ℝ := fun y =>
      Real.exp (∑ i, (y i * Lc a N i y - c * σ2 i * Lc a N i y ^ 2)) with hF
    have hFc : Continuous F := by
      simp only [hF]
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => ?_)
      exact ((continuous_apply i).mul (Lc_cont a N i)).sub
        (continuous_const.mul ((Lc_cont a N i).pow 2))
    -- restricted data
    set ν' : Fin m → Measure ℝ := fun j => ν j.succ with hν'
    haveI : ∀ j, IsProbabilityMeasure (ν' j) := fun j => hν j.succ
    set a' : Fin m → ℝ := fun j => a j.succ with ha'
    set N' : Fin m → Fin m → ℝ := fun j k => N j.succ k.succ with hN'
    set l0 : (Fin m → ℝ) → ℝ := fun z => a 0 + ∑ k, N 0 k.succ * z k with hl0
    set G : (Fin m → ℝ) → ℝ := fun z =>
      Real.exp (∑ j, (z j * Lc a' N' j z - c * (∫ x, x ^ 2 ∂(ν' j)) * Lc a' N' j z ^ 2)) with hG
    have hGc : Continuous G := by
      simp only [hG]
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => ?_)
      exact ((continuous_apply i).mul (Lc_cont a' N' i)).sub
        (continuous_const.mul ((Lc_cont a' N' i).pow 2))
    -- decomposition of F along cons
    have hLsucc : ∀ (x : ℝ) (z : Fin m → ℝ) (j : Fin m),
        Lc a N j.succ (Fin.cons x z) = Lc a' N' j z := by
      intro x z j
      simp only [Lc, ha', hN']
      congr 1
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff, Fin.not_lt_zero]
    have hL0 : ∀ (x : ℝ) (z : Fin m → ℝ), Lc a N 0 (Fin.cons x z) = l0 z := by
      intro x z
      simp only [Lc, hl0]
      congr 1
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_pos]
    have hFcons : ∀ (x : ℝ) (z : Fin m → ℝ), F (Fin.cons x z) =
        Real.exp (x * l0 z - c * σ2 0 * l0 z ^ 2) * G z := by
      intro x z
      simp only [hF, hG]
      rw [← Real.exp_add, Fin.sum_univ_succ]
      congr 1
      simp only [Fin.cons_zero, Fin.cons_succ, hL0, hLsucc, hσ2, hν']
    -- measure preserving split
    have hmp := measurePreserving_piFinSuccAbove (fun i => ν i) (0 : Fin (m + 1))
    simp only [Fin.succAbove_zero] at hmp
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 with he
    have hsymm : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.cons p.1 p.2 := by
      intro p
      simp [he, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
    have hFi : Integrable F (Measure.pi ν) := integrable_box ν β hb F hFc
    have hint : ∫ y, F y ∂(Measure.pi ν) =
        ∫ p, F (e.symm p) ∂((ν 0).prod (Measure.pi ν')) := by
      rw [← hmp.integral_comp' (fun p => F (e.symm p))]
      simp
    have hFi' : Integrable (fun p => F (e.symm p)) ((ν 0).prod (Measure.pi ν')) := by
      rw [← hmp.integrable_comp_emb e.measurableEmbedding]
      have : (fun p => F (e.symm p)) ∘ e = F := by ext y; simp
      rw [this]; exact hFi
    rw [hint, integral_prod_symm _ hFi']
    have hbox := ae_box ν' β (fun j => hb j.succ)
    have hin : ∀ᵐ z ∂(Measure.pi ν'), ∫ x, F (e.symm (x, z)) ∂(ν 0) ≤ G z := by
      filter_upwards [hbox] with z hz
      simp_rw [hsymm, hFcons]
      rw [integral_mul_const]
      have hl0b : |l0 z| ≤ ℓ := by
        simp only [hl0]
        refine le_trans (abs_add_le _ _) ?_
        have h1 : |∑ k, N 0 k.succ * z k| ≤ β * ∑ j, (if (0 : Fin (m + 1)) < j then |N 0 j| else 0) := by
          rw [Fin.sum_univ_succ]
          simp only [lt_self_iff_false, if_false, zero_add, Fin.succ_pos, if_true]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, mul_comm β]
          exact mul_le_mul_of_nonneg_left (hz k) (abs_nonneg _)
        linarith [hℓ 0]
      have h1 := mgf_one' (ν 0) β ℓ (hb 0) (h0 0) hℓβ (l0 z) hl0b
      have e2 : ∀ x : ℝ, Real.exp (x * l0 z - c * σ2 0 * l0 z ^ 2) =
          Real.exp (l0 z * x - (1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂(ν 0)) * l0 z ^ 2) := by
        intro x; congr 1; simp only [hc, hσ2]; ring
      simp_rw [e2]
      calc (∫ x, Real.exp (l0 z * x - (1 + ℓ * β) / 2 * (∫ y, y ^ 2 ∂(ν 0)) * l0 z ^ 2) ∂(ν 0)) * G z
          ≤ 1 * G z := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = G z := one_mul _
    have hi1 : Integrable (fun z => ∫ x, F (e.symm (x, z)) ∂(ν 0)) (Measure.pi ν') :=
      hFi'.integral_prod_right
    have hi2 : Integrable G (Measure.pi ν') := integrable_box ν' β (fun j => hb j.succ) G hGc
    refine le_trans (integral_mono_ae hi1 hi2 hin) ?_
    have hℓ' : ∀ j, |a' j| + β * ∑ k, (if j < k then |N' j k| else 0) ≤ ℓ := by
      intro j
      have := hℓ j.succ
      rw [Fin.sum_univ_succ] at this
      simpa [ha', hN', Fin.succ_lt_succ_iff, Fin.not_lt_zero] using this
    exact ih ν' β (fun j => hb j.succ) (fun j => h0 j.succ) a' N' ℓ hℓ' hℓβ

end RBQ



namespace RBQ

/-! ## Products, linear and diagonal MGFs -/

lemma prod_exp {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (f : Fin m → ℝ → ℝ) :
    ∫ y, Real.exp (∑ i, f i (y i)) ∂(Measure.pi ν) = ∏ i, ∫ x, Real.exp (f i x) ∂(ν i) := by
  simp_rw [Real.exp_sum]
  exact integral_fintype_prod_eq_prod (fun i x => Real.exp (f i x))

lemma prod_le_exp {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ Real.exp (b i)) :
    ∏ i, a i ≤ Real.exp (∑ i, b i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => ha i) (fun i _ => hab i)

lemma mgf_fun (ν : Measure ℝ) [IsProbabilityMeasure ν] (g : ℝ → ℝ) (hg : Continuous g) (B : ℝ)
    (hb : ∀ᵐ y ∂ν, |g y| ≤ B) (h0 : ∫ y, g y ∂ν = 0) (t : ℝ) (ht : |t| * B ≤ 1) :
    ∫ y, Real.exp (t * g y) ∂ν ≤ Real.exp ((1 + |t| * B) * (t ^ 2 * ∫ y, g y ^ 2 ∂ν) / 2) := by
  haveI : IsProbabilityMeasure (ν.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hb' : ∀ᵐ y ∂(ν.map g), |y| ≤ B := by
    rw [ae_map_iff hg.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
    exact hb
  have h0' : ∫ y, y ∂(ν.map g) = 0 := by
    have h := integral_map (μ := ν) hg.aemeasurable (f := fun y : ℝ => y)
      continuous_id.aestronglyMeasurable
    rw [h]; exact h0
  have := mgf_one (ν.map g) B hb' h0' t ht
  rw [integral_map hg.aemeasurable (by fun_prop : Continuous fun y => Real.exp (t * y)).aestronglyMeasurable,
    integral_map hg.aemeasurable (by fun_prop : Continuous fun y : ℝ => y ^ 2).aestronglyMeasurable] at this
  exact this

lemma sq_int_le {ν : Measure ℝ} [IsProbabilityMeasure ν] (β : ℝ) (hb : ∀ᵐ y ∂ν, |y| ≤ β) :
    ∫ y, y ^ 2 ∂ν ≤ β ^ 2 := by
  have : ∫ y, y ^ 2 ∂ν ≤ ∫ _y, β ^ 2 ∂ν := by
    apply integral_mono_ae (integrable_one β hb _ (by fun_prop)) (integrable_const _)
    filter_upwards [hb] with y hy
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  simpa using this

lemma lin_mgf {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) (h0 : ∀ i, ∫ y, y ∂(ν i) = 0)
    (c : Fin m → ℝ) (θ : ℝ) (hc : ∀ k, |θ * c k| * β ≤ 1) :
    ∫ y, Real.exp (θ * ∑ k, c k * y k) ∂(Measure.pi ν) ≤
      Real.exp (θ ^ 2 * β ^ 2 * ∑ k, c k ^ 2) := by
  have e : ∀ y : Fin m → ℝ, θ * ∑ k, c k * y k = ∑ k, (θ * c k) * y k := by
    intro y; rw [Finset.mul_sum]; congr 1; ext k; ring
  simp_rw [e]
  rw [prod_exp ν (fun k x => (θ * c k) * x), Finset.mul_sum]
  apply prod_le_exp
  · intro i; exact integral_nonneg fun x => le_of_lt (Real.exp_pos _)
  · intro k
    refine le_trans (mgf_one (ν k) β (hb k) (h0 k) (θ * c k) (hc k)) ?_
    apply Real.exp_le_exp.mpr
    have h1 := sq_int_le β (hb k)
    have h2 : 0 ≤ ∫ y, y ^ 2 ∂(ν k) := integral_nonneg fun y => sq_nonneg y
    have h3 : 0 ≤ (θ * c k) ^ 2 := sq_nonneg _
    have h4 := hc k
    have : (θ * c k) ^ 2 * ∫ y, y ^ 2 ∂(ν k) ≤ (θ * c k) ^ 2 * β ^ 2 :=
      mul_le_mul_of_nonneg_left h1 h3
    have h5 : 0 ≤ (θ * c k) ^ 2 * ∫ y, y ^ 2 ∂(ν k) := mul_nonneg h3 h2
    calc (1 + |θ * c k| * β) * ((θ * c k) ^ 2 * ∫ y, y ^ 2 ∂(ν k)) / 2
        ≤ 2 * ((θ * c k) ^ 2 * ∫ y, y ^ 2 ∂(ν k)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith) h5
      _ ≤ θ ^ 2 * β ^ 2 * c k ^ 2 := by nlinarith

lemma diag_mgf {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β)
    (D : Fin m → ℝ) (θ : ℝ) (hD : ∀ k, |θ * D k| * β ^ 2 ≤ 1) :
    ∫ y, Real.exp (θ * ∑ k, D k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k))) ∂(Measure.pi ν) ≤
      Real.exp (θ ^ 2 * β ^ 4 * ∑ k, D k ^ 2) := by
  have e : ∀ y : Fin m → ℝ, θ * ∑ k, D k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k)) =
      ∑ k, (θ * D k) * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k)) := by
    intro y; rw [Finset.mul_sum]; congr 1; ext k; ring
  simp_rw [e]
  rw [prod_exp ν (fun k x => (θ * D k) * (x ^ 2 - ∫ x, x ^ 2 ∂(ν k))), Finset.mul_sum]
  apply prod_le_exp
  · intro i; exact integral_nonneg fun x => le_of_lt (Real.exp_pos _)
  · intro k
    set s := ∫ x, x ^ 2 ∂(ν k) with hs
    have hs0 : 0 ≤ s := integral_nonneg fun y => sq_nonneg y
    have hsβ : s ≤ β ^ 2 := sq_int_le β (hb k)
    have hgb : ∀ᵐ y ∂(ν k), |y ^ 2 - s| ≤ β ^ 2 := by
      filter_upwards [hb k] with y hy
      have : y ^ 2 ≤ β ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
    have hg0 : ∫ y, (y ^ 2 - s) ∂(ν k) = 0 := by
      rw [integral_sub (integrable_one β (hb k) _ (by fun_prop)) (integrable_const s)]
      simp [hs]
    have hg2 : ∫ y, (y ^ 2 - s) ^ 2 ∂(ν k) ≤ β ^ 4 := by
      have : ∫ y, (y ^ 2 - s) ^ 2 ∂(ν k) ≤ ∫ _y, (β ^ 2) ^ 2 ∂(ν k) := by
        apply integral_mono_ae (integrable_one β (hb k) _ (by fun_prop)) (integrable_const _)
        filter_upwards [hgb] with y hy
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      simp at this; nlinarith
    refine le_trans (mgf_fun (ν k) (fun y => y ^ 2 - s) (by fun_prop) (β ^ 2) hgb hg0 (θ * D k)
      (hD k)) ?_
    apply Real.exp_le_exp.mpr
    have h2 : 0 ≤ ∫ y, (y ^ 2 - s) ^ 2 ∂(ν k) := integral_nonneg fun y => sq_nonneg _
    have h3 : 0 ≤ (θ * D k) ^ 2 := sq_nonneg _
    have h5 : 0 ≤ (θ * D k) ^ 2 * ∫ y, (y ^ 2 - s) ^ 2 ∂(ν k) := mul_nonneg h3 h2
    have : (θ * D k) ^ 2 * ∫ y, (y ^ 2 - s) ^ 2 ∂(ν k) ≤ (θ * D k) ^ 2 * β ^ 4 :=
      mul_le_mul_of_nonneg_left hg2 h3
    calc (1 + |θ * D k| * β ^ 2) * ((θ * D k) ^ 2 * ∫ y, (y ^ 2 - s) ^ 2 ∂(ν k)) / 2
        ≤ 2 * ((θ * D k) ^ 2 * ∫ y, (y ^ 2 - s) ^ 2 ∂(ν k)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith [hD k]) h5
      _ ≤ θ ^ 2 * β ^ 4 * D k ^ 2 := by nlinarith

/-! ## Hölder step -/

lemma holder_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z V : Ω → ℝ) (p q c V0 Λ : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1)
    (hZ : Integrable (fun ω => Real.exp (Z ω)) μ)
    (h1i : Integrable (fun ω => Real.exp (p * Z ω - c * p ^ 2 * V ω)) μ)
    (h2i : Integrable (fun ω => Real.exp (q * c * p * (V ω - V0))) μ)
    (h1 : ∫ ω, Real.exp (p * Z ω - c * p ^ 2 * V ω) ∂μ ≤ 1)
    (h2 : ∫ ω, Real.exp (q * c * p * (V ω - V0)) ∂μ ≤ Real.exp Λ) :
    ∫ ω, Real.exp (Z ω) ∂μ ≤ Real.exp (c * p * V0 + Λ / q) := by
  have hpq' : p + q = p * q := by
    field_simp at hpq; linarith
  set s := c * V0 + Λ / (p * q) with hs
  have hpw : ∀ ω, Real.exp (Z ω) ≤
      1 / p * (Real.exp (p * s) * Real.exp (p * Z ω - c * p ^ 2 * V ω)) +
      1 / q * (Real.exp (q * (c * p * V0 - s)) * Real.exp (q * c * p * (V ω - V0))) := by
    intro ω
    have hc := convexOn_exp.2 (Set.mem_univ (p * Z ω - c * p ^ 2 * V ω + p * s))
      (Set.mem_univ (q * c * p * (V ω - V0) + q * (c * p * V0 - s)))
      (by positivity : (0 : ℝ) ≤ 1 / p) (by positivity : (0 : ℝ) ≤ 1 / q) hpq
    simp only [smul_eq_mul] at hc
    have e1 : 1 / p * (p * Z ω - c * p ^ 2 * V ω + p * s) +
        1 / q * (q * c * p * (V ω - V0) + q * (c * p * V0 - s)) = Z ω := by
      field_simp; ring
    rw [e1] at hc
    refine le_trans hc (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hI : Integrable (fun ω => 1 / p * (Real.exp (p * s) * Real.exp (p * Z ω - c * p ^ 2 * V ω)) +
      1 / q * (Real.exp (q * (c * p * V0 - s)) * Real.exp (q * c * p * (V ω - V0)))) μ :=
    ((h1i.const_mul _).const_mul _).add ((h2i.const_mul _).const_mul _)
  have hle := integral_mono hZ hI hpw
  rw [integral_add ((h1i.const_mul _).const_mul _) ((h2i.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hle
  refine le_trans hle ?_
  have hA : 1 / p * (Real.exp (p * s) * ∫ ω, Real.exp (p * Z ω - c * p ^ 2 * V ω) ∂μ) ≤
      1 / p * Real.exp (p * s) := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (p * s)))
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hB : 1 / q * (Real.exp (q * (c * p * V0 - s)) *
      ∫ ω, Real.exp (q * c * p * (V ω - V0)) ∂μ) ≤ 1 / q * Real.exp (p * s) := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (q * (c * p * V0 - s))))
    rw [← Real.exp_add] at this
    have e : q * (c * p * V0 - s) + Λ = p * s := by
      have h3 : q * (c * p * V0 - s) + Λ - p * s =
          c * V0 * (p * q - (p + q)) + Λ * (1 - (1 / p + 1 / q)) := by
        rw [hs]; field_simp; ring
      rw [hpq', hpq] at h3; linarith
    rw [e] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e2 : p * s = c * p * V0 + Λ / q := by
    rw [hs]; field_simp
  calc _ ≤ 1 / p * Real.exp (p * s) + 1 / q * Real.exp (p * s) := add_le_add hA hB
    _ = Real.exp (p * s) := by rw [← add_mul, hpq, one_mul]
    _ = _ := by rw [e2]

end RBQ



namespace RBQ

/-! ## The predictable quadratic variation and its decomposition -/

def Dco {m : ℕ} (w : Fin m → ℝ) (M : Fin m → Fin m → ℝ) (k : Fin m) : ℝ :=
  4 * ∑ i, if i < k then w i * M i k ^ 2 else 0

def cco {m : ℕ} (w A : Fin m → ℝ) (M : Fin m → Fin m → ℝ) (k : Fin m) : ℝ :=
  8 * ∑ i, if i < k then w i * A i * M i k else 0

def Pco {m : ℕ} (w : Fin m → ℝ) (M : Fin m → Fin m → ℝ) (k l : Fin m) : ℝ :=
  if k = l then 0 else 4 * ∑ i, if i < k ∧ i < l then w i * M i k * M i l else 0

def Vf {m : ℕ} (w A : Fin m → ℝ) (M : Fin m → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ i, w i * (2 * A i + 2 * ∑ j, if i < j then M i j * y j else 0) ^ 2

lemma V_split {m : ℕ} (w A : Fin m → ℝ) (M : Fin m → Fin m → ℝ) (y : Fin m → ℝ) :
    Vf w A M y = (4 * ∑ i, w i * A i ^ 2 + ∑ k, Dco w M k * w k) + ∑ k, cco w A M k * y k +
      ∑ k, Dco w M k * (y k ^ 2 - w k) + ∑ k, ∑ l, Pco w M k l * y k * y l := by
  set S : Fin m → ℝ := fun i => ∑ j, if i < j then M i j * y j else 0 with hS
  have hV : Vf w A M y = ∑ i, (4 * (w i * A i ^ 2) + 8 * w i * A i * S i + 4 * w i * S i ^ 2) := by
    unfold Vf; refine Finset.sum_congr rfl fun i _ => ?_; simp only [hS]; ring
  have hlin : ∑ i, 8 * w i * A i * S i = ∑ k, cco w A M k * y k := by
    simp only [hS, cco, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hquad : ∑ i, 4 * w i * S i ^ 2 =
      ∑ k, ∑ l, (Pco w M k l + if k = l then Dco w M k else 0) * y k * y l := by
    have e1 : ∀ i, 4 * w i * S i ^ 2 = ∑ k, ∑ l, 4 * w i * (if i < k then M i k * y k else 0) *
        (if i < l then M i l * y l else 0) := by
      intro i
      simp only [hS]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l
    · subst hkl
      simp only [Pco, Dco, if_true, zero_add, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · simp only [Pco, hkl, if_false, add_zero, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : i < k <;> by_cases h2 : i < l <;> simp [h1, h2] <;> ring
  have hdiag : ∑ k, ∑ l, (Pco w M k l + if k = l then Dco w M k else 0) * y k * y l =
      ∑ k, ∑ l, Pco w M k l * y k * y l + ∑ k, Dco w M k * y k ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ l, (Pco w M k l + if k = l then Dco w M k else 0) * y k * y l =
        Pco w M k l * y k * y l + (if k = l then Dco w M k * y k * y l else 0) := by
      intro l; split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [hV, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hlin, hquad, hdiag]
  have : ∑ k, Dco w M k * y k ^ 2 = ∑ k, Dco w M k * w k + ∑ k, Dco w M k * (y k ^ 2 - w k) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [this]; ring

/-! ## Deterministic coefficient bounds -/

lemma cs_w {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i) * ∑ i, a i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * b i)
  have e1 : ∀ i, Real.sqrt (a i) * (Real.sqrt (a i) * b i) = a i * b i := by
    intro i; rw [← mul_assoc, Real.mul_self_sqrt (ha i)]
  have e2 : ∀ i, Real.sqrt (a i) ^ 2 = a i := fun i => Real.sq_sqrt (ha i)
  have e3 : ∀ i, (Real.sqrt (a i) * b i) ^ 2 = a i * b i ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (ha i)]
  simp only [e1, e2, e3] at h
  exact h

section coef

variable {m : ℕ} {w : Fin m → ℝ} (A : Fin m → ℝ) {M : Fin m → Fin m → ℝ} {β R Aa : ℝ}
  (hw0 : ∀ i, 0 ≤ w i) (hwβ : ∀ i, w i ≤ β ^ 2) (hsym : ∀ i j, M i j = M j i)
  (hR : ∀ i, ∑ j, |M i j| ≤ R) (hA : ∀ i, |A i| ≤ Aa)
include hw0 hwβ hsym hR

lemma Mle {i j : Fin m} : |M i j| ≤ R :=
  le_trans (Finset.single_le_sum (f := fun j => |M i j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)) (hR i)

lemma colsum (k : Fin m) : ∑ i, |M i k| ≤ R := by
  have : ∑ i, |M i k| = ∑ i, |M k i| := Finset.sum_congr rfl fun i _ => by rw [hsym]
  rw [this]; exact hR k

lemma R_nonneg [NeZero m] : 0 ≤ R :=
  le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hR 0)

lemma cco_abs (k : Fin m) (hA : ∀ i, |A i| ≤ Aa) : |cco w A M k| ≤ 8 * β ^ 2 * Aa * R := by
  have hAa : ∀ i, 0 ≤ Aa := fun i => le_trans (abs_nonneg _) (hA i)
  unfold cco
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h1 : |∑ i, (if i < k then w i * A i * M i k else 0)| ≤ ∑ i, β ^ 2 * Aa * |M i k| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (hw0 i)]
      have := hA i
      have h2 : w i * |A i| ≤ β ^ 2 * Aa :=
        mul_le_mul (hwβ i) this (abs_nonneg _) (le_trans (hw0 i) (hwβ i))
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    · simp only [abs_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (hAa i)) (abs_nonneg _)
  have h3 : ∑ i, β ^ 2 * Aa * |M i k| ≤ β ^ 2 * Aa * R := by
    rw [← Finset.mul_sum]
    by_cases hm : Nonempty (Fin m)
    · exact mul_le_mul_of_nonneg_left (colsum hw0 hwβ hsym hR k) (mul_nonneg (sq_nonneg _) (hAa k))
    · exact absurd ⟨k⟩ hm
  nlinarith

lemma cco_sq : ∑ k, cco w A M k ^ 2 ≤ 64 * β ^ 4 * R ^ 2 * ∑ i, A i ^ 2 := by
  have hT : ∀ k, cco w A M k ^ 2 ≤ 64 * β ^ 4 * (∑ i, |M i k| * |A i|) ^ 2 := by
    intro k
    unfold cco
    have h1 : |∑ i, (if i < k then w i * A i * M i k else 0)| ≤ β ^ 2 * ∑ i, |M i k| * |A i| := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (hw0 i)]
        have := mul_le_mul_of_nonneg_right (hwβ i) (mul_nonneg (abs_nonneg (A i)) (abs_nonneg (M i k)))
        nlinarith
      · simp only [abs_zero]; positivity
    have h2 : (∑ i, (if i < k then w i * A i * M i k else 0)) ^ 2 ≤
        (β ^ 2 * ∑ i, |M i k| * |A i|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (8 * ∑ i, (if i < k then w i * A i * M i k else 0)) ^ 2
        = 64 * (∑ i, (if i < k then w i * A i * M i k else 0)) ^ 2 := by ring
      _ ≤ 64 * (β ^ 2 * ∑ i, |M i k| * |A i|) ^ 2 := by linarith
      _ = 64 * β ^ 4 * (∑ i, |M i k| * |A i|) ^ 2 := by ring
  have hC : ∀ k, (∑ i, |M i k| * |A i|) ^ 2 ≤ R * ∑ i, |M i k| * A i ^ 2 := by
    intro k
    have := cs_w (fun i => |M i k|) (fun i => |A i|) (fun i => abs_nonneg _)
    simp only [sq_abs] at this
    refine le_trans this (mul_le_mul_of_nonneg_right (colsum hw0 hwβ hsym hR k)
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hS : ∑ k, ∑ i, |M i k| * A i ^ 2 ≤ R * ∑ i, A i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)
  have hR0 : ∀ k : Fin m, 0 ≤ R := fun k =>
    le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hR k)
  calc ∑ k, cco w A M k ^ 2 ≤ ∑ k, 64 * β ^ 4 * (R * ∑ i, |M i k| * A i ^ 2) :=
        Finset.sum_le_sum fun k _ => le_trans (hT k)
          (mul_le_mul_of_nonneg_left (hC k) (by positivity))
    _ = 64 * β ^ 4 * R * ∑ k, ∑ i, |M i k| * A i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ ≤ 64 * β ^ 4 * R * (R * ∑ i, A i ^ 2) := by
        by_cases hm : Nonempty (Fin m)
        · obtain ⟨k0⟩ := hm
          exact mul_le_mul_of_nonneg_left hS (by have := hR0 k0; positivity)
        · simp [not_nonempty_iff.mp hm]
    _ = _ := by ring

lemma Dco_nonneg (k : Fin m) : 0 ≤ Dco w M k := by
  unfold Dco
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact mul_nonneg (hw0 i) (sq_nonneg _)
    · exact le_rfl)

lemma Dco_le_sum (k : Fin m) : Dco w M k ≤ 4 * β ^ 2 * ∑ i, M i k ^ 2 := by
  unfold Dco
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (hwβ i) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sqM_le (k : Fin m) : ∑ i, M i k ^ 2 ≤ R ^ 2 := by
  calc ∑ i, M i k ^ 2 ≤ ∑ i, |M i k| * R := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left (Mle hw0 hwβ hsym hR) (abs_nonneg _)
    _ = (∑ i, |M i k|) * R := by rw [Finset.sum_mul]
    _ ≤ R * R := by
        have hR0 : 0 ≤ R := le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hR k)
        exact mul_le_mul_of_nonneg_right (colsum hw0 hwβ hsym hR k) hR0
    _ = R ^ 2 := by ring

lemma Dco_le (k : Fin m) : Dco w M k ≤ 4 * β ^ 2 * R ^ 2 :=
  le_trans (Dco_le_sum hw0 hwβ hsym hR k)
    (mul_le_mul_of_nonneg_left (sqM_le hw0 hwβ hsym hR k) (by positivity))

lemma Dco_sq : ∑ k, Dco w M k ^ 2 ≤ 16 * β ^ 4 * R ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
  calc ∑ k, Dco w M k ^ 2 ≤ ∑ k, (4 * β ^ 2 * R ^ 2) * (4 * β ^ 2 * ∑ i, M i k ^ 2) :=
        Finset.sum_le_sum fun k _ => by
          rw [sq]
          exact mul_le_mul (Dco_le hw0 hwβ hsym hR k) (Dco_le_sum hw0 hwβ hsym hR k)
            (Dco_nonneg hw0 hwβ hsym hR k) (by positivity)
    _ = 16 * β ^ 4 * R ^ 2 * ∑ k, ∑ i, M i k ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = 16 * β ^ 4 * R ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by rw [Finset.sum_comm]

lemma Pco_symm (k l : Fin m) : Pco w M k l = Pco w M l k := by
  unfold Pco
  by_cases h : k = l
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i < k <;> by_cases h2 : i < l <;> simp [h1, h2]; ring

lemma Pco_diag (k : Fin m) : Pco w M k k = 0 := by simp [Pco]

lemma Pco_abs_le (k l : Fin m) : |Pco w M k l| ≤ 4 * ∑ i, w i * |M i k| * |M i l| := by
  unfold Pco
  split_ifs
  · simp only [abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by
      have := hw0 i; positivity)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (hw0 i)]
    · simp only [abs_zero]; have := hw0 i; positivity

lemma Pco_row (k : Fin m) : ∑ l, |Pco w M k l| ≤ 4 * β ^ 2 * R ^ 2 := by
  have hR0 : 0 ≤ R := le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hR k)
  calc ∑ l, |Pco w M k l| ≤ ∑ l, 4 * ∑ i, w i * |M i k| * |M i l| :=
        Finset.sum_le_sum fun l _ => Pco_abs_le hw0 hwβ hsym hR k l
    _ = 4 * ∑ i, w i * |M i k| * ∑ l, |M i l| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 4 * ∑ i, β ^ 2 * |M i k| * R := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hwβ i) (abs_nonneg _)) (hR i)
          (Finset.sum_nonneg fun l _ => abs_nonneg _) (by positivity)
    _ = 4 * β ^ 2 * R * ∑ i, |M i k| := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ 4 * β ^ 2 * R * R := mul_le_mul_of_nonneg_left (colsum hw0 hwβ hsym hR k) (by positivity)
    _ = 4 * β ^ 2 * R ^ 2 := by ring

lemma Pco_sq : ∑ k, ∑ l, Pco w M k l ^ 2 ≤ 16 * β ^ 4 * R ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
  have hwa : ∀ i l, 0 ≤ w i * |M i l| := fun i l => mul_nonneg (hw0 i) (abs_nonneg _)
  have h1 : ∀ k l, Pco w M k l ^ 2 ≤ 16 * (β ^ 2 * R) * ∑ i, w i * |M i l| * M i k ^ 2 := by
    intro k l
    have hR0 : 0 ≤ R := le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hR k)
    have ha := Pco_abs_le hw0 hwβ hsym hR k l
    have hb : (Pco w M k l) ^ 2 ≤ (4 * ∑ i, w i * |M i k| * |M i l|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hcs := cs_w (fun i => w i * |M i l|) (fun i => |M i k|) (fun i => hwa i l)
    simp only [sq_abs] at hcs
    have e : ∑ i, w i * |M i k| * |M i l| = ∑ i, w i * |M i l| * |M i k| :=
      Finset.sum_congr rfl fun i _ => by ring
    have hsum : ∑ i, w i * |M i l| ≤ β ^ 2 * R := by
      calc ∑ i, w i * |M i l| ≤ ∑ i, β ^ 2 * |M i l| :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwβ i) (abs_nonneg _)
        _ = β ^ 2 * ∑ i, |M i l| := by rw [Finset.mul_sum]
        _ ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left (colsum hw0 hwβ hsym hR l) (sq_nonneg _)
    have hnn : 0 ≤ ∑ i, w i * |M i l| * M i k ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hwa i l) (sq_nonneg _)
    calc Pco w M k l ^ 2 ≤ 16 * (∑ i, w i * |M i l| * |M i k|) ^ 2 := by rw [e] at hb; nlinarith
      _ ≤ 16 * ((∑ i, w i * |M i l|) * ∑ i, w i * |M i l| * M i k ^ 2) := by linarith
      _ ≤ 16 * (β ^ 2 * R * ∑ i, w i * |M i l| * M i k ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hsum hnn
      _ = _ := by ring
  have hR0' : ∀ k : Fin m, 0 ≤ R := fun k =>
    le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hR k)
  calc ∑ k, ∑ l, Pco w M k l ^ 2 ≤ ∑ k, ∑ l, 16 * (β ^ 2 * R) * ∑ i, w i * |M i l| * M i k ^ 2 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l
    _ = 16 * (β ^ 2 * R) * ∑ i, w i * (∑ l, |M i l|) * ∑ k, M i k ^ 2 := by
        have h2 : ∀ k, ∑ l, 16 * (β ^ 2 * R) * ∑ i, w i * |M i l| * M i k ^ 2 =
            ∑ i, ∑ l, 16 * (β ^ 2 * R) * (w i * |M i l| * M i k ^ 2) := by
          intro k
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
        simp_rw [h2]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h3 : 16 * (β ^ 2 * R) * (w i * (∑ l, |M i l|) * ∑ k, M i k ^ 2) =
            (∑ k, 16 * (β ^ 2 * R) * w i * M i k ^ 2) * (∑ l, |M i l|) := by
          rw [← Finset.mul_sum]; ring
        rw [h3, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ 16 * (β ^ 2 * R) * ∑ i, β ^ 2 * R * ∑ k, M i k ^ 2 := by
        by_cases hm : Nonempty (Fin m)
        · obtain ⟨k0⟩ := hm
          have := hR0' k0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun i _ => ?_
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun k _ => sq_nonneg _)
          exact mul_le_mul (hwβ i) (hR i) (Finset.sum_nonneg fun l _ => abs_nonneg _) (sq_nonneg _)
        · simp [not_nonempty_iff.mp hm]
    _ = 16 * β ^ 4 * R ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring

end coef

end RBQ



namespace RBQ

/-! ## Algebraic identities -/

lemma split_lt {m : ℕ} (F : Fin m → Fin m → ℝ) (hF : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if i < j then F i j else 0) + (if j < i then F i j else 0)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp [hF]
  · simp [h, not_lt.mpr h.le]

lemma sym_sum {m : ℕ} (F : Fin m → Fin m → ℝ) (hF : ∀ i, F i i = 0) (hs : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j, (if i < j then F i j else 0) := by
  rw [split_lt F hF]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then F i j else 0)]
  have : ∑ y, ∑ x, (if y < x then F x y else 0) = ∑ i, ∑ j, (if i < j then F i j else 0) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  rw [this]; ring

lemma Z_eq {m : ℕ} (M : Fin m → Fin m → ℝ) (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (A y : Fin m → ℝ) :
    ∑ i, ∑ j, M i j * y i * y j + 2 * ∑ i, A i * y i =
      ∑ i, y i * (2 * A i + 2 * ∑ j, if i < j then M i j * y j else 0) := by
  rw [sym_sum (fun i j => M i j * y i * y j) (fun i => by simp [hdiag])
    (fun i j => by rw [hsym]; ring)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
  have : ∑ j, 2 * (if i < j then M i j * y i * y j else 0) =
      ∑ j, y i * (2 * (if i < j then M i j * y j else 0)) :=
    Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [this]; ring

lemma D_identity {m : ℕ} (w : Fin m → ℝ) (M : Fin m → Fin m → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hdiag : ∀ i, M i i = 0) :
    ∑ k, Dco w M k * w k = 2 * ∑ i, ∑ j, M i j ^ 2 * w i * w j := by
  rw [sym_sum (fun i j => M i j ^ 2 * w i * w j) (fun i => by simp [hdiag])
    (fun i j => by rw [hsym]; ring)]
  simp only [Dco, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma pair_int {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {j k : Fin m} (hjk : j ≠ k) :
    ∫ y, y j * y k ∂(Measure.pi ν) = (∫ x, x ∂(ν j)) * (∫ x, x ∂(ν k)) := by
  have hind := ProbabilityTheory.iIndepFun_pi (μ := ν) (X := fun _ (x : ℝ) => x)
    (fun _ => measurable_id.aemeasurable)
  have h := (hind.indepFun hjk).integral_mul_eq_mul_integral
    (measurable_pi_apply j).aestronglyMeasurable (measurable_pi_apply k).aestronglyMeasurable
  have e : ∀ i, ∫ ω, ω i ∂(Measure.pi ν) = ∫ x, x ∂(ν i) := by
    intro i
    have h1 := integral_map (μ := Measure.pi ν) (measurable_pi_apply i).aemeasurable
      (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable
    rw [(measurePreserving_eval ν i).map_eq] at h1
    exact h1.symm
  rw [← e j, ← e k]
  exact h

lemma cont_S {m : ℕ} (M : Fin m → Fin m → ℝ) (i : Fin m) :
    Continuous (fun y : Fin m → ℝ => ∑ j, if i < j then M i j * y j else 0) := by
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_if_const _ (fun _ => continuous_const.mul (continuous_apply j))
    (fun _ => continuous_const)

lemma cont_quad {m : ℕ} (M : Fin m → Fin m → ℝ) :
    Continuous (fun y : Fin m → ℝ => ∑ i, ∑ j, M i j * y i * y j) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

lemma cont_lin {m : ℕ} (c : Fin m → ℝ) :
    Continuous (fun y : Fin m → ℝ => ∑ i, c i * y i) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma cont_Vf {m : ℕ} (w A : Fin m → ℝ) (M : Fin m → Fin m → ℝ) : Continuous (Vf w A M) := by
  unfold Vf
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_const.add (continuous_const.mul (cont_S M i))).pow 2)

lemma cont_diag {m : ℕ} (D w : Fin m → ℝ) :
    Continuous (fun y : Fin m → ℝ => ∑ k, D k * (y k ^ 2 - w k)) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (((continuous_apply k).pow 2).sub
    continuous_const)

lemma exp3 (a b c : ℝ) : Real.exp (a + b + c) ≤
    (Real.exp (3 * a) + Real.exp (3 * b) + Real.exp (3 * c)) / 3 := by
  have h1 := convexOn_exp.2 (Set.mem_univ (3 * a)) (Set.mem_univ ((3 * b + 3 * c) / 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have h2 := convexOn_exp.2 (Set.mem_univ (3 * b)) (Set.mem_univ (3 * c))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  have e1 : 1 / 3 * (3 * a) + 2 / 3 * ((3 * b + 3 * c) / 2) = a + b + c := by ring
  have e2 : 1 / 2 * (3 * b) + 1 / 2 * (3 * c) = (3 * b + 3 * c) / 2 := by ring
  rw [e1] at h1; rw [e2] at h2
  linarith

/-! ## The core MGF bound -/

theorem core_mgf {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) (h0 : ∀ i, ∫ y, y ∂(ν i) = 0)
    (M : Fin m → Fin m → ℝ) (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (R : ℝ) (hR : ∀ i, ∑ j, |M i j| ≤ R) (A : Fin m → ℝ) (Aa : ℝ) (hA : ∀ i, |A i| ≤ Aa)
    (p : ℝ) (hp : 1 < p) (hℓ : 2 * p * (β * Aa + β ^ 2 * R) ≤ 1)
    (κ : ℝ) (hκ : κ = p / (p - 1) * ((1 + 2 * p * (β * Aa + β ^ 2 * R)) / 2) * p)
    (h1 : 24 * κ * β ^ 3 * Aa * R ≤ 1) (h2 : 12 * κ * β ^ 4 * R ^ 2 ≤ 1)
    (Λ3 : ℝ) (hΛ3 : 0 ≤ Λ3)
    (hoff : ∫ y, Real.exp (3 * κ * ∑ k, ∑ l, Pco (fun i => ∫ x, x ^ 2 ∂(ν i)) M k l * y k * y l)
      ∂(Measure.pi ν) ≤ Real.exp Λ3) :
    ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j + 2 * ∑ i, A i * y i) ∂(Measure.pi ν) ≤
      Real.exp ((1 + 2 * p * (β * Aa + β ^ 2 * R)) / 2 * p *
          (4 * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * A i ^ 2 +
            ∑ k, Dco (fun i => ∫ x, x ^ 2 ∂(ν i)) M k * (∫ x, x ^ 2 ∂(ν k))) +
        (p - 1) / p * (576 * κ ^ 2 * β ^ 6 * R ^ 2 * ∑ i, A i ^ 2 +
          144 * κ ^ 2 * β ^ 8 * R ^ 2 * ∑ i, ∑ j, M i j ^ 2 + Λ3)) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    have hL : ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j + 2 * ∑ i, A i * y i)
        ∂(Measure.pi ν) = 1 := by simp
    rw [hL]
    apply Real.one_le_exp
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, add_zero]
    have : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
    nlinarith
  set w : Fin m → ℝ := fun i => ∫ x, x ^ 2 ∂(ν i) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => integral_nonneg fun x => sq_nonneg x
  have hwβ : ∀ i, w i ≤ β ^ 2 := fun i => sq_int_le β (hb i)
  have hβ : 0 ≤ β := by
    obtain ⟨y, hy⟩ := (hb ⟨0, hm0⟩).exists
    exact le_trans (abs_nonneg _) hy
  have hAa : 0 ≤ Aa := le_trans (abs_nonneg _) (hA ⟨0, hm0⟩)
  have hR0 : 0 ≤ R := le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hR ⟨0, hm0⟩)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set ℓ := 2 * p * (Aa + β * R) with hℓdef
  have hℓβe : ℓ * β = 2 * p * (β * Aa + β ^ 2 * R) := by simp only [hℓdef]; ring
  have hℓβ : ℓ * β ≤ 1 := by rw [hℓβe]; exact hℓ
  set c := (1 + 2 * p * (β * Aa + β ^ 2 * R)) / 2 with hc
  set q := p / (p - 1) with hq
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : 1 / p + 1 / q = 1 := by simp only [hq]; field_simp; ring
  have hκ' : κ = q * c * p := by rw [hκ]
  have hc0 : 0 ≤ c := by simp only [hc]; positivity
  have hκ0 : 0 ≤ κ := by rw [hκ']; positivity
  -- the functions
  set Z : (Fin m → ℝ) → ℝ := fun y => ∑ i, ∑ j, M i j * y i * y j + 2 * ∑ i, A i * y i with hZ
  have hZc : Continuous Z := (cont_quad M).add (continuous_const.mul (cont_lin A))
  set V0 := 4 * ∑ i, w i * A i ^ 2 + ∑ k, Dco w M k * w k with hV0
  -- sequential bound
  have hcond : ∀ i, |2 * p * A i| + β * ∑ j, (if i < j then |2 * p * M i j| else 0) ≤ ℓ := by
    intro i
    have e1 : |2 * p * A i| = 2 * p * |A i| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * p)]
    have e2 : ∑ j, (if i < j then |2 * p * M i j| else 0) ≤ 2 * p * R := by
      calc _ ≤ ∑ j, 2 * p * |M i j| := Finset.sum_le_sum fun j _ => by
              split_ifs
              · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * p)]
              · positivity
        _ = 2 * p * ∑ j, |M i j| := by rw [Finset.mul_sum]
        _ ≤ 2 * p * R := mul_le_mul_of_nonneg_left (hR i) (by positivity)
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left e2 hβ
    have h4 := mul_le_mul_of_nonneg_left (hA i) (by positivity : (0 : ℝ) ≤ 2 * p)
    simp only [hℓdef]; nlinarith
  have hs := seq_mgf m ν β hb h0 (fun i => 2 * p * A i) (fun i j => 2 * p * M i j) ℓ hcond hℓβ
  have hLc : ∀ i (y : Fin m → ℝ), Lc (fun i => 2 * p * A i) (fun i j => 2 * p * M i j) i y =
      p * (2 * A i + 2 * ∑ j, if i < j then M i j * y j else 0) := by
    intro i y
    simp only [Lc, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  have hI1 : ∀ y : Fin m → ℝ, (∑ i, (y i * Lc (fun i => 2 * p * A i) (fun i j => 2 * p * M i j) i y -
      (1 + ℓ * β) / 2 * (∫ x, x ^ 2 ∂(ν i)) *
        Lc (fun i => 2 * p * A i) (fun i j => 2 * p * M i j) i y ^ 2)) =
      p * Z y - c * p ^ 2 * Vf w A M y := by
    intro y
    simp only [hZ]
    rw [Z_eq M hsym hdiag A y, hℓβe]
    simp only [hLc, Vf, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hc]; ring
  have hseq : ∫ y, Real.exp (p * Z y - c * p ^ 2 * Vf w A M y) ∂(Measure.pi ν) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hs
    congr 1; ext y; rw [hI1 y]
  -- the increment bound
  set Λ1 := 576 * κ ^ 2 * β ^ 6 * R ^ 2 * ∑ i, A i ^ 2 with hΛ1
  set Λ2 := 144 * κ ^ 2 * β ^ 8 * R ^ 2 * ∑ i, ∑ j, M i j ^ 2 with hΛ2
  have hΛ10 : 0 ≤ Λ1 := by simp only [hΛ1]; positivity
  have hΛ20 : 0 ≤ Λ2 := by simp only [hΛ2]; positivity
  have hE1 : ∫ y, Real.exp (3 * κ * ∑ k, cco w A M k * y k) ∂(Measure.pi ν) ≤ Real.exp Λ1 := by
    refine le_trans (lin_mgf ν β hb h0 (cco w A M) (3 * κ) (fun k => ?_)) ?_
    · have := cco_abs A hw0 hwβ hsym hR k hA
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * κ)]
      calc 3 * κ * |cco w A M k| * β ≤ 3 * κ * (8 * β ^ 2 * Aa * R) * β := by
            apply mul_le_mul_of_nonneg_right _ hβ
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 24 * κ * β ^ 3 * Aa * R := by ring
        _ ≤ 1 := h1
    · apply Real.exp_le_exp.mpr
      have := cco_sq A hw0 hwβ hsym hR
      simp only [hΛ1]
      have h9 : 0 ≤ (3 * κ) ^ 2 * β ^ 2 := by positivity
      calc (3 * κ) ^ 2 * β ^ 2 * ∑ k, cco w A M k ^ 2
          ≤ (3 * κ) ^ 2 * β ^ 2 * (64 * β ^ 4 * R ^ 2 * ∑ i, A i ^ 2) :=
            mul_le_mul_of_nonneg_left this h9
        _ = _ := by ring
  have hE2 : ∫ y, Real.exp (3 * κ * ∑ k, Dco w M k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k)))
      ∂(Measure.pi ν) ≤ Real.exp Λ2 := by
    refine le_trans (diag_mgf ν β hb (Dco w M) (3 * κ) (fun k => ?_)) ?_
    · have h5 := Dco_le hw0 hwβ hsym hR k
      have h6 := Dco_nonneg hw0 hwβ hsym hR k
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * κ), abs_of_nonneg h6]
      calc 3 * κ * Dco w M k * β ^ 2 ≤ 3 * κ * (4 * β ^ 2 * R ^ 2) * β ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 12 * κ * β ^ 4 * R ^ 2 := by ring
        _ ≤ 1 := h2
    · apply Real.exp_le_exp.mpr
      have := Dco_sq hw0 hwβ hsym hR
      simp only [hΛ2]
      have h9 : 0 ≤ (3 * κ) ^ 2 * β ^ 4 := by positivity
      calc (3 * κ) ^ 2 * β ^ 4 * ∑ k, Dco w M k ^ 2
          ≤ (3 * κ) ^ 2 * β ^ 4 * (16 * β ^ 4 * R ^ 2 * ∑ i, ∑ j, M i j ^ 2) :=
            mul_le_mul_of_nonneg_left this h9
        _ = _ := by ring
  have hΔ : ∫ y, Real.exp (q * c * p * (Vf w A M y - V0)) ∂(Measure.pi ν) ≤
      Real.exp (Λ1 + Λ2 + Λ3) := by
    have hpt : ∀ y, Real.exp (q * c * p * (Vf w A M y - V0)) ≤
        (Real.exp (3 * κ * ∑ k, cco w A M k * y k) +
          Real.exp (3 * κ * ∑ k, Dco w M k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k))) +
          Real.exp (3 * κ * ∑ k, ∑ l, Pco w M k l * y k * y l)) / 3 := by
      intro y
      have e : q * c * p * (Vf w A M y - V0) =
          κ * (∑ k, cco w A M k * y k) + κ * (∑ k, Dco w M k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k))) +
          κ * (∑ k, ∑ l, Pco w M k l * y k * y l) := by
        rw [V_split w A M y, ← hκ']
        simp only [hV0, hw]; ring
      rw [e]
      have := exp3 (κ * (∑ k, cco w A M k * y k))
        (κ * (∑ k, Dco w M k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k))))
        (κ * (∑ k, ∑ l, Pco w M k l * y k * y l))
      simp only [← mul_assoc] at this
      exact this
    have i1 : Integrable (fun y => Real.exp (3 * κ * ∑ k, cco w A M k * y k)) (Measure.pi ν) :=
      integrable_box ν β hb _ (Real.continuous_exp.comp (continuous_const.mul (cont_lin _)))
    have i2 : Integrable (fun y => Real.exp (3 * κ * ∑ k, Dco w M k *
        (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k)))) (Measure.pi ν) :=
      integrable_box ν β hb _ (Real.continuous_exp.comp (continuous_const.mul (cont_diag _ _)))
    have i3 : Integrable (fun y => Real.exp (3 * κ * ∑ k, ∑ l, Pco w M k l * y k * y l))
        (Measure.pi ν) :=
      integrable_box ν β hb _ (Real.continuous_exp.comp (continuous_const.mul (cont_quad _)))
    have i0 : Integrable (fun y => Real.exp (q * c * p * (Vf w A M y - V0))) (Measure.pi ν) :=
      integrable_box ν β hb _ (Real.continuous_exp.comp (continuous_const.mul
        ((cont_Vf w A M).sub continuous_const)))
    have i12 : Integrable (fun y => Real.exp (3 * κ * ∑ k, cco w A M k * y k) +
        Real.exp (3 * κ * ∑ k, Dco w M k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k)))) (Measure.pi ν) :=
      i1.add i2
    have i123 : Integrable (fun y => Real.exp (3 * κ * ∑ k, cco w A M k * y k) +
        Real.exp (3 * κ * ∑ k, Dco w M k * (y k ^ 2 - ∫ x, x ^ 2 ∂(ν k))) +
        Real.exp (3 * κ * ∑ k, ∑ l, Pco w M k l * y k * y l)) (Measure.pi ν) :=
      i12.add i3
    have hle := integral_mono i0 (i123.div_const 3) hpt
    rw [integral_div, integral_add i12 i3, integral_add i1 i2] at hle
    refine le_trans hle ?_
    have hE3 := hoff
    have a1 : Real.exp Λ1 ≤ Real.exp (Λ1 + Λ2 + Λ3) := Real.exp_le_exp.mpr (by linarith)
    have a2 : Real.exp Λ2 ≤ Real.exp (Λ1 + Λ2 + Λ3) := Real.exp_le_exp.mpr (by linarith)
    have a3 : Real.exp Λ3 ≤ Real.exp (Λ1 + Λ2 + Λ3) := Real.exp_le_exp.mpr (by linarith)
    simp only [hw] at hE1 hE2 hE3 ⊢
    linarith
  -- Hölder
  have hZi : Integrable (fun y => Real.exp (Z y)) (Measure.pi ν) :=
    integrable_box ν β hb _ (Real.continuous_exp.comp hZc)
  have h1i : Integrable (fun y => Real.exp (p * Z y - c * p ^ 2 * Vf w A M y)) (Measure.pi ν) :=
    integrable_box ν β hb _ (Real.continuous_exp.comp ((continuous_const.mul hZc).sub
      (continuous_const.mul (cont_Vf w A M))))
  have h2i : Integrable (fun y => Real.exp (q * c * p * (Vf w A M y - V0))) (Measure.pi ν) :=
    integrable_box ν β hb _ (Real.continuous_exp.comp (continuous_const.mul
      ((cont_Vf w A M).sub continuous_const)))
  have hH := holder_step (Measure.pi ν) Z (Vf w A M) p q c V0 (Λ1 + Λ2 + Λ3) hp0 hq0 hpq
    hZi h1i h2i hseq hΔ
  refine le_trans hH (le_of_eq ?_)
  congr 1
  simp only [hq, hc, hV0, hΛ1, hΛ2, hw]
  field_simp

end RBQ



namespace RBQ

lemma sq_int_le' {ν : Measure ℝ} [IsProbabilityMeasure ν] (β : ℝ) (hb : ∀ᵐ y ∂ν, |y| ≤ β) :
    ∫ y, y ^ 2 ∂ν ≤ β ^ 2 := by
  have : ∫ y, y ^ 2 ∂ν ≤ ∫ _y, β ^ 2 ∂ν := by
    apply integral_mono_ae (integrable_one β hb _ (by fun_prop)) (integrable_const _)
    filter_upwards [hb] with y hy
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  simpa using this

lemma cs_w' {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i) * ∑ i, a i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * b i)
  have e1 : ∀ i, Real.sqrt (a i) * (Real.sqrt (a i) * b i) = a i * b i := by
    intro i; rw [← mul_assoc, Real.mul_self_sqrt (ha i)]
  have e2 : ∀ i, Real.sqrt (a i) ^ 2 = a i := fun i => Real.sq_sqrt (ha i)
  have e3 : ∀ i, (Real.sqrt (a i) * b i) ^ 2 = a i * b i ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (ha i)]
  simp only [e1, e2, e3] at h
  exact h

lemma amgm_exp (u v : ℝ) : Real.exp ((u + v) / 2) ≤ (Real.exp u + Real.exp v) / 2 := by
  have e1 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp v = Real.exp (v / 2) * Real.exp (v / 2) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp ((u + v) / 2) = Real.exp (u / 2) * Real.exp (v / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2, e3]
  nlinarith [sq_nonneg (Real.exp (u / 2) - Real.exp (v / 2))]

/-- Upper-triangular partial sum `S_i(y) = ∑_{j > i} P_ij y_j`. -/
def Sf {m : ℕ} (P : Fin m → Fin m → ℝ) (i : Fin m) (y : Fin m → ℝ) : ℝ :=
  ∑ j, if i < j then P i j * y j else 0

lemma Sf_cont {m : ℕ} (P : Fin m → Fin m → ℝ) (i : Fin m) : Continuous (Sf P i) := by
  unfold Sf
  refine continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact continuous_const.mul (continuous_apply j)
  · exact continuous_const

/-- Off-diagonal coefficients of `∑_i σ_i S_i(y)^2`. -/
def Qf {m : ℕ} (σ : Fin m → ℝ) (P : Fin m → Fin m → ℝ) (j k : Fin m) : ℝ :=
  if j = k then 0 else ∑ i, if i < j ∧ i < k then σ i * P i j * P i k else 0

/-- Diagonal coefficients of `∑_i σ_i S_i(y)^2`. -/
def Dg {m : ℕ} (σ : Fin m → ℝ) (P : Fin m → Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, if i < j then σ i * P i j ^ 2 else 0

lemma Lc_eq {m : ℕ} (P : Fin m → Fin m → ℝ) (θ : ℝ) (i : Fin m) (y : Fin m → ℝ) :
    Lc (fun _ => 0) (fun i j => 4 * θ * P i j) i y = 4 * θ * Sf P i y := by
  unfold Lc Sf
  rw [Finset.mul_sum, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma pair_sum {m : ℕ} (P : Fin m → Fin m → ℝ) (hsym : ∀ i j, P i j = P j i)
    (hdiag : ∀ i, P i i = 0) (y : Fin m → ℝ) :
    ∑ k, ∑ l, P k l * y k * y l = 2 * ∑ i, y i * Sf P i y := by
  have hpt : ∀ k l, P k l * y k * y l =
      (if k < l then P k l * y k * y l else 0) + (if l < k then P l k * y l * y k else 0) := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · subst h; simp [hdiag]
    · rw [if_neg (not_lt.mpr h.le), if_pos h, hsym]; ring
  have e0 : ∑ k, ∑ l, P k l * y k * y l = ∑ k, ∑ l, ((if k < l then P k l * y k * y l else 0) +
      (if l < k then P l k * y l * y k else 0)) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l
  rw [e0]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => if l < k then P l k * y l * y k else 0)]
  have : ∑ k, ∑ l, (if k < l then P k l * y k * y l else 0) = ∑ i, y i * Sf P i y := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Sf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [this]; ring

lemma quad_split {m : ℕ} (σ : Fin m → ℝ) (P : Fin m → Fin m → ℝ) (y : Fin m → ℝ) :
    ∑ i, σ i * Sf P i y ^ 2 = ∑ j, Dg σ P j * y j ^ 2 + ∑ j, ∑ k, Qf σ P j k * y j * y k := by
  set G : Fin m → Fin m → ℝ := fun j k =>
    ∑ i, if i < j ∧ i < k then σ i * P i j * P i k else 0 with hG
  have h1 : ∑ i, σ i * Sf P i y ^ 2 = ∑ j, ∑ k, G j k * y j * y k := by
    have : ∀ i, σ i * Sf P i y ^ 2 = ∑ j, ∑ k,
        (if i < j ∧ i < k then σ i * P i j * P i k else 0) * y j * y k := by
      intro i
      unfold Sf
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : i < j <;> by_cases hk : i < k <;> simp [hj, hk] <;> ring
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hG, Finset.sum_mul]
  have h2 : ∀ j k, G j k * y j * y k =
      (if j = k then Dg σ P j * y j * y k else 0) + Qf σ P j k * y j * y k := by
    intro j k
    by_cases h : j = k
    · subst h
      simp only [if_true, Qf, zero_mul, add_zero, hG, Dg]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [and_self]
      split_ifs <;> ring
    · simp only [if_neg h, zero_add, Qf, hG]
  simp_rw [h1, h2, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp; ring

/-! ## Coefficient bounds for `Qf` -/

section qbounds

variable {m : ℕ} (σ : Fin m → ℝ) (P : Fin m → Fin m → ℝ) (β Rp : ℝ)
  (hσ0 : ∀ i, 0 ≤ σ i) (hσβ : ∀ i, σ i ≤ β ^ 2) (hsym : ∀ i j, P i j = P j i)
  (hrow : ∀ i, ∑ j, |P i j| ≤ Rp)

include hsym in
lemma Qf_symm (j k : Fin m) : Qf σ P j k = Qf σ P k j := by
  unfold Qf
  by_cases h : j = k
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i < j <;> by_cases h2 : i < k <;> simp [h1, h2] <;> ring

lemma Qf_diag (j : Fin m) : Qf σ P j j = 0 := by simp [Qf]

include hσ0 in
lemma Qf_abs (j k : Fin m) : |Qf σ P j k| ≤ ∑ i, σ i * |P i j| * |P i k| := by
  have hn : 0 ≤ ∑ i, σ i * |P i j| * |P i k| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hσ0 i) (abs_nonneg _)) (abs_nonneg _)
  unfold Qf
  split_ifs
  · simpa using hn
  · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (hσ0 i)]
    · simp only [abs_zero]
      exact mul_nonneg (mul_nonneg (hσ0 i) (abs_nonneg _)) (abs_nonneg _)

include hsym hrow in
lemma colsum' (k : Fin m) : ∑ i, |P i k| ≤ Rp := by
  have : ∑ i, |P i k| = ∑ i, |P k i| := Finset.sum_congr rfl fun i _ => by rw [hsym]
  rw [this]; exact hrow k

include hσ0 hσβ hsym hrow in
lemma Qf_row (hRp : 0 ≤ Rp) (j : Fin m) : ∑ k, |Qf σ P j k| ≤ β ^ 2 * Rp ^ 2 := by
  calc ∑ k, |Qf σ P j k| ≤ ∑ k, ∑ i, σ i * |P i j| * |P i k| :=
        Finset.sum_le_sum fun k _ => Qf_abs σ P hσ0 j k
    _ = ∑ i, σ i * |P i j| * ∑ k, |P i k| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i, β ^ 2 * |P i j| * Rp := Finset.sum_le_sum fun i _ =>
        mul_le_mul (mul_le_mul_of_nonneg_right (hσβ i) (abs_nonneg _)) (hrow i)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = β ^ 2 * Rp * ∑ i, |P i j| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ β ^ 2 * Rp * Rp := mul_le_mul_of_nonneg_left (colsum' P Rp hsym hrow j) (by positivity)
    _ = β ^ 2 * Rp ^ 2 := by ring

include hσ0 hσβ hsym hrow in
lemma Qf_sq (hRp : 0 ≤ Rp) :
    ∑ j, ∑ k, Qf σ P j k ^ 2 ≤ β ^ 4 * Rp ^ 2 * ∑ j, ∑ k, P j k ^ 2 := by
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have h1 : ∀ j k, Qf σ P j k ^ 2 ≤ β ^ 2 * Rp * ∑ i, σ i * |P i k| * P i j ^ 2 := by
    intro j k
    have ha : ∀ i, 0 ≤ σ i * |P i k| := fun i => mul_nonneg (hσ0 i) (abs_nonneg _)
    have hcs := cs_w' (fun i => σ i * |P i k|) (fun i => |P i j|) ha
    have hq : Qf σ P j k ^ 2 ≤ (∑ i, σ i * |P i k| * |P i j|) ^ 2 := by
      rw [← sq_abs]
      have := Qf_abs σ P hσ0 j k
      have e : ∑ i, σ i * |P i j| * |P i k| = ∑ i, σ i * |P i k| * |P i j| :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [e] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hs : ∑ i, σ i * |P i k| ≤ β ^ 2 * Rp := by
      calc ∑ i, σ i * |P i k| ≤ ∑ i, β ^ 2 * |P i k| :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hσβ i) (abs_nonneg _)
        _ = β ^ 2 * ∑ i, |P i k| := by rw [Finset.mul_sum]
        _ ≤ β ^ 2 * Rp := mul_le_mul_of_nonneg_left (colsum' P Rp hsym hrow k) hβ2
    have hn : 0 ≤ ∑ i, σ i * |P i k| * |P i j| ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
    simp only [sq_abs] at hcs hn
    refine le_trans hq (le_trans hcs ?_)
    exact mul_le_mul_of_nonneg_right hs hn
  calc ∑ j, ∑ k, Qf σ P j k ^ 2 ≤ ∑ j, ∑ k, β ^ 2 * Rp * ∑ i, σ i * |P i k| * P i j ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h1 j k
    _ = ∑ j, β ^ 2 * Rp * ∑ i, σ i * P i j ^ 2 * ∑ k, |P i k| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ ∑ j, β ^ 2 * Rp * ∑ i, β ^ 2 * P i j ^ 2 * Rp := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hσβ i) (sq_nonneg _)) (hrow i)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = β ^ 4 * Rp ^ 2 * ∑ j, ∑ i, P i j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = β ^ 4 * Rp ^ 2 * ∑ j, ∑ k, P j k ^ 2 := by rw [Finset.sum_comm]

include hσ0 hσβ in
lemma Dg_le (j : Fin m) : Dg σ P j ≤ β ^ 2 * ∑ i, P i j ^ 2 := by
  unfold Dg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (hσβ i) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

include hσ0 in
lemma Dg_nonneg (j : Fin m) : 0 ≤ Dg σ P j := by
  unfold Dg
  exact Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact mul_nonneg (hσ0 i) (sq_nonneg _)
    · exact le_refl 0

end qbounds

/-! ## The bootstrap -/

/-- `Good m K`: the crude chaos MGF bound with constant `K` holds in dimension `m`. -/
def Good (m : ℕ) (K : ℝ) : Prop :=
  ∀ (ν : Fin m → Measure ℝ), (∀ i, IsProbabilityMeasure (ν i)) → ∀ β : ℝ, 0 ≤ β →
    (∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) → (∀ i, ∫ y, y ∂(ν i) = 0) →
    ∀ P : Fin m → Fin m → ℝ, (∀ i j, P i j = P j i) → (∀ i, P i i = 0) →
    ∀ Rp θ : ℝ, 0 ≤ Rp → (∀ i, ∑ j, |P i j| ≤ Rp) → |θ| * β ^ 2 * Rp ≤ 1 / 32 →
    ∫ y, Real.exp (θ * ∑ k, ∑ l, P k l * y k * y l) ∂(Measure.pi ν) ≤
      Real.exp (K * (θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2))

lemma Good_mono {m : ℕ} {K K' : ℝ} (h : Good m K) (hK : K ≤ K') : Good m K' := by
  intro ν hν β hβ hb h0 P hsym hdiag Rp θ hRp hrow hθ
  refine le_trans (h ν hν β hβ hb h0 P hsym hdiag Rp θ hRp hrow hθ) (Real.exp_le_exp.mpr ?_)
  have : 0 ≤ θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hK this

/-- First step: martingale + AM–GM reduces the chaos MGF to that of its quadratic variation. -/
lemma first_step {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hβ : 0 ≤ β) (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) (h0 : ∀ i, ∫ y, y ∂(ν i) = 0)
    (P : Fin m → Fin m → ℝ) (hsym : ∀ i j, P i j = P j i) (hdiag : ∀ i, P i i = 0)
    (Rp θ : ℝ) (hRp : 0 ≤ Rp) (hrow : ∀ i, ∑ j, |P i j| ≤ Rp) (hθ : |θ| * β ^ 2 * Rp ≤ 1 / 32)
    (K' : ℝ)
    (hK : ∫ y, Real.exp ((1 + 4 * |θ| * β * Rp * β) / 2 * (16 * θ ^ 2) *
        ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2) ∂(Measure.pi ν) ≤
      Real.exp (K' * (θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2))) :
    ∫ y, Real.exp (θ * ∑ k, ∑ l, P k l * y k * y l) ∂(Measure.pi ν) ≤
      Real.exp (K' / 2 * (θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2)) := by
  set X := θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2 with hX
  set ℓ := 4 * |θ| * β * Rp with hℓ
  set cc := (1 + ℓ * β) / 2 with hcc
  set N : Fin m → Fin m → ℝ := fun i j => 4 * θ * P i j with hN
  set a0 : Fin m → ℝ := fun _ => 0 with ha0
  have hseq := seq_mgf m ν β hb h0 a0 N ℓ (by
      intro i
      simp only [ha0, abs_zero, zero_add, hN]
      have : ∑ j, (if i < j then |4 * θ * P i j| else 0) ≤ 4 * |θ| * Rp := by
        calc ∑ j, (if i < j then |4 * θ * P i j| else 0) ≤ ∑ j, 4 * |θ| * |P i j| :=
              Finset.sum_le_sum fun j _ => by
                split_ifs
                · rw [abs_mul, abs_mul]; norm_num
                · positivity
          _ = 4 * |θ| * ∑ j, |P i j| := by rw [Finset.mul_sum]
          _ ≤ 4 * |θ| * Rp := mul_le_mul_of_nonneg_left (hrow i) (by positivity)
      calc β * ∑ j, (if i < j then |4 * θ * P i j| else 0) ≤ β * (4 * |θ| * Rp) :=
            mul_le_mul_of_nonneg_left this hβ
        _ = ℓ := by rw [hℓ]; ring)
    (by
      have : ℓ * β = 4 * (|θ| * β ^ 2 * Rp) := by rw [hℓ]; ring
      rw [this]; linarith)
  -- integrands
  set Af : (Fin m → ℝ) → ℝ := fun y =>
    ∑ i, (y i * Lc a0 N i y - cc * (∫ x, x ^ 2 ∂(ν i)) * Lc a0 N i y ^ 2) with hAf
  set Bf : (Fin m → ℝ) → ℝ := fun y =>
    cc * (16 * θ ^ 2) * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2 with hBf
  have hLc : ∀ i y, Lc a0 N i y = 4 * θ * Sf P i y := fun i y => Lc_eq P θ i y
  have hsum : ∀ y, θ * ∑ k, ∑ l, P k l * y k * y l = (Af y + Bf y) / 2 := by
    intro y
    have hp := pair_sum P hsym hdiag y
    have hA : Af y = ∑ i, y i * (4 * θ * Sf P i y) -
        ∑ i, cc * (∫ x, x ^ 2 ∂(ν i)) * (4 * θ * Sf P i y) ^ 2 := by
      simp only [hAf, hLc, Finset.sum_sub_distrib]
    have e1 : ∑ i, cc * (∫ x, x ^ 2 ∂(ν i)) * (4 * θ * Sf P i y) ^ 2 =
        cc * (16 * θ ^ 2) * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, y i * (4 * θ * Sf P i y) = 4 * θ * ∑ i, y i * Sf P i y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hB : Bf y = cc * (16 * θ ^ 2) * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2 := rfl
    rw [hp, hA, e1, e2, hB]; ring
  set s := K' * X / 2 with hs
  have hpt : ∀ y, Real.exp (θ * ∑ k, ∑ l, P k l * y k * y l) ≤
      (Real.exp s * Real.exp (Af y) + Real.exp (-s) * Real.exp (Bf y)) / 2 := by
    intro y
    rw [hsum y, ← Real.exp_add, ← Real.exp_add]
    have := amgm_exp (s + Af y) (-s + Bf y)
    have e : (s + Af y + (-s + Bf y)) / 2 = (Af y + Bf y) / 2 := by ring
    rw [e] at this; exact this
  have hAc : Continuous Af := by
    simp only [hAf]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).mul (Lc_cont a0 N i)).sub
      (continuous_const.mul ((Lc_cont a0 N i).pow 2))
  have hBc : Continuous Bf := by
    simp only [hBf]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact continuous_const.mul ((Sf_cont P i).pow 2)
  have hZc : Continuous fun y : Fin m → ℝ => Real.exp (θ * ∑ k, ∑ l, P k l * y k * y l) := by
    fun_prop
  have iA : Integrable (fun y => Real.exp (Af y)) (Measure.pi ν) :=
    integrable_box ν β hb _ (Real.continuous_exp.comp hAc)
  have iB : Integrable (fun y => Real.exp (Bf y)) (Measure.pi ν) :=
    integrable_box ν β hb _ (Real.continuous_exp.comp hBc)
  have iZ := integrable_box ν β hb _ hZc
  have iR : Integrable (fun y => (Real.exp s * Real.exp (Af y) + Real.exp (-s) * Real.exp (Bf y)) / 2)
      (Measure.pi ν) := ((iA.const_mul _).add (iB.const_mul _)).div_const _
  refine le_trans (integral_mono iZ iR hpt) ?_
  rw [integral_div, integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul,
    integral_const_mul]
  have hA1 : ∫ y, Real.exp (Af y) ∂(Measure.pi ν) ≤ 1 := hseq
  have hB1 : ∫ y, Real.exp (Bf y) ∂(Measure.pi ν) ≤ Real.exp (K' * X) := hK
  have es : Real.exp (-s) * Real.exp (K' * X) = Real.exp s := by
    rw [← Real.exp_add]; congr 1; rw [hs]; ring
  have p1 : Real.exp s * ∫ y, Real.exp (Af y) ∂(Measure.pi ν) ≤ Real.exp s :=
    by have := mul_le_mul_of_nonneg_left hA1 (Real.exp_pos s).le; linarith
  have p2 : Real.exp (-s) * ∫ y, Real.exp (Bf y) ∂(Measure.pi ν) ≤ Real.exp s := by
    rw [← es]; exact mul_le_mul_of_nonneg_left hB1 (Real.exp_pos _).le
  have e3 : K' / 2 * X = s := by rw [hs]; ring
  rw [e3]; linarith

lemma sigma_facts {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) :
    (∀ i, 0 ≤ ∫ x, x ^ 2 ∂(ν i)) ∧ (∀ i, ∫ x, x ^ 2 ∂(ν i) ≤ β ^ 2) :=
  ⟨fun i => integral_nonneg fun x => sq_nonneg x, fun i => sq_int_le' β (hb i)⟩

lemma cc_le (θ β Rp : ℝ) (hβ : 0 ≤ β) (hRp : 0 ≤ Rp) (hθ : |θ| * β ^ 2 * Rp ≤ 1 / 32) :
    0 ≤ (1 + 4 * |θ| * β * Rp * β) / 2 ∧ (1 + 4 * |θ| * β * Rp * β) / 2 ≤ 1 := by
  have e : 4 * |θ| * β * Rp * β = 4 * (|θ| * β ^ 2 * Rp) := by ring
  have : 0 ≤ |θ| * β ^ 2 * Rp := by positivity
  rw [e]; constructor <;> linarith

lemma Good_base (m : ℕ) : Good m (8 * m) := by
  intro ν hν β hβ hb h0 P hsym hdiag Rp θ hRp hrow hθ
  haveI := hν
  have := first_step ν β hβ hb h0 P hsym hdiag Rp θ hRp hrow hθ (16 * m) ?_
  · refine le_trans this (le_of_eq ?_); congr 1; ring
  obtain ⟨hσ0, hσβ⟩ := sigma_facts ν β hb
  obtain ⟨hc0, hc1⟩ := cc_le θ β Rp hβ hRp hθ
  set cc := (1 + 4 * |θ| * β * Rp * β) / 2
  have hpt' : ∀ᵐ y ∂(Measure.pi ν),
      Real.exp (cc * (16 * θ ^ 2) * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2) ≤
      Real.exp (16 * m * (θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2)) := by
    filter_upwards [ae_box ν β hb] with y hy
    rw [Real.exp_le_exp]
    have hS : ∀ i, Sf P i y ^ 2 ≤ (∑ j, P i j ^ 2) * (m * β ^ 2) := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => if i < j then P i j else 0) y
      have e : Sf P i y = ∑ j, (if i < j then P i j else 0) * y j := by
        unfold Sf; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp
      rw [e]
      refine le_trans h (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
      · refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_refl _
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg _
      · calc ∑ j, y j ^ 2 ≤ ∑ _j : Fin m, β ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
          _ = m * β ^ 2 := by simp
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hT : ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2 ≤
        ∑ i, β ^ 2 * ((∑ j, P i j ^ 2) * (m * β ^ 2)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul (hσβ i) (hS i) (sq_nonneg _) (sq_nonneg _)
    have e2 : ∑ i, β ^ 2 * ((∑ j, P i j ^ 2) * (m * β ^ 2)) =
        m * β ^ 4 * ∑ i, ∑ j, P i j ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e2] at hT
    have hn : 0 ≤ ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hσ0 i) (sq_nonneg _)
    have hθ2 : 0 ≤ 16 * θ ^ 2 := by positivity
    calc cc * (16 * θ ^ 2) * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2
        ≤ 1 * (16 * θ ^ 2) * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hθ2) hn
      _ ≤ 1 * (16 * θ ^ 2) * (m * β ^ 4 * ∑ i, ∑ j, P i j ^ 2) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 16 * m * (θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2) := by ring
  calc _ ≤ ∫ _y, Real.exp (16 * m * (θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2)) ∂(Measure.pi ν) :=
        integral_mono_ae (integrable_box ν β hb _ (by
          refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
          exact continuous_const.mul ((Sf_cont P i).pow 2))) (integrable_const _) hpt'
    _ = _ := by simp

lemma Good_step (m : ℕ) (K : ℝ) (hK0 : 0 ≤ K) (hK : Good m K) : Good m (8 + K / 8) := by
  intro ν hν β hβ hb h0 P hsym hdiag Rp θ hRp hrow hθ
  haveI := hν
  have := first_step ν β hβ hb h0 P hsym hdiag Rp θ hRp hrow hθ (16 + K / 4) ?_
  · refine le_trans this (le_of_eq ?_); congr 1; ring
  obtain ⟨hσ0, hσβ⟩ := sigma_facts ν β hb
  obtain ⟨hc0, hc1⟩ := cc_le θ β Rp hβ hRp hθ
  set cc := (1 + 4 * |θ| * β * Rp * β) / 2
  set σ : Fin m → ℝ := fun i => ∫ x, x ^ 2 ∂(ν i) with hσ
  set X := θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2 with hX
  set θ2 := cc * (16 * θ ^ 2) with hθ2
  have hθ20 : 0 ≤ θ2 := by positivity
  have hθ2le : θ2 ≤ 16 * θ ^ 2 := by
    have : 0 ≤ 16 * θ ^ 2 := by positivity
    calc θ2 = cc * (16 * θ ^ 2) := rfl
      _ ≤ 1 * (16 * θ ^ 2) := mul_le_mul_of_nonneg_right hc1 this
      _ = 16 * θ ^ 2 := one_mul _
  -- pointwise split
  have hDsum : ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ β) →
      θ2 * ∑ j, Dg σ P j * y j ^ 2 ≤ 16 * X := by
    intro y hy
    have h1 : ∑ j, Dg σ P j * y j ^ 2 ≤ ∑ j, (β ^ 2 * ∑ i, P i j ^ 2) * β ^ 2 :=
      Finset.sum_le_sum fun j _ => mul_le_mul (Dg_le σ P β hσ0 hσβ j)
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2) (sq_nonneg _)
        (by positivity)
    have e : ∑ j, (β ^ 2 * ∑ i, P i j ^ 2) * β ^ 2 = β ^ 4 * ∑ k, ∑ l, P k l ^ 2 := by
      rw [Finset.sum_comm (f := fun k l => P k l ^ 2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [e] at h1
    have hn : 0 ≤ ∑ j, Dg σ P j * y j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Dg_nonneg σ P hσ0 j) (sq_nonneg _)
    calc θ2 * ∑ j, Dg σ P j * y j ^ 2 ≤ 16 * θ ^ 2 * ∑ j, Dg σ P j * y j ^ 2 :=
          mul_le_mul_of_nonneg_right hθ2le hn
      _ ≤ 16 * θ ^ 2 * (β ^ 4 * ∑ k, ∑ l, P k l ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * X := by rw [hX]; ring
  have hcont : Continuous fun y : Fin m → ℝ =>
      Real.exp (θ2 * ∑ j, ∑ k, Qf σ P j k * y j * y k) := by fun_prop
  have hpt : ∀ᵐ y ∂(Measure.pi ν),
      Real.exp (cc * (16 * θ ^ 2) * ∑ i, (∫ x, x ^ 2 ∂(ν i)) * Sf P i y ^ 2) ≤
      Real.exp (16 * X) * Real.exp (θ2 * ∑ j, ∑ k, Qf σ P j k * y j * y k) := by
    filter_upwards [ae_box ν β hb] with y hy
    rw [← Real.exp_add, Real.exp_le_exp]
    have e := quad_split σ P y
    simp only [hσ] at e
    rw [e, ← hθ2, mul_add]
    linarith [hDsum y hy]
  refine le_trans (integral_mono_ae (integrable_box ν β hb _ (by
      refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
      exact continuous_const.mul ((Sf_cont P i).pow 2)))
    ((integrable_box ν β hb _ hcont).const_mul _) hpt) ?_
  rw [integral_const_mul]
  -- apply the hypothesis to Qf
  have hRq : 0 ≤ β ^ 2 * Rp ^ 2 := by positivity
  have hθq : |θ2| * β ^ 2 * (β ^ 2 * Rp ^ 2) ≤ 1 / 32 := by
    rw [abs_of_nonneg hθ20]
    have h0' : 0 ≤ |θ| * β ^ 2 * Rp := by positivity
    have : θ2 * β ^ 2 * (β ^ 2 * Rp ^ 2) ≤ 16 * (|θ| * β ^ 2 * Rp) ^ 2 := by
      have e : 16 * (|θ| * β ^ 2 * Rp) ^ 2 = 16 * θ ^ 2 * β ^ 2 * (β ^ 2 * Rp ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ2le (sq_nonneg _)) hRq
    nlinarith
  have hQ := hK ν hν β hβ hb h0 (Qf σ P) (Qf_symm σ P hsym) (Qf_diag σ P) (β ^ 2 * Rp ^ 2) θ2 hRq
    (Qf_row σ P β Rp hσ0 hσβ hsym hrow hRp) hθq
  have hQs := Qf_sq σ P β Rp hσ0 hσβ hsym hrow hRp
  have hbound : K * (θ2 ^ 2 * β ^ 4 * ∑ k, ∑ l, Qf σ P k l ^ 2) ≤ K / 4 * X := by
    have hx : θ2 ^ 2 * β ^ 4 * ∑ k, ∑ l, Qf σ P k l ^ 2 ≤ X / 4 := by
      have h1 : θ2 ^ 2 ≤ 256 * θ ^ 4 := by
        have := pow_le_pow_left₀ hθ20 hθ2le 2
        nlinarith
      have hP0 : 0 ≤ ∑ k, ∑ l, P k l ^ 2 := by positivity
      have hQ0 : 0 ≤ ∑ k, ∑ l, Qf σ P k l ^ 2 := by positivity
      have h0' : 0 ≤ |θ| * β ^ 2 * Rp := by positivity
      have hsq : (|θ| * β ^ 2 * Rp) ^ 2 ≤ 1 / 1024 := by nlinarith
      have e : (|θ| * β ^ 2 * Rp) ^ 2 = θ ^ 2 * β ^ 4 * Rp ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [e] at hsq
      calc θ2 ^ 2 * β ^ 4 * ∑ k, ∑ l, Qf σ P k l ^ 2
          ≤ 256 * θ ^ 4 * β ^ 4 * (β ^ 4 * Rp ^ 2 * ∑ j, ∑ k, P j k ^ 2) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hQs hQ0
              (by positivity)
        _ = 256 * (θ ^ 2 * β ^ 4 * Rp ^ 2) * X := by rw [hX]; ring
        _ ≤ 256 * (1 / 1024) * X := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by rw [hX]; positivity)
        _ = X / 4 := by ring
    calc K * (θ2 ^ 2 * β ^ 4 * ∑ k, ∑ l, Qf σ P k l ^ 2) ≤ K * (X / 4) :=
          mul_le_mul_of_nonneg_left hx hK0
      _ = K / 4 * X := by ring
  calc Real.exp (16 * X) * ∫ y, Real.exp (θ2 * ∑ j, ∑ k, Qf σ P j k * y j * y k) ∂(Measure.pi ν)
      ≤ Real.exp (16 * X) * Real.exp (K / 4 * X) :=
        mul_le_mul_of_nonneg_left (le_trans hQ (Real.exp_le_exp.mpr hbound)) (Real.exp_pos _).le
    _ = Real.exp ((16 + K / 4) * X) := by rw [← Real.exp_add]; congr 1; ring

lemma Good_iter (m : ℕ) : ∀ n : ℕ, Good m (64 / 7 + 8 * m / 8 ^ n) := by
  intro n
  induction n with
  | zero => exact Good_mono (Good_base m) (by norm_num)
  | succ n ih =>
    have h0 : 0 ≤ 64 / 7 + 8 * (m : ℝ) / 8 ^ n := by positivity
    refine Good_mono (Good_step m _ h0 ih) (le_of_eq ?_)
    rw [pow_succ]; field_simp; ring

lemma Good_eleven (m : ℕ) : Good m 11 := by
  refine Good_mono (Good_iter m (m + 1)) ?_
  have h1 : (m : ℝ) < 8 ^ m := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 8)
  have h2 : 8 * (m : ℝ) / 8 ^ (m + 1) ≤ 1 := by
    rw [div_le_one (by positivity), pow_succ]; nlinarith
  linarith

/-- Crude MGF bound for a centred, bounded homogeneous chaos of order two. -/
theorem chaos_mgf : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (m : ℕ) (ν : Fin m → Measure ℝ), (∀ i, IsProbabilityMeasure (ν i)) → ∀ β : ℝ,
    (∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) → (∀ i, ∫ y, y ∂(ν i) = 0) →
    ∀ P : Fin m → Fin m → ℝ, (∀ i j, P i j = P j i) → (∀ i, P i i = 0) →
    ∀ Rp θ : ℝ, (∀ i, ∑ j, |P i j| ≤ Rp) → |θ| * β ^ 2 * Rp ≤ c →
    ∫ y, Real.exp (θ * ∑ k, ∑ l, P k l * y k * y l) ∂(Measure.pi ν) ≤
      Real.exp (C * θ ^ 2 * β ^ 4 * ∑ k, ∑ l, P k l ^ 2) := by
  refine ⟨11, 1 / 32, by norm_num, by norm_num, ?_⟩
  intro m ν hν β hb h0 P hsym hdiag Rp θ hrow hθ
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hβ : 0 ≤ β := by
    haveI := hν ⟨0, hm⟩
    obtain ⟨y, hy⟩ := (hb ⟨0, hm⟩).exists
    exact le_trans (abs_nonneg _) hy
  have hRp : 0 ≤ Rp := le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) (hrow ⟨0, hm⟩)
  have := Good_eleven m ν hν β hβ hb h0 P hsym hdiag Rp θ hRp hrow hθ
  refine le_trans this (le_of_eq ?_); congr 1; ring

end RBQ



namespace RBQ

/-! ## Expectation of the quadratic form -/

lemma quad_expect {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (b : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b) (M : Fin m → Fin m → ℝ) (hdiag : ∀ i, M i i = 0) :
    ∫ y, (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) =
      ∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) := by
  have hint : ∀ i j, Integrable (fun y : Fin m → ℝ => M i j * y i * y j) (Measure.pi ν) :=
    fun i j => integrable_box ν b hb _ (by fun_prop)
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · have e : ∀ y : Fin m → ℝ, M i j * y i * y j = M i j * (y i * y j) := fun y => by ring
    simp_rw [e]
    rw [integral_const_mul, pair_int ν hij, mul_assoc]

/-! ## Centring -/

lemma centre_identity {m : ℕ} (M : Fin m → Fin m → ℝ) (hsym : ∀ i j, M i j = M j i)
    (μ y : Fin m → ℝ) :
    ∑ i, ∑ j, M i j * (y i - μ i) * (y j - μ j) + 2 * ∑ i, (∑ j, M i j * μ j) * (y i - μ i) =
      ∑ i, ∑ j, M i j * y i * y j - ∑ i, ∑ j, M i j * μ i * μ j := by
  have h1 : ∑ i, ∑ j, M i j * (y i - μ i) * (y j - μ j) =
      ∑ i, ∑ j, M i j * y i * y j - ∑ i, ∑ j, M i j * y i * μ j -
        ∑ i, ∑ j, M i j * μ i * y j + ∑ i, ∑ j, M i j * μ i * μ j := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, ∑ j, M i j * μ i * y j = ∑ i, ∑ j, M i j * y i * μ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]; ring
  have h3 : ∑ i, (∑ j, M i j * μ j) * (y i - μ i) =
      ∑ i, ∑ j, M i j * y i * μ j - ∑ i, ∑ j, M i j * μ i * μ j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, h3]; ring

/-- Centred law of a coordinate. -/
lemma centred_facts (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : ∀ᵐ y ∂ν, |y| ≤ b) :
    IsProbabilityMeasure (ν.map (fun x => x - ∫ y, y ∂ν)) ∧
    (∀ᵐ y ∂(ν.map (fun x => x - ∫ y, y ∂ν)), |y| ≤ 2 * b) ∧
    ∫ y, y ∂(ν.map (fun x => x - ∫ y, y ∂ν)) = 0 ∧
    ∫ y, y ^ 2 ∂(ν.map (fun x => x - ∫ y, y ∂ν)) = ∫ y, y ^ 2 ∂ν - (∫ y, y ∂ν) ^ 2 := by
  set μ := ∫ y, y ∂ν with hμ
  have hg : Measurable fun x : ℝ => x - μ := by fun_prop
  have hμb : |μ| ≤ b := by
    rw [hμ]
    calc |∫ y, y ∂ν| ≤ ∫ y, |y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _y, b ∂ν := integral_mono_ae (integrable_one b hb _ continuous_abs)
          (integrable_const _) hb
      _ = b := by simp
  have i1 : Integrable (fun y : ℝ => y) ν := integrable_one b hb _ continuous_id
  have i2 : Integrable (fun y : ℝ => y ^ 2) ν := integrable_one b hb _ (by fun_prop)
  refine ⟨Measure.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · rw [ae_map_iff hg.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
    filter_upwards [hb] with y hy
    calc |y - μ| ≤ |y| + |μ| := abs_sub _ _
      _ ≤ 2 * b := by linarith
  · have h := integral_map (μ := ν) hg.aemeasurable (f := fun y : ℝ => y)
      continuous_id.aestronglyMeasurable
    rw [h, integral_sub i1 (integrable_const _)]
    simp [← hμ]
  · have h := integral_map (μ := ν) hg.aemeasurable (f := fun y : ℝ => y ^ 2)
      (by fun_prop : Continuous fun y : ℝ => y ^ 2).aestronglyMeasurable
    rw [h]
    have e : ∀ x : ℝ, (x - μ) ^ 2 = x ^ 2 + (-(2 * μ) * x + μ ^ 2) := fun x => by ring
    simp_rw [e]
    have i3 : Integrable (fun x : ℝ => -(2 * μ) * x + μ ^ 2) ν :=
      (i1.const_mul _).add (integrable_const _)
    rw [integral_add i2 i3,
      integral_add (i1.const_mul _) (integrable_const _), integral_const_mul]
    simp [← hμ]; ring

/-! ## Scalar bookkeeping -/

lemma kappa_facts (γ p κ : ℝ) (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 500) (hp : p = 1 + γ)
    (hκdef : κ = p / (p - 1) * ((1 + 2 * p * γ) / 2) * p) :
    0 < κ ∧ κ * γ ≤ 51 / 100 ∧ 2 * p * γ ≤ 1 ∧ (1 + 2 * p * γ) * p - 1 ≤ 4 * γ ∧
      (p - 1) / p ≤ γ ∧ 0 ≤ (p - 1) / p ∧ 1 < p := by
  have hp1 : p - 1 = γ := by rw [hp]; ring
  have hp0 : 0 < p := by rw [hp]; linarith
  have hκ : κ * γ = p ^ 2 * (1 + 2 * p * γ) / 2 := by
    rw [hκdef, hp1]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hκdef, hp1]; positivity
  · rw [hκ, hp]
    have h1 : (1 + γ) ^ 2 ≤ (1 + 1 / 500) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 1 + 2 * (1 + γ) * γ ≤ 1 + 2 * (1 + 1 / 500) * (1 / 500) := by nlinarith
    have : (1 + γ) ^ 2 * (1 + 2 * (1 + γ) * γ) ≤
        (1 + 1 / 500) ^ 2 * (1 + 2 * (1 + 1 / 500) * (1 / 500)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h3 : (1 + 1 / 500 : ℝ) ^ 2 * (1 + 2 * (1 + 1 / 500) * (1 / 500)) ≤ 102 / 100 := by norm_num
    linarith
  · rw [hp]; nlinarith
  · rw [hp]
    have h1 : γ * γ ≤ γ * (1 / 500) := mul_le_mul_of_nonneg_left hγ hγ0.le
    have h2 : γ * γ * γ ≤ γ * γ * (1 / 500) := mul_le_mul_of_nonneg_left hγ (by positivity)
    nlinarith
  · rw [hp1, div_le_iff₀ hp0, hp]; nlinarith
  · rw [hp1]; positivity
  · rw [hp]; linarith

lemma final_arith (b R Aa β γ p κ V1 V2 SA SM SP : ℝ) (hb : 0 < b) (hR : 0 < R) (hAa : 0 ≤ Aa)
    (hβ : β = 2 * b) (hγ : γ = β * Aa + β ^ 2 * R) (hκ0 : 0 < κ) (hκγ : κ * γ ≤ 51 / 100)
    (hT1 : (1 + 2 * p * γ) * p - 1 ≤ 4 * γ) (hT2 : (p - 1) / p ≤ γ) (hT2' : 0 ≤ (p - 1) / p)
    (hV1 : 0 ≤ V1) (hV1' : V1 ≤ β ^ 2 * SA) (hV2 : 0 ≤ V2) (hV2' : V2 ≤ β ^ 4 * SM)
    (hSA : 0 ≤ SA) (hSM : 0 ≤ SM) (hSP : 0 ≤ SP) (hSP' : SP ≤ 16 * β ^ 4 * R ^ 2 * SM) :
    (1 + 2 * p * γ) / 2 * p * (4 * V1 + 2 * V2) +
        (p - 1) / p * (576 * κ ^ 2 * β ^ 6 * R ^ 2 * SA + 144 * κ ^ 2 * β ^ 8 * R ^ 2 * SM +
          11 * ((3 * κ) ^ 2 * β ^ 4 * SP)) ≤
      2 * V1 + V2 + 100000 * (b ^ 2 * R + b * Aa) * (b ^ 4 * SM + b ^ 2 * SA) := by
  have hβ0 : 0 ≤ β := by rw [hβ]; linarith
  have hβR0 : 0 ≤ β ^ 2 * R := by positivity
  have hβA0 : 0 ≤ β * Aa := by positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hβR : β ^ 2 * R ≤ γ := by rw [hγ]; linarith
  have hk2 : κ ^ 2 * γ ^ 2 ≤ 2601 / 10000 := by
    have h0 : 0 ≤ κ * γ := by positivity
    have := pow_le_pow_left₀ h0 hκγ 2
    rw [mul_pow] at this; norm_num at this ⊢; linarith
  have e1 : β ^ 6 * R ^ 2 ≤ β ^ 2 * γ ^ 2 := by
    have := pow_le_pow_left₀ hβR0 hβR 2
    have e : β ^ 6 * R ^ 2 = β ^ 2 * (β ^ 2 * R) ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have e2 : β ^ 8 * R ^ 2 ≤ β ^ 4 * γ ^ 2 := by
    have := pow_le_pow_left₀ hβR0 hβR 2
    have e : β ^ 8 * R ^ 2 = β ^ 4 * (β ^ 2 * R) ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have t1 : 576 * κ ^ 2 * β ^ 6 * R ^ 2 * SA ≤ 150 * β ^ 2 * SA := by
    have a : κ ^ 2 * (β ^ 6 * R ^ 2) ≤ κ ^ 2 * (β ^ 2 * γ ^ 2) := mul_le_mul_of_nonneg_left e1 hκ2
    have b' : κ ^ 2 * (β ^ 2 * γ ^ 2) ≤ 2601 / 10000 * β ^ 2 := by
      have := mul_le_mul_of_nonneg_right hk2 (sq_nonneg β)
      have e : κ ^ 2 * (β ^ 2 * γ ^ 2) = κ ^ 2 * γ ^ 2 * β ^ 2 := by ring
      rw [e]; exact this
    have c' : κ ^ 2 * (β ^ 6 * R ^ 2) ≤ 2601 / 10000 * β ^ 2 := le_trans a b'
    have h := mul_le_mul_of_nonneg_right c' hSA
    have e2 : 576 * κ ^ 2 * β ^ 6 * R ^ 2 * SA = 576 * (κ ^ 2 * (β ^ 6 * R ^ 2) * SA) := by ring
    have h0 : 0 ≤ β ^ 2 * SA := by positivity
    rw [e2]
    have e3 : 2601 / 10000 * β ^ 2 * SA = 2601 / 10000 * (β ^ 2 * SA) := by ring
    rw [e3] at h
    linarith
  have t2 : 144 * κ ^ 2 * β ^ 8 * R ^ 2 * SM + 11 * ((3 * κ) ^ 2 * β ^ 4 * SP) ≤
      450 * β ^ 4 * SM := by
    have a0 : 11 * ((3 * κ) ^ 2 * β ^ 4 * SP) ≤ 11 * ((3 * κ) ^ 2 * β ^ 4 * (16 * β ^ 4 * R ^ 2 * SM)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSP' (by positivity)) (by norm_num)
    have e : 144 * κ ^ 2 * β ^ 8 * R ^ 2 * SM + 11 * ((3 * κ) ^ 2 * β ^ 4 * (16 * β ^ 4 * R ^ 2 * SM))
        = 1728 * (κ ^ 2 * (β ^ 8 * R ^ 2)) * SM := by ring
    have a : κ ^ 2 * (β ^ 8 * R ^ 2) ≤ κ ^ 2 * (β ^ 4 * γ ^ 2) := mul_le_mul_of_nonneg_left e2 hκ2
    have b' : κ ^ 2 * (β ^ 4 * γ ^ 2) ≤ 2601 / 10000 * β ^ 4 := by
      have := mul_le_mul_of_nonneg_right hk2 (by positivity : (0 : ℝ) ≤ β ^ 4)
      have e : κ ^ 2 * (β ^ 4 * γ ^ 2) = κ ^ 2 * γ ^ 2 * β ^ 4 := by ring
      rw [e]; exact this
    have c' := mul_le_mul_of_nonneg_right (le_trans a b') hSM
    have h0 : 0 ≤ β ^ 4 * SM := by positivity
    have e3 : 2601 / 10000 * β ^ 4 * SM = 2601 / 10000 * (β ^ 4 * SM) := by ring
    rw [e3] at c'
    have e4 : 1728 * (κ ^ 2 * (β ^ 8 * R ^ 2)) * SM = 1728 * (κ ^ 2 * (β ^ 8 * R ^ 2) * SM) := by ring
    rw [e4] at e
    linarith
  have hY0 : 0 ≤ 576 * κ ^ 2 * β ^ 6 * R ^ 2 * SA + 144 * κ ^ 2 * β ^ 8 * R ^ 2 * SM +
      11 * ((3 * κ) ^ 2 * β ^ 4 * SP) := by positivity
  have hA2 : (p - 1) / p * (576 * κ ^ 2 * β ^ 6 * R ^ 2 * SA + 144 * κ ^ 2 * β ^ 8 * R ^ 2 * SM +
      11 * ((3 * κ) ^ 2 * β ^ 4 * SP)) ≤ γ * (150 * β ^ 2 * SA + 450 * β ^ 4 * SM) :=
    mul_le_mul hT2 (by linarith) hY0 hγ0
  have hW0 : 0 ≤ 2 * V1 + V2 := by linarith
  have hA1 : (1 + 2 * p * γ) / 2 * p * (4 * V1 + 2 * V2) ≤
      2 * V1 + V2 + 4 * γ * (2 * β ^ 2 * SA + β ^ 4 * SM) := by
    have e : (1 + 2 * p * γ) / 2 * p * (4 * V1 + 2 * V2) =
        (2 * V1 + V2) + (2 * V1 + V2) * ((1 + 2 * p * γ) * p - 1) := by ring
    rw [e]
    have a := mul_le_mul_of_nonneg_left hT1 hW0
    have b' : (2 * V1 + V2) * (4 * γ) ≤ (2 * β ^ 2 * SA + β ^ 4 * SM) * (4 * γ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hsum : γ * (158 * β ^ 2 * SA + 454 * β ^ 4 * SM) ≤
      100000 * (b ^ 2 * R + b * Aa) * (b ^ 4 * SM + b ^ 2 * SA) := by
    have hδ2 : 0 ≤ b ^ 4 * SM + b ^ 2 * SA := by positivity
    have h1 : 158 * β ^ 2 * SA + 454 * β ^ 4 * SM ≤ 7264 * (b ^ 4 * SM + b ^ 2 * SA) := by
      rw [hβ]
      have e : 158 * (2 * b) ^ 2 * SA + 454 * (2 * b) ^ 4 * SM =
          632 * (b ^ 2 * SA) + 7264 * (b ^ 4 * SM) := by ring
      rw [e]; linarith [mul_nonneg (sq_nonneg b) hSA]
    have h2 : γ ≤ 4 * (b ^ 2 * R + b * Aa) := by
      rw [hγ, hβ]
      have e : 2 * b * Aa + (2 * b) ^ 2 * R = 2 * (b * Aa) + 4 * (b ^ 2 * R) := by ring
      rw [e]; linarith [mul_nonneg hb.le hAa]
    calc γ * (158 * β ^ 2 * SA + 454 * β ^ 4 * SM) ≤ γ * (7264 * (b ^ 4 * SM + b ^ 2 * SA)) :=
          mul_le_mul_of_nonneg_left h1 hγ0
      _ ≤ 4 * (b ^ 2 * R + b * Aa) * (7264 * (b ^ 4 * SM + b ^ 2 * SA)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 100000 * (b ^ 2 * R + b * Aa) * (b ^ 4 * SM + b ^ 2 * SA) := by
          have : 0 ≤ (b ^ 2 * R + b * Aa) * (b ^ 4 * SM + b ^ 2 * SA) := by positivity
          have e : 4 * (b ^ 2 * R + b * Aa) * (7264 * (b ^ 4 * SM + b ^ 2 * SA)) =
              29056 * ((b ^ 2 * R + b * Aa) * (b ^ 4 * SM + b ^ 2 * SA)) := by ring
          have e' : 100000 * (b ^ 2 * R + b * Aa) * (b ^ 4 * SM + b ^ 2 * SA) =
              100000 * ((b ^ 2 * R + b * Aa) * (b ^ 4 * SM + b ^ 2 * SA)) := by ring
          rw [e, e']; linarith
  have e3 : 4 * γ * (2 * β ^ 2 * SA + β ^ 4 * SM) + γ * (150 * β ^ 2 * SA + 450 * β ^ 4 * SM) =
      γ * (158 * β ^ 2 * SA + 454 * β ^ 4 * SM) := by ring
  linarith

/-! ## The main bound -/

lemma core_apply {m : ℕ} (ν' : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν' i)]
    (b β R Aa γ p κ : ℝ) (hbpos : 0 < b) (hRpos : 0 < R) (hAa : 0 ≤ Aa) (hβ : β = 2 * b)
    (hγ : γ = β * Aa + β ^ 2 * R) (hp : p = 1 + γ)
    (hκ : κ = p / (p - 1) * ((1 + 2 * p * γ) / 2) * p) (hδ : b ^ 2 * R + b * Aa ≤ 1 / 2000)
    (hb' : ∀ i, ∀ᵐ y ∂(ν' i), |y| ≤ β) (h0' : ∀ i, ∫ y, y ∂(ν' i) = 0)
    (M : Fin m → Fin m → ℝ) (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (hR : ∀ i, ∑ j, |M i j| ≤ R) (A : Fin m → ℝ) (hA' : ∀ i, |A i| ≤ Aa) :
    ∫ ξ, Real.exp (∑ i, ∑ j, M i j * ξ i * ξ j + 2 * ∑ i, A i * ξ i) ∂(Measure.pi ν') ≤
      Real.exp (2 * ∑ i, (∫ x, x ^ 2 ∂(ν' i)) * A i ^ 2 +
        ∑ i, ∑ j, M i j ^ 2 * (∫ x, x ^ 2 ∂(ν' i)) * (∫ x, x ^ 2 ∂(ν' j)) +
        100000 * (b ^ 2 * R + b * Aa) * (b ^ 4 * ∑ i, ∑ j, M i j ^ 2 + b ^ 2 * ∑ i, A i ^ 2)) := by
  have hβ0 : 0 ≤ β := by rw [hβ]; linarith
  have hβA0 : 0 ≤ β * Aa := mul_nonneg hβ0 hAa
  have hβR0 : 0 < β ^ 2 * R := by rw [hβ]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγle : γ ≤ 1 / 500 := by
    rw [hγ, hβ]
    have e : 2 * b * Aa + (2 * b) ^ 2 * R = 2 * (b * Aa) + 4 * (b ^ 2 * R) := by ring
    rw [e]; linarith [mul_nonneg hbpos.le hAa]
  obtain ⟨hκ0, hκγ, hℓ, hT1, hT2, hT2', hp1⟩ := kappa_facts γ p κ hγ0 hγle hp hκ
  have hβR : β ^ 2 * R ≤ γ := by rw [hγ]; linarith
  have hβA : β * Aa ≤ γ := by rw [hγ]; linarith
  have hγ2 : β ^ 3 * Aa * R ≤ γ * γ := by
    have e : β ^ 3 * Aa * R = (β * Aa) * (β ^ 2 * R) := by ring
    rw [e]; exact mul_le_mul hβA hβR hβR0.le hγ0.le
  have hγ3 : β ^ 4 * R ^ 2 ≤ γ * γ := by
    have e : β ^ 4 * R ^ 2 = (β ^ 2 * R) * (β ^ 2 * R) := by ring
    rw [e]; exact mul_le_mul hβR hβR hβR0.le hγ0.le
  have k1 : κ * γ * γ ≤ 51 / 100 * (1 / 500) := mul_le_mul hκγ hγle hγ0.le (by norm_num)
  have h1 : 24 * κ * β ^ 3 * Aa * R ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hγ2 hκ0.le
    have e : 24 * κ * β ^ 3 * Aa * R = 24 * (κ * (β ^ 3 * Aa * R)) := by ring
    have e2 : κ * (γ * γ) = κ * γ * γ := by ring
    rw [e]; rw [e2] at this; linarith
  have h2 : 12 * κ * β ^ 4 * R ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hγ3 hκ0.le
    have e : 12 * κ * β ^ 4 * R ^ 2 = 12 * (κ * (β ^ 4 * R ^ 2)) := by ring
    have e2 : κ * (γ * γ) = κ * γ * γ := by ring
    rw [e]; rw [e2] at this; linarith
  set w : Fin m → ℝ := fun i => ∫ x, x ^ 2 ∂(ν' i) with hwdef
  have hw0 : ∀ i, 0 ≤ w i := fun i => integral_nonneg fun x => sq_nonneg x
  have hwβ : ∀ i, w i ≤ β ^ 2 := fun i => sq_int_le' β (hb' i)
  have hcond : |3 * κ| * β ^ 2 * (4 * β ^ 2 * R ^ 2) ≤ 1 / 32 := by
    rw [abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hγ3 hκ0.le
    have e : 3 * κ * β ^ 2 * (4 * β ^ 2 * R ^ 2) = 12 * (κ * (β ^ 4 * R ^ 2)) := by ring
    have e2 : κ * (γ * γ) = κ * γ * γ := by ring
    rw [e]; rw [e2] at this; linarith
  have hoff := Good_eleven m ν' (fun i => inferInstance) β hβ0 hb' h0' (Pco w M)
    (Pco_symm hw0 hwβ hsym hR) (Pco_diag hw0 hwβ hsym hR)
    (4 * β ^ 2 * R ^ 2) (3 * κ) (by positivity) (Pco_row hw0 hwβ hsym hR) hcond
  have hcore := core_mgf ν' β hb' h0' M hsym hdiag R hR A Aa hA' p hp1 (by rw [← hγ]; exact hℓ)
    κ (by rw [← hγ]; exact hκ) h1 h2
    (11 * ((3 * κ) ^ 2 * β ^ 4 * ∑ k, ∑ l, Pco w M k l ^ 2)) (by positivity) hoff
  have hfin := final_arith b R Aa β γ p κ (∑ i, w i * A i ^ 2) (∑ i, ∑ j, M i j ^ 2 * w i * w j)
    (∑ i, A i ^ 2) (∑ i, ∑ j, M i j ^ 2) (∑ k, ∑ l, Pco w M k l ^ 2) hbpos hRpos hAa hβ hγ hκ0 hκγ
    hT1 hT2 hT2'
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _))
    (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hwβ i) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (hw0 i)) (hw0 j))
    (by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have h := mul_le_mul (hwβ i) (hwβ j) (hw0 j) (sq_nonneg β)
      have e : M i j ^ 2 * w i * w j = M i j ^ 2 * (w i * w j) := by ring
      have e' : β ^ 4 * M i j ^ 2 = M i j ^ 2 * (β ^ 2 * β ^ 2) := by ring
      rw [e, e']; exact mul_le_mul_of_nonneg_left h (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Pco_sq hw0 hwβ hsym hR)
  have hDid := D_identity w M hsym hdiag
  refine le_trans hcore (Real.exp_le_exp.mpr ?_)
  rw [hDid, ← hγ]
  linarith

lemma transport {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (M : Fin m → Fin m → ℝ) (hsym : ∀ i j, M i j = M j i) (μ : Fin m → ℝ) :
    ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) =
      Real.exp (∑ i, ∑ j, M i j * μ i * μ j) *
        ∫ ξ, Real.exp (∑ i, ∑ j, M i j * ξ i * ξ j + 2 * ∑ i, (∑ j, M i j * μ j) * ξ i)
          ∂(Measure.pi (fun i => (ν i).map (fun x => x - μ i))) := by
  have hmeas : ∀ i, AEMeasurable (fun x : ℝ => x - μ i) (ν i) := fun i => by fun_prop
  have hpi : (Measure.pi ν).map (fun y i => y i - μ i) =
      Measure.pi (fun i => (ν i).map (fun x => x - μ i)) := Measure.pi_map_pi hmeas
  have hGc : Continuous fun ξ : Fin m → ℝ =>
      Real.exp (∑ i, ∑ j, M i j * ξ i * ξ j + 2 * ∑ i, (∑ j, M i j * μ j) * ξ i) := by fun_prop
  have hφ : AEMeasurable (fun (y : Fin m → ℝ) (i : Fin m) => y i - μ i) (Measure.pi ν) :=
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub measurable_const).aemeasurable
  rw [← hpi, integral_map hφ hGc.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  have := centre_identity M hsym μ y
  linarith

theorem main_core {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (b : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b)
    (M : Fin m → Fin m → ℝ) (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (R Aa : ℝ) (hR : ∀ i, ∑ j, |M i j| ≤ R)
    (μ v : Fin m → ℝ) (hμ : ∀ i, ∫ y, y ∂(ν i) = μ i)
    (hv : ∀ i, ∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2 = v i)
    (hA : ∀ i, |∑ j, M i j * μ j| ≤ Aa) (hδ : b ^ 2 * R + b * Aa ≤ 1 / 2000) :
    ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) ≤
      Real.exp (∑ i, ∑ j, M i j * μ i * μ j +
        (2 * ∑ i, v i * (∑ j, M i j * μ j) ^ 2 + ∑ i, ∑ j, M i j ^ 2 * v i * v j) +
        100000 * (b ^ 2 * R + b * Aa) *
          (b ^ 4 * ∑ i, ∑ j, M i j ^ 2 + b ^ 2 * ∑ i, (∑ j, M i j * μ j) ^ 2)) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0; simp
  have hb0 : 0 ≤ b := by
    obtain ⟨y, hy⟩ := (hb ⟨0, hm0⟩).exists
    exact le_trans (abs_nonneg _) hy
  have hAa : 0 ≤ Aa := le_trans (abs_nonneg _) (hA ⟨0, hm0⟩)
  -- degenerate case b = 0
  rcases eq_or_lt_of_le hb0 with hbz | hbpos
  · subst hbz
    have hz : ∀ i, ∀ᵐ y ∂(ν i), y = 0 := fun i =>
      (hb i).mono fun y hy => abs_nonpos_iff.mp hy
    have hμ0 : ∀ i, μ i = 0 := by
      intro i; rw [← hμ i]
      exact integral_eq_zero_of_ae ((hz i).mono fun y hy => by simp [hy])
    have hv0 : ∀ i, v i = 0 := by
      intro i; rw [← hv i, hμ i, hμ0 i]
      have : ∫ y, y ^ 2 ∂(ν i) = 0 :=
        integral_eq_zero_of_ae ((hz i).mono fun y hy => by simp [hy])
      rw [this]; ring
    have hL : ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) = 1 := by
      have : (fun y : Fin m → ℝ => Real.exp (∑ i, ∑ j, M i j * y i * y j)) =ᵐ[Measure.pi ν]
          fun _ => 1 := by
        filter_upwards [ae_box ν 0 hb] with y hy
        have : ∀ i, y i = 0 := fun i => abs_nonpos_iff.mp (hy i)
        simp [this]
      rw [integral_congr_ae this]; simp
    rw [hL]
    apply Real.one_le_exp
    simp [hμ0, hv0]
  -- degenerate case R ≤ 0
  rcases le_or_gt R 0 with hRn | hRpos
  · have hM0 : ∀ i j, M i j = 0 := by
      intro i j
      have h1 : |M i j| ≤ ∑ k, |M i k| :=
        Finset.single_le_sum (f := fun k => |M i k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      have := le_trans h1 (le_trans (hR i) hRn)
      exact abs_nonpos_iff.mp this
    simp [hM0]
  -- main case
  have cf : ∀ i, IsProbabilityMeasure ((ν i).map (fun x => x - μ i)) ∧
      (∀ᵐ y ∂((ν i).map (fun x => x - μ i)), |y| ≤ 2 * b) ∧
      ∫ y, y ∂((ν i).map (fun x => x - μ i)) = 0 ∧
      ∫ y, y ^ 2 ∂((ν i).map (fun x => x - μ i)) = v i := by
    intro i
    have h := centred_facts (ν i) b (hb i)
    rw [hμ i] at h
    rw [← hv i, hμ i]
    exact h
  haveI : ∀ i, IsProbabilityMeasure ((ν i).map (fun x => x - μ i)) := fun i => (cf i).1
  have hca := core_apply (fun i => (ν i).map (fun x => x - μ i)) b (2 * b) R Aa
    (2 * b * Aa + (2 * b) ^ 2 * R) (1 + (2 * b * Aa + (2 * b) ^ 2 * R))
    ((1 + (2 * b * Aa + (2 * b) ^ 2 * R)) / ((1 + (2 * b * Aa + (2 * b) ^ 2 * R)) - 1) *
      ((1 + 2 * (1 + (2 * b * Aa + (2 * b) ^ 2 * R)) * (2 * b * Aa + (2 * b) ^ 2 * R)) / 2) *
      (1 + (2 * b * Aa + (2 * b) ^ 2 * R)))
    hbpos hRpos hAa rfl rfl rfl rfl hδ (fun i => (cf i).2.1) (fun i => (cf i).2.2.1)
    M hsym hdiag hR (fun i => ∑ j, M i j * μ j) hA
  have hw : ∀ i, ∫ y, y ^ 2 ∂((ν i).map (fun x => x - μ i)) = v i := fun i => (cf i).2.2.2
  simp only [hw] at hca
  rw [transport ν M hsym μ]
  refine le_trans (mul_le_mul_of_nonneg_left hca (Real.exp_pos _).le) (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

/-- The statement of `RGGThreshold.rbt_qfmgf`. -/
theorem qfmgf : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (m : ℕ) (ν : Fin m → Measure ℝ), (∀ i, IsProbabilityMeasure (ν i)) → ∀ b : ℝ,
    (∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b) →
    ∀ M : Fin m → Fin m → ℝ, (∀ i j, M i j = M j i) → (∀ i, M i i = 0) →
    ∀ R Aa : ℝ, (∀ i, ∑ j, |M i j| ≤ R) → (∀ i, |∑ j, M i j * ∫ y, y ∂(ν j)| ≤ Aa) →
    b ^ 2 * R + b * Aa ≤ c →
    ∫ y, (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) =
        ∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) ∧
    ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) ≤
      Real.exp (∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) +
        (2 * ∑ i, (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) * (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2 +
          ∑ i, ∑ j, M i j ^ 2 * (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) *
            (∫ y, y ^ 2 ∂(ν j) - (∫ y, y ∂(ν j)) ^ 2)) +
        C * (b ^ 2 * R + b * Aa) *
          (b ^ 4 * ∑ i, ∑ j, M i j ^ 2 + b ^ 2 * ∑ i, (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2)) := by
  refine ⟨100000, 1 / 2000, by norm_num, by norm_num, ?_⟩
  intro m ν hν b hb M hsym hdiag R Aa hR hA hδ
  haveI := hν
  exact ⟨quad_expect ν b hb M hdiag,
    main_core ν b hb M hsym hdiag R Aa hR (fun i => ∫ y, y ∂(ν i))
      (fun i => ∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) (fun i => rfl) (fun i => rfl) hA hδ⟩

end RBQ


theorem solution : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (m : ℕ) (ν : Fin m → Measure ℝ), (∀ i, IsProbabilityMeasure (ν i)) → ∀ b : ℝ,
    (∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b) →
    ∀ M : Fin m → Fin m → ℝ, (∀ i j, M i j = M j i) → (∀ i, M i i = 0) →
    ∀ R Aa : ℝ, (∀ i, ∑ j, |M i j| ≤ R) → (∀ i, |∑ j, M i j * ∫ y, y ∂(ν j)| ≤ Aa) →
    b ^ 2 * R + b * Aa ≤ c →
    ∫ y, (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) =
        ∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) ∧
    ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) ≤
      Real.exp (∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) +
        (2 * ∑ i, (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) * (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2 +
          ∑ i, ∑ j, M i j ^ 2 * (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) *
            (∫ y, y ^ 2 ∂(ν j) - (∫ y, y ∂(ν j)) ^ 2)) +
        C * (b ^ 2 * R + b * Aa) *
          (b ^ 4 * ∑ i, ∑ j, M i j ^ 2 + b ^ 2 * ∑ i, (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2)) :=
  RBQ.qfmgf
