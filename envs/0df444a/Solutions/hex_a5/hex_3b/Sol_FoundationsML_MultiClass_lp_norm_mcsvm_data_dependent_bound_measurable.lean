-- Prove2me | solution 1 for FoundationsML.MultiClass.lp_norm_mcsvm_data_dependent_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:29.351162+00:00
-- url     : https://prove2.me/submissions/90128127-d835-4738-8b94-79fd60631882

import Mathlib
import Theorems.hex_1f.hex_da.Thm_FoundationsML_MultiClass_gaussian_complexity_data_dependent_bound_measurable

open MeasureTheory ProbabilityTheory Real Finset

namespace C3Aux

lemma second_moment : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simpa [sq] using hv

lemma cov {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ v : ι → ℝ, v i * v j ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  classical
  have e : (fun v : ι → ℝ => v i * v j) = fun v => ∏ k, (fun k (x : ℝ) =>
      (if k = i then x else 1) * (if k = j then x else 1)) k (v k) := by
    funext v
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j]
    simp
  have hp := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))
    (μ := fun _ : ι => gaussianReal 0 1)
  rw [e, hp]
  split_ifs with hij
  · subst hij
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i
    · subst hk; simp only [if_true]; exact second_moment
    · simp [hk]
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hji : ¬ i = j := hij
    simp only [if_true, hji, if_false, mul_one]
    exact integral_id_gaussianReal

lemma isometry {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∫ v : ι → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∑ i, a i ^ 2 := by
  classical
  have hint : ∀ i j : ι, Integrable (fun v : ι → ℝ => a i * a j * (v i * v j))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro i j
    apply Integrable.const_mul
    have h2 : MemLp (fun v : ι → ℝ => v i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    have h2' : MemLp (fun v : ι → ℝ => v j) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    exact h2.integrable_mul h2'
  have e : (fun v : ι → ℝ => (∑ i, a i * v i) ^ 2) =
      fun v => ∑ i, ∑ j, a i * a j * (v i * v j) := by
    funext v; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_const_mul, cov]
  simp [sq]

noncomputable abbrev γn (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

lemma coord_integrable (ι : Type) [Fintype ι] (i : ι) : Integrable (fun g : ι → ℝ => g i) (γn ι) :=
  ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ i)).integrable le_rfl

lemma coord_mean (ι : Type) [Fintype ι] (i : ι) : ∫ g : ι → ℝ, g i ∂(γn ι) = 0 := by
  have hmp := measurePreserving_eval (μ := fun _ : ι => gaussianReal 0 1) i
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [← h0]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

lemma lin_integrable (ι : Type) [Fintype ι] (a : ι → ℝ) :
    Integrable (fun g : ι → ℝ => ∑ i, a i * g i) (γn ι) :=
  integrable_finsetSum _ fun i _ => (coord_integrable ι i).const_mul _

lemma lin_mean (ι : Type) [Fintype ι] (a : ι → ℝ) : ∫ g : ι → ℝ, ∑ i, a i * g i ∂(γn ι) = 0 := by
  rw [integral_finsetSum _ fun i _ => (coord_integrable ι i).const_mul _]
  simp [integral_const_mul, coord_mean]

lemma lin_continuous (ι : Type) [Fintype ι] (a : ι → ℝ) : Continuous (fun g : ι → ℝ => ∑ i, a i * g i) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma sup_integrable {ι : Type} [Fintype ι] {T : Type} [Fintype T] [Nonempty T] (h : T → (ι → ℝ) → ℝ)
    (hc : ∀ t, Continuous (h t)) (hi : ∀ t, Integrable (h t) (γn ι)) :
    Integrable (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => h t g)) (γn ι) := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun t _ => (hi t).abs) ?_ ?_
  · exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ => hc t).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun g => ?_
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨t0⟩ := (inferInstance : Nonempty T)
    constructor
    · have h1 : h t0 g ≤ Finset.univ.sup' Finset.univ_nonempty (fun t => h t g) :=
        Finset.le_sup' (fun t => h t g) (Finset.mem_univ t0)
      have h2 : |h t0 g| ≤ ∑ t, |h t g| :=
        Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t0)
      have := neg_abs_le (h t0 g)
      linarith
    · apply Finset.sup'_le
      intro t _
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t))

lemma lin_memLp {ι : Type} [Fintype ι] (a : ι → ℝ) :
    MemLp (fun v : ι → ℝ => ∑ i, a i * v i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have e : (fun v : ι → ℝ => ∑ i, a i * v i) = ∑ i, fun v : ι → ℝ => a i * v i := by
    funext v; simp
  rw [e]
  exact memLp_finsetSum' _ fun i _ =>
    ((memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)).const_mul (a i)

lemma sqrt_le_amgm (Y s : ℝ) (hY : 0 ≤ Y) (hs : 0 < s) : Real.sqrt Y ≤ (Y / s + s) / 2 := by
  have h1 := Real.sq_sqrt hY
  have h2 : 0 ≤ (Real.sqrt Y - s) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ hs.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma power_mean (c : ℕ) (a : Fin c → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∑ j, a j ^ q) ^ (1 / q) ≤ (c : ℝ) ^ (1 / q - 1 / 2) * Real.sqrt (∑ j, a j ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hr : 1 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
  have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (f := fun j => a j ^ q) hr
    (fun j _ => Real.rpow_nonneg (ha j) _)
  simp only [card_univ, Fintype.card_fin] at key
  have e2 : ∀ j, (a j ^ q) ^ (2 / q) = a j ^ 2 := by
    intro j
    rw [← Real.rpow_mul (ha j), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  simp_rw [e2] at key
  have hS : 0 ≤ ∑ j, a j ^ q := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hS2 : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) key (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul hS, Real.mul_rpow (Real.rpow_nonneg hc0 _) hS2, ← Real.rpow_mul hc0,
    ← Real.sqrt_eq_rpow] at this
  convert this using 2 <;> ring


lemma gen_bound {ι T : Type} [Fintype ι] [Fintype T] [Nonempty T] {c d : ℕ} (hc : 1 ≤ c)
    (z : ι → Fin c → EuclideanSpace ℝ (Fin d)) (W : T → Fin c → EuclideanSpace ℝ (Fin d))
    (p Λ : ℝ) (hp : 2 ≤ p) (hΛ : 0 ≤ Λ) (hW : ∀ t, (∑ j, ‖W t j‖ ^ p) ^ (1 / p) ≤ Λ) :
    ∫ ω, univ.sup' univ_nonempty (fun t => ∑ j, inner ℝ (W t j) (∑ a, ω a • z a j)) ∂(γn ι) ≤
      Λ * (c : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (∑ a, ∑ j, ‖z a j‖ ^ 2) := by
  set q : ℝ := p / (p - 1) with hqdef
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have h1q : 1 / q - 1 / 2 = 1 / 2 - 1 / p := by
    have : p - 1 ≠ 0 := by linarith
    have : p ≠ 0 := hp0.ne'
    simp only [q]; field_simp; ring
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  have hq2 : q ≤ 2 := by
    simp only [q]; rw [div_le_iff₀ (by linarith)]; linarith
  let v : (ι → ℝ) → Fin c → EuclideanSpace ℝ (Fin d) := fun ω j => ∑ a, ω a • z a j
  let Y : (ι → ℝ) → ℝ := fun ω => ∑ j, ‖v ω j‖ ^ 2
  let K : ℝ := Λ * (c : ℝ) ^ (1 / 2 - 1 / p)
  have hK : 0 ≤ K := mul_nonneg hΛ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbound : ∀ ω t, ∑ j, inner ℝ (W t j) (v ω j) ≤ K * Real.sqrt (Y ω) := by
    intro ω t
    calc ∑ j, inner ℝ (W t j) (v ω j) ≤ ∑ j, ‖W t j‖ * ‖v ω j‖ :=
          sum_le_sum fun j _ => real_inner_le_norm _ _
      _ ≤ (∑ j, ‖W t j‖ ^ p) ^ (1 / p) * (∑ j, ‖v ω j‖ ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun j _ => norm_nonneg _)
            (fun j _ => norm_nonneg _)
      _ ≤ Λ * ((c : ℝ) ^ (1 / q - 1 / 2) * Real.sqrt (Y ω)) := by
          apply mul_le_mul (hW t) (power_mean c _ (fun j => norm_nonneg _) q hq1 hq2)
            (Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) _) hΛ
      _ = K * Real.sqrt (Y ω) := by rw [h1q]; simp only [K]; ring
  -- the processes are linear
  have hlin : ∀ t, (fun ω : ι → ℝ => ∑ j, inner ℝ (W t j) (v ω j)) =
      fun ω => ∑ a, (∑ j, inner ℝ (W t j) (z a j)) * ω a := by
    intro t; funext ω
    simp only [v, inner_sum, inner_smul_right]
    rw [sum_comm]; simp only [sum_mul]
    exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
  have hsupint : Integrable (fun ω => univ.sup' univ_nonempty
      (fun t => ∑ j, inner ℝ (W t j) (v ω j))) (γn ι) := by
    refine sup_integrable (fun t ω => ∑ j, inner ℝ (W t j) (v ω j)) (fun t => ?_) (fun t => ?_)
    · rw [hlin t]; exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a)
    · rw [hlin t]; exact integrable_finsetSum _ fun a _ => (coord_integrable ι a).const_mul _
  have hcoord : ∀ ω j (k : Fin d), (v ω j) k = ∑ a, (z a j k) * ω a := by
    intro ω j k
    simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have hYeq : ∀ ω, Y ω = ∑ j, ∑ k : Fin d, (∑ a, (z a j k) * ω a) ^ 2 := by
    intro ω
    refine sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hcoord]
  have hYint : Integrable Y (γn ι) := by
    have : Y = fun ω => ∑ j, ∑ k : Fin d, (∑ a, (z a j k) * ω a) ^ 2 := funext hYeq
    rw [this]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (lin_memLp _).integrable_sq
  set S := ∑ a, ∑ j, ‖z a j‖ ^ 2 with hSdef
  have hYmean : ∫ ω, Y ω ∂(γn ι) = S := by
    simp_rw [hYeq]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (lin_memLp _).integrable_sq]
    simp_rw [integral_finsetSum _ fun k _ => (lin_memLp _).integrable_sq]
    simp only [isometry]
    have hn2 : ∀ a j, ‖z a j‖ ^ 2 = ∑ k : Fin d, (z a j k) ^ 2 := by
      intro a j
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    calc ∑ j, ∑ k : Fin d, ∑ a, (z a j k) ^ 2 = ∑ j, ∑ a, ∑ k : Fin d, (z a j k) ^ 2 :=
          sum_congr rfl fun j _ => sum_comm
      _ = ∑ a, ∑ j, ∑ k : Fin d, (z a j k) ^ 2 := sum_comm
      _ = S := by
          rw [hSdef]; exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => (hn2 a j).symm
  have hYnn : ∀ ω, 0 ≤ Y ω := fun ω => sum_nonneg fun j _ => sq_nonneg _
  have hRcont : Continuous fun ω => Real.sqrt (Y ω) := by
    simp only [Y, v]; fun_prop
  have hRint : Integrable (fun ω => Real.sqrt (Y ω)) (γn ι) := by
    refine Integrable.mono' ((hYint.add (integrable_const 1)).div_const 2)
      hRcont.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := sqrt_le_amgm (Y ω) 1 (hYnn ω) one_pos
    simpa using this
  have hRmean : ∀ s : ℝ, 0 < s → ∫ ω, Real.sqrt (Y ω) ∂(γn ι) ≤ S / s / 2 + s / 2 := by
    intro s hs
    have h : ∫ ω, Real.sqrt (Y ω) ∂(γn ι) ≤ ∫ ω, (Y ω / s + s) / 2 ∂(γn ι) :=
      integral_mono hRint ((hYint.div_const s |>.add (integrable_const s)).div_const 2)
        (fun ω => sqrt_le_amgm (Y ω) s (hYnn ω) hs)
    rw [integral_div, integral_add (hYint.div_const s) (integrable_const s), integral_div, hYmean,
      integral_const] at h
    have hμ1 : (γn ι).real Set.univ = 1 := by simp [γn]
    rw [hμ1, one_smul] at h
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun a _ => sum_nonneg fun j _ => sq_nonneg _
  have hRle : ∫ ω, Real.sqrt (Y ω) ∂(γn ι) ≤ Real.sqrt S := by
    rcases hS0.lt_or_eq with hpos | hzero
    · have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hpos
      have := hRmean _ hs
      have e : S / Real.sqrt S = Real.sqrt S := by
        rw [div_eq_iff hs.ne', Real.mul_self_sqrt hpos.le]
      linarith
    · rw [← hzero, Real.sqrt_zero]
      by_contra hcon
      push Not at hcon
      have := hRmean _ hcon
      rw [← hzero, zero_div, zero_div, zero_add] at this
      linarith
  calc ∫ ω, univ.sup' univ_nonempty (fun t => ∑ j, inner ℝ (W t j) (∑ a, ω a • z a j)) ∂(γn ι)
      ≤ ∫ ω, K * Real.sqrt (Y ω) ∂(γn ι) :=
        integral_mono hsupint (hRint.const_mul K) fun ω => sup'_le _ _ fun t _ => hbound ω t
    _ = K * ∫ ω, Real.sqrt (Y ω) ∂(γn ι) := integral_const_mul _ _
    _ ≤ K * Real.sqrt S := mul_le_mul_of_nonneg_left hRle hK

end C3Aux

open C3Aux

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 2 ≤ p) (hΛ : 0 ≤ Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    (∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (L1 * (c : ℝ) ^ (1 - 1 / p) + L2 * (c : ℝ) ^ (1 / 2 - 1 / p))}).toReal := by
  intro H hb hm hΦ hghost hrad δ hδ hδ1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hHne : H.Nonempty := ⟨fun x j => inner ℝ ((0 : Fin c → EuclideanSpace ℝ (Fin d)) j) x,
    0, by simp; rw [Real.zero_rpow (by linarith), mul_zero, Real.zero_rpow (inv_pos.2 (by linarith)).ne']; exact hΛ, rfl⟩
  set M : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
    Λ * (L1 * (c : ℝ) ^ (1 - 1 / p) + L2 * (c : ℝ) ^ (1 / 2 - 1 / p)) *
      Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) with hMdef
  have hM : ∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c) (T : Type) [Fintype T] [Nonempty T]
      (h : T → EuclideanSpace ℝ (Fin d) → Fin c → ℝ), (∀ t, h t ∈ H) →
      L1 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (S i).1 j)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) +
      L2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ω (Sum.inl i) * h t (S i).1 (S i).2)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤ M S := by
    intro S T _ _ h hmem
    choose W hW hWeq using hmem
    obtain rfl : h = fun t x j => inner ℝ (W t j) x := funext fun t => hWeq t
    set x : Fin n → EuclideanSpace ℝ (Fin d) := fun i => (S i).1
    set r : Fin n → Fin c := fun i => (S i).2
    let z1 : Fin n ⊕ (Fin n × Fin c) → Fin c → EuclideanSpace ℝ (Fin d) := fun a j =>
      match a with
      | Sum.inl _ => 0
      | Sum.inr ij => if ij.2 = j then x ij.1 else 0
    let z2 : Fin n ⊕ (Fin n × Fin c) → Fin c → EuclideanSpace ℝ (Fin d) := fun a j =>
      match a with
      | Sum.inl i => if r i = j then x i else 0
      | Sum.inr _ => 0
    have hv1 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) j,
        ∑ a, ω a • z1 a j = ∑ i, ω (Sum.inr (i, j)) • x i := by
      intro ω j
      rw [Fintype.sum_sum_type]
      simp only [z1, smul_zero, sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
      simp
    have hv2 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) j,
        ∑ a, ω a • z2 a j = ∑ i, ω (Sum.inl i) • (if r i = j then x i else 0) := by
      intro ω j
      rw [Fintype.sum_sum_type]
      simp only [z2, smul_zero, sum_const_zero, add_zero]
    have e1 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) t,
        ∑ i, ∑ j, ω (Sum.inr (i, j)) * inner ℝ (W t j) (x i) =
          ∑ j, inner ℝ (W t j) (∑ a, ω a • z1 a j) := by
      intro ω t
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [hv1, inner_sum]
      simp [inner_smul_right]
    have e2 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) t,
        ∑ i, ω (Sum.inl i) * inner ℝ (W t (r i)) (x i) =
          ∑ j, inner ℝ (W t j) (∑ a, ω a • z2 a j) := by
      intro ω t
      simp_rw [hv2, inner_sum, inner_smul_right]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (r i) (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
      simp
    have hn0 : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 0 := by simp
    have S1 : ∑ a, ∑ j, ‖z1 a j‖ ^ 2 = c * ∑ i, ‖x i‖ ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [z1, hn0, sum_const_zero, zero_add]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl fun j' _ => sum_eq_single j' (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    have S2 : ∑ a, ∑ j, ‖z2 a j‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
      rw [Fintype.sum_sum_type]
      simp only [z2, hn0, sum_const_zero, add_zero]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (r i) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    have B1 := gen_bound hc z1 W p Λ hp hΛ hW
    have B2 := gen_bound hc z2 W p Λ hp hΛ hW
    simp_rw [← e1] at B1
    simp_rw [← e2] at B2
    rw [S1] at B1
    rw [S2] at B2
    set A := ∑ i, ‖x i‖ ^ 2
    have hcomb : (c : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (c * A) =
        (c : ℝ) ^ (1 - 1 / p) * Real.sqrt A := by
      rw [Real.sqrt_mul hc0.le, Real.sqrt_eq_rpow (c : ℝ), ← mul_assoc, ← Real.rpow_add hc0]
      ring_nf
    rw [mul_assoc Λ, hcomb] at B1
    calc L1 * _ + L2 * _ ≤ L1 * (Λ * ((c : ℝ) ^ (1 - 1 / p) * Real.sqrt A)) +
          L2 * (Λ * (c : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt A) := by
          gcongr
      _ = M S := by rw [hMdef]; ring
  have hT2 := FoundationsML.MultiClass.gaussian_complexity_data_dependent_bound_measurable hn D H hHne Ψ
    L1 L2 hL1 hL2 hΨ BΨ hBΨ hb hm hΦ hghost hrad M hM δ hδ hδ1
  refine hT2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  have := hS h hh
  rw [hMdef] at this
  calc _ ≤ _ := this
    _ = _ := by ring
