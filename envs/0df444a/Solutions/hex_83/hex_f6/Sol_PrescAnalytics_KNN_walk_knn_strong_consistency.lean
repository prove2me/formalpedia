-- Prove2me | solution 1 for PrescAnalytics.KNN.walk_knn_strong_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:13.127151+00:00
-- url     : https://prove2.me/submissions/75be522a-9d86-443f-8299-4816b419bd5b

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic
import Theorems.hex_0d.hex_24.Thm_PrescAnalytics_KNN_knn_weight_sum_eq_one
import Theorems.hex_5a.hex_f7.Thm_PrescAnalytics_KNN_knn_ae_swap
import Theorems.hex_78.hex_d1.Thm_PrescAnalytics_KNN_knn_upper_bound

open MeasureTheory ProbabilityTheory Filter Topology

namespace PrescAnalytics.KNN.AuxWalk

theorem conv_of_bounds {a : ℕ → ℝ} {A : ℝ} (hup : ∀ η > 0, ∀ᶠ N in atTop, a N ≤ A + η)
    (hlo : ∀ η > 0, ∀ᶠ N in atTop, A - η ≤ a N) : Tendsto a atTop (𝓝 A) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hup (ε / 2) (by linarith))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hlo (ε / 2) (by linarith))
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 N (le_of_max_le_left hN)
  have h2 := hN2 N (le_of_max_le_right hN)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Lower bound for a nonnegative function from the upper bounds for `M - min g M`. -/
theorem lower_of_upper {dy : ℕ} (w : ℕ → ℕ → ℝ) (ys : ℕ → EuclideanSpace ℝ (Fin dy))
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (κ : Measure (EuclideanSpace ℝ (Fin dy)))
    [IsProbabilityMeasure κ] (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hgi : Integrable g κ)
    (hw_nn : ∀ N i, 0 ≤ w N i) (hw_sum : ∀ᶠ N in atTop, ∑ i ∈ Finset.range N, w N i = 1)
    (hM : ∀ M : ℕ, ∀ η > 0, ∀ᶠ N in atTop,
      weightedMean w ys (fun y => (M : ℝ) - min (g y) M) N ≤ (∫ y, ((M : ℝ) - min (g y) M) ∂κ) + η) :
    ∀ η > 0, ∀ᶠ N in atTop, (∫ y, g y ∂κ) - η ≤ weightedMean w ys g N := by
  intro η hη
  have hmin_int : ∀ M : ℕ, Integrable (fun y => min (g y) (M : ℝ)) κ := by
    intro M
    refine Integrable.mono' (integrable_const (M : ℝ)) ((hg_meas.min measurable_const).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn y) (Nat.cast_nonneg M))]; exact min_le_right _ _
  have hlim : Tendsto (fun M : ℕ => ∫ y, min (g y) (M : ℝ) ∂κ) atTop (𝓝 (∫ y, g y ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence g (fun M => (hmin_int M).aestronglyMeasurable) hgi
      (fun M => Filter.Eventually.of_forall fun y => ?_) (Filter.Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn y) (Nat.cast_nonneg M))]; exact min_le_left _ _
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈g y⌉₊] with M hM
      exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM))).symm
  obtain ⟨M, hMb⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).1 _ (by linarith : (∫ y, g y ∂κ) - η / 2 < ∫ y, g y ∂κ))
  have hMb := hMb M le_rfl
  filter_upwards [hM M (η / 2) (by linarith), hw_sum] with N hN hs
  have hlin : weightedMean w ys (fun y => (M : ℝ) - min (g y) M) N
      = (M : ℝ) - weightedMean w ys (fun y => min (g y) M) N := by
    simp only [weightedMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  have hint : (∫ y, ((M : ℝ) - min (g y) M) ∂κ) = (M : ℝ) - ∫ y, min (g y) (M : ℝ) ∂κ := by
    rw [integral_sub (integrable_const _) (hmin_int M)]; simp
  have hmono : weightedMean w ys (fun y => min (g y) M) N ≤ weightedMean w ys g N := by
    unfold weightedMean
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw_nn N i)
  rw [hlin, hint] at hN
  linarith

end PrescAnalytics.KNN.AuxWalk

open PrescAnalytics.KNN PrescAnalytics.KNN.AuxWalk

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ i, P.map (S i) = μ)
    (C δ : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : EuclideanSpace ℝ (Fin dy) → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun p => h p.2) μ) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
      Tendsto (fun N => weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N)
        atTop (𝓝 (∫ y, h y ∂(μ.condKernel x))) := by
  apply knn_ae_swap μ S hS_meas C δ h hh_meas
  set hp : EuclideanSpace ℝ (Fin dy) → ℝ := fun y => max (h y) 0 with hp_def
  set hm : EuclideanSpace ℝ (Fin dy) → ℝ := fun y => max (-h y) 0 with hm_def
  have hp_meas : Measurable hp := hh_meas.max measurable_const
  have hm_meas : Measurable hm := hh_meas.neg.max measurable_const
  have hp_nn : ∀ y, 0 ≤ hp y := fun y => le_max_right _ _
  have hm_nn : ∀ y, 0 ≤ hm y := fun y => le_max_right _ _
  have hp_int : Integrable (fun p => hp p.2) μ := hh_int.pos_part
  have hm_int : Integrable (fun p => hm p.2) μ := hh_int.neg_part
  have hcut_meas : ∀ (g : EuclideanSpace ℝ (Fin dy) → ℝ), Measurable g → ∀ M : ℕ,
      Measurable (fun y => (M : ℝ) - min (g y) M) := fun g hg M =>
    measurable_const.sub (hg.min measurable_const)
  have hcut_nn : ∀ (g : EuclideanSpace ℝ (Fin dy) → ℝ) (M : ℕ) y, 0 ≤ (M : ℝ) - min (g y) M :=
    fun g M y => sub_nonneg.2 (min_le_right _ _)
  have hcut_int : ∀ (g : EuclideanSpace ℝ (Fin dy) → ℝ), Measurable g → (∀ y, 0 ≤ g y) → ∀ M : ℕ,
      Integrable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
        (M : ℝ) - min (g p.2) M) μ := by
    intro g hg hg0 M
    refine Integrable.mono' (integrable_const ((M : ℝ)))
      ((hcut_meas g hg M).comp measurable_snd).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hcut_nn g M p.2)]
    have := le_min (hg0 p.2) (Nat.cast_nonneg (α := ℝ) M); linarith
  have U := fun g hg hnn hint =>
    knn_upper_bound μ S hS_meas hS_indep hS_law C δ hC hδ0 hδ1 g hg hnn hint
  have Up := U hp hp_meas hp_nn hp_int
  have Um := U hm hm_meas hm_nn hm_int
  have UpM : ∀ᵐ x ∂(μ.map Prod.fst), ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N in atTop,
      weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
        (fun y => (M : ℝ) - min (hp y) M) N
        ≤ (∫ y, ((M : ℝ) - min (hp y) M) ∂(μ.condKernel x)) + η :=
    ae_all_iff.2 fun M => U _ (hcut_meas hp hp_meas M) (hcut_nn hp M) (hcut_int hp hp_meas hp_nn M)
  have UmM : ∀ᵐ x ∂(μ.map Prod.fst), ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N in atTop,
      weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
        (fun y => (M : ℝ) - min (hm y) M) N
        ≤ (∫ y, ((M : ℝ) - min (hm y) M) ∂(μ.condKernel x)) + η :=
    ae_all_iff.2 fun M => U _ (hcut_meas hm hm_meas M) (hcut_nn hm M) (hcut_int hm hm_meas hm_nn M)
  have hpi : ∀ᵐ x ∂(μ.map Prod.fst), Integrable hp (μ.condKernel x) := hp_int.condKernel_ae
  have hmi : ∀ᵐ x ∂(μ.map Prod.fst), Integrable hm (μ.condKernel x) := hm_int.condKernel_ae
  have hw_nn : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x N i, 0 ≤ knnWeight C δ xs x N i := by
    intro xs x N i
    unfold knnWeight knnWeightK
    split_ifs <;> positivity
  have hw_sum : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x, ∀ᶠ N in atTop,
      ∑ i ∈ Finset.range N, knnWeight C δ xs x N i = 1 := fun xs x => by
    filter_upwards [eventually_ge_atTop 2] with N hN using knn_weight_sum_eq_one C δ hC xs x N hN
  filter_upwards [Up, Um, UpM, UmM, hpi, hmi] with x hxp hxm hxpM hxmM hxpi hxmi
  filter_upwards [hxp, hxm, ae_all_iff.2 hxpM, ae_all_iff.2 hxmM] with ω hp1 hm1 hpM hmM
  have lp := lower_of_upper (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) hp
    (μ.condKernel x) hp_meas hp_nn hxpi (fun N i => hw_nn _ x N i) (hw_sum _ x) hpM
  have lm := lower_of_upper (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) hm
    (μ.condKernel x) hm_meas hm_nn hxmi (fun N i => hw_nn _ x N i) (hw_sum _ x) hmM
  have tp := conv_of_bounds hp1 lp
  have tm := conv_of_bounds hm1 lm
  have hsplit : ∀ y, h y = hp y - hm y := fun y => by
    simp only [hp_def, hm_def]; rcases le_total 0 (h y) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hint : (∫ y, h y ∂(μ.condKernel x)) = (∫ y, hp y ∂(μ.condKernel x)) - ∫ y, hm y ∂(μ.condKernel x) := by
    rw [← integral_sub hxpi hxmi]; congr 1; funext y; exact hsplit y
  rw [hint]
  refine (tp.sub tm).congr fun N => ?_
  simp only [weightedMean, ← Finset.sum_sub_distrib, ← mul_sub, hsplit]
