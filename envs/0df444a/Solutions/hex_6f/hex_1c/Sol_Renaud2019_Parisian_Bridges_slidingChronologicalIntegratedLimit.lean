-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingChronologicalIntegratedLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:28.298543+00:00
-- url     : https://prove2.me/submissions/4e22a31c-7eba-483f-8d7b-c9af15fbf002

import Theorems.hex_3c.hex_53.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalMaskedLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section

open scoped Classical in
theorem solution (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d B R : ℝ → ℝ) (hmX : Measurable X) (hmD : Measurable D)
    (hmR : Measurable R) (hd : Continuous d) (hB : Continuous B)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M) (hBb : ∀ y, ‖B y‖ ≤ 1)
    (x T : ℝ) (hT : 0 < T)
    (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → b ∈ S → a ∈ S) (hmS : MeasurableSet S)
    (hSL : MeasurableSet {t : ℝ | ∀ s<t, s ∈ S})
    (hX : ∀ t ∈ Ioc (0:ℝ) T, ContinuousWithinAt X (Ici t) t)
    (hDl : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[>] t) (𝓝 (R t)))
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ t, (∫ v in Ioo (0:ℝ) 1, ∫ u in Ioo (0:ℝ) 1,
      let s := t-v*h n
      if s ∈ Ioo (0:ℝ) T ∧ s ∈ S then B s*d (x + X (t+(1-v)*h n) -
        ((1-u)*D s+u*D (t+(1-v)*h n))) else 0) ∂μ) atTop
      (𝓝 (∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*D t+u*R t))) else 0) ∂μ)) := by
  classical
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
  have hV : V univ = 1 := by simp [V,Measure.restrict_apply,Real.volume_Ioo]
  letI : IsFiniteMeasure V := ⟨by rw [hV]; exact ENNReal.one_lt_top⟩
  let C (n : ℕ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
    let t := z.1
    let v := z.2.1
    let u := z.2.2
    let s := t-v*h n
    if s ∈ Ioo (0:ℝ) T ∧ s ∈ S then B s*d (x + X (t+(1-v)*h n) -
      ((1-u)*D s+u*D (t+(1-v)*h n))) else 0
  let C₀ (z : ℝ × (ℝ × ℝ)) : ℝ :=
    let t := z.1
    let u := z.2.2
    if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
      B t*d (x+X t-((1-u)*D t+u*R t)) else 0
  have hmC (n : ℕ) : Measurable (C n) := by
    let s (z : ℝ × (ℝ × ℝ)) := z.1-z.2.1*h n
    let a (z : ℝ × (ℝ × ℝ)) := z.1+(1-z.2.1)*h n
    have hs : Measurable s := measurable_fst.sub ((measurable_fst.comp measurable_snd).mul_const _)
    have ha : Measurable a := measurable_fst.add ((measurable_const.sub (measurable_fst.comp measurable_snd)).mul_const _)
    have hU : Measurable (fun z : ℝ × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
    exact Measurable.ite ((hs measurableSet_Ioo).inter (hs hmS))
      ((hB.measurable.comp hs).mul (hd.measurable.comp
        ((measurable_const.add (hmX.comp ha)).sub
          (((measurable_const.sub hU).mul (hmD.comp hs)).add (hU.mul (hmD.comp ha))))))
      measurable_const
  have hmC₀ : Measurable C₀ := by
    have hU : Measurable (fun z : ℝ × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
    exact Measurable.ite ((measurable_fst measurableSet_Ioc).inter (measurable_fst hSL))
      ((hB.measurable.comp measurable_fst).mul (hd.measurable.comp
        ((measurable_const.add (hmX.comp measurable_fst)).sub
          (((measurable_const.sub hU).mul (hmD.comp measurable_fst)).add (hU.mul (hmR.comp measurable_fst))))))
      measurable_const
  have hcb (y z : ℝ) : ‖B y*d z‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hBb y) (norm_nonneg _)).trans (by simpa using hdb z)
  have hb (n : ℕ) (z : ℝ × (ℝ × ℝ)) : ‖C n z‖ ≤ M := by
    dsimp [C]
    split
    · exact hcb _ _
    · simpa only [Real.norm_eq_abs,abs_zero] using hM
  have hb₀ (z : ℝ × (ℝ × ℝ)) : ‖C₀ z‖ ≤ M := by
    dsimp [C₀]
    split
    · exact hcb _ _
    · simpa only [Real.norm_eq_abs,abs_zero] using hM
  let μ' := μ.prod (V.prod V)
  have hC_lim : ∀ᵐ z ∂μ', Tendsto (fun n => C n z) atTop (𝓝 (C₀ z)) := by
    apply (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := V.prod V) ?_).2
    · apply Eventually.of_forall
      intro t
      apply (Measure.ae_prod_iff_ae_ae (μ := V) (ν := V) ?_).2
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
        exact Eventually.of_forall fun u => Renaud2019.Parisian.Bridges.slidingChronologicalMaskedLimit
          h hh hlim X D d B hd x t v u T (R t) hT hv (· ∈ S) hS hB.continuousAt
          (hX t) (hDl t) (hDr t)
      · exact measurableSet_tendsto_fun (fun n => (hmC n).comp (measurable_const.prodMk measurable_id))
          ((hmC₀).comp (measurable_const.prodMk measurable_id))
    · exact measurableSet_tendsto_fun hmC hmC₀
  have iC (n : ℕ) : Integrable (C n) μ' :=
    (integrable_const M).mono ((hmC n).aestronglyMeasurable) (Eventually.of_forall (fun z => (hb n z).trans (le_abs_self M)))
  have iC₀ : Integrable C₀ μ' :=
    (integrable_const M).mono hmC₀.aestronglyMeasurable (Eventually.of_forall (fun z => (hb₀ z).trans (le_abs_self M)))
  have H := tendsto_integral_of_dominated_convergence (μ := μ') (F := C) (f := C₀)
    (fun _ => M) (fun n => (hmC n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) hC_lim
  have HC (n : ℕ) : (∫ z, C n z ∂μ') = ∫ t, (∫ v, ∫ u, C n (t,v,u) ∂V ∂V) ∂μ := by
    rw [integral_prod (C n) (iC n)]
    apply integral_congr_ae
    filter_upwards [(iC n).prod_right_ae] with t ht
    exact integral_prod _ ht
  have HC₀ : (∫ z, C₀ z ∂μ') = ∫ t, (∫ v, ∫ u, C₀ (t,v,u) ∂V ∂V) ∂μ := by
    rw [integral_prod C₀ iC₀]
    apply integral_congr_ae
    filter_upwards [iC₀.prod_right_ae] with t ht
    exact integral_prod _ ht
  simp_rw [HC,HC₀] at H
  have hl (t : ℝ) : (∫ v, ∫ u, C₀ (t,v,u) ∂V ∂V) =
      (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
         B t*(∫ u, d (x+X t-((1-u)*D t+u*R t)) ∂V) else 0) := by
    by_cases ht : t ∈ Ioc (0:ℝ) T ∧ ∀ s<t, s ∈ S
    · simp only [C₀,if_pos ht,integral_const_mul,integral_const,measureReal_def,hV,
        ENNReal.toReal_one,one_smul]
    · simp only [C₀,if_neg ht,integral_zero]
  simp_rw [hl] at H
  exact H
