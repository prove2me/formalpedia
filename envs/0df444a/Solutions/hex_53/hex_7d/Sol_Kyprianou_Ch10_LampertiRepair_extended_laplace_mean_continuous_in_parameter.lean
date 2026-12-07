-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.extended_laplace_mean_continuous_in_parameter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:05:13.327776+00:00
-- url     : https://prove2.me/submissions/6d5d90b1-6a5d-404e-9b02-6d8eaaf2ab3f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) :
    let F (q : Time) := ∫ w, (expNegMass q (Z w)).toReal ∂P
    Continuous F ∧ Antitone F ∧ ∀ q : Time, F q ∈ Icc (0 : ℝ) 1 := by
  let G (q : Time) (w : Ω) : ℝ := (expNegMass q (Z w)).toReal
  let F (q : Time) := ∫ w, G q w ∂P
  have hG (q : Time) : Measurable (G q) := by
    change Measurable (fun w => (expNegMass q (Z w)).toReal)
    unfold expNegMass
    exact (Measurable.ite (hz (measurableSet_singleton (⊤ : Mass))) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (hz.ennreal_toReal.const_mul (q : ℝ)).neg))).ennreal_toReal
  have hg (q : Time) (w : Ω) : G q w = if Z w = ⊤ then 0 else
      Real.exp (-((q : ℝ)*(Z w).toReal)) := by
    by_cases h : Z w = ⊤
    · simp [G,expNegMass,h]
    · simp [G,expNegMass,h,Real.exp_nonneg]
  have hPos (q : Time) (w : Ω) : 0 ≤ G q w := ENNReal.toReal_nonneg
  have hLe (q : Time) (w : Ω) : G q w ≤ 1 := by
    rw [hg]
    split_ifs
    · exact zero_le_one
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
  have hInt (q : Time) : Integrable (G q) P := by
    exact Integrable.of_bound (hG q).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hPos q w)]; exact hLe q w)
  change Continuous F ∧ Antitone F ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro q
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    · exact Eventually.of_forall fun q => (hG q).aestronglyMeasurable
    · exact Eventually.of_forall fun q => Eventually.of_forall fun w =>
        by rw [Real.norm_of_nonneg (hPos q w)]; exact hLe q w
    · exact integrable_const _
    · apply Eventually.of_forall
      intro w
      have H : Continuous (fun q : Time => G q w) := by
        by_cases hw : Z w = ⊤
        · simp only [hg,hw,if_true]
          exact continuous_const
        · simp only [hg,hw,if_false]
          fun_prop
      exact H.continuousAt
  · intro a b hab
    apply integral_mono (hInt b) (hInt a)
    intro w
    rw [hg,hg]
    split_ifs
    · rfl
    · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr hab) ENNReal.toReal_nonneg))
  · intro q
    refine ⟨integral_nonneg (hPos q),?_⟩
    have H := integral_mono (hInt q) (integrable_const (1:ℝ)) (hLe q)
    simpa [F] using H
