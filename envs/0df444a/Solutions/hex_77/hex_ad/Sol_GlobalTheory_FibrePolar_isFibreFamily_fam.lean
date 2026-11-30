-- Prove2me | solution 1 for GlobalTheory.FibrePolar.isFibreFamily_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:41:26.652762+00:00
-- url     : https://prove2.me/submissions/f7e4ae14-d485-4b86-8318-8b5e177f80dd

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
import Theorems.hex_16.hex_e8.Thm_GlobalTheory_FibrePolar_continuous_qf
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_5d.hex_90.Thm_GlobalTheory_FibrePolar_continuous_glue
import Theorems.hex_c1.hex_62.Thm_GlobalTheory_FibrePolar_measurePreserving_glue
import Theorems.hex_83.hex_67.Thm_GlobalTheory_FibrePolar_norm_le_glue
import Theorems.hex_5c.hex_62.Thm_GlobalTheory_FibrePolar_qf_glue
import Theorems.hex_df.hex_29.Thm_GlobalTheory_FibrePolar_continuous_pt
import Theorems.hex_f0.hex_77.Thm_GlobalTheory_CompactDualQuot_card_eq
import Theorems.hex_99.hex_cb.Thm_GlobalTheory_CompactDualQuot_sg_eq
import Theorems.hex_09.hex_46.Thm_GlobalTheory_lintegral_complex_eq_lintegral_sqrt_mul_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FibrePolar.glue_none
attribute [local simp] GlobalTheory.FibrePolar.glue_some

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibrePolar
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.FibrePolar
theorem _root_.solution {e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)} (he : SignCompat e) :
    IsFibreFamily (dx P Q) (qf : Sp P Q → ℝ) id {y | y (e none) ≠ 0} (volume : Measure ℝ)
      Set.univ (fam e) := by
  have hO : IsOpen {y : Sp P Q | y (e none) ≠ 0} :=
    isOpen_ne_fun (continuous_apply _) continuous_const
  set O := {y : Sp P Q | y (e none) ≠ 0} with hOdef
  have hk : ((2 : ℝ≥0∞) ^ (P' + Q')) ≠ ⊤ := by simp
  have hpt := continuous_pt e
  have hpt' : ∀ t, Continuous fun p => pt e (t, p) := fun t => hpt.comp (by fun_prop)
  have hε := sg_eq (e none)
  refine ⟨fun t => ?_, fun φ hφ => ?_, fun φ hφ hs ht => ?_⟩
  · have hS : MeasurableSet (qf ⁻¹' {id t} ∩ O)ᶜ :=
      ((continuous_qf.measurable (measurableSet_singleton t)).inter hO.measurableSet).compl
    rw [fam, Measure.smul_apply, Measure.restrict_apply hS,
      Measure.map_apply (hpt' t).measurable (hS.inter hO.measurableSet)]
    have : (fun p => pt e (t, p)) ⁻¹' ((qf ⁻¹' {id t} ∩ O)ᶜ ∩ O) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => hp.1 ⟨?_, hp.2⟩
      have h : 0 < sg (e none) * (t - qf p.2) := by
        by_contra h
        exact hp.2 (by simp [pt, Real.sqrt_eq_zero_of_nonpos (not_lt.1 h)])
      have hn : Complex.normSq ((Real.sqrt (sg (e none) * (t - qf p.2)) : ℂ) *
          Complex.exp ((p.1 : ℂ) * Complex.I)) = sg (e none) * (t - qf p.2) := by
        rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h.le, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]; simp
      change qf (glue e _) = t
      rw [qf_glue he, hn]
      rcases hε with h1 | h1 <;> rw [h1] <;> ring
    rw [this, measure_empty, smul_zero]
  · have hG : Measurable (O.indicator φ) := hφ.indicator hO.measurableSet
    have hJ := hG.comp hpt.measurable
    have e1 : ∀ t, ∫⁻ v, φ v ∂(fam e t) = (2 : ℝ≥0∞) ^ (P' + Q') *
        ∫⁻ y, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, O.indicator φ (pt e (t, θ, y)) := fun t => by
      rw [fam, lintegral_smul_measure, ← lintegral_indicator hO.measurableSet,
        lintegral_map hG (hpt' t).measurable, base,
        lintegral_prod_symm' (fun p => O.indicator φ (pt e (t, p)))
          (hG.comp (hpt' t).measurable), smul_eq_mul]
    simp only [e1]
    rw [lintegral_const_mul' _ _ hk, ← lintegral_indicator hO.measurableSet, dx,
      lintegral_smul_measure, smul_eq_mul, card_eq e, pow_succ, mul_assoc]
    congr 1
    rw [← (measurePreserving_glue e).lintegral_comp hG,
      lintegral_prod_symm' (fun a => O.indicator φ (glue e a))
        (hG.comp (continuous_glue e).measurable), ← lintegral_const_mul' _ _ (by simp)]
    symm
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y => Eq.symm ?_
      rw [lintegral_complex_eq_lintegral_sqrt_mul_exp (sg (e none)) (qf y) hε
        (fun z => O.indicator φ (glue e (z, y)))
        (hG.comp ((continuous_glue e).measurable.comp measurable_prodMk_right))
        (Set.indicator_of_notMem (by simp [hOdef]) _), ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_congr fun t => ?_
      rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      rfl
    · refine Measurable.aemeasurable ?_
      refine Measurable.lintegral_prod_right' (f := fun a : (ℝ × Sp P' Q') × ℝ =>
        O.indicator φ (pt e (a.1.1, a.2, a.1.2))) ?_
      exact hJ.comp (by fun_prop)
  · obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hs
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
    let b : ℝ × Sp P' Q' → ℝ := (Set.univ ×ˢ Metric.closedBall 0 R).indicator fun _ => C
    have hb : Integrable b (base P' Q') := by
      refine (integrable_indicator_iff
        (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet)).2
        (integrableOn_const ?_ (by simp))
      rw [base, Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne
    have hle : ∀ t p, ‖φ (pt e (t, p))‖ ≤ b p := fun t p => by
      by_cases h : p ∈ (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : Sp P' Q') R
      · simp only [b, Set.indicator_of_mem h]; exact hC _
      · simp only [b, Set.indicator_of_notMem h]
        rw [image_eq_zero_of_notMem_tsupport (f := φ), norm_zero]
        intro h1
        exact h ⟨trivial, mem_closedBall_zero_iff.2 ((norm_le_glue e (_, p.2)).trans
          (mem_closedBall_zero_iff.1 (hR h1)))⟩
    have hm : ∀ t, AEStronglyMeasurable (fun p => φ (pt e (t, p))) (base P' Q') := fun t =>
      (hφ.comp (hpt' t)).aestronglyMeasurable
    constructor
    · intro t _
      refine Integrable.smul_measure (Integrable.restrict ?_) hk
      rw [integrable_map_measure hφ.aestronglyMeasurable (hpt' t).aemeasurable]
      exact hb.mono' (hm t) (ae_of_all _ (hle t))
    · have e2 : ∀ t, ∫ x, φ x ∂(fam e t) =
          ((2 : ℝ≥0∞) ^ (P' + Q')).toReal * ∫ p, φ (pt e (t, p)) ∂(base P' Q') := fun t => by
        rw [fam, integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (ht h)),
          integral_map (hpt' t).aemeasurable hφ.aestronglyMeasurable, smul_eq_mul]
      simp only [e2]
      exact (continuous_const.mul (continuous_of_dominated hm (fun t => ae_of_all _ (hle t)) hb
        (ae_of_all _ fun p => hφ.comp (hpt.comp (by fun_prop))))).continuousOn
end GlobalTheory.FibrePolar
