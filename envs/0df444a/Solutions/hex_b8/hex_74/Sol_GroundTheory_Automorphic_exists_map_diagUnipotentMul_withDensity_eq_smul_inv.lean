-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_map_diagUnipotentMul_withDensity_eq_smul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:35.62636+00:00
-- url     : https://prove2.me/submissions/bfda43d6-fcab-4755-9017-8fc45d573d97

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_0f.hex_83.Thm_GroundTheory_Automorphic_measurable_iwasawaDelta_diagPos
import Theorems.hex_33.hex_25.Thm_GroundTheory_Automorphic_iwasawaDelta_diagPos_ne_zero
import Theorems.hex_c7.hex_f8.Thm_GroundTheory_Automorphic_measurable_diagUnipotentMul
import Theorems.hex_57.hex_f8.Thm_GroundTheory_Automorphic_isMulRightInvariant_map_diagUnipotentMul_withDensity
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution
    (μA : Measure (diagPosSubgroup n 𝕜)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure]
    (μB : Measure (upperPosSubgroup n 𝕜)) [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ map diagUnipotentMul ((μA.withDensity fun a =>
      (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)).prod μN) = c • μB.inv := by
  set ρ := μA.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) with hρ
  set lam := map diagUnipotentMul (ρ.prod μN) with hlam
  haveI : lam.IsMulRightInvariant := isMulRightInvariant_map_diagUnipotentMul_withDensity μA μN
  haveI : IsFiniteMeasureOnCompacts lam := IsFiniteMeasureOnCompacts.map (ρ.prod μN)
    diagUnipotentHomeomorph
  have h := isMulLeftInvariant_eq_smul lam.inv μB
  set c := haarScalarFactor lam.inv μB
  have key : lam = c • μB.inv := by
    rw [← Measure.inv_inv lam, h, Measure.inv_def (c • μB), Measure.map_smul, ← Measure.inv_def]
  refine ⟨c, ?_, key⟩
  intro h0
  rw [h0, zero_smul] at key
  have hu := congrArg (fun ν : Measure (upperPosSubgroup n 𝕜) => ν univ) key
  simp only [lam, map_apply measurable_diagUnipotentMul MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, prod_prod, Measure.coe_zero, Pi.zero_apply, mul_eq_zero] at hu
  rcases hu with hu | hu
  · rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_eq_zero_iff measurable_iwasawaDelta_diagPos] at hu
    have : μA {a | (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) ≠ 0} = 0 := ae_iff.1 hu
    have e : {a : diagPosSubgroup n 𝕜 | (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) ≠ 0} = univ :=
      eq_univ_of_forall fun a => ENNReal.coe_ne_zero.2 (iwasawaDelta_diagPos_ne_zero a)
    rw [e] at this
    exact IsOpenPosMeasure.open_pos (μ := μA) univ isOpen_univ univ_nonempty this
  · exact IsOpenPosMeasure.open_pos (μ := μN) univ isOpen_univ univ_nonempty hu
end GroundTheory.Automorphic
