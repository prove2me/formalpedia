-- Prove2me | solution 1 for GroundTheory.Automorphic.isMulRightInvariant_map_diagUnipotentMul_withDensity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:44.168255+00:00
-- url     : https://prove2.me/submissions/2050c299-6c3d-4a40-8d0d-dd0911770ca2

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_33.hex_25.Thm_GroundTheory_Automorphic_iwasawaDelta_diagPos_ne_zero
import Theorems.hex_7b.hex_5d.Thm_GroundTheory_Automorphic_map_mul_right_withDensity_iwasawaDelta
import Theorems.hex_c7.hex_f8.Thm_GroundTheory_Automorphic_measurable_diagUnipotentMul
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_01.hex_fa.Thm_GroundTheory_Automorphic_continuous_diagConj
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_10.hex_be.Thm_GroundTheory_Automorphic_map_diagConj_haar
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
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure] :
    (map diagUnipotentMul ((μA.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)).prod
      μN)).IsMulRightInvariant := by
  constructor
  intro b
  obtain ⟨⟨a', u'⟩, rfl⟩ := diagUnipotentHomeomorph.surjective b
  set ρ := μA.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)
  let φ : upperUnipotentSubgroup n 𝕜 → upperUnipotentSubgroup n 𝕜 := fun u => diagConj a'⁻¹ u * u'
  have hφ : Measurable φ := ((continuous_diagConj _).mul continuous_const).measurable
  have e : (fun x => x * diagUnipotentHomeomorph (a', u')) ∘ diagUnipotentMul =
      diagUnipotentMul ∘ Prod.map (· * a') φ := by
    funext p
    apply Subtype.ext
    simp only [Function.comp_apply, diagUnipotentHomeomorph_apply, Subgroup.coe_mul,
      coe_diagUnipotentMul, coe_diagConj, Subgroup.coe_inv, Prod.map_fst, Prod.map_snd, φ]
    group
  have hφμ : map φ μN = ((iwasawaDelta ((a'⁻¹ : diagPosSubgroup n 𝕜) : GL n 𝕜) : ℝ≥0∞))⁻¹ • μN := by
    have e2 : φ = (· * u') ∘ diagConj a'⁻¹ := rfl
    rw [e2, ← map_map (measurable_mul_const u') (continuous_diagConj _).measurable,
      map_diagConj_haar, Measure.map_smul, map_mul_right_eq_self]
  have hδ0 : (iwasawaDelta ((a'⁻¹ : diagPosSubgroup n 𝕜) : GL n 𝕜) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (iwasawaDelta_diagPos_ne_zero _)
  have hδt : (iwasawaDelta ((a'⁻¹ : diagPosSubgroup n 𝕜) : GL n 𝕜) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.coe_ne_top
  rw [map_map (measurable_mul_const _) measurable_diagUnipotentMul, e,
    ← map_map measurable_diagUnipotentMul ((measurable_mul_const a').prodMap hφ),
    ← map_prod_map _ _ (measurable_mul_const a') hφ, map_mul_right_withDensity_iwasawaDelta, hφμ,
    prod_smul_left, prod_smul_right, smul_smul, ENNReal.mul_inv_cancel hδ0 hδt, one_smul]
end GroundTheory.Automorphic
