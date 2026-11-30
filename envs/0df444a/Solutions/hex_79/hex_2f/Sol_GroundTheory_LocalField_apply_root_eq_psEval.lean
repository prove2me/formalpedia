-- Prove2me | solution 1 for GroundTheory.LocalField.apply_root_eq_psEval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:54.460884+00:00
-- url     : https://prove2.me/submissions/5ce5bccb-ecae-45f5-a2ea-bb230a322ad2

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ef.hex_f8.Thm_GroundTheory_LocalField_FormalGroup_lubinTateGalPointMap_val
import Theorems.hex_d6.hex_5a.Thm_GroundTheory_LocalField_FormalGroup_lubinTatePointEquiv_mem_torsion_iff
import Theorems.hex_24.hex_cf.Thm_GroundTheory_LocalField_FormalGroup_lubinTatePointEquiv_val
import Theorems.hex_72.hex_53.Thm_GroundTheory_LocalField_FormalGroup_lubinTate_smul_val
import Theorems.hex_0b.hex_9f.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion_ltPoly_iff
import Theorems.hex_f5.hex_8e.Thm_GroundTheory_LocalField_FormalGroup_valuation_lt_one_of_aeval_ltPolyIter_eq_zero
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup IntermediateField
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
include hπ hf
namespace GroundTheory.LocalField
theorem _root_.solution (m : ℕ) (w : 𝒪[K]ˣ) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ x ∈ lubinTateTorsion Ω (hπ := hπ) hf (m + 1),
      lubinTateGalPointMap (hπ := hπ) hf σ x = ((w⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) • x) {l : Ω}
    (hl : Polynomial.aeval l ((ltEisenstein π m).map (algebraMap 𝒪[K] K)) = 0) :
    σ l = psEval (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π)
      ((w⁻¹ : 𝒪[K]ˣ) : 𝒪[K])).toPowerSeries fun _ => l := by
  have hl' : Polynomial.aeval l ((ltPolyIter π (m + 1)).map (algebraMap 𝒪[K] K)) = 0 := by
    rw [ltPolyIter_succ_eq_mul, Polynomial.map_mul, map_mul, hl, mul_zero]
  let lpt : IdealPoint Ω (lubinTateFormalGroup hπ (isLubinTateSeries_ltPoly π)) :=
    IdealPoint.mk l (valuation_lt_one_of_aeval_ltPolyIter_eq_zero hπ (m + 1) hl')
  have hlt : lpt ∈ lubinTateTorsion Ω (isLubinTateSeries_ltPoly π) (m + 1) :=
    (mem_lubinTateTorsion_ltPoly_iff (m + 1) lpt).mpr hl'
  have he := (lubinTatePointEquiv_mem_torsion_iff hf (isLubinTateSeries_ltPoly π) (m + 1) lpt).mpr hlt
  have h1 := hσ _ he
  have hcomm : lubinTateGalPointMap hf σ (lubinTatePointEquiv hf (isLubinTateSeries_ltPoly π) lpt) =
      lubinTatePointEquiv hf (isLubinTateSeries_ltPoly π)
        (lubinTateGalPointMap (isLubinTateSeries_ltPoly π) σ lpt) := by
    apply IdealPoint.ext
    rw [lubinTateGalPointMap_val, lubinTatePointEquiv_val, lubinTatePointEquiv_val,
      lubinTateGalPointMap_val, algEquiv_psEval σ _ _ fun _ => lpt.valuation_lt_one]
  have h2 := (lubinTatePointEquiv hf (isLubinTateSeries_ltPoly π)).injective
    (hcomm.symm.trans (h1.trans (map_smul _ _ _).symm))
  have h3 := congrArg IdealPoint.val h2
  rwa [lubinTateGalPointMap_val, lubinTate_smul_val] at h3
end GroundTheory.LocalField
