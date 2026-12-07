-- Prove2me | solution 1 for GlobalTheory.DelEps.GaussBridge.term_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:32.772702+00:00
-- url     : https://prove2.me/submissions/7e2669cc-a27a-4a9d-9f81-fe357589c924

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_19.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTateEpsTateEpsAndNeZero
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_21.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorsAtOneHalf
import Theorems.hex_d3.hex_fa.Thm_GlobalTheory_DelEps_GaussBridge_inv_mul_mem_of_sub_mem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ec.hex_53.Thm_GroundTheory_LocalField_quasiCharConductor_pos
import Theorems.hex_ee.hex_42.Thm_GroundTheory_LocalField_unitFiltrationUnits_quasiCharConductor_le_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelEps GlobalTheory.DelEps.GaussBridge
open GroundTheory.LocalField (valBall unitFiltrationUnits addCharConductor quasiCharConductor
  IsUnramifiedChar unifUnit unitsModRep unitsModFiltration unitsModCoset gaussSum)
local notation "ordF" => GroundTheory.LocalField.ord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {χ : Fˣ →* ℂˣ} {ψ : AddChar F Circle}
namespace GlobalTheory.DelEps.GaussBridge
theorem _root_.solution (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (hχ : Continuous χ) (hr : ¬ IsUnramifiedChar χ)
    {y z : Fˣ} (hy : ordF (y : F) = addCharConductor ψ - quasiCharConductor χ)
    (h : (z : F) - y ∈ valBall F (addCharConductor ψ)) :
    ((χ z : ℂˣ) : ℂ)⁻¹ * (ψ (z : F) : ℂ) = ((χ y : ℂˣ) : ℂ)⁻¹ * (ψ (y : F) : ℂ) := by
  have ha := GroundTheory.LocalField.quasiCharConductor_pos hχ hr
  have hw := inv_mul_mem_of_sub_mem ha hy (by rwa [sub_add_cancel])
  have hk : χ (y⁻¹ * z) = 1 := GroundTheory.LocalField.unitFiltrationUnits_quasiCharConductor_le_ker hχ hw
  have hχz : χ y * χ (y⁻¹ * z) = χ z := by rw [← map_mul, mul_inv_cancel_left]
  rw [hk, mul_one] at hχz
  have hψz : ψ (z : F) = ψ (y : F) := by
    rw [show (z : F) = y + ((z : F) - y) by ring, AddChar.map_add_eq_mul,
      GroundTheory.LocalField.isTrivialOn_addCharConductor hψ hψ1 _ h, mul_one]
  rw [← hχz, hψz]
end GlobalTheory.DelEps.GaussBridge
