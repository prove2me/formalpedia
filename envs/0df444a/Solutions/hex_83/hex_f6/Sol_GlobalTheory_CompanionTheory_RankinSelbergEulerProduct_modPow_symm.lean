-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.modPow_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:48:25.292972+00:00
-- url     : https://prove2.me/submissions/043560cb-ba1f-4a92-bcb8-c833079ff74a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_b2.hex_c8.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_finMod_cpow
import Theorems.hex_b8.hex_4a.Thm_GroundTheory_Automorphic_GodementSection_modPow_eq
import Theorems.hex_43.hex_48.Thm_GroundTheory_Automorphic_GodementSection_toFinite_symm
import Theorems.hex_4d.hex_f3.Thm_GroundTheory_Automorphic_GodementSection_toInfinite_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
theorem _root_.solution (a : (InfiniteAdeleRing ℚ)ˣ) (b : Afˣ) (z : ℂ) :
    modPow ((IdeleGroup.prodEquiv ℚ).symm (a, b)) z =
      ((GodementSection.infMod a : ℝ) : ℂ) ^ z * ∏ᶠ v : Pl, mp (lf v b) z := by
  rw [GroundTheory.Automorphic.GodementSection.modPow_eq, GroundTheory.Automorphic.GodementSection.toInfinite_symm,
    GroundTheory.Automorphic.GodementSection.toFinite_symm, finMod_cpow]
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
