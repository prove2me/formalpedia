-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.lc_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:47.702692+00:00
-- url     : https://prove2.me/submissions/459b3685-7c7e-42ea-a363-951d5b2b70a0

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_2e.hex_18.Thm_GroundTheory_Automorphic_GodementSection_val_symm_snd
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
theorem _root_.solution (v : Pl) (p : (InfiniteAdeleRing ℚ)ˣ × Afˣ) :
    lc v ((IdeleGroup.prodEquiv ℚ).symm p) = lf v p.2 := by
  apply Units.ext
  change (((IdeleGroup.prodEquiv ℚ).symm p : Jd) : 𝔸[ℚ]).2 v = _
  rw [GroundTheory.Automorphic.GodementSection.val_symm_snd]
  rfl
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
