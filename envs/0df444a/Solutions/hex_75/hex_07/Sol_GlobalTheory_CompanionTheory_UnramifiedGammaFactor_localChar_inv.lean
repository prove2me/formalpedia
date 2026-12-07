-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramifiedGammaFactor.localChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:08:50.893698+00:00
-- url     : https://prove2.me/submissions/8b326d6c-3a0a-4ff5-a787-ec9bf195ac48

import Mathlib
import Definitions.hex_1c.hex_f8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_AdmInv
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_1c.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_Pack
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramifiedGammaFactor
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.UnramifiedGammaFactor
theorem _root_.solution (c : HeckeCharacter K) (v : PlK K) : localChar c⁻¹ v = (localChar c v)⁻¹ := by
  ext a
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, GodementSection.coe_localChar, GodementSection.coe_localChar]
  rfl
end GlobalTheory.CompanionTheory.UnramifiedGammaFactor
