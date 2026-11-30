-- Prove2me | solution 1 for GlobalTheory.Sieg.sg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:23:24.378758+00:00
-- url     : https://prove2.me/submissions/70048df2-4cc4-498e-b2a6-2fa5175b209a

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_9a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularSSmulStatement
import Definitions.hex_6b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmulStatement
import Definitions.hex_57.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2ActionStatement
import Definitions.hex_a1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularLawOfSAndTStatement
import Definitions.hex_df.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformation
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_T_admissible_of_sl2_action
import Theorems.hex_7f.hex_d1.Thm_GlobalTheory_T_modular_law_of_s_and_t
import Theorems.hex_7c.hex_b9.Thm_GlobalTheory_T_smoothedSiegelUnit_modularGroupT_smul
import Theorems.hex_0e.hex_00.Thm_GlobalTheory_T_smoothedSiegelUnit_modularS_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg
namespace GlobalTheory.Sieg
theorem _root_.solution (c : ℕ) (x : Fin 2 → ℚ) (γ : SL(2, ℤ)) (τ : ℍ) (hx : admitted c x) :
    sg c x (γ • τ) = sg c (act x γ) τ :=
  GlobalTheory.T.modular_law_of_s_and_t (admitted c) (sg c) (fun x γ h => GlobalTheory.T.admissible_of_sl2_action c x γ h)
    (fun x τ h => GlobalTheory.T.smoothedSiegelUnit_modularS_smul c x τ h) (fun x τ _ => GlobalTheory.T.smoothedSiegelUnit_modularGroupT_smul c x τ) γ x τ hx
end GlobalTheory.Sieg
