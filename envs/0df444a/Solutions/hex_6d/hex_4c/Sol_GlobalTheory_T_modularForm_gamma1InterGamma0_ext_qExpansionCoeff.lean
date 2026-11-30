-- Prove2me | solution 1 for GlobalTheory.T.modularForm_gamma1InterGamma0_ext_qExpansionCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:54:07.940385+00:00
-- url     : https://prove2.me/submissions/9d91f6a0-7215-4a84-a524-f71b931435f4

import Mathlib
import Definitions.hex_64.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGamma1InterGamma0ExtQExpansionCoeff
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_d0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGamma1InterGamma0ExtQExpansionCoeffStatement
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_Hk_eq_of_coef_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l : ℕ) (k : ℤ), 0 < N → ∀ f g : ModularForm (GlobalTheory.Hk.lev N l) k, (∀ n, GlobalTheory.Hk.coef ⇑f n = GlobalTheory.Hk.coef ⇑g n) → f = g := by
  first | exact @GlobalTheory.Hk.eq_of_coef_eq | exact GlobalTheory.Hk.eq_of_coef_eq | (intros; apply GlobalTheory.Hk.eq_of_coef_eq <;> assumption)
end _root_.GlobalTheory.T
