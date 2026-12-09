-- Prove2me | solution 1 for GlobalTheory.UnipKill.herm_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:28.795192+00:00
-- url     : https://prove2.me/submissions/00a2bce0-d96a-4d73-8f02-cbc0e7a86079

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_c3.hex_00.Thm_GlobalTheory_UnipKill_herm_add_left
import Theorems.hex_b0.hex_8f.Thm_GlobalTheory_UnipKill_herm_neg_left
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_SelfCube_herm_add_left
import Theorems.hex_88.hex_27.Thm_GlobalTheory_SplitGenus_herm_add_left
import Theorems.hex_3f.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_add_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (G : Matrix (Fin N) (Fin N) E)
namespace GlobalTheory.UnipKill
theorem _root_.solution (x x' y : Fin N → E) : herm G (x - x') y = herm G x y - herm G x' y := by
  rw [sub_eq_add_neg, herm_add_left, herm_neg_left, sub_eq_add_neg]
end GlobalTheory.UnipKill
