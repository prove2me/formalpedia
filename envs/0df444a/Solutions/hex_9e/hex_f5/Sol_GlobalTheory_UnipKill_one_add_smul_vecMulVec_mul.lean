-- Prove2me | solution 1 for GlobalTheory.UnipKill.one_add_smul_vecMulVec_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:37:54.217806+00:00
-- url     : https://prove2.me/submissions/f1818a86-e1d2-4c94-a5ee-1a52fcd26815

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_a0.hex_ec.Thm_GlobalTheory_UnipKill_herm_smul_left
import Theorems.hex_f7.hex_4a.Thm_GlobalTheory_UnipKill_one_add_smul_vecMulVec_mulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_e4.hex_20.Thm_GlobalTheory_SelfCube_herm_smul_left
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_UnRep_ReflStep_herm_smul_left
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left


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
namespace GlobalTheory.UnipKill
theorem _root_.solution (G : Matrix (Fin N) (Fin N) E) (u v u' v' : Fin N → E) :
    rk1 G u v * rk1 G u' v' = herm G u' v • rk1 G u v' := by
  rw [Matrix.ext_iff_mulVec]; intro x
  rw [← Matrix.mulVec_mulVec, one_add_smul_vecMulVec_mulVec, one_add_smul_vecMulVec_mulVec, herm_smul_left, Matrix.smul_mulVec,
    one_add_smul_vecMulVec_mulVec, smul_smul, mul_comm]
end GlobalTheory.UnipKill
