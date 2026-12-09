-- Prove2me | solution 1 for GlobalTheory.UnipKill.transvMat_mul_transvMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:35.662558+00:00
-- url     : https://prove2.me/submissions/ffa6632c-e9b6-44c8-aee9-833fed205330

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_9e.hex_f5.Thm_GlobalTheory_UnipKill_one_add_smul_vecMulVec_mul
import Theorems.hex_b6.hex_d0.Thm_GlobalTheory_UnipKill_transvMat_eq
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm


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
theorem _root_.solution (ξ ξ' : Fin N → E) (h : herm G ξ' ξ = 0) (α β : E) :
    transvMat G ξ α * transvMat G ξ' β = 1 + (α • rk1 G ξ ξ + β • rk1 G ξ' ξ') := by
  rw [transvMat_eq, transvMat_eq, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
    one_add_smul_vecMulVec_mul, h, zero_smul, smul_zero, smul_zero]
  abel
end GlobalTheory.UnipKill
