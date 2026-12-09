-- Prove2me | solution 1 for GlobalTheory.UnipKill.transvMat_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:38:07.227698+00:00
-- url     : https://prove2.me/submissions/92ba255f-db3e-4cdb-83ff-075cc9f5a22f

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_b6.hex_d0.Thm_GlobalTheory_UnipKill_transvMat_eq
import Theorems.hex_63.hex_b9.Thm_GlobalTheory_UnipKill_transvMat_mul_transvMat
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
theorem _root_.solution (ξ : Fin N → E) (h : herm G ξ ξ = 0) (α β : E) :
    transvMat G ξ α * transvMat G ξ β = transvMat G ξ (α + β) := by
  rw [transvMat_mul_transvMat G ξ ξ h, transvMat_eq, add_smul]
end GlobalTheory.UnipKill
