-- Prove2me | solution 2 for GlobalTheory.LeviCut.GridProof.commute_proj_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:41.389076+00:00
-- url     : https://prove2.me/submissions/b79c1a1f-ca0a-4ed7-a822-ebde0323cfff

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_LeviCut_GridProof_commute_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {A : Type} [Ring A] [Algebra ℚ A] {X Y X' Y' : A} (h1 : Commute X X') (h2 : Commute X Y')
    (h3 : Commute Y X') (h4 : Commute Y Y') (K j K' j' : ℕ) : Commute (proj K j X Y) (proj K' j' X' Y') :=
  (commute_proj (commute_proj h1 h2 K' j').symm (commute_proj h3 h4 K' j').symm K j).symm
end GlobalTheory.LeviCut.GridProof
