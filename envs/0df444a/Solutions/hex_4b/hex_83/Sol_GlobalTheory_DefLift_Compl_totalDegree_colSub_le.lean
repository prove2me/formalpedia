-- Prove2me | solution 1 for GlobalTheory.DefLift.Compl.totalDegree_colSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:11:11.804486+00:00
-- url     : https://prove2.me/submissions/c8833ca1-f46d-4750-b5fb-4be437fa2cff

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_74.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AevalTotalDegreeLe
import Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColStableDisjoint
import Theorems.hex_e9.hex_38.Thm_GlobalTheory_DefLift_Compl_totalDegree_subst_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.MvPoly GlobalTheory.Harm Matrix
open GlobalTheory GlobalTheory.DefLift
open GlobalTheory.DefLift.Compl
variable {ι : Type} {m n : ℕ}
namespace GlobalTheory.DefLift.Compl
theorem _root_.solution (τ : ι) (g : Matrix.unitaryGroup (Fin n) ℂ) (P : Pol ι m n) :
    (colSub m τ g P).totalDegree ≤ P.totalDegree := by
  unfold colSub
  rw [AlgHom.toLinearMap_apply]
  exact totalDegree_subst_le _ _ _
end GlobalTheory.DefLift.Compl
