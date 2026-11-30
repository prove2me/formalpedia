-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.KP.LL.wv_ne_xi
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T22:41:54.524915+00:00
-- url     : https://prove2.me/submissions/52d22128-8c51-4389-ac92-e2fde7150f29

import Definitions.hex_20.hex_db.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_ChainEmbInj
import Definitions.hex_f7.hex_66.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_BiHomPlus
import Theorems.hex_75.hex_ff.Thm_Formalism_InvariantFactorPaths_KP_LL_finPos_pos_val
import Theorems.hex_fe.hex_88.Thm_Formalism_InvariantFactorPaths_KP_LL_pos_succ_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.KP Formalism.InvariantFactorPaths.KP.LL
open Formalism.GM
open MvPolynomial Finset Formalism.GM.M
variable {p : ℕ} [Fact p.Prime] {N r : ℕ} [NeZero r] {D : BlockData N}
namespace Formalism.InvariantFactorPaths.KP.LL
theorem _root_.solution (hB : D.BlockOK) (i : Fin D.T.t) (c d : Fin r) : wv D i c ≠ xiVar N r D.T.t d := by
  intro h
  simp only [wv, xiVar, Sum.inl.injEq, Prod.mk.injEq] at h
  have h1 := congrArg Fin.val h.1
  rw [finPos_pos_val hB, Fin.val_last] at h1
  have := pos_succ_lt hB i
  omega
end Formalism.InvariantFactorPaths.KP.LL
