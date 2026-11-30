-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_antisym_isHomogeneous_10079a77fa63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:46.607215+00:00
-- url     : https://prove2.me/submissions/a6de4581-a2f8-4c38-8ae0-3484d92f5d84

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_bc.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
theorem _root_.solution {P : RootPoly Ψ N} {m : ℕ} (hP : P.IsHomogeneous m) :
    (antisym Ψ N P).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun w _ =>
    (homogeneousSubmodule (Ψ × Fin N) ℚ m).smul_mem (weylSign Ψ N w) hP.rename_isHomogeneous
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
