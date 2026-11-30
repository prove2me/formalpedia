-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_castAdd_b150664b6fd4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:42.505813+00:00
-- url     : https://prove2.me/submissions/26543afd-4886-4142-b16c-d9a644d85344

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (j m : ℕ) (i : Fin j) : ((blockSwap j m (Fin.castAdd m i) : Fin (j + m)) : ℕ) = m + i := by
  simp [blockSwap]
  omega
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
