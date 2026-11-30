-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_sum_68e7635d5de4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:51:08.251658+00:00
-- url     : https://prove2.me/submissions/d4a5ee64-1d25-4dae-95b7-42507d50b563

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Definitions.hex_c1.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
theorem _root_.solution {ι : Type} (s : Finset ι) (P : ι → RootPoly Ψ N) :
    flagInt Ψ N (∑ i ∈ s, P i) = ∑ i ∈ s, flagInt Ψ N (P i) := by
  unfold flagInt antisym
  simp only [map_sum, Finset.smul_sum, coeff_sum]
  exact Finset.sum_comm
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
