-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_proof_ba06664756ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:33.686346+00:00
-- url     : https://prove2.me/submissions/0a71a5e5-a01f-4a83-b647-8e82f7898d4d

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_bc.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuDegree
import Theorems.hex_d4.hex_93.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_muPoly_isHomogeneous_814b9dce380f
import Theorems.hex_ac.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_antisym_isHomogeneous_10079a77fa63
import Theorems.hex_4c.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_rhoMono_degree_f73329477af9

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
theorem _root_.solution : FlagIntMuDegree.Statement := by
  intro Ψ _ _ N j hj b hb
  have hP : (muPoly Ψ N j ^ dimN Ψ N j * monomial b (1 : ℚ)).IsHomogeneous
      (dimN Ψ N j + b.degree) := by
    have h := ((muPoly_isHomogeneous Ψ N j).pow (dimN Ψ N j)).mul
      (isHomogeneous_monomial (1 : ℚ) (rfl : b.degree = b.degree))
    rwa [one_mul] at h
  unfold flagInt
  refine (antisym_isHomogeneous Ψ N hP).coeff_eq_zero ?_
  rw [rhoMono_degree Ψ N j hj]
  omega
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
