-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_proof_b4b64215e682
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:15.594582+00:00
-- url     : https://prove2.me/submissions/b5ae55aa-2926-4aca-a56b-ed7a5ad59332

import Mathlib
import Definitions.hex_22.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntProjection
import Definitions.hex_19.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlockAltUnique
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_9e.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Theorems.hex_25.hex_31.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_flagInt_rename_3428c2be270d
import Theorems.hex_6d.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_muPoly_rename_e29d5e404066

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
open MvPolynomial Equiv
open FlagIntProjection
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlagIntProjection
theorem _root_.solution (hU : BlockAltUnique.Statement) (hD : FlagIntMuDegree.Statement)
    (hP : FlagIntMuProd.Statement) (hO : FlagIntMuOne.Statement) : FlagIntProjection.Statement := by
  intro Ψ _ _ N j hj P
  have key := hU Ψ N j hj (flagIntMul Ψ N (muPoly Ψ N j ^ dimN Ψ N j))
    (fun w hw P => by
      show flagInt Ψ N (_ * rename _ P) = _ * flagInt Ψ N (_ * P)
      have h : muPoly Ψ N j ^ dimN Ψ N j * rename (weylAct Ψ N w) P =
          rename (weylAct Ψ N w) (muPoly Ψ N j ^ dimN Ψ N j * P) := by
        rw [map_mul, map_pow, muPoly_rename Ψ N j w hw]
      rw [h, flagInt_rename])
    (fun b hb => hD Ψ N j hj b hb) P
  change flagInt Ψ N (_ * P) = flagInt Ψ N (_ * monomial _ 1) * blockInt Ψ N j P at key
  rw [key, hP Ψ N j hj, hO N j hj]
  unfold grassProdDeg dimN
  rw [mul_pow, ← pow_mul]
  ring_nf
end FlagIntProjection
end GroundTheory.Heights₂.Heights.LowerBoundFree
