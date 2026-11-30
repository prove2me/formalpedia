-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_totSum_lineF_d83b652b31ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:49.182864+00:00
-- url     : https://prove2.me/submissions/cdfda189-7740-4a7c-8ff7-21617d21649c

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
import Definitions.hex_ff.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TotSumLineF
import Theorems.hex_81.hex_63.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_proof_e781ab36944a
import Theorems.hex_73.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_TotOfPower_proof_24674bf34b22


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace HeightEvaluation
theorem _root_.solution (d : IndexData) (u : Idx d → ℚ) :
    (totSum d (lineF d u) : ℝ) = -((d.D : ℝ) + 1) * (degAt d u : ℝ) *
      ∑ τ : Fin d.f, ∑ i : Fin d.N, (u (τ, i) : ℝ) := by
  unfold totSum lineF
  simp only [TotOfPower.proof d]
  push_cast
  rw [Finset.mul_sum]
end HeightEvaluation
end GroundTheory.Heights₂.Heights.TheoremB
