-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_proof_e781ab36944a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:06:08.717634+00:00
-- url     : https://prove2.me/submissions/5ba1b05b-38b8-47b6-b8f9-bdc6122ce690

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
import Theorems.hex_e5.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_pow_81b30ccd5ab4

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
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace ShOfPower
theorem _root_.solution : ShOfPower.Statement := by
  intro d τ u
  have hs : ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j),
        pderiv (τ, i) (lineClass d u ^ (d.D + 1)) =
      C (-((d.D + 1 : ℕ) : ℚ) * ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j), u (τ, i)) *
        lineClass d u ^ d.D := by
    rw [Finset.mul_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => ShOfPower.pderiv_lineClass_pow d u (τ, i))
  unfold shiftFl degAt
  rw [hs, C_mul', LinearMap.map_smul, smul_eq_mul]
  ring
end ShOfPower
end GroundTheory.Heights₂.Heights.TheoremB
