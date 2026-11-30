-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_GramSumOfMinors_proof_f23fc47b6592
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:08.437309+00:00
-- url     : https://prove2.me/submissions/39282830-1786-4e43-9980-7e50e9a6efaa

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGramSumOfMinors
import Theorems.hex_3a.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose_bc2a85d66d52

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset
open scoped ComplexConjugate Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace GramSumOfMinors
theorem _root_.solution (h0 : PluckerFrameChange.Statement) : GramSumOfMinors.Statement := by
  intro l N V
  have hg := sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose h0 V
  refine ⟨hg, fun hd => ?_⟩
  have hS : (0 : ℝ) ≤ ∑ I ∈ powersetCard l (univ : Finset (Fin N)), ‖pluckerCoord V I‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  rw [← Finset.sum_div, ← hg, Complex.norm_real, Real.norm_of_nonneg hS]
  apply div_self
  intro hz
  apply hd
  rw [← hg, hz, Complex.ofReal_zero]
end GramSumOfMinors
end GroundTheory.Heights₂.Heights.FlagBundles
