-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.small_term_bound_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:13:25.496279+00:00
-- url     : https://prove2.me/submissions/e4420cea-de78-4e34-9345-45a450713018

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution : Small2 := by
  intro P X' A hH hR hB
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  have hX := F.X_pos
  have hb' : 0 < P.b' := hH.b'_pos
  have hf0 : (0 : ℝ) ≤ P.f := Nat.cast_nonneg _
  have hNr0 : (0 : ℝ) ≤ P.Nr := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ P.t := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by linarith [F.A_ge]
  have hNr2 : (P.Nr : ℝ) ^ 2 ≤ 4 * (P.t : ℝ) ^ 2 := by
    nlinarith [mul_le_mul F.Nr2 F.Nr2 hNr0 (by linarith)]
  have e1 : 1.3 * (P.f : ℝ) * (P.Nr : ℝ) ^ 2 * P.b' ≤ 5.2 * (P.f : ℝ) * (P.t : ℝ) ^ 2 * P.b' := by
    nlinarith [mul_le_mul_of_nonneg_left hNr2 (mul_nonneg hf0 hb'.le)]
  have htt : (P.t : ℝ) ^ 2 ≤ A ^ 2 := by nlinarith [mul_le_mul F.tA F.tA ht0 hA0]
  have hft : (P.f : ℝ) * (P.t : ℝ) ^ 2 ≤ A ^ 3 := by
    nlinarith [mul_le_mul F.fA htt (sq_nonneg _) hA0]
  have eb : 5.2 * A ^ 3 * P.x * P.b / X' = 5.2 * A ^ 3 * P.b' := by
    rw [hR.b'_eq]; ring
  have e2 : 5.2 * (P.f : ℝ) * (P.t : ℝ) ^ 2 * P.b' ≤ 5.2 * A ^ 3 * P.x * P.b / X' := by
    rw [eb]; nlinarith [mul_le_mul_of_nonneg_right hft hb'.le]
  have e3 : 5.2 * A ^ 3 * P.x * P.b / X' ≤ P.b := by
    rw [div_le_iff₀ hX]
    nlinarith [mul_le_mul_of_nonneg_left hB.X2 hb.le]
  exact ⟨e1, e2, e3⟩
end Formalism.CohomologicalDescent.LargeParameterEstimates
