-- Prove2me | solution 1 for P2M_Formalism_CohomologicalDescent_LP_casimir_central__186b9c879a8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:41.697055+00:00
-- url     : https://prove2.me/submissions/7b4dbc8e-b9e1-4a19-beba-e6f84bb2e958

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution : CasCentral := by
  intro K N q _ _ _ T hgl c d
  have e : ∀ b b', T b b' * T b' b * T c d - T c d * (T b b' * T b' b) =
      ((if b = c then T b b' * T b' d else 0) - (if d = b' then T b b' * T c b else 0)) +
      ((if b' = c then T b d * T b' b else 0) - (if d = b then T c b' * T b' b else 0)) := by
    intro b b'
    have h1 := hgl b' b c d
    have h2 := hgl b b' c d
    calc T b b' * T b' b * T c d - T c d * (T b b' * T b' b)
        = T b b' * (T b' b * T c d - T c d * T b' b) + (T b b' * T c d - T c d * T b b') * T b' b := by
          noncomm_ring
      _ = _ := by
          rw [h1, h2]
          simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  show casOp T * T c d = T c d * casOp T
  rw [← sub_eq_zero]
  unfold casOp
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ b, ∑ b', (if b = c then T b b' * T b' d else 0) = ∑ b', T c b' * T b' d := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have s2 : ∑ b, ∑ b', (if d = b' then T b b' * T c b else 0) = ∑ b, T b d * T c b := by
    simp [Finset.sum_ite_eq]
  have s3 : ∑ b, ∑ b', (if b' = c then T b d * T b' b else 0) = ∑ b, T b d * T c b := by
    simp [Finset.sum_ite_eq']
  have s4 : ∑ b, ∑ b', (if d = b then T c b' * T b' b else 0) = ∑ b', T c b' * T b' d := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [s1, s2, s3, s4]
  abel
end Formalism.CohomologicalDescent.LP
