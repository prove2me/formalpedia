-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialH_final_eq_at_nearby_query
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:57:07.606212+00:00
-- url     : https://prove2.me/submissions/931be968-de7d-4197-9e15-7c5f651c3d5c

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Theorems.hex_64.hex_f6.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_final_eq_at_nearby_query

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hp : 1 ≤ p) (hT : 1 ≤ T) (hdelta : 0 < data.delta)
    (hchi : data.delta = 2 * data.chi)
    (hsteps : ∀ s < T, (∀ r < s, data.sigma r ≠ data.sigma s) ∧
      (data.sigma s).val < T ∧
      (∀ j : Fin d, j.val < T → (∀ r < s, data.sigma r ≠ j) →
        |data.queries s j| ≤ |data.queries s (data.sigma s)|) ∧
      (data.xi s = 1 ∨ data.xi s = -1) ∧
      data.xi s * data.queries s (data.sigma s) =
        |data.queries s (data.sigma s)| ∧
      ResistingMaximumAt data s ∧
      (∀ x, data.partialH s x =
        max (data.partialG s x / 2) (lpNorm p x - 3 / 2)) ∧
      (∀ x, (data.partialOracle s).value x =
        data.beta * (data.kernel.smooth data.chi (data.partialH s)).value x) ∧
      (∀ x, (data.partialOracle s).gradient x =
        data.beta • (data.kernel.smooth data.chi (data.partialH s)).gradient x))
    {t : ℕ} (ht : t < T) (v : Point d) (hv : lpNorm p v ≤ data.chi) :
    data.partialH (T - 1) (data.queries t + v) =
      data.partialH t (data.queries t + v) := by
  have hlast : T - 1 < T := by omega
  rw [(hsteps (T - 1) hlast).2.2.2.2.2.2.1,
    (hsteps t ht).2.2.2.2.2.2.1]
  rw [partialG_final_eq_at_nearby_query data hp hT hdelta hchi hsteps ht v hv]
end V7.Stage5AboveTwoLowerS5A2Envelope
