-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialG_final_eq_at_nearby_query
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:55:11.643881+00:00
-- url     : https://prove2.me/submissions/37256f61-85d6-4b19-baac-9a5a030e1322

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Theorems.hex_4d.hex_12.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_future_piece_le_at_nearby_query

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
    data.partialG (T - 1) (data.queries t + v) =
      data.partialG t (data.queries t + v) := by
  have hlast : T - 1 < T := by omega
  have htlast : t ≤ T - 1 := by omega
  let y := data.queries t + v
  have hresT := (hsteps t ht).2.2.2.2.2.1 y
  have hresLast := (hsteps (T - 1) hlast).2.2.2.2.2.1 y
  apply le_antisymm
  · obtain ⟨i, hiLast, hiEq⟩ := hresLast.2
    rw [hiEq]
    by_cases hit : i ≤ t
    · exact hresT.1 i hit
    · have hti : t < i := Nat.lt_of_not_ge hit
      exact (future_piece_le_at_nearby_query data hp hdelta hchi hsteps
        ht (lt_of_le_of_lt hiLast hlast) hti v hv).trans (hresT.1 t le_rfl)
  · obtain ⟨i, hit, hiEq⟩ := hresT.2
    rw [hiEq]
    exact hresLast.1 i (hit.trans htlast)
end V7.Stage5AboveTwoLowerS5A2Envelope
