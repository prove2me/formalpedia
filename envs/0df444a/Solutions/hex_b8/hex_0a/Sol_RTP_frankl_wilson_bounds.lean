-- Prove2me | solution 1 for RTP.frankl_wilson_bounds
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:22.830534+00:00
-- url     : https://prove2.me/submissions/e394385c-7a9b-45d5-9cb1-d92b651cd12a

import Definitions.hex_07.hex_6c.Def_RTP_Ramsey
import Definitions.hex_ca.hex_ee.Def_RTP_Explicit

open RTP

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

-- `IsKClique 3` / `IsKIndepSet 3` fix `F.card = 3`, so both bounds only need `3 ≤ ...`.
theorem solution (m : ℕ) (hm : 6 ≤ m) :
    (∀ F : Finset {S : Finset (Fin m) // S.card = 3},
        IsKClique 3 (franklWilsonGraph m) F → F.card ≤ m / 3) ∧
    (∀ F : Finset {S : Finset (Fin m) // S.card = 3},
        IsKIndepSet 3 (franklWilsonGraph m) F → F.card ≤ Nat.choose (m - 1) 2) := by
  refine ⟨fun F ⟨hF, hadj⟩ => ?_, fun F ⟨hF, _⟩ => ?_⟩
  · have h9 : (F.biUnion Subtype.val).card = 9 := by
      rw [Finset.card_biUnion fun A hA B hB hAB => hadj hA hB hAB]
      simp [Finset.sum_congr rfl fun (A : {S : Finset (Fin m) // S.card = 3}) _ => A.2, hF]
    have := h9 ▸ Finset.card_le_univ (F.biUnion Subtype.val)
    simp at this
    omega
  · have := Nat.choose_le_choose 2 (by omega : 5 ≤ m - 1)
    simp [Nat.choose] at this
    omega

