-- Prove2me | solution 1 for LangtonsAnt.shiftCount_spec
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:28.977512+00:00
-- url     : https://prove2.me/submissions/087661c5-08ab-4f98-92c4-8b91c997813e

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution (s : Int) : ∀ (n : Nat) (l : Int),
    (l < s → shiftCount s n l = 0) ∧
    (s ≤ l → l < s + 4 * n → s - 4 ≤ l - 4 * (shiftCount s n l : Int) ∧ l - 4 * (shiftCount s n l : Int) < s) ∧
    (s + 4 * n ≤ l → shiftCount s n l = n)
| 0, l => ⟨fun _ => rfl, fun h1 h2 => by omega, fun _ => rfl⟩
  | n + 1, l => by
    obtain ⟨ih1, ih2, ih3⟩ := solution s n l
    have e : shiftCount s (n + 1) l
        = if l - 4 * (shiftCount s n l : Int) < s then shiftCount s n l else shiftCount s n l + 1 := rfl
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · have h0 := ih1 h
      rw [e, h0]
      simp
      omega
    · by_cases hn : l < s + 4 * n
      · obtain ⟨b1, b2⟩ := ih2 h1 hn
        rw [e, if_pos b2]
        exact ⟨b1, b2⟩
      · have h0 := ih3 (by omega)
        have hc : ¬ l - 4 * (shiftCount s n l : Int) < s := by rw [h0]; omega
        rw [e, if_neg hc, h0]
        constructor <;> omega
    · have h0 := ih3 (by omega)
      have hc : ¬ l - 4 * (shiftCount s n l : Int) < s := by rw [h0]; omega
      rw [e, if_neg hc, h0]
