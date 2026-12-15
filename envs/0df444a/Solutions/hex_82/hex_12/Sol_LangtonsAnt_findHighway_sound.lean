-- Prove2me | solution 1 for LangtonsAnt.findHighway_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:23.07061+00:00
-- url     : https://prove2.me/submissions/d8f6a747-6274-4787-b7ea-51428cf7bfa6

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution : ∀ (fuel B : Nat) (c : CSt) (prev : Option Drift) (F : Nat) (w : Drift),
    findHighway fuel B c prev = some (F, w) →
    ∃ D, F = B + D ∧ ∃ R, HighwayCert P w.vec R (run (P * D) c.abs)
| 0, _, _, _, _, _, h => by simp [findHighway] at h
  | fuel + 1, B, c, prev, F, w, h => by
    have next : ∀ prev', findHighway fuel (B + 1) (crunFast P c) prev' = some (F, w) →
        ∃ D, F = B + D ∧ ∃ R, HighwayCert P w.vec R (run (P * D) c.abs) := by
      intro prev' h'
      obtain ⟨D, e, R, hc⟩ := solution fuel (B + 1) (crunFast P c) prev' F w h'
      refine ⟨D + 1, by omega, R, ?_⟩
      rw [abs_crunFast, ← run_add] at hc
      have e2 : P + P * D = P * (D + 1) := by rw [Nat.mul_succ]; omega
      rw [e2] at hc
      exact hc
    unfold findHighway at h
    cases hd : driftOfMove c (crunFast P c) with
    | none =>
      rw [hd] at h
      exact next none h
    | some w' =>
      rw [hd] at h
      dsimp only at h
      by_cases ht : (decide (prev = some w') && certHere c w') = true
      · rw [if_pos ht] at h
        have e := Option.some.inj h
        have eB : B = F := congrArg Prod.fst e
        have ew : w' = w := congrArg Prod.snd e
        rw [Bool.and_eq_true] at ht
        subst ew
        exact ⟨0, by omega, _, certChk_sound (mkBlock_ok c) ht.2⟩
      · rw [if_neg ht] at h
        exact next (some w') h
