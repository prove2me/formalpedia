-- Prove2me | solution 1 for BealCycle20.eisenstein_depletion_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:10:52.346903+00:00
-- url     : https://prove2.me/submissions/f23db4a8-ebb9-4dd0-9d64-48d03ca6da86

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution (e : Nat) :
    -- At p = 3: E_{2,3}(z) = E_2(z) - 3*E_2(3z) has a_{3^{e+1}} = sigma1(3^{e+1}) - 3*sigma1(3^e) = 1
    -- so G_1(z) = E_{2,3}(z) - E_{2,3}(3z) has a_0 = 0 and a_{3^{e+1}} = 1 - 1 = 0!
    sigma1PrimePow 3 (e + 1) = 3 * sigma1PrimePow 3 e + 1 ∧
    -- At p = 13: G_1(z) - 14*G_1(13z) + 13*G_1(169z) satisfies:
    --   e = 1: sigma1(13) - 14 * 1 = 0
    --   e >= 2: sigma1(13^{e+2}) + 13*sigma1(13^e) = 14*sigma1(13^{e+1})!
    sigma1PrimePow 13 1 = 14 ∧
    sigma1PrimePow 13 (e + 2) + 13 * sigma1PrimePow 13 e = 14 * sigma1PrimePow 13 (e + 1) := by
  have h3 : ∀ k : Nat, sigma1PrimePow 3 (k + 1) = 3 * sigma1PrimePow 3 k + 1 := by
    intro k
    induction k with
    | zero => decide
    | succ m ih =>
      simp only [sigma1PrimePow] at ih ⊢
      have hp : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by
        rw [Nat.pow_succ]; omega
      omega
  have h13_step : ∀ k : Nat, sigma1PrimePow 13 (k + 1) = 13 * sigma1PrimePow 13 k + 1 := by
    intro k
    induction k with
    | zero => decide
    | succ m ih =>
      simp only [sigma1PrimePow] at ih ⊢
      have hp : 13 ^ (m + 2) = 13 * 13 ^ (m + 1) := by
        rw [Nat.pow_succ]; omega
      omega
  refine ⟨h3 e, by decide, ?_⟩
  have ha : sigma1PrimePow 13 (e + 2) = 13 * sigma1PrimePow 13 (e + 1) + 1 := h13_step (e + 1)
  have hb : sigma1PrimePow 13 (e + 1) = 13 * sigma1PrimePow 13 e + 1 := h13_step e
  omega
