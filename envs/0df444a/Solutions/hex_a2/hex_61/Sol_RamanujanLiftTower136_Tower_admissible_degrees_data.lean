-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.admissible_degrees_data
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:03:44.58705+00:00
-- url     : https://prove2.me/submissions/5f115b6a-76ed-45ae-92b5-31c66551564b

import Mathlib

namespace RLT136DG

theorem infinitely_many : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 17]}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n (q := 17) (a := 1)
    (by norm_num) (by norm_num)
  exact ⟨p, ⟨hp, hmod⟩, hpn⟩

theorem first_three (p : ℕ) (hp : p.Prime) (hm : p ≡ 1 [MOD 17]) (hlt : p < 240) :
    p = 103 ∨ p = 137 ∨ p = 239 := by
  have h1 : p % 17 = 1 := by
    have := hm; unfold Nat.ModEq at this; simpa using this
  obtain ⟨k, rfl⟩ : ∃ k, p = 17 * k + 1 := ⟨p / 17, by omega⟩
  have hk : k ≤ 14 := by omega
  interval_cases k <;> (try norm_num at hp) <;> omega

theorem first_three_prime : (103 : ℕ).Prime ∧ (137 : ℕ).Prime ∧ (239 : ℕ).Prime ∧
    103 ≡ 1 [MOD 17] ∧ 137 ≡ 1 [MOD 17] ∧ 239 ≡ 1 [MOD 17] := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩

theorem residues : jacobiSym 13 17 = 1 ∧ jacobiSym 19 17 = 1 ∧ jacobiSym 43 17 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [jacobiSym]

end RLT136DG

theorem solution :
    {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 17]}.Infinite ∧
    (∀ p : ℕ, p.Prime → p ≡ 1 [MOD 17] → p < 240 → p = 103 ∨ p = 137 ∨ p = 239) ∧
    ((103 : ℕ).Prime ∧ (137 : ℕ).Prime ∧ (239 : ℕ).Prime ∧
      103 ≡ 1 [MOD 17] ∧ 137 ≡ 1 [MOD 17] ∧ 239 ≡ 1 [MOD 17]) ∧
    (jacobiSym 13 17 = 1 ∧ jacobiSym 19 17 = 1 ∧ jacobiSym 43 17 = 1) :=
  ⟨RLT136DG.infinitely_many, RLT136DG.first_three, RLT136DG.first_three_prime, RLT136DG.residues⟩
