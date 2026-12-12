-- Prove2me | solution 1 for SubtractionSolitonCore.sg2Even_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:53:35.632777+00:00
-- url     : https://prove2.me/submissions/94ba7182-7f01-4c89-b607-e24f82c302dd

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k n : Nat) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    sg2Even k n = mex2 (sg2Even k (n - 1)) (if 2 * k ≤ n then sg2Even k (n - 2 * k) else 99) := by
  have hP : 0 < 2 * k + 1 := by omega
  have h2kne0 : (0 : Nat) ≠ 2 * k := by omega
  by_cases hb : 2 * k ≤ n
  · simp only [hb, ite_true]
    have hdiv : n = (2 * k + 1) * (n / (2 * k + 1)) + n % (2 * k + 1) :=
      (Nat.div_add_mod n (2 * k + 1)).symm
    have hlt : n % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt n hP
    by_cases hr0 : n % (2 * k + 1) = 0
    · have hge : 2 * k + 1 ≤ n := by
        by_cases hltP : n < 2 * k + 1
        · have : n % (2 * k + 1) = n := Nat.mod_eq_of_lt hltP
          omega
        · omega
      have hqpos : 1 ≤ n / (2 * k + 1) := Nat.div_pos hge hP
      have h1 : (n - 1) % (2 * k + 1) = 2 * k := by
        have hstep : (2 * k + 1) * (n / (2 * k + 1)) =
                     (2 * k + 1) * (n / (2 * k + 1) - 1) + (2 * k + 1) := by
          have := Nat.mul_add (2 * k + 1) (n / (2 * k + 1) - 1) 1
          have hq : n / (2 * k + 1) - 1 + 1 = n / (2 * k + 1) := by omega
          rw [Nat.mul_one] at this; rw [← this, hq]
        have heq : n - 1 = (2 * k + 1) * (n / (2 * k + 1) - 1) + 2 * k := by omega
        rw [heq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (n - 2 * k) % (2 * k + 1) = 1 := by
        have hstep : (2 * k + 1) * (n / (2 * k + 1)) =
                     (2 * k + 1) * (n / (2 * k + 1) - 1) + (2 * k + 1) := by
          have := Nat.mul_add (2 * k + 1) (n / (2 * k + 1) - 1) 1
          have hq : n / (2 * k + 1) - 1 + 1 = n / (2 * k + 1) := by omega
          rw [Nat.mul_one] at this; rw [← this, hq]
        have heq : n - 2 * k = (2 * k + 1) * (n / (2 * k + 1) - 1) + 1 := by omega
        rw [heq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have h1ne2k : (1 : Nat) ≠ 2 * k := by omega
      unfold sg2Even mex2
      rw [hr0, h1, h2]
      simp [h2kne0, h1ne2k]
    · by_cases hr2k : n % (2 * k + 1) = 2 * k
      · have h1 : (n - 1) % (2 * k + 1) = 2 * k - 1 := by
          have heq : n - 1 = (2 * k + 1) * (n / (2 * k + 1)) + (2 * k - 1) := by omega
          rw [heq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (n - 2 * k) % (2 * k + 1) = 0 := by
          have heq : n - 2 * k = (2 * k + 1) * (n / (2 * k + 1)) + 0 := by omega
          rw [heq, Nat.mul_add_mod]; simp
        have hne : 2 * k - 1 ≠ 2 * k := by omega
        have hodd : (2 * k - 1) % 2 = 1 := by omega
        unfold sg2Even mex2
        rw [hr2k, h1, h2]
        simp [hne, hodd, h2kne0]
      · have hge : 2 * k + 1 ≤ n := by
          by_cases hltP : n < 2 * k + 1
          · have : n % (2 * k + 1) = n := Nat.mod_eq_of_lt hltP
            omega
          · omega
        have hqpos : 1 ≤ n / (2 * k + 1) := Nat.div_pos hge hP
        have h1 : (n - 1) % (2 * k + 1) = n % (2 * k + 1) - 1 := by
          have heq : n - 1 = (2 * k + 1) * (n / (2 * k + 1)) + (n % (2 * k + 1) - 1) := by omega
          rw [heq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (n - 2 * k) % (2 * k + 1) = n % (2 * k + 1) + 1 := by
          have hstep : (2 * k + 1) * (n / (2 * k + 1)) =
                       (2 * k + 1) * (n / (2 * k + 1) - 1) + (2 * k + 1) := by
            have := Nat.mul_add (2 * k + 1) (n / (2 * k + 1) - 1) 1
            have hq : n / (2 * k + 1) - 1 + 1 = n / (2 * k + 1) := by omega
            rw [Nat.mul_one] at this; rw [← this, hq]
          have heq : n - 2 * k = (2 * k + 1) * (n / (2 * k + 1) - 1) + (n % (2 * k + 1) + 1) := by omega
          rw [heq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
        have hne1 : n % (2 * k + 1) - 1 ≠ 2 * k := by omega
        unfold sg2Even mex2
        rw [h1, h2]
        by_cases hr2k1 : n % (2 * k + 1) + 1 = 2 * k
        · have hp0 : (n % (2 * k + 1)) % 2 = 1 := by omega
          have hp1 : (n % (2 * k + 1) - 1) % 2 = 0 := by omega
          simp [hr2k, hne1, hr2k1, hp0, hp1]
        · have hpar : (n % (2 * k + 1)) % 2 = 0 ∨ (n % (2 * k + 1)) % 2 = 1 := by omega
          rcases hpar with hp | hp
          · have hp1 : (n % (2 * k + 1) - 1) % 2 = 1 := by omega
            have hp2 : (n % (2 * k + 1) + 1) % 2 = 1 := by omega
            simp [hr2k, hne1, hr2k1, hp, hp1, hp2]
          · have hp1 : (n % (2 * k + 1) - 1) % 2 = 0 := by omega
            have hp2 : (n % (2 * k + 1) + 1) % 2 = 0 := by omega
            simp [hr2k, hne1, hr2k1, hp, hp1, hp2]
  · simp only [hb, ite_false]
    have hmodn : n % (2 * k + 1) = n := Nat.mod_eq_of_lt (by omega)
    have hmodp : (n - 1) % (2 * k + 1) = n - 1 := Nat.mod_eq_of_lt (by omega)
    have hne1 : n ≠ 2 * k := by omega
    have hne2 : n - 1 ≠ 2 * k := by omega
    unfold sg2Even mex2
    rw [hmodn, hmodp]
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with hp | hp
    · have hp1 : (n - 1) % 2 = 1 := by omega
      simp [hne1, hne2, hp, hp1]
    · have hp1 : (n - 1) % 2 = 0 := by omega
      simp [hne1, hne2, hp, hp1]
