-- Prove2me | solution 1 for CyclePowerInertiaPhase.thm3_closed_form_identities_and_gaps
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:28:41.942963+00:00
-- url     : https://prove2.me/submissions/d46ddd40-35bf-421f-93cb-51689aa660b8

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase

theorem solution (k : Nat) (hk : k ≥ 3) :
    let M := (k - 1) / 2
    let N := k / 2
    -- s = 1 exact collapse across BOTH parities: M(M+1) + N(2k - N - 1) = k(k - 1)
    (M * (M + 1) + N * (2 * k - N - 1) = k * (k - 1)) ∧
    -- s = 3 strict < 5/12 gap (3 | k and 3 ∤ k)
    (2 * (5 * k - 9) < 5 * (2 * k - 3)) ∧
    (2 * (5 * k * k - 9 * k + 4) < 5 * k * (2 * k - 3)) ∧
    -- s = k (odd k >= 3) strict < 5/12 gap: 12 * (k - 1)^2 < 20 * k * (k - 2)
    (12 * (k - 1) * (k - 1) < 20 * k * (k - 2)) ∧
    -- s = 0, 2 strict < 1/8 bound: 8 * M * (k - 1 - M) < 2 * k * (k - 1)
    (4 * M * (k - 1 - M) < k * (k - 1)) := by
  intro M N
  have h1 : M * (M + 1) + N * (2 * k - N - 1) = k * (k - 1) := by
    have hpar : k = 2 * N + k % 2 := (Nat.div_add_mod k 2).symm
    have hlt2 : k % 2 < 2 := Nat.mod_lt k (by decide)
    match hr : k % 2 with
    | 0 =>
      have hk2N : k = 2 * N := by omega
      have hM : M = N - 1 := by omega
      rw [hM, hk2N]
      have hN1 : N ≥ 1 := by omega
      have hNp : N = (N - 1) + 1 := by omega
      generalize hp : N - 1 = p at hNp ⊢
      rw [hNp]
      have h2a : 2 * (2 * (p + 1)) - (p + 1) - 1 = 3 * p + 2 := by omega
      have h3a : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
      rw [h2a, h3a]
      have hL : p * (p + 1) + (p + 1) * (3 * p + 2) = (p + 1) * (4 * p + 2) := by
        rw [Nat.mul_comm p (p + 1), ← Nat.mul_add]; congr 1; omega
      have hR : 2 * (p + 1) * (2 * p + 1) = (p + 1) * (4 * p + 2) := by
        rw [Nat.mul_comm 2 (p + 1), Nat.mul_assoc]; congr 1; omega
      rw [hL, hR]
    | 1 =>
      have hk2N : k = 2 * N + 1 := by omega
      have hM : M = N := by omega
      rw [hM, hk2N]
      have hsub : 2 * (2 * N + 1) - N - 1 = 3 * N + 1 := by omega
      have hsub2 : 2 * N + 1 - 1 = 2 * N := by omega
      rw [hsub, hsub2]
      calc N * (N + 1) + N * (3 * N + 1)
          = N * ((N + 1) + (3 * N + 1)) := (Nat.mul_add N (N + 1) (3 * N + 1)).symm
        _ = N * (4 * N + 2) := by congr 1; omega
        _ = (2 * N + 1) * (2 * N) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
            have : N * (4 * N) = 2 * N * (2 * N) := by
              calc N * (4 * N) = 4 * (N * N) := Nat.mul_left_comm N 4 N
                _ = 2 * (2 * (N * N)) := by omega
                _ = 2 * (N * (2 * N)) := by rw [Nat.mul_left_comm 2 N N]
                _ = 2 * N * (2 * N) := (Nat.mul_assoc 2 N (2 * N)).symm
            omega
    | r' + 2 => omega
  have h2 : 2 * (5 * k - 9) < 5 * (2 * k - 3) := by omega
  have h3 : 2 * (5 * k * k - 9 * k + 4) < 5 * k * (2 * k - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have h1a : 5 * (m + 3) * (m + 3) - 9 * (m + 3) + 4 = 5 * (m * m) + 21 * m + 22 := by
      have hexp : 5 * (m + 3) * (m + 3) = 5 * (m * m) + 30 * m + 45 := by
        rw [Nat.mul_assoc 5, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
      omega
    have h2a : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
    rw [h1a, h2a]
    have h3a : 5 * (m + 3) * (2 * m + 3) = 10 * (m * m) + 45 * m + 45 := by
      have h2m : m * (2 * m) = 2 * (m * m) := Nat.mul_left_comm m 2 m
      rw [Nat.mul_assoc 5, Nat.add_mul, Nat.mul_add, Nat.mul_add, h2m, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h52 : 5 * (2 * (m * m)) = 10 * (m * m) := (Nat.mul_assoc 5 2 (m * m)).symm
      rw [h52]; omega
    omega
  have h4 : 12 * (k - 1) * (k - 1) < 20 * k * (k - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have h1a : m + 3 - 1 = m + 2 := by omega
    have h2a : m + 3 - 2 = m + 1 := by omega
    rw [h1a, h2a]
    have hL : 12 * (m + 2) * (m + 2) = 12 * (m * m) + 48 * m + 48 := by
      rw [Nat.mul_assoc 12, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
    have hR : 20 * (m + 3) * (m + 1) = 20 * (m * m) + 80 * m + 60 := by
      rw [Nat.mul_assoc 20, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
    omega
  have h5 : 4 * M * (k - 1 - M) < k * (k - 1) := by
    have hM2 : 2 * M ≤ k - 1 := by omega
    obtain ⟨d, hd⟩ : ∃ d, k - 1 = 2 * M + d := ⟨k - 1 - 2 * M, by omega⟩
    have h1a : k - 1 - M = M + d := by omega
    rw [h1a]
    have hprod : 4 * M * (M + d) ≤ (2 * M + d) * (2 * M + d) := by
      have hL : 4 * M * (M + d) = 4 * (M * M) + 4 * (M * d) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      have hR : (2 * M + d) * (2 * M + d) = 4 * (M * M) + 4 * (M * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h1m : 2 * M * (2 * M) = 4 * (M * M) := by
          calc 2 * M * (2 * M) = 2 * (M * (2 * M)) := Nat.mul_assoc 2 M (2 * M)
            _ = 2 * (2 * (M * M)) := by rw [Nat.mul_left_comm M 2 M]
            _ = 4 * (M * M) := (Nat.mul_assoc 2 2 (M * M)).symm
        have h2m : d * (2 * M) = 2 * (M * d) := by
          rw [Nat.mul_comm d (2 * M), Nat.mul_assoc]
        have h3m : 2 * M * d = 2 * (M * d) := Nat.mul_assoc 2 M d
        rw [h1m, h2m, h3m]; omega
      omega
    rw [← hd] at hprod
    have hlt : (k - 1) * (k - 1) < k * (k - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega : k - 1 < k) (by omega : 0 < k - 1)
    exact Nat.lt_of_le_of_lt hprod hlt
  exact ⟨h1, h2, h3, h4, h5⟩
