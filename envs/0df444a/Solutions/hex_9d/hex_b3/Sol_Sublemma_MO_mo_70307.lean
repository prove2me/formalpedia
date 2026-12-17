-- Prove2me | solution 1 for Sublemma.MO.mo_70307
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:27.181678+00:00
-- url     : https://prove2.me/submissions/3e0dfa27-cd3e-4268-bfb6-652228942275

import Mathlib
import Definitions.hex_f6.hex_32.Def_Sublemma_Rem_mo_70307

set_option autoImplicit false

open Problem

namespace OMA.P70307
open Problem

lemma cop_mod (a i n : ℕ) : Nat.Coprime (a + i) n ↔ Nat.Coprime (a % n + i) n := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm (a + i), Nat.gcd_comm (a % n + i), Nat.gcd_rec n (a + i), Nat.gcd_rec n (a % n + i),
    Nat.add_mod, Nat.add_mod (a % n) i, Nat.mod_mod]

lemma jac_ne (n : ℕ) (hn : 0 < n) :
    (n + 1) ∈ {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n} := by
  refine ⟨by omega, fun a => ⟨n - a % n + 1, by omega, ?_, ?_⟩⟩
  · have := Nat.mod_lt a hn
    omega
  · have h1 : a + (n - a % n + 1) = n * (a / n + 1) + 1 := by
      have hd := Nat.div_add_mod a n
      have hr := Nat.mod_lt a hn
      rw [Nat.mul_add, Nat.mul_one]
      generalize n * (a / n) = t at *
      omega
    rw [h1]
    simp

lemma j42 : jac 42 = 6 := by
  have hmem : 6 ∈ {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) 42} := by
    refine ⟨by norm_num, fun a => ?_⟩
    have key : ∀ r : Fin 42, ∃ i : Fin 7, 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6 ∧ Nat.Coprime ((r : ℕ) + i) 42 := by
      decide
    obtain ⟨i, h1, h2, h3⟩ := key ⟨a % 42, Nat.mod_lt _ (by norm_num)⟩
    exact ⟨i, h1, h2, (cop_mod a i 42).2 h3⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨6, hmem⟩
  rintro m ⟨hm, hall⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨i, h1, h2, h3⟩ := hall 5
  interval_cases m <;> interval_cases i <;> revert h3 <;> decide

lemma js42 : jacSq 42 = 4 := by
  have hmem : 4 ∈ {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) 42} := by
    refine ⟨by norm_num, fun s => ?_⟩
    have key : ∀ r : Fin 42, ∃ i : Fin 5, 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 4 ∧ Nat.Coprime ((r : ℕ) ^ 2 + i) 42 := by
      decide
    obtain ⟨i, h1, h2, h3⟩ := key ⟨s % 42, Nat.mod_lt _ (by norm_num)⟩
    refine ⟨i, h1, h2, ?_⟩
    rw [cop_mod, Nat.pow_mod]
    have : (s % 42) ^ 2 % 42 = (s % 42) ^ 2 % 42 := rfl
    have h4 := (cop_mod ((s % 42) ^ 2) i 42).1 h3
    simpa [Nat.pow_mod] using h4
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨4, hmem⟩
  rintro m ⟨hm, hall⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨i, h1, h2, h3⟩ := hall 1
  interval_cases m <;> interval_cases i <;> revert h3 <;> decide

end OMA.P70307

open OMA.P70307 in
theorem solution : (∀ n : ℕ, 0 < n → jacSq n ≤ jac n) ∧ jac 42 = 6 ∧ jacSq 42 = 4 := by
  refine ⟨?_, j42, js42⟩
  intro n hn
  have hne : ∃ m, m ∈ {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n} :=
    ⟨_, jac_ne n hn⟩
  have hj := Nat.sInf_mem hne
  apply Nat.sInf_le
  refine ⟨hj.1, fun s => ?_⟩
  exact hj.2 (s ^ 2)
