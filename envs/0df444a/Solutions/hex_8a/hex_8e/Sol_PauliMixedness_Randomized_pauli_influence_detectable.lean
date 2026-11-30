-- Prove2me | solution 1 for PauliMixedness.Randomized.pauli_influence_detectable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:49:40.339296+00:00
-- url     : https://prove2.me/submissions/b5c1ede3-78f6-4327-997d-ea72f0aa9abb

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel
import Theorems.hex_a4.hex_e1.Thm_PauliMixedness_Randomized_levin_work_investment

open PauliMixedness.Randomized

namespace PMAux.LV2

def wordOf {N : ℕ} (P : Setting N) (S : Finset (Fin N)) : Word N :=
  fun j => if j ∈ S then ⟨(P j).val + 1, by omega⟩ else 0

lemma mem_iff {N : ℕ} (P : Setting N) (S : Finset (Fin N)) (j : Fin N) :
    j ∈ S ↔ wordOf P S j ≠ 0 := by
  unfold wordOf
  by_cases h : j ∈ S
  · simp only [h, if_true, true_iff]
    intro h0
    have := congrArg Fin.val h0
    simp at this
  · simp [h]

lemma wordOf_eq_zero {N : ℕ} (P : Setting N) (S : Finset (Fin N)) :
    wordOf P S = (fun _ => 0) ↔ S = ∅ := by
  constructor
  · intro h
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    exact (mem_iff P S j).1 hj (by rw [h])
  · intro h; subst h; funext j; simp [wordOf]

lemma sum_succ_ind (b : Fin 4) :
    (∑ a : Fin 3, (if (⟨a.val + 1, by omega⟩ : Fin 4) = b then (3 : ℝ) else 0)) =
      if b = 0 then 0 else 3 := by
  have e : ∀ a : Fin 3, (⟨a.val + 1, by omega⟩ : Fin 4) = a.succ := fun a => rfl
  simp only [e]
  refine Fin.cases ?_ (fun c => ?_) b
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_inj, Fin.succ_ne_zero]

lemma factor {N : ℕ} (Q : Word N) (P : Setting N) (S : Finset (Fin N)) :
    (if wordOf P S = Q then (3 : ℝ) ^ S.card else 0) =
      ∏ j, (if j ∈ S then (if (⟨(P j).val + 1, by omega⟩ : Fin 4) = Q j then (3 : ℝ) else 0)
        else (if Q j = 0 then 1 else 0)) := by
  classical
  by_cases h : wordOf P S = Q
  · rw [if_pos h]
    have : ∀ j, (if j ∈ S then (if (⟨(P j).val + 1, by omega⟩ : Fin 4) = Q j then (3 : ℝ) else 0)
        else (if Q j = 0 then 1 else 0)) = if j ∈ S then 3 else 1 := by
      intro j
      have hj := congrFun h j
      unfold wordOf at hj
      by_cases hs : j ∈ S
      · simp only [hs, if_true] at hj ⊢; rw [if_pos hj]
      · simp only [hs, if_false] at hj ⊢; rw [if_pos hj.symm]
    rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_ite]
    simp [Finset.filter_mem_eq_inter]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, wordOf P S j ≠ Q j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold wordOf at hj
    by_cases hs : j ∈ S
    · simp only [hs, if_true] at hj ⊢; rw [if_neg hj]
    · simp only [hs, if_false] at hj ⊢; rw [if_neg (Ne.symm hj)]

lemma count {N : ℕ} (Q : Word N) :
    (∑ P : Setting N, ∑ S : Finset (Fin N), (if wordOf P S = Q then (3 : ℝ) ^ S.card else 0))
      = 3 ^ N := by
  classical
  rw [Finset.sum_comm]
  simp_rw [factor Q]
  have h1 : ∀ S : Finset (Fin N),
      (∑ P : Setting N, ∏ j, (if j ∈ S then
        (if (⟨(P j).val + 1, by omega⟩ : Fin 4) = Q j then (3 : ℝ) else 0)
        else (if Q j = 0 then 1 else 0))) =
      ∏ j, (if j ∈ S then (if Q j = 0 then (0:ℝ) else 3) else (if Q j = 0 then 3 else 0)) := by
    intro S
    refine (Fintype.prod_sum (fun (j : Fin N) (a : Fin 3) => (if j ∈ S then
        (if (⟨a.val + 1, by omega⟩ : Fin 4) = Q j then (3 : ℝ) else 0)
        else (if Q j = 0 then 1 else 0)))).symm.trans ?_
    apply Finset.prod_congr rfl
    intro j _
    by_cases hs : j ∈ S
    · simp only [hs, if_true]; exact sum_succ_ind (Q j)
    · simp only [hs, if_false]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun S _ => h1 S)]
  have h2 : ∀ S : Finset (Fin N),
      ∏ j, (if j ∈ S then (if Q j = 0 then (0:ℝ) else 3) else (if Q j = 0 then 3 else 0)) =
      (∏ j ∈ S, (if Q j = 0 then (0:ℝ) else 3)) *
        ∏ j ∈ Finset.univ \ S, (if Q j = 0 then (3:ℝ) else 0) := by
    intro S
    rw [Finset.prod_ite]
    congr 1
    · congr 1; ext j; simp
    · congr 1; ext j; simp
  rw [Finset.sum_congr rfl (fun S _ => h2 S)]
  rw [← Finset.powerset_univ, ← Finset.prod_add]
  have : ∀ j, (if Q j = 0 then (0:ℝ) else 3) + (if Q j = 0 then 3 else 0) = 3 := by
    intro j; split_ifs <;> norm_num
  simp [this]

noncomputable def G {N : ℕ} (ρ : Operator N) (Q : Word N) : ℝ :=
  if Q = (fun _ => 0) then 0 else pauliCoeff ρ Q ^ 2

lemma h1 {N : ℕ} (ρ : Operator N) (P : Setting N) (S : Finset (Fin N)) :
    (if S = ∅ then 0 else (3 : ℝ) ^ S.card * basisCoeff ρ P S ^ 2) =
      ∑ Q : Word N, (if wordOf P S = Q then (3 : ℝ) ^ S.card else 0) * G ρ Q := by
  classical
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hb : basisCoeff ρ P S = pauliCoeff ρ (wordOf P S) := rfl
  by_cases hS : S = ∅
  · rw [if_pos hS, G, if_pos ((wordOf_eq_zero P S).2 hS), mul_zero]
  · rw [if_neg hS, G, if_neg (fun h => hS ((wordOf_eq_zero P S).1 h)), hb]

lemma influence_sum {N : ℕ} (ρ : Operator N) :
    ∑ P : Setting N, pauliInfluence ρ P = 3 ^ N * totalPauliEnergy ρ := by
  classical
  unfold pauliInfluence
  simp_rw [h1]
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, count, ← Finset.mul_sum]
  rfl

end PMAux.LV2

open PMAux.LV2 in
theorem solution (N : ℕ) (hN : 1 ≤ N)
    (ρ : Operator N) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧
      (3 : ℝ)^(-(i : ℤ)) / (N : ℝ) ≤
        ((Finset.univ.filter (fun P : Setting N =>
          (3 : ℝ)^((i : ℤ) - 2) * totalPauliEnergy ρ ≤ pauliInfluence ρ P)).card : ℝ) /
          (3 : ℝ)^N := by
  classical
  have hcard : Fintype.card (Setting N) = 3 ^ N := by simp [Setting]
  let e : Setting N ≃ Fin (3 ^ N) := Fintype.equivFinOfCardEq hcard
  have hk : 2 ≤ 3 ^ N := by
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hnn : ∀ P, 0 ≤ pauliInfluence ρ P := by
    intro P; unfold pauliInfluence
    apply Finset.sum_nonneg; intro S _; split_ifs <;> positivity
  have hmean : totalPauliEnergy ρ ≤
      (∑ x : Fin (3 ^ N), pauliInfluence ρ (e.symm x)) / ((3 ^ N : ℕ) : ℝ) := by
    rw [Equiv.sum_comp e.symm (fun P => pauliInfluence ρ P), influence_sum]
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨i, hi1, hiN, hi⟩ := PauliMixedness.Randomized.levin_work_investment (3 ^ N) hk
    (fun x => pauliInfluence ρ (e.symm x)) (totalPauliEnergy ρ) (fun x => hnn _) hmean
  have hceil : ⌈Real.log (((3 ^ N : ℕ) : ℝ)) / Real.log 3⌉₊ = N := by
    push_cast
    rw [Real.log_pow, mul_div_assoc, div_self (by positivity), mul_one, Nat.ceil_natCast]
  rw [hceil] at hiN hi
  refine ⟨i, hi1, hiN, ?_⟩
  have hc : ((Finset.univ.filter (fun x : Fin (3 ^ N) =>
      (3 : ℝ)^((i : ℤ) - 2) * totalPauliEnergy ρ ≤ pauliInfluence ρ (e.symm x))).card) =
      (Finset.univ.filter (fun P : Setting N =>
        (3 : ℝ)^((i : ℤ) - 2) * totalPauliEnergy ρ ≤ pauliInfluence ρ P)).card := by
    apply Finset.card_bij (fun x _ => e.symm x)
    · intro x hx; simpa using hx
    · intro x _ y _ h; exact e.symm.injective h
    · intro P hP; exact ⟨e P, by simpa using hP, by simp⟩
  rw [hc] at hi
  push_cast at hi
  exact hi
