-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_complete_code_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:44:54.863139+00:00
-- url     : https://prove2.me/submissions/ccd588aa-c53f-471e-8410-19e06689e18e

import Mathlib

namespace CCAux

lemma half_card {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (σ : α → α)
    (hσ : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x, σ (σ x) = x) (hswap : ∀ x ∈ S, (P (σ x) ↔ ¬ P x)) :
    2 * (S.filter P).card = S.card := by
  have h : (S.filter P).card = (S.filter fun x => ¬ P x).card := by
    apply Finset.card_nbij' σ σ
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
      exact ⟨hσ x hx.1, fun h' => ((hswap x hx.1).1 h') hx.2⟩
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
      exact ⟨hσ x hx.1, (hswap x hx.1).2 hx.2⟩
    · intro x _; exact hinv x
    · intro x _; exact hinv x
  have := Finset.card_filter_add_card_filter_not (s := S) P
  omega

def tog {k : ℕ} (t : Fin k) (c : Fin k → Bool) : Fin k → Bool := Function.update c t (!c t)

lemma tog_tog {k : ℕ} (t : Fin k) (c : Fin k → Bool) : tog t (tog t c) = c := by
  funext i
  by_cases h : i = t
  · subst h; simp [tog]
  · simp [tog, Function.update_of_ne h]

lemma tog_ne {k : ℕ} (t : Fin k) (c : Fin k → Bool) (i : Fin k) (h : i ≠ t) : tog t c i = c i := by
  simp [tog, Function.update_of_ne h]

lemma tog_eq {k : ℕ} (t : Fin k) (c : Fin k → Bool) : tog t c t = !c t := by
  simp [tog]

end CCAux

open CCAux in
theorem solution (k : ℕ) (hk : 2 ≤ k) (r r' : Fin k) (hrr : r ≠ r') :
    ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun c => c ⟨0, by omega⟩ = true ∧ ∃ i, c i = false)).card = 2 ^ (k - 1) - 1 ∧
    ∑ c ∈ (Finset.univ : Finset (Fin k → Bool)).filter
        (fun c => c ⟨0, by omega⟩ = true ∧ ∃ i, c i = false),
      (1 - (if c r then (1 : ℝ) else -1) * (if c r' then (1 : ℝ) else -1)) / 2 =
      (2 : ℝ) ^ (k - 2) := by
  set z : Fin k := ⟨0, by omega⟩ with hz
  set A := (Finset.univ : Finset (Fin k → Bool)).filter (fun c => c z = true) with hA
  have hAcard : A.card = 2 ^ (k - 1) := by
    have h := half_card (Finset.univ : Finset (Fin k → Bool)) (fun c => c z = true) (tog z)
      (fun _ _ => Finset.mem_univ _) (tog_tog z) (fun c _ => by simp [tog_eq])
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [← hA] at h
    omega
  set cols := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun c => c z = true ∧ ∃ i, c i = false) with hcols
  have hsplit : cols = A.erase (fun _ => true) := by
    ext c
    simp only [hcols, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h1, i, hi⟩
      refine ⟨fun h => ?_, h1⟩
      rw [h] at hi; simp at hi
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      by_contra hc
      push Not at hc
      apply h1; funext i; simpa using hc i
  have htrue : (fun _ => true : Fin k → Bool) ∈ A := by simp [hA]
  refine ⟨?_, ?_⟩
  · rw [hsplit, Finset.card_erase_of_mem htrue, hAcard]
  · -- choose a toggle coordinate t ∈ {r, r'} different from 0
    obtain ⟨t, u, htu, htz, hset⟩ : ∃ t u : Fin k, t ≠ u ∧ t ≠ z ∧
        ((t = r ∧ u = r') ∨ (t = r' ∧ u = r)) := by
      by_cases h : r = z
      · exact ⟨r', r, Ne.symm hrr, fun h' => hrr (h.trans h'.symm), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨r, r', hrr, h, Or.inl ⟨rfl, rfl⟩⟩
    have hdiff : ∀ c : Fin k → Bool, (c r ≠ c r') ↔ (c t ≠ c u) := by
      intro c; rcases hset with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> [rfl; exact ne_comm]
    set D := A.filter (fun c => c r ≠ c r') with hD
    have hDcard : 2 * D.card = A.card := by
      apply half_card A (fun c => c r ≠ c r') (tog t)
      · intro c hc
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rw [tog_ne t c z (Ne.symm htz)]; exact hc
      · exact tog_tog t
      · intro c _
        rw [hdiff, hdiff, tog_eq, tog_ne t c u (Ne.symm htu)]
        cases c t <;> cases c u <;> simp
    have hterm : ∀ c : Fin k → Bool,
        (1 - (if c r then (1 : ℝ) else -1) * (if c r' then (1 : ℝ) else -1)) / 2 =
          if c r ≠ c r' then 1 else 0 := by
      intro c; cases c r <;> cases c r' <;> norm_num
    simp only [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : cols.filter (fun c => c r ≠ c r') = D := by
      rw [hsplit, hD]
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨⟨fun hc => ?_, h⟩, h'⟩
        rw [hc] at h'; exact h' rfl
    rw [hfilt]
    have hD2 : D.card = 2 ^ (k - 2) := by
      rw [hAcard] at hDcard
      have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
      omega
    rw [hD2]; push_cast; rfl
