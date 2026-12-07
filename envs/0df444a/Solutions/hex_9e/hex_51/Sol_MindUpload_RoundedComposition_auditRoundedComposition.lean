-- Prove2me | solution 1 for MindUpload.RoundedComposition.auditRoundedComposition
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:08:28.580767+00:00
-- url     : https://prove2.me/submissions/d07f1c63-d040-44d4-bd73-0119c5ca18ed

import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Forall2

theorem solution (n d : ℤ) (p : List (ℤ × ℤ))
    (_hp : 0 < n) (hd : 0 < d) :
    let lo := fun w : ℤ × ℤ => max 0 ((n*w.1-1)/d+1)
    let hi := fun w : ℤ × ℤ => min n ((n*w.2-1)/d)
    let valid := fun w : ℤ × ℤ => fun k : ℤ =>
      0 ≤ k ∧ k ≤ n ∧ n*w.1 ≤ k*d ∧ k*d < n*w.2
    (∃ v : List ℤ, List.Forall₂ valid p v ∧ v.sum = n) ↔
    (∀ w ∈ p, lo w ≤ hi w) ∧ (p.map lo).sum ≤ n ∧ n ≤ (p.map hi).sum := by
  intro lo hi valid
  have hv : ∀ w k, valid w k ↔ lo w ≤ k ∧ k ≤ hi w := by
    intro w k
    have e1 : (n*w.1-1)/d < k ↔ n*w.1 - 1 < k*d := Int.ediv_lt_iff_lt_mul hd
    have e2 : k ≤ (n*w.2-1)/d ↔ k*d ≤ n*w.2-1 := Int.le_ediv_iff_mul_le hd
    have e3 : (n*w.1-1)/d + 1 ≤ k ↔ (n*w.1-1)/d < k := by omega
    show (0 ≤ k ∧ k ≤ n ∧ n*w.1 ≤ k*d ∧ k*d < n*w.2) ↔
      max 0 ((n*w.1-1)/d+1) ≤ k ∧ k ≤ min n ((n*w.2-1)/d)
    clear e3
    omega
  have hsum : ∀ q : List (ℤ × ℤ), (∀ w ∈ q, lo w ≤ hi w) → (q.map lo).sum ≤ (q.map hi).sum := by
    intro q
    induction q with
    | nil => intro _; simp
    | cons w q ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      have a := h w (List.mem_cons_self ..)
      have b := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega
  have key : ∀ (q : List (ℤ × ℤ)) (s : ℤ), (∃ v : List ℤ, List.Forall₂ valid q v ∧ v.sum = s) ↔
      (∀ w ∈ q, lo w ≤ hi w) ∧ (q.map lo).sum ≤ s ∧ s ≤ (q.map hi).sum := by
    intro q
    induction q with
    | nil =>
      intro s
      simp only [List.forall₂_nil_left_iff, exists_eq_left, List.sum_nil, List.map_nil,
        List.not_mem_nil, false_imp_iff, implies_true, true_and]
      omega
    | cons w q ih =>
      intro s
      simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons]
      constructor
      · rintro ⟨v, hv2, hs⟩
        cases hv2 with
        | cons h1 h2 =>
          rename_i k v'
          have I := (ih v'.sum).1 ⟨v', h2, rfl⟩
          rw [hv] at h1
          simp only [List.sum_cons] at hs
          obtain ⟨I1, I2, I3⟩ := I
          exact ⟨⟨by omega, I1⟩, by omega, by omega⟩
      · rintro ⟨⟨hw, hq⟩, h2, h3⟩
        have hle := hsum q hq
        obtain ⟨k, k1, k2, k3⟩ : ∃ k, lo w ≤ k ∧ s - (q.map hi).sum ≤ k ∧
            (k = lo w ∨ k = s - (q.map hi).sum) :=
          ⟨max (lo w) (s - (q.map hi).sum), by omega⟩
        obtain ⟨v', hv', hs'⟩ := (ih (s - k)).2 ⟨hq, by omega, by omega⟩
        refine ⟨k :: v', List.Forall₂.cons ((hv w k).2 ⟨k1, by omega⟩) hv', ?_⟩
        simp only [List.sum_cons]; omega
  exact key p n
