-- Prove2me | solution 1 for LindbladShallow.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:33:15.97374+00:00
-- url     : https://prove2.me/submissions/5c675842-6d32-4054-9891-ad8ce4d877a4

import Mathlib
import Definitions.hex_f9.hex_60.Def_LindbladShallow_dnorm
import Definitions.hex_e7.hex_8d.Def_LindbladShallow_extendPriv

open scoped Matrix ComplexOrder

open LindbladShallow

private theorem orderedProd_append_singleton' {n : Type*} [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    orderedProd (l ++ [A]) = A * orderedProd l := by
  simp [orderedProd, List.foldl_append]

private theorem filter_lt_finRange (L t : ℕ) (ht : t ≤ L) :
    (List.finRange L).filter (fun i => decide (i.val < t)) =
      (List.finRange t).map (Fin.castLE ht) := by
  induction L generalizing t with
  | zero =>
    have : t = 0 := by omega
    subst this
    simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    rcases Nat.lt_or_ge t (n + 1) with h | h
    · have htn : t ≤ n := by omega
      have h1 : List.filter ((fun i : Fin (n + 1) => decide (i.val < t)) ∘ Fin.castSucc)
          (List.finRange n) = List.filter (fun i : Fin n => decide (i.val < t)) (List.finRange n) := by
        rfl
      rw [h1, ih t htn, List.map_map]
      have h2 : List.filter (fun i : Fin (n + 1) => decide (i.val < t)) [Fin.last n] = [] := by
        simp [Fin.last]; omega
      rw [h2, List.append_nil]
      rfl
    · have htn : t = n + 1 := by omega
      subst htn
      have h1 : List.filter ((fun i : Fin (n + 1) => decide (i.val < n + 1)) ∘ Fin.castSucc)
          (List.finRange n) = List.finRange n := by
        rw [List.filter_eq_self]
        intro a _
        simp
      rw [h1]
      have h2 : List.filter (fun i : Fin (n + 1) => decide (i.val < n + 1)) [Fin.last n] =
          [Fin.last n] := by
        simp
      rw [h2, ← List.finRange_succ_last]
      simp

private theorem key42 {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} {κ : Fin L → Type*}
    [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (j : Fin L) (Sj : Matrix (ι ⊕ κ j) (ι ⊕ κ j) ℂ) (Vj : Matrix ι ι ℂ) (γj : Matrix (κ j) ι ℂ)
    (hSγ : Sj * Matrix.fromRows (1 : Matrix ι ι ℂ) γj = Matrix.fromRows Vj γj)
    (W : Matrix ι ι ℂ) (G : Matrix (Σ k, κ k) ι ℂ) (hG : ∀ y x, G ⟨j, y⟩ x = (γj * W) y x) :
    extendPriv j Sj * Matrix.fromRows W G = Matrix.fromRows (Vj * W) G := by
  have h2 : Sj * Matrix.fromRows W (γj * W) = Matrix.fromRows (Vj * W) (γj * W) := by
    have e1 : Matrix.fromRows W (γj * W) = Matrix.fromRows (1 : Matrix ι ι ℂ) γj * W := by
      rw [Matrix.fromRows_mul, Matrix.one_mul]
    rw [e1, ← Matrix.mul_assoc, hSγ, Matrix.fromRows_mul]
  ext p x
  rcases p with a | ⟨k, y'⟩
  · have := congrFun (congrFun h2 (Sum.inl a)) x
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at this
    simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] at this
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    rw [← this]
    congr 1
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp [extendPriv, hG]
    · intro k _ hk
      simp [extendPriv, hk]
    · simp
  · by_cases hk : k = j
    · subst hk
      have := congrFun (congrFun h2 (Sum.inr y')) x
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at this
      simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] at this
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      rw [hG, ← this]
      congr 1
      · simp [extendPriv]
      · rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single k]
        · simp [extendPriv, hG]
        · intro k' _ hk'
          simp [extendPriv, hk']
        · simp
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have h0 : ∑ b : ι, extendPriv j Sj (Sum.inr ⟨k, y'⟩) (Sum.inl b) * W b x = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [extendPriv, hk]
      rw [h0, zero_add, Fintype.sum_sigma, Finset.sum_eq_single k]
      · simp [extendPriv, hk]
      · intro k' _ hk'
        apply Finset.sum_eq_zero
        intro y _
        have hk'' : ¬ k = k' := fun h => hk' h.symm
        simp [extendPriv, hk, hk'']
      · simp

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} {κ : Fin L → Type*}
    [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (S : ∀ j, Matrix (ι ⊕ κ j) (ι ⊕ κ j) ℂ) (V : Fin L → Matrix ι ι ℂ)
    (γ : ∀ j, Matrix (κ j) ι ℂ) (hS : ∀ j, S j ∈ Matrix.unitaryGroup (ι ⊕ κ j) ℂ)
    (hSγ : ∀ j, S j * Matrix.fromRows 1 (γ j) = Matrix.fromRows (V j) (γ j)) :
    let Γ : Matrix (Σ k, κ k) ι ℂ := fun p x =>
      (γ p.1 * orderedProd (((List.finRange L).filter fun i => i < p.1).map V)) p.2 x
    orderedProd (List.ofFn fun j => extendPriv j (S j)) * Matrix.fromRows 1 Γ =
      Matrix.fromRows (orderedProd (List.ofFn V)) Γ := by
  intro Γ
  have hfilt : ∀ j : Fin L, ((List.finRange L).filter fun i => decide (i < j)) =
      (List.finRange j.val).map (Fin.castLE j.isLt.le) := by
    intro j
    rw [← filter_lt_finRange L j.val j.isLt.le]
    congr 1
  have hpre : ∀ t (ht : t ≤ L),
      orderedProd (((List.finRange t).map (Fin.castLE ht)).map fun j => extendPriv j (S j)) *
          Matrix.fromRows (1 : Matrix ι ι ℂ) Γ =
        Matrix.fromRows (orderedProd (((List.finRange t).map (Fin.castLE ht)).map V)) Γ := by
    intro t
    induction t with
    | zero => intro ht; simp [orderedProd]
    | succ t ih =>
      intro ht
      have htL : t < L := ht
      have hsplit : (List.finRange (t + 1)).map (Fin.castLE ht) =
          (List.finRange t).map (Fin.castLE htL.le) ++ [⟨t, htL⟩] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map]
        rfl
      rw [hsplit, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        orderedProd_append_singleton', orderedProd_append_singleton', Matrix.mul_assoc,
        ih htL.le]
      apply key42 ⟨t, htL⟩ (S ⟨t, htL⟩) (V ⟨t, htL⟩) (γ ⟨t, htL⟩) (hSγ ⟨t, htL⟩)
      intro y x
      show (γ ⟨t, htL⟩ * orderedProd (((List.finRange L).filter fun i => i < ⟨t, htL⟩).map V)) y x = _
      rw [hfilt ⟨t, htL⟩]
  have := hpre L le_rfl
  have hid : (List.finRange L).map (Fin.castLE (le_refl L)) = List.finRange L := by
    conv_rhs => rw [← List.map_id (List.finRange L)]
    rfl
  rw [hid] at this
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact this
