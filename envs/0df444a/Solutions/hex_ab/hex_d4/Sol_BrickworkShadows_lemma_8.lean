-- Prove2me | solution 1 for BrickworkShadows.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:36:12.581123+00:00
-- url     : https://prove2.me/submissions/4ff1c684-b3f9-463a-96e7-d0e57133ed7d

import Mathlib
import Definitions.hex_c8.hex_3f.Def_BrickworkShadows_SymProjector

/-!
# Lemma 8 of arXiv:2211.09835v2: `Tr₃ P_sym3 = ((d + 2)/6)(1 + F)`

The symmetric projector is `(1/6) Σ_{π ∈ S₃} P_π` and the partial trace is linear, so it is enough
to compute `Tr₃ P_π` for the six permutations `π` of `Fin 3`:

* `Tr₃ P_id = d • 1` and `Tr₃ P_(0 1) = d • F` (the traced index is free);
* `Tr₃ P_(0 2) = Tr₃ P_(1 2) = 1` and `Tr₃ P_(0 1 2) = Tr₃ P_(0 2 1) = F`
  (the traced index is tied to one row index and one column index).

Adding the six contributions gives `(1/6)((d + 2) • 1 + (d + 2) • F)`.
-/

open BrickworkShadows

namespace BrickworkShadowsLemma8

/-- The six elements of `S₃`: the identity, the three transpositions and the two 3-cycles. -/
theorem univ_perm3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  decide

/-- A sum over `S₃` written out as six terms. -/
theorem sum_perm3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ π, f π = f 1 + (f (Equiv.swap 0 1) + (f (Equiv.swap 0 2) + (f (Equiv.swap 1 2)
      + (f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1))))) := by
  rw [univ_perm3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- Equality of a triple with a permuted triple, coordinate by coordinate. -/
theorem vec3_eq_comp_iff {α : Type*} (a0 a1 a2 : α) (b : Fin 3 → α) (π : Equiv.Perm (Fin 3)) :
    (![a0, a1, a2] = b ∘ π) ↔ a0 = b (π 0) ∧ a1 = b (π 1) ∧ a2 = b (π 2) := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The partial trace is additive. -/
theorem ptrace3_add (d : ℕ) (X Y : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) :
    ptrace3 d (X + Y) = ptrace3 d X + ptrace3 d Y := by
  ext x y
  simp only [ptrace3, Matrix.add_apply, Finset.sum_add_distrib]

/-- The partial trace commutes with scalars. -/
theorem ptrace3_smul (d : ℕ) (c : ℂ) (X : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) :
    ptrace3 d (c • X) = c • ptrace3 d X := by
  ext x y
  simp only [ptrace3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Entries of the partial trace of the permutation operator of `π`, where `π` sends
`0, 1, 2` to `i, j, k`. -/
theorem ptrace3_permOp_apply (d : ℕ) (π : Equiv.Perm (Fin 3)) (i j k : Fin 3)
    (hi : π 0 = i) (hj : π 1 = j) (hk : π 2 = k) (x y : Fin d × Fin d) :
    ptrace3 d (permOp d π) x y =
      ∑ z : Fin d, if x.1 = ![y.1, y.2, z] i ∧ x.2 = ![y.1, y.2, z] j ∧
        z = ![y.1, y.2, z] k then (1 : ℂ) else 0 := by
  subst hi hj hk
  unfold ptrace3 permOp
  exact Finset.sum_congr rfl fun z _ => if_congr (vec3_eq_comp_iff _ _ _ _ _) rfl rfl

/-- Summing over an index that the summand does not constrain gives a factor `d`. -/
theorem sum_ite_free {d : ℕ} (p q : Prop) [Decidable p] [Decidable q] :
    (∑ z : Fin d, if p ∧ q ∧ z = z then (1 : ℂ) else 0) = (d : ℂ) * if p ∧ q then 1 else 0 := by
  have h : ∀ z : Fin d, (if p ∧ q ∧ z = z then (1 : ℂ) else 0) = if p ∧ q then 1 else 0 :=
    fun z => if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl⟩⟩ rfl rfl
  rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Summing out an index that is tied to both `u` and `v` leaves the constraint `u = v`. -/
theorem sum_ite_link {d : ℕ} (u v : Fin d) :
    (∑ z : Fin d, if u = z ∧ z = v then (1 : ℂ) else 0) = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl]
    have h : ∀ z : Fin d, (if u = z ∧ z = u then (1 : ℂ) else 0) = if z = u then 1 else 0 :=
      fun z => if_congr ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_ite_eq' Finset.univ u,
      if_pos (Finset.mem_univ u)]
  · rw [if_neg huv]
    exact Finset.sum_eq_zero fun z _ => if_neg fun h => huv (h.1.trans h.2)

/-- `sum_ite_link` with a side condition in the middle. -/
theorem sum_ite_link_left {d : ℕ} (u v : Fin d) (p : Prop) [Decidable p] :
    (∑ z : Fin d, if u = z ∧ p ∧ z = v then (1 : ℂ) else 0) = if u = v ∧ p then 1 else 0 := by
  by_cases hp : p
  · have h : ∀ z : Fin d, (if u = z ∧ p ∧ z = v then (1 : ℂ) else 0) =
        if u = z ∧ z = v then 1 else 0 :=
      fun z => if_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hp, h.2⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl fun z _ => h z, sum_ite_link]
    exact if_congr ⟨fun h => ⟨h, hp⟩, fun h => h.1⟩ rfl rfl
  · rw [if_neg fun h => hp h.2]
    exact Finset.sum_eq_zero fun z _ => if_neg fun h => hp h.2.1

/-- `sum_ite_link` with a side condition in front. -/
theorem sum_ite_link_right {d : ℕ} (u v : Fin d) (p : Prop) [Decidable p] :
    (∑ z : Fin d, if p ∧ u = z ∧ z = v then (1 : ℂ) else 0) = if p ∧ u = v then 1 else 0 := by
  by_cases hp : p
  · have h : ∀ z : Fin d, (if p ∧ u = z ∧ z = v then (1 : ℂ) else 0) =
        if u = z ∧ z = v then 1 else 0 :=
      fun z => if_congr ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl fun z _ => h z, sum_ite_link]
    exact if_congr ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩ rfl rfl
  · rw [if_neg fun h => hp h.1]
    exact Finset.sum_eq_zero fun z _ => if_neg fun h => hp h.1

/-- Entries of the identity on `ℂ^d ⊗ ℂ^d`. -/
theorem one_apply_pair {d : ℕ} (x y : Fin d × Fin d) :
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) x y =
      if x.1 = y.1 ∧ x.2 = y.2 then 1 else 0 := by
  rw [Matrix.one_apply]
  exact if_congr Prod.ext_iff rfl rfl

/-- Entries of the flip on `ℂ^d ⊗ ℂ^d`. -/
theorem swapOp_apply_pair {d : ℕ} (x y : Fin d × Fin d) :
    swapOp (Fin d) x y = if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0 := rfl

/-- `Tr₃ P_id = d • 1`. -/
theorem ptrace3_permOp_one (d : ℕ) :
    ptrace3 d (permOp d 1) = (d : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  ext x y
  rw [ptrace3_permOp_apply d 1 0 1 2 rfl rfl rfl, Matrix.smul_apply, one_apply_pair, smul_eq_mul]
  exact sum_ite_free (x.1 = y.1) (x.2 = y.2)

/-- `Tr₃ P_(0 1) = d • F`. -/
theorem ptrace3_permOp_swap01 (d : ℕ) :
    ptrace3 d (permOp d (Equiv.swap 0 1)) = (d : ℂ) • swapOp (Fin d) := by
  ext x y
  rw [ptrace3_permOp_apply d _ 1 0 2 (by decide) (by decide) (by decide), Matrix.smul_apply,
    swapOp_apply_pair, smul_eq_mul]
  exact sum_ite_free (x.1 = y.2) (x.2 = y.1)

/-- `Tr₃ P_(0 2) = 1`. -/
theorem ptrace3_permOp_swap02 (d : ℕ) :
    ptrace3 d (permOp d (Equiv.swap 0 2)) = 1 := by
  ext x y
  rw [ptrace3_permOp_apply d _ 2 1 0 (by decide) (by decide) (by decide), one_apply_pair]
  exact sum_ite_link_left x.1 y.1 (x.2 = y.2)

/-- `Tr₃ P_(1 2) = 1`. -/
theorem ptrace3_permOp_swap12 (d : ℕ) :
    ptrace3 d (permOp d (Equiv.swap 1 2)) = 1 := by
  ext x y
  rw [ptrace3_permOp_apply d _ 0 2 1 (by decide) (by decide) (by decide), one_apply_pair]
  exact sum_ite_link_right x.2 y.2 (x.1 = y.1)

/-- `Tr₃ P_(0 1 2) = F`. -/
theorem ptrace3_permOp_cycle012 (d : ℕ) :
    ptrace3 d (permOp d (Equiv.swap 0 1 * Equiv.swap 1 2)) = swapOp (Fin d) := by
  ext x y
  rw [ptrace3_permOp_apply d _ 1 2 0 (by decide) (by decide) (by decide), swapOp_apply_pair]
  exact sum_ite_link_right x.2 y.1 (x.1 = y.2)

/-- `Tr₃ P_(0 2 1) = F`. -/
theorem ptrace3_permOp_cycle021 (d : ℕ) :
    ptrace3 d (permOp d (Equiv.swap 1 2 * Equiv.swap 0 1)) = swapOp (Fin d) := by
  ext x y
  rw [ptrace3_permOp_apply d _ 2 0 1 (by decide) (by decide) (by decide), swapOp_apply_pair]
  exact sum_ite_link_left x.1 y.2 (x.2 = y.1)

/-- Lemma 8 for every `d`: `Tr₃ P_sym3 = ((d + 2)/6)(1 + F)`. -/
theorem ptrace3_symProj3 (d : ℕ) :
    ptrace3 d (symProj3 d) = (((d : ℂ) + 2) / 6) • (1 + swapOp (Fin d)) := by
  unfold symProj3
  rw [ptrace3_smul, sum_perm3, ptrace3_add, ptrace3_add, ptrace3_add, ptrace3_add, ptrace3_add,
    ptrace3_permOp_one, ptrace3_permOp_swap01, ptrace3_permOp_swap02, ptrace3_permOp_swap12,
    ptrace3_permOp_cycle012, ptrace3_permOp_cycle021]
  module

end BrickworkShadowsLemma8

/-- arXiv:2211.09835v2, Lemma 8, p. 22: on three copies of `ℂ^d` (`d ≥ 1`), the partial trace over the
third copy of the projector onto the symmetric subspace is `Tr₃ P_sym3 = ((d + 2)/6)(1 + F)`, with
`F` the flip of the remaining two copies.

The hypothesis `1 ≤ d` is not needed: the identity holds for every `d`, see
`BrickworkShadowsLemma8.ptrace3_symProj3`. -/
theorem solution (d : ℕ) (hd : 1 ≤ d) :
    ptrace3 d (symProj3 d) = (((d : ℂ) + 2) / 6) • (1 + swapOp (Fin d)) :=
  BrickworkShadowsLemma8.ptrace3_symProj3 d
