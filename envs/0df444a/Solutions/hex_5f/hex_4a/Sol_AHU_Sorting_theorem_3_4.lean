-- Prove2me | solution 1 for AHU.Sorting.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:20:35.44415+00:00
-- url     : https://prove2.me/submissions/db53543e-ffef-439a-a4f6-85f7d9534731

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_8f.hex_c9.Def_AHU_Sorting_Sorts
open AHU.Sorting

/-- **Theorem 3.4** (Aho–Hopcroft–Ullman 1974, p. 86). Any decision tree that sorts `n` distinct
elements has height at least `log₂ n!`. -/
theorem solution (n : ℕ) (T : DecisionTree n (Equiv.Perm (Fin n))) (hT : Sorts T) :
    Real.logb 2 (n.factorial : ℝ) ≤ (T.height : ℝ) := by
  classical
  have key : ∀ T' : DecisionTree n (Equiv.Perm (Fin n)), ∃ S : Finset (Equiv.Perm (Fin n)),
      S.card ≤ 2 ^ T'.height ∧ ∀ a : Fin n → Fin n, T'.eval a ∈ S := by
    intro T'
    induction T' with
    | leaf b =>
      exact ⟨{b}, by simp [DecisionTree.height, DecisionTree.toBinTree, BinTree.height],
        fun a => by simp [DecisionTree.eval]⟩
    | node i j l r ihl ihr =>
      obtain ⟨Sl, hl, hal⟩ := ihl
      obtain ⟨Sr, hr, har⟩ := ihr
      refine ⟨Sl ∪ Sr, ?_, fun a => ?_⟩
      · have hh : (DecisionTree.node i j l r).height = max l.height r.height + 1 := rfl
        rw [hh, pow_succ]
        calc (Sl ∪ Sr).card ≤ Sl.card + Sr.card := Finset.card_union_le _ _
          _ ≤ 2 ^ l.height + 2 ^ r.height := Nat.add_le_add hl hr
          _ ≤ 2 ^ max l.height r.height + 2 ^ max l.height r.height :=
            Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
              (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
          _ = 2 ^ max l.height r.height * 2 := by ring
      · simp only [DecisionTree.eval]
        split_ifs
        · exact Finset.mem_union_left _ (hal a)
        · exact Finset.mem_union_right _ (har a)
  obtain ⟨S, hS, hmem⟩ := key T
  have hinj : Function.Injective (fun τ : Equiv.Perm (Fin n) => T.eval (⇑τ)) := by
    intro τ₁ τ₂ h
    have h1 := hT (Fin n) (⇑τ₁) τ₁.injective
    have h2 := hT (Fin n) (⇑τ₂) τ₂.injective
    simp only at h
    rw [h] at h1
    have hr1 : Set.range (⇑τ₁ ∘ ⇑(T.eval ⇑τ₂)) = Set.univ :=
      (τ₁.surjective.comp (T.eval ⇑τ₂).surjective).range_eq
    have hr2 : Set.range (⇑τ₂ ∘ ⇑(T.eval ⇑τ₂)) = Set.univ :=
      (τ₂.surjective.comp (T.eval ⇑τ₂).surjective).range_eq
    have heq := (h1.range_inj h2).1 (hr1.trans hr2.symm)
    refine Equiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (T.eval ⇑τ₂).surjective x
    exact congrFun heq y
  have hcard : n.factorial ≤ 2 ^ T.height := by
    calc n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
          simp [Fintype.card_perm]
      _ ≤ S.card := Finset.card_le_card_of_injOn _ (by intro τ _; exact hmem τ) hinj.injOn
      _ ≤ _ := hS
  have hpos : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc Real.logb 2 (n.factorial : ℝ) ≤ Real.logb 2 ((2:ℝ) ^ T.height) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hcard)
    _ = T.height := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]


