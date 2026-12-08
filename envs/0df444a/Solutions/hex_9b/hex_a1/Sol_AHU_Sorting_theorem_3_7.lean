-- Prove2me | solution 1 for AHU.Sorting.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T19:08:41.144261+00:00
-- url     : https://prove2.me/submissions/5e35d9d4-a2dc-494b-9cfc-fc4535a03589

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_8f.hex_c9.Def_AHU_Sorting_Sorts
import Definitions.hex_43.hex_c3.Def_AHU_Sorting_DecisionTree_expectedDepth

namespace AHUSortingAux

open AHU.Sorting AHU.Sorting.DecisionTree Finset

/-- Splitting inequality: `m ln m ≤ m₁ ln m₁ + m₂ ln m₂ + m ln 2` for `m = m₁ + m₂`. -/
lemma split_ineq (m₁ m₂ : ℕ) :
    ((m₁ + m₂ : ℕ) : ℝ) * Real.log ((m₁ + m₂ : ℕ) : ℝ) ≤
      (m₁ : ℝ) * Real.log m₁ + (m₂ : ℝ) * Real.log m₂ + ((m₁ + m₂ : ℕ) : ℝ) * Real.log 2 := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos m₁ with h1 | h1
  · subst h1
    simp only [zero_add, CharP.cast_eq_zero, zero_mul]
    have : (0 : ℝ) ≤ (m₂ : ℝ) * Real.log 2 := by positivity
    linarith
  rcases Nat.eq_zero_or_pos m₂ with h2 | h2
  · subst h2
    simp only [add_zero, CharP.cast_eq_zero, zero_mul]
    have : (0 : ℝ) ≤ (m₁ : ℝ) * Real.log 2 := by positivity
    linarith
  push_cast
  have r1 : (0 : ℝ) < m₁ := by exact_mod_cast h1
  have r2 : (0 : ℝ) < m₂ := by exact_mod_cast h2
  set m : ℝ := (m₁ : ℝ) + m₂ with hm
  have hm0 : 0 < m := by positivity
  -- `ln (m / (2 mᵢ)) ≤ m / (2 mᵢ) - 1`
  have e1 : Real.log (m / (2 * m₁)) = Real.log m - Real.log 2 - Real.log m₁ := by
    rw [Real.log_div hm0.ne' (by positivity), Real.log_mul (by norm_num) r1.ne']; ring
  have e2 : Real.log (m / (2 * m₂)) = Real.log m - Real.log 2 - Real.log m₂ := by
    rw [Real.log_div hm0.ne' (by positivity), Real.log_mul (by norm_num) r2.ne']; ring
  have i1 := Real.log_le_sub_one_of_pos (show 0 < m / (2 * m₁) by positivity)
  have i2 := Real.log_le_sub_one_of_pos (show 0 < m / (2 * m₂) by positivity)
  rw [e1] at i1
  rw [e2] at i2
  have j1 := mul_le_mul_of_nonneg_left i1 r1.le
  have j2 := mul_le_mul_of_nonneg_left i2 r2.le
  have k1 : (m₁ : ℝ) * (m / (2 * m₁) - 1) = m / 2 - m₁ := by field_simp
  have k2 : (m₂ : ℝ) * (m / (2 * m₂) - 1) = m / 2 - m₂ := by field_simp
  rw [k1] at j1
  rw [k2] at j2
  nlinarith

/-- **Main lemma** (AHU's `D(m) ≥ m log m`): if the inputs `f x`, `x ∈ S`, follow pairwise
distinct root-to-leaf paths of `T`, then `#S · ln #S ≤ ln 2 · Σ_{x ∈ S} depth(f x)`. -/
lemma card_log_le_sum_depth {n : ℕ} {β : Type} {α : Type} [LinearOrder α] {ι : Type}
    (T : DecisionTree n β) (S : Finset ι) (f : ι → Fin n → α)
    (hinj : Set.InjOn (fun x => T.pathOn (f x)) S) :
    (#S : ℝ) * Real.log (#S : ℝ) ≤
      Real.log 2 * ∑ x ∈ S, ((T.pathOn (f x)).length : ℝ) := by
  induction T generalizing S with
  | leaf out =>
    have hS : #S ≤ 1 := Finset.card_le_one.2 fun x hx y hy => hinj hx hy rfl
    simp only [pathOn, List.length_nil, CharP.cast_eq_zero, sum_const_zero, mul_zero]
    interval_cases h : #S <;> simp
  | node i j l r ihl ihr =>
    classical
    set S₁ := S.filter (fun x => f x i < f x j) with hS₁
    set S₂ := S.filter (fun x => ¬ f x i < f x j) with hS₂
    have hcard : #S₁ + #S₂ = #S := Finset.card_filter_add_card_filter_not _
    have hsum₁ : ∑ x ∈ S₁, (((node i j l r).pathOn (f x)).length : ℝ) =
        ∑ x ∈ S₁, ((l.pathOn (f x)).length : ℝ) + #S₁ := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      simp [pathOn, hx']
    have hsum₂ : ∑ x ∈ S₂, (((node i j l r).pathOn (f x)).length : ℝ) =
        ∑ x ∈ S₂, ((r.pathOn (f x)).length : ℝ) + #S₂ := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      simp [pathOn, hx']
    have h₁ := ihl S₁ (by
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.1 hx
      have hy' := Finset.mem_filter.1 hy
      refine hinj hx'.1 hy'.1 ?_
      simp only at hxy ⊢
      simp [pathOn, hx'.2, hy'.2, hxy])
    have h₂ := ihr S₂ (by
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.1 hx
      have hy' := Finset.mem_filter.1 hy
      refine hinj hx'.1 hy'.1 ?_
      simp only at hxy ⊢
      simp [pathOn, hx'.2, hy'.2, hxy])
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => f x i < f x j), ← hS₁, ← hS₂,
      hsum₁, hsum₂, ← hcard]
    have hsp := split_ineq #S₁ #S₂
    push_cast at hsp ⊢
    nlinarith

/-- Inputs following the same root-to-leaf path reach the same leaf, hence the same output. -/
lemma eval_eq_of_pathOn_eq {n : ℕ} {β : Type} {α : Type} [LinearOrder α]
    (T : DecisionTree n β) (a a' : Fin n → α) (h : T.pathOn a = T.pathOn a') :
    T.eval a = T.eval a' := by
  induction T with
  | leaf out => rfl
  | node i j l r ihl ihr =>
    simp only [pathOn] at h
    simp only [eval]
    split_ifs at h ⊢ with h1 h2 h2
    · exact ihl (by simpa using h)
    · simp at h
    · simp at h
    · exact ihr (by simpa using h)

/-- A sorting tree sends distinct permutations of `b` along distinct root-to-leaf paths. -/
lemma pathOn_perm_injective {n : ℕ} (T : DecisionTree n (Equiv.Perm (Fin n))) (hT : Sorts T)
    {α : Type} [LinearOrder α] (b : Fin n → α) (hb : Function.Injective b) :
    Function.Injective (fun π : Equiv.Perm (Fin n) => T.pathOn (b ∘ ⇑π)) := by
  intro π π' h
  have hσ := eval_eq_of_pathOn_eq T _ _ h
  obtain ⟨σ, hσdef⟩ : ∃ σ, T.eval (b ∘ ⇑π) = σ := ⟨_, rfl⟩
  have m₁ := hT α (b ∘ ⇑π) (hb.comp π.injective)
  have m₂ := hT α (b ∘ ⇑π') (hb.comp π'.injective)
  rw [← hσ, hσdef] at m₂
  rw [hσdef] at m₁
  have hr : ∀ ρ : Equiv.Perm (Fin n), Set.range ((b ∘ ⇑ρ) ∘ ⇑σ) = Set.range b := by
    intro ρ
    rw [Function.comp_assoc, (ρ.surjective.comp σ.surjective).range_comp]
  have hfg := (m₁.range_inj m₂).1 ((hr π).trans (hr π').symm)
  ext y
  have := congrFun hfg (σ.symm y)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  exact congrArg Fin.val (hb this)

end AHUSortingAux

open AHU.Sorting in
theorem solution (n : ℕ) (T : DecisionTree n (Equiv.Perm (Fin n))) (hT : Sorts T)
    {α : Type} [LinearOrder α] (b : Fin n → α) (hb : Function.Injective b) :
    Real.logb 2 (n.factorial : ℝ) ≤ T.expectedDepth b := by
  classical
  set g : Equiv.Perm (Fin n) → List (Comparison n) := fun π => T.pathOn (b ∘ ⇑π) with hg
  -- expected depth = average depth over the `n!` permutations
  have hE : T.expectedDepth b =
      (∑ π : Equiv.Perm (Fin n), ((g π).length : ℝ)) / (n.factorial : ℝ) := by
    rw [Finset.sum_comp (fun p : List (Comparison n) => (p.length : ℝ)) g, Finset.sum_div]
    unfold DecisionTree.expectedDepth DecisionTree.leafProb
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [nsmul_eq_mul]
    ring
  have hkey := AHUSortingAux.card_log_le_sum_depth T Finset.univ (fun π : Equiv.Perm (Fin n) => b ∘ ⇑π)
    (AHUSortingAux.pathOn_perm_injective T hT b hb).injOn
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hkey
  rw [hE, Real.logb, div_le_div_iff₀ (Real.log_pos (by norm_num)) (by positivity)]
  have hf : (0 : ℝ) < n.factorial := by positivity
  nlinarith
