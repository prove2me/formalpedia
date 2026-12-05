-- Prove2me | solution 1 for PvsNP.nine_bit_rectangular_guard_not_additive
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:47:17.412677+00:00
-- url     : https://prove2.me/submissions/08cd6248-177d-459e-894a-84ac1d450455

import Mathlib

set_option autoImplicit false
set_option maxRecDepth 4096

namespace PvsNP.BooleanRectangularNonadditive

def code : Fin 5 → Fin 9 → Bool :=
  ![![true, false, false, true, false, true, false, true, false],
    ![false, true, false, false, true, true, false, false, true],
    ![false, false, true, false, false, false, true, true, true],
    ![false, false, false, true, true, true, true, true, true],
    ![false, false, false, false, false, false, false, false, false]]

def excluded : Fin 9 → Bool :=
  ![true, true, true, false, false, true, false, true, true]

def allowed (x : Fin 9 → Bool) : Prop := ∃ i : Fin 5, code i = x

/-- No codeword lies between two distinct other codewords in the Boolean cube. -/
theorem no_middle : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
    ∃ i : Fin 9, code a i = code c i ∧ code b i ≠ code a i := by decide

theorem excluded_not_allowed : ¬ allowed excluded := by
  intro valid
  obtain ⟨a, eq⟩ := valid
  have witnesses : ∀ a : Fin 5, ∃ i : Fin 9, code a i ≠ excluded i := by decide
  obtain ⟨i, diff⟩ := witnesses a
  exact diff (congrFun eq i)

/-- For any bipartition, three corners in the code force the remaining
corner. The Boolean split mask has no restriction on its support. -/
theorem every_cut_rectangular (split : Fin 9 → Bool) (first middle last : Fin 9 → Bool)
    (firstAllowed : allowed first) (middleAllowed : allowed middle) (lastAllowed : allowed last)
    (leftMatch : ∀ i, split i = true → middle i = first i)
    (rightMatch : ∀ i, split i = false → middle i = last i) :
    allowed (fun i => if split i then last i else first i) := by
  obtain ⟨a, rfl⟩ := firstAllowed
  obtain ⟨b, rfl⟩ := middleAllowed
  obtain ⟨c, rfl⟩ := lastAllowed
  by_cases ab : a = b
  · subst b
    refine ⟨c, funext fun i => ?_⟩
    cases h : split i with
    | true => simp
    | false => simpa only [h, Bool.false_eq_true, ↓reduceIte] using (rightMatch i h).symm
  by_cases bc : b = c
  · subst c
    refine ⟨a, funext fun i => ?_⟩
    cases h : split i with
    | true => simpa only [h, ↓reduceIte] using (leftMatch i h).symm
    | false => simp
  by_cases ac : a = c
  · subst c
    exact ⟨a, funext fun i => by simp⟩
  obtain ⟨i, same, different⟩ := no_middle a b c ab bc ac
  exfalso
  apply different
  cases h : split i with
  | true => exact leftMatch i h
  | false => exact (rightMatch i h).trans same.symm

def labelSum {G : Type*} [AddCommGroup G] (label : Fin 9 → Bool → G) (word : Fin 9 → Bool) : G :=
  ∑ i, label i (word i)

/-- Any additively separable equation true on this code also accepts the
excluded word, for arbitrary coordinate labels in any abelian group. -/
theorem additive_equation_forces_excluded {G : Type*} [AddCommGroup G]
    (label : Fin 9 → Bool → G) (target : G)
    (contains : ∀ w, allowed w → labelSum label w = target) :
    labelSum label excluded = target := by
  have pointwise (i : Fin 9) :
      label i (code 0 i) + label i (code 1 i) + label i (code 2 i) =
        label i (code 3 i) + label i (code 4 i) + label i (excluded i) := by
    fin_cases i <;> simp [code, excluded] <;> ac_rfl
  have identity :
      labelSum label (code 0) + labelSum label (code 1) + labelSum label (code 2) =
        labelSum label (code 3) + labelSum label (code 4) + labelSum label excluded := by
    unfold labelSum
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => pointwise i
  have good (a : Fin 5) : labelSum label (code a) = target := contains _ ⟨a, rfl⟩
  simp only [good] at identity
  exact (add_left_cancel identity).symm

/-- In particular, the code is not an intersection of separable additive
equations over a common abelian group. The preceding lemma applies to each
individual equation even if different groups are used. -/
theorem no_separable_additive_presentation {G : Type*} [AddCommGroup G] {Test : Type*}
    (labels : Test → Fin 9 → Bool → G) (targets : Test → G) :
    ¬ (∀ word, allowed word ↔ ∀ t, labelSum (labels t) word = targets t) := by
  intro presentation
  apply excluded_not_allowed
  apply (presentation excluded).mpr
  intro t
  exact additive_equation_forces_excluded (labels t) (targets t) fun w hw => (presentation w).mp hw t

end PvsNP.BooleanRectangularNonadditive

open scoped BigOperators

theorem solution {G T : Type} [AddCommGroup G] (labels : T → Fin 9 → Bool → G) (targets : T → G) :
    let code : Fin 5 → Fin 9 → Bool :=
      ![![true, false, false, true, false, true, false, true, false],
        ![false, true, false, false, true, true, false, false, true],
        ![false, false, true, false, false, false, true, true, true],
        ![false, false, false, true, true, true, true, true, true],
        ![false, false, false, false, false, false, false, false, false]]
    let allowed := fun x : Fin 9 → Bool => ∃ i : Fin 5, code i = x
    (∀ (split first middle last : Fin 9 → Bool),
        allowed first → allowed middle → allowed last →
        (∀ i, split i = true → middle i = first i) →
        (∀ i, split i = false → middle i = last i) →
        allowed (fun i => if split i then last i else first i)) ∧
    ¬ (∀ word, allowed word ↔ ∀ t, (∑ i, labels t i (word i)) = targets t) := by
  exact ⟨PvsNP.BooleanRectangularNonadditive.every_cut_rectangular,
    PvsNP.BooleanRectangularNonadditive.no_separable_additive_presentation labels targets⟩
