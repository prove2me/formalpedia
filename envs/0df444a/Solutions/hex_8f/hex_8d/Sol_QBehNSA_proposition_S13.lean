-- Prove2me | solution 1 for QBehNSA.proposition_S13
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T15:36:14.106027+00:00
-- url     : https://prove2.me/submissions/c88eb496-3aea-41c0-bd47-dc4d05a67f53

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
set_option autoImplicit false
namespace QBehNSA
namespace main

lemma key (α x y z : ℝ) (h1 : 1 < α) (h2 : α < 2) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hzx : z ≤ x) (hzy : z ≤ y) (hx : x ≤ 1 ∨ 2 ≤ x) (hy : y ≤ 1 ∨ 2 ≤ y) :
    0 < x * y - 2 * α * z + α ^ 2 := by
  have hxa : 0 < (x - α) ^ 2 := by
    rcases hx with h | h
    · have : x - α < 0 := by linarith
      nlinarith
    · have : 0 < x - α := by linarith
      positivity
  have hya : 0 < (y - α) ^ 2 := by
    rcases hy with h | h
    · have : y - α < 0 := by linarith
      nlinarith
    · have : 0 < y - α := by linarith
      positivity
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg hx0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hy0 (sub_nonneg.2 h)]

lemma Ffun_det (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (f g : Fin 4 → Fin 2) :
    0 < Ffun (detBehavior f g) α := by
  have e : Ffun (detBehavior f g) α =
      ((Finset.univ.filter (fun i => f i = 1)).card : ℝ) *
        ((Finset.univ.filter (fun i => g i = 1)).card : ℝ)
      - 2 * α * ((Finset.univ.filter (fun i => f i = 1 ∧ g i = 1)).card : ℝ) + α ^ 2 := by
    simp only [Ffun, detBehavior]
    have : ∀ i j : Fin 4, (if (1 : Fin 2) = f i ∧ (1 : Fin 2) = g j then (1:ℝ) else 0)
        = (if f i = 1 then 1 else 0) * (if g j = 1 then 1 else 0) := by
      intro i j
      by_cases a : f i = 1 <;> by_cases b : g j = 1 <;> simp [a, b, eq_comm]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => this i j))]
    rw [← Finset.sum_mul_sum]
    simp only [Finset.sum_boole]
    simp only [eq_comm (a := (1 : Fin 2))]
  rw [e]
  have c1 : (Finset.univ.filter (fun i => f i = 1 ∧ g i = 1)).card ≤
      (Finset.univ.filter (fun i => f i = 1)).card :=
    Finset.card_le_card (fun i => by simp <;> tauto)
  have c2 : (Finset.univ.filter (fun i => f i = 1 ∧ g i = 1)).card ≤
      (Finset.univ.filter (fun i => g i = 1)).card :=
    Finset.card_le_card (fun i => by simp <;> tauto)
  apply key α _ _ _ h1 h2 (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast c1) (by exact_mod_cast c2)
  · rcases Nat.lt_or_ge (Finset.univ.filter (fun i => f i = 1)).card 2 with h | h
    · left; have : (Finset.univ.filter (fun i => f i = 1)).card ≤ 1 := by omega
      exact_mod_cast this
    · right; exact_mod_cast h
  · rcases Nat.lt_or_ge (Finset.univ.filter (fun i => g i = 1)).card 2 with h | h
    · left; have : (Finset.univ.filter (fun i => g i = 1)).card ≤ 1 := by omega
      exact_mod_cast this
    · right; exact_mod_cast h

lemma Ffun_comb (α a b : ℝ) (hab : a + b = 1) (p q : Behavior (Fin 4) (Fin 4) 2 2) :
    Ffun (a • p + b • q) α = a * Ffun p α + b * Ffun q α := by
  simp only [Ffun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have : α ^ 2 = (a + b) * α ^ 2 := by rw [hab]; ring
  linear_combination (-1 : ℝ) * 0 + (α ^ 2) * (-(hab)) * (-1) * 0 + 0 * this + (-(α^2)) * hab

lemma not_local (α : ℝ) (h1 : 1 < α) (h2 : α < 2) : curve α ∉ LocalSet (Fin 4) (Fin 4) 2 2 := by
  intro hm
  have hc : Convex ℝ {p : Behavior (Fin 4) (Fin 4) 2 2 | 0 < Ffun p α} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at *
    rw [Ffun_comb α a b hab]
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; simpa using hy
    · have := mul_pos h hx
      nlinarith [mul_nonneg hb hy.le]
  have hsub : LocalSet (Fin 4) (Fin 4) 2 2 ⊆ {p : Behavior (Fin 4) (Fin 4) 2 2 | 0 < Ffun p α} := by
    apply convexHull_min _ hc
    rintro _ ⟨fg, rfl⟩
    exact Ffun_det α h1 h2 fg.1 fg.2
  have := hsub hm
  simp only [Set.mem_setOf_eq] at this
  have z : Ffun (curve α) α = 0 := by
    simp [Ffun, curve, Fin.sum_univ_succ]
    ring
  linarith


def bal (f : Fin 4 → Fin 2) : Prop := (∑ i, (f i : ℕ)) = 2
def cst (f : Fin 4 → Fin 2) : Prop := f 0 = f 1 ∧ f 1 = f 2 ∧ f 2 = f 3
instance : DecidablePred bal := fun f => by unfold bal; infer_instance
instance : DecidablePred cst := fun f => by unfold cst; infer_instance

noncomputable def wt (t : ℝ) (f : Fin 4 → Fin 2) : ℝ :=
  (1 - t) / 6 * (if bal f then 1 else 0) + t / 2 * (if cst f then 1 else 0)

lemma cardbal : (Finset.univ.filter (fun f : Fin 4 → Fin 2 => bal f)).card = 6 := by decide
lemma cardcst : (Finset.univ.filter (fun f : Fin 4 → Fin 2 => cst f)).card = 2 := by decide

lemma sumA : ∀ i j : Fin 4, (∑ f : Fin 4 → Fin 2,
    (if bal f then ((-1 : ℤ) ^ ((f i : ℕ) + (f j : ℕ))) else 0)) = if i = j then 6 else -2 := by
  decide
lemma sumB : ∀ i j : Fin 4, (∑ f : Fin 4 → Fin 2,
    (if cst f then ((-1 : ℤ) ^ ((f i : ℕ) + (f j : ℕ))) else 0)) = 2 := by
  decide

noncomputable def qb (t : ℝ) : Behavior (Fin 4) (Fin 4) 2 2 :=
  ∑ f : Fin 4 → Fin 2, wt t f • detBehavior f f

lemma wt_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (f) : 0 ≤ wt t f := by
  unfold wt
  have : 0 ≤ (1 - t) / 6 := by linarith
  have : 0 ≤ t / 2 := by linarith
  split_ifs <;> simp <;> positivity

lemma wt_sum (t : ℝ) : ∑ f, wt t f = 1 := by
  unfold wt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole,
    cardbal, cardcst]
  push_cast; ring

lemma qb_mem (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : qb t ∈ LocalSet (Fin 4) (Fin 4) 2 2 := by
  unfold qb
  apply (convex_convexHull ℝ _).sum_mem (fun f _ => wt_nonneg t h0 h1 f) (wt_sum t)
  intro f _
  exact subset_convexHull ℝ _ ⟨(f, f), rfl⟩

lemma aux (w : ℝ) (x y : Fin 2) :
    ∑ a : Fin 2, ∑ b : Fin 2, (-1 : ℝ) ^ (a.val + b.val) * (w * if a = x ∧ b = y then 1 else 0)
      = w * (-1) ^ (x.val + y.val) := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two]

lemma qb_corr (t : ℝ) (i j : Fin 4) :
    correlator (qb t) i j = (1 - t) / 6 * (if i = j then 6 else -2) + t / 2 * 2 := by
  have e : correlator (qb t) i j =
      ∑ f : Fin 4 → Fin 2, wt t f * (-1 : ℝ) ^ ((f i : ℕ) + (f j : ℕ)) := by
    unfold correlator qb
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, detBehavior, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    exact aux _ _ _
  rw [e]
  have hA := fun i j => congrArg (Int.cast : ℤ → ℝ) (sumA i j)
  have hB := fun i j => congrArg (Int.cast : ℤ → ℝ) (sumB i j)
  push_cast at hA hB
  unfold wt
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have h1 : ∀ f : Fin 4 → Fin 2, (if bal f then (1:ℝ) else 0) * (-1) ^ ((f i : ℕ) + (f j : ℕ)) =
      if bal f then (-1) ^ ((f i : ℕ) + (f j : ℕ)) else 0 := fun f => by split_ifs <;> simp
  have h2 : ∀ f : Fin 4 → Fin 2, (if cst f then (1:ℝ) else 0) * (-1) ^ ((f i : ℕ) + (f j : ℕ)) =
      if cst f then (-1) ^ ((f i : ℕ) + (f j : ℕ)) else 0 := fun f => by split_ifs <;> simp
  simp only [h1, h2]
  rw [hA i j, hB i j]


lemma curve_corr (α : ℝ) (i j : Fin 4) :
    correlator (curve α) i j = if i = j then 1 else 1 - α * (4 - α) / 3 := by
  by_cases h : i = j
  · simp [correlator, curve, h, Fin.sum_univ_two]
  · simp [correlator, curve, h, Fin.sum_univ_two]
    ring

theorem main (α : ℝ) (h1 : 1 < α) (h2 : α < 2) :
    curve α ∉ LocalSet (Fin 4) (Fin 4) 2 2 ∧
      ∃ q ∈ LocalSet (Fin 4) (Fin 4) 2 2, ∀ i j, correlator q i j = correlator (curve α) i j := by
  refine ⟨not_local α h1 h2, qb ((2 - α) ^ 2 / 4), qb_mem _ (by positivity) (by nlinarith), ?_⟩
  intro i j
  rw [qb_corr, curve_corr]
  split_ifs <;> ring

end main

end QBehNSA

theorem solution (α : ℝ) (h1 : 1 < α) (h2 : α < 2) :
    QBehNSA.curve α ∉ QBehNSA.LocalSet (Fin 4) (Fin 4) 2 2 ∧
      ∃ q ∈ QBehNSA.LocalSet (Fin 4) (Fin 4) 2 2,
        ∀ i j, QBehNSA.correlator q i j = QBehNSA.correlator (QBehNSA.curve α) i j :=
  QBehNSA.main.main α h1 h2
