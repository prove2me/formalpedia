-- Prove2me | solution 1 for CatalyticNC2.trueTable_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:39:17.064908+00:00
-- url     : https://prove2.me/submissions/75319fed-16c0-4e80-b2dd-a16867828bda

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
open CatalyticNC2

namespace CatalyticNC2.Sol_trueTable_univ
open Finset

theorem path_sum {W : ℕ} : ∀ (w : ℕ) (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (a b : Fin W),
    (List.ofFn M).prod a b =
      ∑ t : Fin (w + 1) → Fin W,
        if t 0 = a ∧ t (Fin.last w) = b then ∏ i, M i (t i.castSucc) (t i.succ) else 0 := by
  intro w
  induction w with
  | zero =>
    intro M a b
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, Finset.sum_eq_single (fun _ => a)]
      · simp
      · intro t _ ht
        rw [if_neg]
        rintro ⟨h0, -⟩
        apply ht
        funext c
        have hc : c = 0 := Fin.ext (by omega)
        rw [hc, h0]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Matrix.one_apply_ne hab]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg]
      rintro ⟨h0, h1⟩
      apply hab
      rw [← h0, ← h1]
      rfl
  | succ w ih =>
    intro M a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp only [ih, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    conv_rhs =>
      rw [← (Fin.consEquiv (fun _ : Fin (w + 2) => Fin W)).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ,
      Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
    by_cases hb : t (Fin.last w) = b
    · simp [hb]
    · simp [hb]

theorem mem_interior {w : ℕ} (c : Fin (w + 1)) :
    c ∈ interiorCuts (Finset.univ : Finset (Fin w)) ↔ c ≠ 0 ∧ c ≠ Fin.last w := by
  simp only [interiorCuts, leftCuts, rightCuts, Finset.mem_inter, Finset.mem_image,
    Finset.mem_univ, true_and]
  rw [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
  tauto

end CatalyticNC2.Sol_trueTable_univ

open CatalyticNC2.Sol_trueTable_univ in
theorem solution {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (s : CutStates w W) :
    trueTable M Finset.univ s = (List.ofFn M).prod (s 0) (s (Fin.last w)) := by
  rw [path_sum]
  unfold trueTable sumOver
  refine Finset.sum_congr rfl fun t _ => ?_
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    exact ⟨h 0 (fun h0 => ((mem_interior 0).1 h0).1 rfl),
      h _ (fun h0 => ((mem_interior _).1 h0).2 rfl)⟩
  · rintro ⟨h0, h1⟩ c hc
    rw [mem_interior] at hc
    by_cases hc0 : c = 0
    · rw [hc0, h0]
    · have : c = Fin.last w := by
        by_contra hne
        exact hc ⟨hc0, hne⟩
      rw [this, h1]
