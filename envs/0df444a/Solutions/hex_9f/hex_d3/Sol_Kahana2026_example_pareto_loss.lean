-- Prove2me | solution 1 for Kahana2026.example_pareto_loss
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:03:11.258309+00:00
-- url     : https://prove2.me/submissions/a07a9b47-5b6c-4755-84db-31f83911214f

import Mathlib
import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
set_option autoImplicit false
set_option autoImplicit false
open Finset Kahana2026

namespace Kahana2026

theorem ex1_peak (i : Fin 2) (t : Fin 5) : peak ex1u i t = if t = 0 then 6 else 2 := by
  unfold peak
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    have ha := a.isLt
    unfold ex1u ex1tab
    fin_cases i <;> fin_cases t <;> simp [ex1k] at ha ⊢ <;> interval_cases (a : ℕ) <;> norm_num
  · have hi : i.val < ex1k t := by
      have := i.isLt; unfold ex1k; split <;> omega
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨i.val, hi⟩ : Fin (ex1k t))))
    unfold ex1u ex1tab
    fin_cases i <;> fin_cases t <;> simp

theorem ex1_prop (i : Fin 2) : propShare ex1u i = 7 := by
  unfold propShare
  simp only [ex1_peak, Fin.sum_univ_five]
  norm_num [Fin.ext_iff]

theorem ex1_util_c1 (i : Fin 2) : util ex1u i ex1c1 = if i = 0 then 4 else 10 := by
  unfold util
  simp only [Fin.sum_univ_five]
  fin_cases i <;> simp (config := {decide := true}) [ex1u, ex1tab] <;> norm_num

theorem ex1_util_c2 (i : Fin 2) : util ex1u i ex1c2 = if i = 0 then 4 else 12 := by
  unfold util
  simp only [Fin.sum_univ_five]
  fin_cases i <;> norm_num (config := {decide := true}) [ex1u, ex1tab]

theorem example_pareto_loss_arch :
    Prop1 ex1u ex1c1 ∧ (∀ i, util ex1u i ex1c1 ≤ util ex1u i ex1c2) ∧
    (∃ i, util ex1u i ex1c1 < util ex1u i ex1c2) ∧ ¬ Prop1 ex1u ex1c2 := by
  refine ⟨?_, ?_, ⟨1, ?_⟩, ?_⟩
  · intro i
    refine ⟨0, ?_⟩
    rw [ex1_util_c1, ex1_peak, ex1_prop]
    fin_cases i <;> simp (config := {decide := true}) [ex1u, ex1tab] <;> norm_num
  · intro i
    rw [ex1_util_c1, ex1_util_c2]
    fin_cases i <;> norm_num
  · rw [ex1_util_c1, ex1_util_c2]; norm_num
  · intro h
    obtain ⟨t, ht⟩ := h 0
    rw [ex1_util_c2, ex1_peak, ex1_prop] at ht
    fin_cases t <;> norm_num [ex1u, ex1tab, ex1c2] at ht

end Kahana2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Kahana2026 in
theorem solution :
    Prop1 ex1u ex1c1 ∧ (∀ i, util ex1u i ex1c1 ≤ util ex1u i ex1c2) ∧
    (∃ i, util ex1u i ex1c1 < util ex1u i ex1c2) ∧ ¬ Prop1 ex1u ex1c2 := by
  apply Kahana2026.example_pareto_loss_arch <;> assumption
