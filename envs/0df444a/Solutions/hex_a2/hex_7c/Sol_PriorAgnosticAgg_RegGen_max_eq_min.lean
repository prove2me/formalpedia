-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_max_eq_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:53.117611+00:00
-- url     : https://prove2.me/submissions/e0eb9502-9bae-4267-8395-e60d6a2a9cda

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
import Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq

universe u

namespace PriorAgnosticAgg

lemma max_dual_min : (fun x₁ x₂ : ℝ => 1 - min (1 - x₁) (1 - x₂)) = fun x₁ x₂ => max x₁ x₂ := by
  funext a b
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring

/-- **`min` and `max` have the same worst-case regret** (general structures and known `{0,1}` states). -/
theorem RegGen_max_eq_min_aux :
    RegGen.{u} (fun x₁ x₂ => max x₁ x₂) = RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
    Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  constructor
  · have h := (Reg_relabel_eq.{u} (fun x₁ x₂ => min x₁ x₂) (fun _ => True)
      (fun _ _ => trivial) (fun _ _ => trivial)).2
    rw [max_dual_min] at h
    exact h
  · have h := (Reg_relabel_eq.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      (fun I hI => hI) (fun I hI => by
        show 1 - I.θ₂ = 0 ∧ 1 - I.θ₁ = 1
        rw [hI.1, hI.2]; norm_num)).2
    rw [max_dual_min] at h
    exact h

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegGen.{u} (fun x₁ x₂ => max x₁ x₂) = RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
    Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  RegGen_max_eq_min_aux.{u}
