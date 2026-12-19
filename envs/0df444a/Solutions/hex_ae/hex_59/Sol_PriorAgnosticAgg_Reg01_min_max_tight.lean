-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_min_max_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:36:37.268617+00:00
-- url     : https://prove2.me/submissions/c792b66a-8a83-4f67-b9d6-0cdedb288892

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_82.hex_91.Thm_PriorAgnosticAgg_RegGen_min_max_tight

universe u

namespace PriorAgnosticAgg

lemma reg01_le_gen_mm (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

/-- **Minimum and maximum with known states `{0,1}`: same five-digit bracket.** -/
theorem Reg01_min_max_tight_aux :
    (((30097 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((301 / 1000 : ℝ) : EReal)) ∧
    (((30097 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((301 / 1000 : ℝ) : EReal)) := by
  refine ⟨⟨?_, (reg01_le_gen_mm.{u} _).trans RegGen_min_max_tight.{u}.1.2⟩,
    ⟨?_, (reg01_le_gen_mm.{u} _).trans RegGen_min_max_tight.{u}.2.2⟩⟩
  · have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => min x₁ x₂) (43/100) (123/500) (39/500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    refine le_trans ?_ h
    rw [EReal.coe_le_coe_iff]
    norm_num [min_def]
  · have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => max x₁ x₂) (43/100) (123/500) (39/500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1
    refine le_trans ?_ h
    rw [EReal.coe_le_coe_iff]
    norm_num [max_def]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((30097 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((301 / 1000 : ℝ) : EReal)) ∧
    (((30097 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((301 / 1000 : ℝ) : EReal)) :=
  Reg01_min_max_tight_aux.{u}
