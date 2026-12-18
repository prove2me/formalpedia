-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_mono_of_subclass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:16:48.356253+00:00
-- url     : https://prove2.me/submissions/dc25029d-04f8-4b15-a550-045db4b877e5

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg

/-- The inclusion argument (arXiv:2604.24517v2, Section 3.2 p. 13, proofs of Corollaries 4.1 and 4.2,
pp. 18-19): restricting the adversary to the known state space `Θ = {0,1}` can only lower the
worst-case regret, so for every aggregation function `f` and every class `Π`,
`Reg_{Π, Θ={0,1}}[f] ≤ Reg_Π[f]`; more generally `Reg` is monotone in the class. Hence every lower bound
proved for the known-`{0,1}` setting carries over to the unknown-state setting. -/
theorem Reg_mono_of_subclass (f : ℝ → ℝ → ℝ) (P Q : Instance.{u} → Prop)
    (h : ∀ I, P I → Q I) :
    Reg f P ≤ Reg f Q ∧ Reg f (fun I => P I ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ Reg f P := by
  constructor
  · exact iSup₂_mono' fun I hI => ⟨I, h I hI, le_rfl⟩
  · exact iSup₂_mono' fun I hI => ⟨I, hI.1, le_rfl⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (P Q : Instance.{u} → Prop)
    (h : ∀ I, P I → Q I) :
    Reg f P ≤ Reg f Q ∧ Reg f (fun I => P I ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ Reg f P :=
  Reg_mono_of_subclass f P Q h
