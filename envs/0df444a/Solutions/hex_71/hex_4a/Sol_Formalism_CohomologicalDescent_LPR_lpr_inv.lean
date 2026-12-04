-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LPR.lpr_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:38:09.247695+00:00
-- url     : https://prove2.me/submissions/c9fcfe32-c76b-4d22-ba46-fde1a49e2f1e

import Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
namespace Formalism.CohomologicalDescent.LPR
theorem _root_.solution {K A : Type*} [Field K] [AddCommGroup A] [Module K A] (f : Module.End K A) (p : Submodule K A)
    (hp : ∀ x ∈ p, f x ∈ p) (s : Finset K) :
    ∀ x : K → A, (∀ μ ∈ s, f (x μ) = μ • x μ) → ∑ μ ∈ s, x μ ∈ p → ∀ μ ∈ s, x μ ∈ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _ _ μ hμ
    simp at hμ
  | insert a s ha ih =>
    intro x hx hsum
    have hxa : f (x a) = a • x a := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ μ ∈ s, f (x μ) = μ • x μ := fun μ hμ => hx μ (Finset.mem_insert_of_mem hμ)
    rw [Finset.sum_insert ha] at hsum

    have h1 : f (x a + ∑ μ ∈ s, x μ) - a • (x a + ∑ μ ∈ s, x μ) ∈ p :=
      p.sub_mem (hp _ hsum) (p.smul_mem a hsum)
    have e : f (x a + ∑ μ ∈ s, x μ) - a • (x a + ∑ μ ∈ s, x μ) = ∑ μ ∈ s, (μ - a) • x μ := by
      rw [map_add, map_sum, smul_add, Finset.smul_sum, Finset.sum_congr rfl hxs, hxa]
      rw [show a • x a + ∑ μ ∈ s, μ • x μ - (a • x a + ∑ μ ∈ s, a • x μ) =
          ∑ μ ∈ s, μ • x μ - ∑ μ ∈ s, a • x μ by abel, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun μ _ => (sub_smul μ a (x μ)).symm
    rw [e] at h1
    have ih' := ih (fun μ => (μ - a) • x μ)
      (fun μ hμ => by rw [map_smul, hxs μ hμ, smul_comm]) h1
    have hs : ∀ μ ∈ s, x μ ∈ p := fun μ hμ => by
      have hμa : μ - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hμ))
      have h2 := p.smul_mem (μ - a)⁻¹ (ih' μ hμ)
      rwa [smul_smul, inv_mul_cancel₀ hμa, one_smul] at h2
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ
    · have h3 := p.sub_mem hsum (p.sum_mem hs)
      rwa [add_sub_cancel_right] at h3
    · exact hs μ hμ
end Formalism.CohomologicalDescent.LPR
