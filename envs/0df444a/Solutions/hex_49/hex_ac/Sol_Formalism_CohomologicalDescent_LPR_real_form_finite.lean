-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LPR.real_form_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:32.551159+00:00
-- url     : https://prove2.me/submissions/9a2b70bd-cd8d-4eb6-b7ba-b504dd2ee3c2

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
theorem _root_.solution : RealFinite := by
  intro r n ν
  classical
  have hfin : Set.Finite {d : Fin r × Fin n →₀ ℕ | Finsupp.weight (colW r n) d = ν} := by
    apply Set.Finite.subset (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun q : Fin r × Fin n => ν q.2))).finite_toSet
    intro d hd
    simp only [Set.mem_setOf_eq] at hd
    rw [Finset.coe_Iic, Set.mem_Iic, Finsupp.le_def]
    intro q
    have h := congrFun hd q.2
    rw [Finsupp.weight_apply, Finsupp.sum] at h
    simp only [Finset.sum_apply, Pi.smul_apply, colW, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at h
    show d q ≤ ν q.2
    rw [← h]
    by_cases hq : q ∈ d.support
    · calc d q = (if q.2 = q.2 then d q else 0) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun i => if q.2 = i.2 then d i else 0) (fun _ _ => Nat.zero_le _) hq
    · rw [show d q = 0 from by simpa using hq]
      exact Nat.zero_le _
  have hW : weightedHomogeneousSubmodule ℚ (colW r n) ν ≤
      Submodule.span ℚ ((fun d => monomial d (1 : ℚ)) '' {d | Finsupp.weight (colW r n) d = ν}) := by
    intro p hp
    rw [mem_weightedHomogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdS : Finsupp.weight (colW r n) d = ν := hp (mem_support_iff.1 hd)
    rw [show monomial d (coeff d p) = coeff d p • monomial d (1 : ℚ) by rw [smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hdS, rfl⟩)
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ((fun d => monomial d (1 : ℚ)) ''
      {d | Finsupp.weight (colW r n) d = ν})) := FiniteDimensional.span_of_finite ℚ (hfin.image _)
  have hle : dualWeyl ℚ r n ν ≤ weightedHomogeneousSubmodule ℚ (colW r n) ν := by
    unfold dualWeyl
    exact inf_le_left
  exact Submodule.finiteDimensional_of_le (hle.trans hW)
end Formalism.CohomologicalDescent.LPR
