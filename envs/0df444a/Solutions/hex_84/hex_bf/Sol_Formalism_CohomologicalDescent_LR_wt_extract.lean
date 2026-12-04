-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.wt_extract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:36:39.667086+00:00
-- url     : https://prove2.me/submissions/71d28117-3c1d-452a-a8ac-db807c3fc45f

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Theorems.hex_be.hex_d0.Thm_Formalism_CohomologicalDescent_LR_coeff_der_diag
import Theorems.hex_c6.hex_58.Thm_Formalism_CohomologicalDescent_LR_mem_wt
import Theorems.hex_2c.hex_b4.Thm_Formalism_CohomologicalDescent_LR_real_weight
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
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (u : VQ p q w lam2) (hu : u ≠ 0) (κ : Fin p ⊕ Fin q → ℤ)
    (hw' : u ∈ (rationalBlockModuleSetting p q w lam2).wt κ) :
    ∃ μN : Fin (p + q) → ℕ, IsWeightedHomogeneous (rowW (p + q) (p + q))
      (u : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) μN ∧ κ = fun a => (μN (idx p q a) : ℤ) := by
  have hu' : (u : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) ≠ 0 := fun h => hu (Subtype.ext h)
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hu'
  rw [MvPolynomial.mem_support_iff] at hd
  have hκ : κ = fun a => ((Finsupp.weight (rowW (p + q) (p + q)) d (idx p q a) : ℕ) : ℤ) := by
    funext a
    have h1 := congrArg (fun x : VQ p q w lam2 => coeff d (x : MvPolynomial _ ℚ)) (((mem_wt p q w lam2 u κ).1 hw') a)
    simp only [EV_coe, coeff_der_diag, Submodule.coe_smul, coeff_smul, smul_eq_mul] at h1
    have h2 := mul_right_cancel₀ hd h1
    exact_mod_cast h2.symm
  refine ⟨Finsupp.weight (rowW (p + q) (p + q)) d, ?_, hκ⟩
  rw [hκ] at hw'
  exact (real_weight p q w lam2 u _).2 hw'
end Formalism.CohomologicalDescent.LR
