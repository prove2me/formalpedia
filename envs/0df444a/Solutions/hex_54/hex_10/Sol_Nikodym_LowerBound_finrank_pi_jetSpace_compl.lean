-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_pi_jetSpace_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:44:33.444132+00:00
-- url     : https://prove2.me/submissions/f1033733-ff82-4d37-b406-52bb49841350

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]
namespace Nikodym.LowerBound
theorem _root_.solution :
    Module.finrank K (∀ x : {x : Fin d → F // x ∉ B₀}, JetSpace I (liftPt x.1) r) =
      ∑ x ∈ B₀ᶜ, jetDim I (liftPt x) r := by
  rw [Module.finrank_pi_fintype K]
  exact (Finset.sum_subtype B₀ᶜ (fun x ↦ Finset.mem_compl) fun x ↦ jetDim I (liftPt x) r).symm
end Nikodym.LowerBound
