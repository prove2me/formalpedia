-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.closed_of_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:53.028312+00:00
-- url     : https://prove2.me/submissions/926d1ad9-ebf3-4b3c-a6e9-c3991695a631

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_f9.hex_46.Thm_P2M_Formalism_CohomologicalDescent_LR_rowDiv_zero__7c46d3998445
import Theorems.hex_be.hex_87.Thm_Formalism_CohomologicalDescent_LR_rowDiv_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution {r n : ℕ} (a b : Fin r) (M : Submodule ℚ (MvPolynomial (Fin r × Fin n) ℚ))
    (hM : ∀ f ∈ M, der r n a b f ∈ M) (k : ℕ) : ∀ f ∈ M, rowDiv ℚ a b k f ∈ M := by
  induction k with
  | zero => intro f hf; rwa [rowDiv_zero']
  | succ k ih =>
    intro f hf
    have h := rowDiv_succ a b k f
    have h2 : rowDiv ℚ a b k (der r n a b f) - (if a = b then (k : ℚ) • rowDiv ℚ a b k f else 0) ∈ M := by
      refine M.sub_mem (ih _ (hM f hf)) ?_
      split_ifs
      · exact M.smul_mem _ (ih f hf)
      · exact M.zero_mem
    rw [← h] at h2
    have h3 := M.smul_mem (((k + 1 : ℕ) : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3
end Formalism.CohomologicalDescent.LR
