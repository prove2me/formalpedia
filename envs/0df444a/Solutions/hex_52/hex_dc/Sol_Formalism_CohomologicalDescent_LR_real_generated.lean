-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.real_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:29:18.708472+00:00
-- url     : https://prove2.me/submissions/b8451955-67e3-4f63-8c8f-340f118e7a27

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_90.hex_27.Thm_Formalism_CohomologicalDescent_LR_hwV_mem
import Theorems.hex_43.hex_43.Thm_Formalism_CohomologicalDescent_LR_top_of_stable
import Theorems.hex_9d.hex_be.Thm_Formalism_CohomologicalDescent_LR_hwV_ne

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
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution : RealGenerated := by
  intro p q w lam2 ha hb U hW hU
  refine top_of_stable p q w lam2 ha hb U hU ?_
  intro h0
  have h1 : hwV p q w lam2 ha hb ∈ U := hW (hwV_mem p q w lam2 ha hb)
  rw [h0, Submodule.mem_bot] at h1
  exact hwV_ne p q w lam2 ha hb h1
end Formalism.CohomologicalDescent.LR
