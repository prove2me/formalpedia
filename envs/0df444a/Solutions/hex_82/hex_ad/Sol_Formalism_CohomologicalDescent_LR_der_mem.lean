-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.der_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:19:59.586708+00:00
-- url     : https://prove2.me/submissions/ccb11cb3-1b39-4162-a4a7-2a7169ecd43b

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable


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
theorem _root_.solution {r n : ℕ} (ν : Fin n → ℕ) (a b : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ)
    (hf : f ∈ dualWeyl ℚ r n ν) : (der r n a b : Module.End ℚ _) f ∈ dualWeyl ℚ r n ν := by
  have h := rowDivStable ℚ r n ν a b 1 f hf
  rwa [rowDiv_one] at h
end Formalism.CohomologicalDescent.LR
