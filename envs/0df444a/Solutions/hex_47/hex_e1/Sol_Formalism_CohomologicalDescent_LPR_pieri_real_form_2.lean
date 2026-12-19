-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LPR.pieri_real_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:02:53.099516+00:00
-- url     : https://prove2.me/submissions/e347fbe9-94e3-436d-aa14-a860919c71b8

import Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Theorems.hex_49.hex_ac.Thm_Formalism_CohomologicalDescent_LPR_real_form_finite
import Theorems.hex_f3.hex_4f.Thm_Formalism_CohomologicalDescent_LPR_real_form_modular
import Theorems.hex_62.hex_51.Thm_Formalism_CohomologicalDescent_LPR_real_form_generation
import Theorems.hex_bd.hex_6e.Thm_Formalism_CohomologicalDescent_LP_pieri_generated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
namespace Formalism.CohomologicalDescent.LPR
theorem _root_.solution : PieriReal := by
  intro p q w lam2 ha hb n
  have : FiniteDimensional ℚ (VQ p q w lam2) := real_form_finite _ _ _
  exact pieri_generated ℚ (Fin p) _ q _ _ lam2 (real_form_modular p q w lam2) (real_form_generation p q w lam2 ha hb) n
end Formalism.CohomologicalDescent.LPR
