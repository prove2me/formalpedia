-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.fock_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:14:15.635864+00:00
-- url     : https://prove2.me/submissions/931eef59-d0b7-4db1-9419-a72f840ec056

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one
import Theorems.hex_e0.hex_81.Thm_Formalism_GradedWeylDivisibility_fockQRowDivAdj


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
theorem _root_.solution {r n : ℕ} (a b : Fin r) (f g : MvPolynomial (Fin r × Fin n) ℚ) :
    fockQ (der r n a b f) g = fockQ f (der r n b a g) := by
  rw [← rowDiv_one, ← rowDiv_one]
  exact fockQRowDivAdj r n a b 1 f g
end Formalism.CohomologicalDescent.LR
