-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.der_hw_raise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:33.427354+00:00
-- url     : https://prove2.me/submissions/39970b1b-51ca-4a23-a443-8529085860c9

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one
import Theorems.hex_0c.hex_55.Thm_Formalism_GradedWeylDivisibility_hwRaise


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
theorem _root_.solution {r : ℕ} (ν : Fin r → ℕ) (a b : Fin r) (hab : a < b) : der r r a b (hw ℚ le_rfl ν) = 0 := by
  rw [← rowDiv_one]
  exact hwRaise ℚ r r le_rfl ν a b 1 hab le_rfl
end Formalism.CohomologicalDescent.LR
