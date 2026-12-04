-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.hwV_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:51.142755+00:00
-- url     : https://prove2.me/submissions/ea565689-8c55-4bf6-a7a8-9c7e37971581

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe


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
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w) :
    hwV p q w lam2 ha hb ≠ 0 := fun h => hwNe ℚ _ _ le_rfl _ (congrArg Subtype.val h)
end Formalism.CohomologicalDescent.LR
