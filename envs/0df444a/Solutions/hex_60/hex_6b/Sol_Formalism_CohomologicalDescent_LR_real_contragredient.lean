-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.real_contragredient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:12:03.710577+00:00
-- url     : https://prove2.me/submissions/7420e00c-f432-4e15-b770-e715d46942c9

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_62.hex_4f.Thm_Formalism_CohomologicalDescent_LR_formB_apply
import Theorems.hex_a3.hex_ab.Thm_Formalism_CohomologicalDescent_LR_fock_der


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
theorem _root_.solution : RealContra := by
  intro p q w lam2 a b x y
  show formB p q w lam2 (EV p q w lam2 a b x) y = formB p q w lam2 x (EV p q w lam2 b a y)
  rw [formB_apply, formB_apply, EV_coe, EV_coe, fock_der]
end Formalism.CohomologicalDescent.LR
