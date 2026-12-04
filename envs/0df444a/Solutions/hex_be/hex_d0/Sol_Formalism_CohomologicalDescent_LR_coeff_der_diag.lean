-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.coeff_der_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:46:24.762164+00:00
-- url     : https://prove2.me/submissions/237201a8-2b92-4a4b-a959-e49180740a2d

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one
import Theorems.hex_5e.hex_47.Thm_Formalism_GradedWeylDivisibility_lgraded_coeff_euler
import Theorems.hex_a0.hex_ae.Thm_Formalism_GradedWeylDivisibility_lgraded_weight_rowW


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
theorem _root_.solution {r n : ℕ} (a : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) (m : Fin r × Fin n →₀ ℕ) :
    coeff m (der r n a a f) = ((Finsupp.weight (rowW r n) m a : ℕ) : ℚ) * coeff m f := by
  rw [← rowDiv_one, lgraded_coeff_euler, lgraded_weight_rowW]
end Formalism.CohomologicalDescent.LR
