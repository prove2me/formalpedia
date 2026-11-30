-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.hat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:28.596686+00:00
-- url     : https://prove2.me/submissions/c5a6dd9a-74fc-4d45-95d8-7aa6ca2a302b

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (R : Setup ℓ) {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : hat R (1 : Matrix (Fin r) (Fin r) R.As) = 1 := by
  unfold hat
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
