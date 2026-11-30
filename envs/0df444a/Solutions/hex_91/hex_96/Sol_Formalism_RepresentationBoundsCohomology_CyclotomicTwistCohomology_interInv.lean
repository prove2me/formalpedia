-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.interInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:50.935921+00:00
-- url     : https://prove2.me/submissions/d45e4b65-1619-461a-97d4-5c54f64229ff

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Theorems.hex_16.hex_83.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_mat_cancel
import Theorems.hex_ff.hex_48.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_map_scalar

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
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatInterInv := by
  intro ℓ _ G _ OC _ _ actO r S S' Y Y' hℓ hY h1 h2 g
  apply mat_cancel (ℓ : OC) hℓ
  calc (ℓ : OC) • (Y'.map (actO g) * S.Mx g)
      = Y'.map (actO g) * S.Mx g * ((ℓ : OC) • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
    _ = Y'.map (actO g) * (S.Mx g * Y) * Y' := by rw [← h1]; simp only [Matrix.mul_assoc]
    _ = (Y'.map (actO g) * Y.map (actO g)) * S'.Mx g * Y' := by rw [← hY g]; simp only [Matrix.mul_assoc]
    _ = ((ℓ : OC) • 1) * S'.Mx g * Y' := by
        rw [← map_scalar (actO g), ← h2, Matrix.map_mul]
    _ = (ℓ : OC) • (S'.Mx g * Y') := by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
