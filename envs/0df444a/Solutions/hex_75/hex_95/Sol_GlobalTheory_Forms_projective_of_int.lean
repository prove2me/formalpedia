-- Prove2me | solution 1 for GlobalTheory.Forms.projective_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:14:46.558642+00:00
-- url     : https://prove2.me/submissions/6b87b05d-9f7f-4795-a8f5-819f5f0392c0

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Theorems.hex_2d.hex_ff.Thm_GlobalTheory_Forms_torsion_eq_bot_of_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable (O : Type*) [CommRing O] (X : Type*) [AddCommGroup X] [Module O X]
namespace GlobalTheory.Forms
theorem _root_.solution [IsDedekindDomain O] [Module.Finite ℤ O] [Module.Finite ℤ X]
    [Module.IsTorsionFree ℤ X] : Module.Projective O X := by
  have : Module.Finite O X := Module.Finite.of_restrictScalars_finite ℤ O X
  have : Module.Flat O X :=
    IsDedekindDomain.flat_iff_torsion_eq_bot.2 (torsion_eq_bot_of_int O X)
  have : Module.FinitePresentation O X := Module.finitePresentation_of_finite O X
  exact Module.Flat.projective_of_finitePresentation
end GlobalTheory.Forms
