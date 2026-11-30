-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.exact_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:40.803293+00:00
-- url     : https://prove2.me/submissions/5d1941a1-1b99-4b48-9299-1cb2d7153e90

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
theorem _root_.solution (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) :
    ((ShortComplex.mk (K.iCycles n) (K.d n ((ComplexShape.down ℕ).next n)) (K.iCycles_d _ _)).map
      ((evaluation _ _).obj T)).Exact :=
  (ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n _ rfl)).map _
end LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
