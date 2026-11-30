-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.lift_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:46.675992+00:00
-- url     : https://prove2.me/submissions/51528bb0-cc89-46ab-861e-60edb9962602

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
import Theorems.hex_6a.hex_a3.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_exact_cyc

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
theorem _root_.solution (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (x : (K.X n).obj T) (hx : Cyc K n T x) :
    ∃ y, ((K.iCycles n).app T).hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (exact_cyc K n T) x (hx _)
end LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
