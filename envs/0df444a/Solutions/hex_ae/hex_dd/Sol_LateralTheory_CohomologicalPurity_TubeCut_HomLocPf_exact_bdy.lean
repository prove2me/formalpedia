-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.exact_bdy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:38.141267+00:00
-- url     : https://prove2.me/submissions/09d6fb40-d360-4641-bced-ad45039e128c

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
    ((ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ _ _)).map ((evaluation _ _).obj T)).Exact :=
  (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel _ n (ChainComplex.prev ℕ n))).map _
end LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
