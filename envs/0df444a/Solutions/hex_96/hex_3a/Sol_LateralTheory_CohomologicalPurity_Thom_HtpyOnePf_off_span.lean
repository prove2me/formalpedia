-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.off_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:12.851651+00:00
-- url     : https://prove2.me/submissions/50875f03-6f91-4557-ac82-3b194cdcebd4

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_3d.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyOnePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyOnePf
namespace LateralTheory.CohomologicalPurity.Thom.HtpyOnePf
theorem _root_.solution (A : Type) [CommRing A] (x : A) :
    off A (Ideal.span {x}) = PrimeSpectrum.basicOpen x := by
  apply TopologicalSpace.Opens.ext
  change (PrimeSpectrum.zeroLocus ((Ideal.span {x} : Ideal A) : Set A))ᶜ = _
  rw [PrimeSpectrum.zeroLocus_span]; exact (PrimeSpectrum.basicOpen_eq_zeroLocus_compl x).symm
end LateralTheory.CohomologicalPurity.Thom.HtpyOnePf
