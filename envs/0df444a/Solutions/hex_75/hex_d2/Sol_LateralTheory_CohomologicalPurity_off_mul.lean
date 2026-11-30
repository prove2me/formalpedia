-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.off_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:57.366656+00:00
-- url     : https://prove2.me/submissions/00af745f-bb3d-4cd5-adf3-5431d5fe8d13

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (A : Type) [CommRing A] (I1 I2 : Ideal A) : off A (I1 * I2) = off A I1 ⊓ off A I2 := by
  apply TopologicalSpace.Opens.ext
  change (PrimeSpectrum.zeroLocus ((I1 * I2 : Ideal A) : Set A))ᶜ =
    (PrimeSpectrum.zeroLocus (I1 : Set A))ᶜ ∩ (PrimeSpectrum.zeroLocus (I2 : Set A))ᶜ
  rw [PrimeSpectrum.zeroLocus_mul, Set.compl_union]
end LateralTheory.CohomologicalPurity
