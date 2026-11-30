-- Prove2me | solution 1 for LateralTheory.E.LeafGlueProperPf.normal_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:19.102649+00:00
-- url     : https://prove2.me/submissions/42c54034-55ec-4f64-8bd4-aca7d6d1f6f2

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueProperPf
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (p : Sp R) :
    IsIntegrallyClosed ((Sp R).presheaf.stalk p) := by
  let q : PrimeSpectrum R := p
  have : IsIntegrallyClosed ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk q) := by
    haveI : q.asIdeal.IsPrime := q.isPrime
    exact isIntegrallyClosed_of_isLocalization (R := R) _ q.asIdeal.primeCompl
      (fun x hx => mem_nonZeroDivisors_of_ne_zero (fun h => hx (h ▸ q.asIdeal.zero_mem)))
  exact this
end LateralTheory.E.LeafGlueProperPf
