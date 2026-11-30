-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafPolyPf.one_tmul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:21.37479+00:00
-- url     : https://prove2.me/submissions/88ecf424-9859-4e95-b0fa-7f16c8e0a6d7

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPolyPf
namespace LateralTheory.CohomologicalPurity.LeafPolyPf
theorem _root_.solution {P S A : Type} [CommRing P] [CommRing S] [CommRing A] [Algebra P S] [Algebra P A]
    (p : P) : (1 : S) ⊗ₜ[P] algebraMap P A p = algebraMap P S p ⊗ₜ[P] (1 : A) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
end LateralTheory.CohomologicalPurity.LeafPolyPf
