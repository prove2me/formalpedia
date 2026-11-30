-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafTwPairExistsPf_LeafTwPairExists_of__3a195f05c8c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:19.350364+00:00
-- url     : https://prove2.me/submissions/d8e98a39-90f9-407b-aa22-85b1f23dea27

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Definitions.hex_15.hex_af.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPfExt
import Theorems.hex_51.hex_46.Thm_LateralTheory_E_LeafTwPairExistsPf_leafTwResExt
import Theorems.hex_8d.hex_17.Thm_LateralTheory_E_LeafTwPairExistsPf_LeafTwPairExists_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwPairExistsPf
variable (q : ℕ) (k : ℤ)
namespace LateralTheory.E.LeafTwPairExistsPf
theorem _root_.solution (h1 : LeafTwTensEx) (h2 : LeafTwTensRes) : LateralTheory.E.CupProductRingLaws.LeafTwPairExists :=
  LeafTwPairExists_of h1 h2 leafTwResExt
end LateralTheory.E.LeafTwPairExistsPf
