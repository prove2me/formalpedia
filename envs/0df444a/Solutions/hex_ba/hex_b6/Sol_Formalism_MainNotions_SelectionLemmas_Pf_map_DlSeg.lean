-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.map_DlSeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:49:45.127532+00:00
-- url     : https://prove2.me/submissions/e14a9291-fd74-44d6-acd3-d61aa8496a40

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
import Theorems.hex_7d.hex_ac.Thm_Formalism_MainNotions_SelectionLemmas_Pf_map_detPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n' r : ℕ} [NeZero n'] (X : Dat n' r)
    (p K : ℕ) (j : ℤ) : MvPolynomial.map f (X.DlSeg p K R j) = X.DlSeg p K S j := by
  unfold Dat.DlSeg
  rw [map_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [map_pow, map_detPl]
end Formalism.MainNotions.SelectionLemmas.Pf
