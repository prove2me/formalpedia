-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sel_red_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:05:10.045957+00:00
-- url     : https://prove2.me/submissions/66765c33-7423-49e0-9408-2cfd8d2ff0d7

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_73.hex_08.Def_Lemmata_ComplementLifts_ComplLift
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport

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
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {ι : Type} [Fintype ι] (c : ι → O) (v : ι → MvPolynomial σ O) :
    MvPolynomial.map (IsLocalRing.residue O) (∑ i, c i • v i) =
      ∑ i, IsLocalRing.residue O (c i) • MvPolynomial.map (IsLocalRing.residue O) (v i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
end Formalism.MainNotions.SelectionLemmas.Pf
