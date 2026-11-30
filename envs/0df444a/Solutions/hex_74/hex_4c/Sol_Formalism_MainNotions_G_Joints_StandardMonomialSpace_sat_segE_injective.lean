-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_segE_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:36:27.719825+00:00
-- url     : https://prove2.me/submissions/cce26e2b-5188-4a63-8cd8-2bad32760107

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) : Function.Injective (segE F j) := by
  intro a b h
  unfold segE at h
  exact ((F.letters j).orderIsoOfFin rfl).injective (Subtype.ext h)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
