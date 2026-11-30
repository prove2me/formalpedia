-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.exists_thr_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:22:01.586584+00:00
-- url     : https://prove2.me/submissions/0b345263-6f94-41dd-84a2-34ccdf2943ce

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
open Formalism.MainNotions.CovariantDegrees
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (v : WithTop ℤ) (Bv : Finset ℤ) :
    ∃ t : ℤ, (t : WithTop ℤ) ≤ v ∧ ∀ X ∈ Bv, (X : WithTop ℤ) ≤ v → X ≤ t := by
  induction v using WithTop.recTopCoe with
  | top =>
    obtain ⟨t, ht⟩ := Bv.exists_le
    exact ⟨t, le_top, fun X hX _ => ht X hX⟩
  | coe z => exact ⟨z, le_rfl, fun X _ h => WithTop.coe_le_coe.mp h⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
