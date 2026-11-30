-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.PushPf.pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:13.113135+00:00
-- url     : https://prove2.me/submissions/86b574b8-d2b6-4c40-9b9f-ebfaffbe574a

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e0.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_PresSheafify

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.PushPf
variable (R : Type) [CommRing R]
namespace LateralTheory.CohomologicalPurity.Bd.PushPf
theorem _root_.solution (p : ℤ) : PreservesColimitsOfShape WalkingSpan (chains R ⋙ HomologicalComplex.eval _ _ p) := by
  by_cases hp : ∃ k : ℕ, ComplexShape.embeddingDownNat.f k = p
  · obtain ⟨k, rfl⟩ := hp
    have := pres_N R k
    exact preservesColimitsOfShape_of_natIso (isoC R k).symm
  · push Not at hp
    apply Functor.preservesColimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    intro X
    exact HomologicalComplex.isZero_extend_X _ _ _ hp
end LateralTheory.CohomologicalPurity.Bd.PushPf
