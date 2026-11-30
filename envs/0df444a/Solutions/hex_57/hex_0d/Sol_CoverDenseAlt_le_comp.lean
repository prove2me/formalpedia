-- Prove2me | solution 1 for CoverDenseAlt.le_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:50.003901+00:00
-- url     : https://prove2.me/submissions/d1accaf4-6c71-415f-ae7a-1f0634e30419

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CoverDenseAlt
variable {Z : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
namespace CoverDenseAlt
theorem _root_.solution (φ : A →+* A') {z : Sp A ⟶ Z} {V : Z.Opens} (h : ⊤ ≤ z ⁻¹ᵁ V) :
    ⊤ ≤ (spMap φ ≫ z) ⁻¹ᵁ V := fun p _ => h (Set.mem_univ ((spMap φ) p))
end CoverDenseAlt
