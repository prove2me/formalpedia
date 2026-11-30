-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.genOf_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:40.623166+00:00
-- url     : https://prove2.me/submissions/21b9d53d-56cf-49cc-870c-c02c77f0f2ec

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution : GenOf (Y := Y) M fun _ _ _ => 1 := by
  refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, LB.oneGen M, ?_, fun U _ h => by simp⟩
  intro i j
  have hg : (LB.LinComb M (Y := Y) (K := PEmpty) PEmpty.elim PEmpty.elim).g i j = 1 := by
    simp [LB.LinComb]
    rfl
  rw [hg, _root_.one_mul]
  simp only [LB.oneGen, map_one]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
