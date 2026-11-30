-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.val_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:59.52028+00:00
-- url     : https://prove2.me/submissions/62236eec-ebb9-4d4a-aa98-3499a1c6fba1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
attribute [instance] RatModel.integral
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
variable {M}
variable (M)
variable {M}
variable (M)
variable {M}
variable {K : Type} [Field K]
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution (x : Ω) : M.val M.pt x = x := by
  obtain ⟨U, f, hU, rfl⟩ := M.onto x
  exact val_valF ((top_le_preimage_iff M.pt U).1 (M.top_le_preimage_pt hU)) f
end GlobalTheory.ZH.RatModel
