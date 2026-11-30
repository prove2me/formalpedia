-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:39.516133+00:00
-- url     : https://prove2.me/submissions/acaab891-9bf9-4423-be15-68d7a7f3855c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_58.hex_d8.Thm_GlobalTheory_ZH_RatModel_IsHom_map_mem_O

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
variable (M)
variable {M}
variable {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'} {f : M'.Z ⟶ M.Z}
namespace GlobalTheory.ZH.RatModel
namespace IsHom
theorem _root_.solution (hf : M.IsHom M' φ f) {J : Type} {t : J → Ω} {i : J} {z : M'.Z} (h : M.Div t i (f z)) :
    M'.Div (fun j => φ (t j)) i z := by
  show φ (t i) ≠ 0 ∧ ∀ j, φ (t j) / φ (t i) ∈ M'.O z
  refine ⟨(map_ne_zero φ).2 h.1, fun j => ?_⟩
  rw [← map_div₀]
  exact hf.map_mem_O (h.2 j)
end IsHom
end GlobalTheory.ZH.RatModel
