-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_pullRel_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:21:09.216525+00:00
-- url     : https://prove2.me/submissions/560fbcb6-de9f-4b9f-a243-54c7e4fca838

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_d8.hex_e4.Thm_GlobalTheory_GeomPointSections_exists_sec_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
variable {w : LB.Iso L' (L.pull F)} {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.GeomPointSections
theorem _root_.solution (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) {k : Y ⟶ Y'} (hk : k ≫ h = 𝟙 Y)
    (hk' : h ≫ k = 𝟙 Y') (hh : ∀ i, φ' i ≫ F = h ≫ φ i) (s' : LB.Sec (LB.LinComb L' φ' ε)) :
    ∃ s : LB.Sec (LB.LinComb L φ ε), PullRel w φ' φ ε h s.f s'.f := by
  obtain ⟨s, hs⟩ := exists_sec_up hw hL hL' (φ := φ) k
    (fun i => by rw [Category.assoc, hh, ← Category.assoc, hk, Category.id_comp]) s'
  refine ⟨s, fun Z r z p q a b => ?_⟩
  have e : (r ≫ h) ≫ k = r := by rw [Category.assoc, hk', Category.comp_id]
  have := hs Z (r ≫ h) z p q a ((congrArg (fun u : Z ⟶ Y' => u z ∈ LB.wchart L' φ' q) e).mpr b)
  rwa [e] at this
end GlobalTheory.GeomPointSections
