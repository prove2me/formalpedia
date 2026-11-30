-- Prove2me | solution 1 for GlobalTheory.PresCharts.le_preimage_chartOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:57:46.103607+00:00
-- url     : https://prove2.me/submissions/6d677837-a5ab-4811-9345-c90e7f724271

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Theorems.hex_ad.hex_1b.Thm_GlobalTheory_PresCharts_range_affPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresCharts
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
namespace GlobalTheory.PresCharts
theorem _root_.solution (P : S.Presents s i) (T : AffOp X₀) :
    T.unop.1 ≤ i ⁻¹ᵁ chartOpen P T := by
  haveI := P.isOpen T
  intro x₀ hx₀
  have hx' : x₀ ∈ Set.range (affPt s₀ T.unop) := by rw [range_affPt]; exact hx₀
  obtain ⟨q, rfl⟩ := hx'
  change i (affPt s₀ T.unop q) ∈ ((P.y T).opensRange : Set X)
  rw [Scheme.Hom.coe_opensRange, ← Scheme.Hom.comp_apply, ← P.red T, Scheme.Hom.comp_apply]
  exact Set.mem_range_self _
end GlobalTheory.PresCharts
