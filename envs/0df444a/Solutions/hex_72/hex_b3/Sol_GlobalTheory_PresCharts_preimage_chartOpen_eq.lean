-- Prove2me | solution 1 for GlobalTheory.PresCharts.preimage_chartOpen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:32.400591+00:00
-- url     : https://prove2.me/submissions/6b444f3c-9197-4375-bdfc-5dbca351acd9

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Theorems.hex_15.hex_a6.Thm_GlobalTheory_PresCharts_exists_of_mem_chartOpen
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_PresCharts_le_preimage_chartOpen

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
theorem _root_.solution (hI : I ^ 2 = 0) (hinj : Function.Injective i) (P : S.Presents s i)
    (T : AffOp X₀) : i ⁻¹ᵁ chartOpen P T = T.unop.1 := by
  refine le_antisymm (fun x₀ hx₀ ↦ ?_) (le_preimage_chartOpen P T)
  obtain ⟨y₀, hy₀, e⟩ := exists_of_mem_chartOpen hI P T (i x₀) hx₀
  rw [← hinj e]
  exact hy₀
end GlobalTheory.PresCharts
