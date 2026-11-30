-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.anX_isChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:24:33.318123+00:00
-- url     : https://prove2.me/submissions/d01cdf8c-2e2d-4d58-a525-e93d06302eac

import Definitions.hex_65.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnLawX
import Definitions.hex_c1.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ComposeLinearAction
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Theorems.hex_11.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anX_act
import Theorems.hex_41.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anX_law_chart
import Theorems.hex_99.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anX_tan
import Theorems.hex_de.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anX_trunc
import Theorems.hex_4e.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anX_zero
import Theorems.hex_d4.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_basis_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ' : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} [Algebra c.F ℂ]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution [StarRing (𝓞 E)] (F : FamilyUnif Xo σ' ty) (i : Fin F.n) (P : (F.Di i).La →+ (Fin g → ℂ))
    (hP : IsPeriod (F.Di i) ty P) (y : FrPt Xo c ℂ) (hy : y.x = F.u i P) (e' : Fin g ≃ Lt1 Dw)
    (hder : ∀ ℓ : Lt1 Dw, IsDerivAt0 (anE F i P) (Pi.single (e'.symm ℓ) 1) (y.u ℓ.1 ℓ.2))
    (hPair : IsHolTo (Set.univ : Set (Fin (2 * g) → ℂ)) fun v =>
      pullback.lift (F.ex i P (anPr 0 v)).left (F.ex i P (anPr 1 v)).left
        ((Over.w (F.ex i P (anPr 0 v))).trans (Over.w (F.ex i P (anPr 1 v))).symm)) :
    IsChart y g (anFB ty).G.F (anFB ty).A.act (anUvec e') (anX F i P hP y hy) where
  zero m := anX_zero F i P hP y hy m
  trunc m := anX_trunc F i P hP y hy m
  law m := anX_law_chart F i P hP y hy hPair m
  act m a := anX_act F i P hP y hy m a
  tan ℓ := anX_tan F i P hP y hy (e'.symm ℓ) (y.u ℓ.1 ℓ.2) (hder ℓ)
  basis v := basis_single e' v
end ReciprocityTheory.ChartRestriction.G.PullbackSections
