-- Prove2me | solution 1 for GlobalTheory.PushSym.prod_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:59:23.081046+00:00
-- url     : https://prove2.me/submissions/8662a4a4-fb90-4b03-9bb1-4f1f2b1d4d29

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FamSyPush
import Theorems.hex_39.hex_35.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cube__6ab39bbe7291
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open GlobalTheory GlobalTheory.PushSym
namespace GlobalTheory.PushSym
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
    {T : Over X0} (a b : T ⟶ t.G) (s : T ⟶ T) (ha : s ≫ a = b) (hb : s ≫ b = a) {U : Type} [CommGroup U]
    (h : (T.left ⟶ t.G.left) → U) :
    ∏ k, h (s.left ≫ cφG t ![a, b] k) ^ cε 2 k = ∏ k, h (cφG t ![a, b] k) ^ cε 2 k := by
  have e : ∀ k, s.left ≫ cφG t ![a, b] k = cφG t ![b, a] k := fun k => by
    have := psum_hom (preHom (G := t.G) s) ![a, b] k.down
    have e2 : (fun i => preHom (G := t.G) s (![a, b] i)) = ![b, a] := by
      funext i; fin_cases i
      exacts [ha, hb]
    rw [e2] at this
    exact congrArg (fun q => q.left) this
  refine (Finset.prod_congr rfl fun k _ => congrArg (fun q => h q ^ cε 2 k) (e k)).trans ?_
  refine (prod_cube₂ b a h).trans (Eq.trans ?_ (prod_cube₂ a b h).symm)
  rw [_root_.mul_comm b a, mul_right_comm (h (a * b).left)]
end GlobalTheory.PushSym
