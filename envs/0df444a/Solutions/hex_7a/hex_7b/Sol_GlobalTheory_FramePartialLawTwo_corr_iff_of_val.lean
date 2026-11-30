-- Prove2me | solution 1 for GlobalTheory.FramePartialLawTwo.corr_iff_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:51:26.121129+00:00
-- url     : https://prove2.me/submissions/7113b9b3-9e7f-4295-bd21-c28965083df7

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePartialLawTwo
namespace GlobalTheory.FramePartialLawTwo
theorem _root_.solution {X X' Y : Scheme.{0}} {L : LB X} {L' : LB X'} (hL : L.IsLB) (hL' : L'.IsLB)
    {K₁ K₂ K₃ K₄ : Type} [Fintype K₁] [Fintype K₂] [Fintype K₃] [Fintype K₄]
    {φ₁ : K₁ → (Y ⟶ X)} {ε₁ : K₁ → ℤ} {φ₂ : K₂ → (Y ⟶ X)} {ε₂ : K₂ → ℤ}
    {φ₃ : K₃ → (Y ⟶ X')} {ε₃ : K₃ → ℤ} {φ₄ : K₄ → (Y ⟶ X')} {ε₄ : K₄ → ℤ}
    {a : LB.Gen (LB.LinComb L φ₁ ε₁)} {b : LB.Gen (LB.LinComb L φ₂ ε₂)}
    {a' : LB.Gen (LB.LinComb L' φ₃ ε₃)} {b' : LB.Gen (LB.LinComb L' φ₄ ε₄)}
    (h : ∀ (y : Y) J J', Good L y J → Good L' y J' →
      ∃ c, val a (𝟙 Y) y J = c * val a' (𝟙 Y) y J' ∧ val b (𝟙 Y) y J = c * val b' (𝟙 Y) y J') :
    LB.Gen.Corr L _ _ _ _ a b ↔ LB.Gen.Corr L' _ _ _ _ a' b' := by
  constructor
  · intro H
    refine corr_of_val hL' fun y J' hJ' => ?_
    choose J hJ using fun χ : Y ⟶ X => exists_chart hL (χ y)
    obtain ⟨c, e₁, e₂⟩ := h y J J' hJ hJ'
    exact mul_left_cancel (e₁.symm.trans ((val_corr hJ H _).trans e₂))
  · intro H
    refine corr_of_val hL fun y J hJ => ?_
    choose J' hJ' using fun χ : Y ⟶ X' => exists_chart hL' (χ y)
    obtain ⟨c, e₁, e₂⟩ := h y J J' hJ hJ'
    exact e₁.trans ((congrArg (c * ·) (val_corr hJ' H _)).trans e₂.symm)
end GlobalTheory.FramePartialLawTwo
