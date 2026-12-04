-- Prove2me | solution 1 for GlobalTheory.GermValuation.constantCoeff_of_isSer1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:12:02.075845+00:00
-- url     : https://prove2.me/submissions/5c2a91e2-fbd8-4671-8633-869881ef241b

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGe
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroLinearCombinationIntegralSections
import Theorems.hex_9d.hex_a8.Thm_GlobalTheory_JetSer_fnVal_specMap
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermValuation
namespace GlobalTheory.GermValuation
theorem _root_.solution (halg : JetSer.JetAlgSt) (hrep : JetSer.RepSt) {R : Type} [CommRing R]
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {d : ℕ} {x : JetSer.Fam G (Fin d)} (hx : Chart.IsUnivChart G d x)
    {U : G.left.Opens} (e : Spec (CommRingCat.of R) ⟶ G.left) (he : e = η[G].left) (hU : ⊤ ≤ e ⁻¹ᵁ U) {f : Γ(G.left, U)} {g : PS R 1 d}
    (h : JetSer.IsSer1 x U f g) : MvPowerSeries.constantCoeff g = JetSer.fnVal e U f := by
  have hr := (hrep R G d x hx (Fin 1 × Fin d)).2.2.2.1
  have hs := (h 1 _ _ hr 0).2
  have e₁ : (1 : Chart.sp (R₀ := R) (Chart.JetR R (Fin 1 × Fin d) 0) ⟶ G).left =
      Spec.map (CommRingCat.ofHom (algebraMap R (Chart.JetR R (Fin 1 × Fin d) 0))) ≫ e := by
    rw [he, Hom.one_def, Over.comp_left]
    congr 1
  beta_reduce at hs
  rw [e₁, JetSer.fnVal_specMap _ _ _ hU] at hs
  have e₂ := congrArg (Chart.jetAug R (Fin 1 × Fin d) 0) hs
  rw [AlgHom.commutes, ((halg R (Fin 1 × Fin d)).2.1 0 _).2] at e₂
  have e₃ : ev (n := 1) ![(0 : Fin d → PS R 1 d)] g = MvPowerSeries.C (MvPowerSeries.constantCoeff g) := by
    have := MvPowerSeries.subst_zero_eq_C_constantCoeff (τ := Fin 1 × Fin d) (S := R) (f := g)
    refine Eq.trans ?_ this
    unfold ev
    congr 1
    funext p
    obtain ⟨a, b⟩ := p
    fin_cases a
    rfl
  rw [e₃, MvPowerSeries.constantCoeff_C] at e₂
  exact e₂.symm
end GlobalTheory.GermValuation
