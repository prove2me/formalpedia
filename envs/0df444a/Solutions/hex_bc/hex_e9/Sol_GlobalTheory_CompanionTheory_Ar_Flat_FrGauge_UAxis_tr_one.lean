-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.tr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:09.428254+00:00
-- url     : https://prove2.me/submissions/c86faa75-fdef-47ec-ac17-18531830dd56

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_b6.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_appTop_eq_one
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X Y F Y' Z : Scheme.{0}} {L : LB X} {M : LB Y} {f : F ⟶ X} {g : F ⟶ Y}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
theorem _root_.solution {K : Type} [Fintype K] (hL : L.IsLB) (hM : M.IsLB) {w : LB.Iso (L.pull f) (M.pull g)}
    {φ : K → (Y' ⟶ F)} {φL : K → (Y' ⟶ X)} {φM : K → (Y' ⟶ Y)} {ε : K → ℤ} {c : LB.Gen (LB.LinComb L φL ε)}
    {b : LB.Gen (LB.LinComb M φM ε)} {u : Γ(Y', ⊤)ˣ} (hT : Tr w φ φL φM ε c b u) (r : Z ⟶ Y')
    (hc : ∀ z JL, Good L z JL → val c r z JL = 1) (hb : ∀ z JM, Good M z JM → val b r z JM = 1)
    (hp : ∀ z JL JM, ∏ k, wv w (r ≫ φ k) z JL JM ^ ε k = 1) : r.appTop.hom u.val = 1 :=
  appTop_eq_one r u fun z => by
    choose JL hJL using fun χ : Z ⟶ X => exists_chart hL (χ z)
    choose JM hJM using fun χ : Z ⟶ Y => exists_chart hM (χ z)
    have e := hT Z r z JL JM hJL hJM
    rw [hc z JL hJL, hp, hb z JM hJM, _root_.mul_one, _root_.mul_one] at e
    exact e.symm
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
