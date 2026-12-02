-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.prod_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:09.399592+00:00
-- url     : https://prove2.me/submissions/c8885b2a-7965-4154-9823-777af8a76559

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_e2.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_adF_inl
import Theorems.hex_fb.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_adF_inr
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X)
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
theorem _root_.solution {U : Type} [CommGroup U] {T : Over (Sp k)} (P R : T ⟶ GF t x) (a : 𝓞 E) (W : (T.left ⟶ (GF t x).left) → U)
    (h₀ : ∏ I : ULift.{0} (Finset (Fin 2)), W (psum (GF t x) ![P, R ≫ (Over.pullback x).map (t.act.act (H.bar a))] I.down).left ^ cε 2 I = 1)
    (h₁ : ∏ I : ULift.{0} (Finset (Fin 2)), W (psum (GF t x) ![P ≫ (Over.pullback x).map (t.act.act a), R] I.down).left ^ cε 2 I = 1) :
    ∏ i : ULift.{0} (Finset (Fin 2)) ⊕ ULift.{0} (Finset (Fin 2)), W ((lift P R).left ≫ adF t x a i) ^ (Sum.elim (cε 2) (fun I => -cε 2 I) i) = 1 := by
  have e₀ := adF_inl t x P R a
  have e₁ := adF_inr t x P R a
  have A : ∏ I : ULift.{0} (Finset (Fin 2)), W ((lift P R).left ≫ adF t x a (Sum.inl I)) ^ cε 2 I = 1 :=
    (Finset.prod_congr rfl fun I _ => congrArg (fun z => W z ^ cε 2 I) (e₀ I)).trans h₀
  have B : ∏ I : ULift.{0} (Finset (Fin 2)), W ((lift P R).left ≫ adF t x a (Sum.inr I)) ^ cε 2 I = 1 :=
    (Finset.prod_congr rfl fun I _ => congrArg (fun z => W z ^ cε 2 I) (e₁ I)).trans h₁
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
  rw [A, B, inv_one, _root_.mul_one]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
