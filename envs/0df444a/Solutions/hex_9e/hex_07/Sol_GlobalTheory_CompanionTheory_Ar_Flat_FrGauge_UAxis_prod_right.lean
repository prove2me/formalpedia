-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.prod_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:05.984223+00:00
-- url     : https://prove2.me/submissions/30c2d3d8-c2d4-4d9d-a0a9-cf710fb081fc

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_5a.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_prod_cube
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_psum_nil
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_psum_fst
import Theorems.hex_87.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_psum_snd
import Theorems.hex_52.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_psum_both
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
variable {U : Type} [CommGroup U] {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsCommMonObj G] {T : Over S}
  {F : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
theorem _root_.solution (W : (T.left ⟶ G.left) → U) (A : T ⟶ G) :
    ∏ I : ULift.{0} (Finset (Fin 2)), W (psum G ![A, 1] I.down).left ^ cε 2 I = 1 := by
  rw [prod_cube (fun I => W (psum G ![A, 1] I.down).left)]
  simp only [psum_nil, psum_fst, psum_snd, psum_both, _root_.mul_one]
  simp [mul_comm]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
