-- Prove2me | solution 1 for PositivityTheory.HtPt.Stight.BadRed.isTight_trS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:20.138451+00:00
-- url     : https://prove2.me/submissions/8cc27005-250e-4d8e-88c8-94f51e697535

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_de.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbFactorProdRetract
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_92.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrdersOfZmodPExtremesStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_30.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductTightHopfOrdersStatement
import Definitions.hex_ea.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsHopfOrderStatement
import Definitions.hex_4a.hex_cb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_StightBad
import Theorems.hex_2b.hex_6c.Thm_PositivityTheory_HtPt_Stight_BadRed_trS_intFun
import Theorems.hex_40.hex_04.Thm_PositivityTheory_HtPt_Stight_BadRed_trS_addFun
import Theorems.hex_9c.hex_25.Thm_PositivityTheory_HtPt_Stight_BadRed_trS_pFun
import Theorems.hex_c7.hex_69.Thm_PositivityTheory_HtPt_Stight_BadRed_trS_inf
import Theorems.hex_e0.hex_34.Thm_PositivityTheory_HtPt_Stight_BadRed_trS_sup
import Theorems.hex_0e.hex_a5.Thm_PositivityTheory_HtPt_Stight_BadRed_trS_augIdeal
import Theorems.hex_67.hex_58.Thm_PositivityTheory_HtPt_Stight_BadRed_trS_sqIdeal
import Theorems.hex_67.hex_6d.Thm_PositivityTheory_HtPt_Stight_BadRed_hasLen_of_equiv
import Theorems.hex_4e.hex_59.Thm_PositivityTheory_HtPt_Stight_BadRed_hasColen_trS
import Theorems.hex_eb.hex_88.Thm_PositivityTheory_HtPt_Rc_hasLen_of_equiv
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_a6.hex_c3.Thm_ReciprocityTheory_PGsh_Up_hasLen_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Stight PositivityTheory.HtPt.Stight.BadRed
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {N N' : Type} [AddCommGroup N] [AddCommGroup N']
variable [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
namespace PositivityTheory.HtPt.Stight.BadRed
theorem _root_.solution {v : Valuation C NNReal} {q : ℕ} {M : Submodule R (N → C)} (e : N ≃+ N')
    (h : IsTight v q M) : IsTight v q (trS M e) := by
  obtain ⟨cA, cN, cO, h1, h2, h3, h4, h5⟩ := h
  have hcard : Fintype.card N = Fintype.card N' := Fintype.card_congr e.toEquiv
  refine ⟨cA, cN, cO, ?_, hasColen_trS e h2, ?_, ?_, ?_⟩
  · refine hasLen_of_equiv (subquotEquiv (tr e) _ _ _ _ ?_ ?_) h1
    · exact (trS_inf _ _ e).trans (by rw [trS_intFun, trS_addFun]; rfl)
    · exact (trS_sup _ _ e).trans (by
        rw [trS_pFun, show afFun q M = M ⊓ addFun R q N from rfl, trS_inf, trS_addFun]; rfl)
  · refine hasLen_of_equiv (subquotEquiv (tr e) _ _ _ _ ?_ ?_) h3
    · exact trS_augIdeal M e
    · exact (trS_sqIdeal _ e).trans (by rw [trS_augIdeal])
  · rw [← hcard]; exact h4
  · rw [← hcard]; exact h5
end PositivityTheory.HtPt.Stight.BadRed
