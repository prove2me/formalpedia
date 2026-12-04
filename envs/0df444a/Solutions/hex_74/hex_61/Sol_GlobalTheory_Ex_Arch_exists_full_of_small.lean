-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.exists_full_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:02.545702+00:00
-- url     : https://prove2.me/submissions/598f3c32-bae6-4198-b4e8-a7afab71826e

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_39.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThEqClassicalThetaFunctionValues
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
import Definitions.hex_1a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PeriodConstantPartEqZeroInjective
import Definitions.hex_78.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNFrame
import Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
import Definitions.hex_62.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSumAppellHumbert
import Definitions.hex_ca.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValIso
import Definitions.hex_64.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullEndo
import Definitions.hex_fc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VFEqGenValMul
import Definitions.hex_14.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymPmaps
import Definitions.hex_32.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_StalkUnitsSymmGm
import Definitions.hex_d6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DifferentiableQuot
import Definitions.hex_9e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValIsoChart
import Definitions.hex_f6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibLieOfLaws
import Definitions.hex_38.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VFCorr
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_86.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLogFrame
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPtNsmul
import Definitions.hex_76.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraceEqSumFinrank
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TripleStOfLaws
import Definitions.hex_e1.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_Reframe
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ObjStOfTripleReframe
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPointComplexDegenerationSmall
import Theorems.hex_75.hex_5d.Thm_GlobalTheory_Ex_Arch_of_steps
import Theorems.hex_7e.hex_af.Thm_GlobalTheory_ActValues_brAct
import Theorems.hex_33.hex_c7.Thm_GlobalTheory_Ex_Arch_AbVal_valSt
import Theorems.hex_a8.hex_63.Thm_GlobalTheory_Ex_Arch_FibEx_fibEx
import Theorems.hex_08.hex_fe.Thm_GlobalTheory_Ex_Arch_FibPrim_fibPrim_of_laws
import Theorems.hex_95.hex_77.Thm_GlobalTheory_Ex_Arch_FibRos_fibRosSt
import Theorems.hex_59.hex_6e.Thm_GlobalTheory_Ex_Arch_FibSym_fibSymSt
import Theorems.hex_76.hex_58.Thm_GlobalTheory_Ex_Arch_Wp_wp_eq
import Theorems.hex_0f.hex_31.Thm_GlobalTheory_Ex_Arch_dict_of_val
import Theorems.hex_0d.hex_ee.Thm_GlobalTheory_Ex_Arch_fibCubeSt
import Theorems.hex_17.hex_8a.Thm_GlobalTheory_Ex_Arch_fibGrp
import Theorems.hex_be.hex_e7.Thm_GlobalTheory_Ex_Arch_fibLie_of_laws
import Theorems.hex_1c.hex_02.Thm_GlobalTheory_Ex_Arch_fibSec
import Theorems.hex_b7.hex_79.Thm_GlobalTheory_Ex_Arch_objSt_of_triple_reframe
import Theorems.hex_b2.hex_28.Thm_GlobalTheory_Ex_Arch_ptSt
import Theorems.hex_6a.hex_15.Thm_GlobalTheory_Ex_Arch_qkSt_of_ptSt
import Theorems.hex_4a.hex_f9.Thm_GlobalTheory_Ex_Arch_reframe
import Theorems.hex_28.hex_56.Thm_GlobalTheory_Ex_Arch_theta_sum_appellHumbert
import Theorems.hex_2e.hex_98.Thm_GlobalTheory_Ex_Arch_towerSt_of
import Theorems.hex_21.hex_2e.Thm_GlobalTheory_Ex_Arch_tripleSt_of_laws
import Theorems.hex_59.hex_5f.Thm_GlobalTheory_Ex_Arch_txSt_of_ptSt
import Theorems.hex_64.hex_80.Thm_GlobalTheory_Ex_Arch_typeSt
import Theorems.hex_61.hex_ad.Thm_GlobalTheory_Ex_GtValues_points_correspond
import Theorems.hex_fa.hex_09.Thm_GlobalTheory_Ex_brFam
import Theorems.hex_bd.hex_1e.Thm_GlobalTheory_WeilValues_weil_eq_values


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.Ex.Arch
theorem _root_.solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun {_} _ _ _ {H} D => ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ] (A : ArcF D R ℂ), A.ρ = H.rt0 → ∀ (k : ℕ) (β : A.N.Form k), A.Bal β → ∀ (m : ℕ) (hm : m ^ 2 ∣ k), Odd m → ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂˣ, ‖(u : ℂ)‖ < ε → (∀ x, Summable fun χ => ‖(A.N.twist β u).txT m (A.N.twQ β u hm (A.q _ x)) χ‖) ∧ ∃ o : Full D ℂ, o.ρ = H.rt0 ∧ o.I.ζ (m ^ 2) = A.I.ζ (m ^ 2) ∧ o.Theta m fun x => (A.N.twist β u).tx m (A.N.twQ β u hm (A.q _ x)) := fun hV _ _ _ _ _ hT =>
  have hL : Laws := hV.1.1
  have hL2 : Laws2 := hV.1.2.1
  have hF : BrFamSt := _root_.GlobalTheory.Ex.brFam hL hL2
  of_steps hL hL2 hT
    (_root_.GlobalTheory.Ex.Arch.dict_of_val (_root_.GlobalTheory.ActValues.brAct hL) (_root_.GlobalTheory.Ex.Arch.AbVal.valSt hL hF (_root_.GlobalTheory.Ex.Arch.FibEx.fibEx hL hT) _root_.GlobalTheory.Ex.Arch.fibGrp (_root_.GlobalTheory.Ex.Arch.fibCubeSt hL) (_root_.GlobalTheory.Ex.Arch.FibSym.fibSymSt hL)
      (_root_.GlobalTheory.Ex.Arch.FibRos.fibRosSt hL) (_root_.GlobalTheory.Ex.Arch.FibPrim.fibPrim_of_laws hL) _root_.GlobalTheory.Ex.Arch.fibSec (_root_.GlobalTheory.Ex.Arch.fibLie_of_laws hL)))
    (_root_.GlobalTheory.Ex.Arch.towerSt_of _root_.GlobalTheory.Ex.GtValues.points_correspond (_root_.GlobalTheory.WeilValues.weil_eq_values _root_.GlobalTheory.Ex.GtValues.points_correspond hF) _root_.GlobalTheory.Ex.Arch.ptSt (_root_.GlobalTheory.Ex.Arch.qkSt_of_ptSt _root_.GlobalTheory.Ex.Arch.ptSt) _root_.GlobalTheory.Ex.Arch.Wp.wp_eq)
    _root_.GlobalTheory.Ex.Arch.typeSt (_root_.GlobalTheory.Ex.Arch.objSt_of_triple_reframe hL (_root_.GlobalTheory.Ex.Arch.tripleSt_of_laws hL hT) (_root_.GlobalTheory.Ex.Arch.reframe hT)) _root_.GlobalTheory.Ex.Arch.theta_sum_appellHumbert (_root_.GlobalTheory.Ex.Arch.txSt_of_ptSt _root_.GlobalTheory.Ex.Arch.ptSt)
end GlobalTheory.Ex.Arch
