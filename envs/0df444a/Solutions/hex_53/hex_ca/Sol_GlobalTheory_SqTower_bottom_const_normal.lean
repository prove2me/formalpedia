-- Prove2me | solution 1 for GlobalTheory.SqTower.bottom_const_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:54.12155+00:00
-- url     : https://prove2.me/submissions/b53d58a7-7483-4353-8123-a8492b27a6c1

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_4f.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorNegSpaceFrameChangeConjSubst
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompat
import Definitions.hex_fb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorBasisChangeEqSubstitution
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassSignature
import Definitions.hex_5b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawsRescaleWithS
import Definitions.hex_73.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTowerConstantsDifferByFactor
import Theorems.hex_06.hex_68.Thm_GlobalTheory_SqTower_Normal_exists_haar_factor
import Theorems.hex_db.hex_a4.Thm_GlobalTheory_SqTower_Normal_ker_left
import Theorems.hex_11.hex_63.Thm_P2M_GlobalTheory_SqTower_Normal_ker__left_26594ef58113
import Theorems.hex_fb.hex_33.Thm_GlobalTheory_SqTower_Normal_ker_eq
import Theorems.hex_22.hex_e2.Thm_P2M_GlobalTheory_SqTower_Normal_ker__eq_c4a2473c9bc8
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_98.hex_5e.Thm_GlobalTheory_LastSteps_Good_const_mul
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_00.hex_a4.Thm_GlobalTheory_Mem_Th_WeilFun_ker_left
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SqTower
open MeasureTheory GlobalTheory.SqTower.Normal
namespace GlobalTheory.SqTower
theorem _root_.solution : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData Lc sc} (W : G.Weil) (i j : Fin D.R.m) {A A' WW : HSp D} (X Y : Tri T A A' WW),
  IsBottomTri W i j X → GlobalTheory.SqTower.IsStageC W i j 0 0 Y →
  Y.rA.Λ = X.rA.Λ → Y.rA'.Λ = X.rA'.Λ → Y.rW.Λ = X.rW.Λ → Y.rA.β = X.rA.β → Y.rA'.β = X.rA'.β → Y.rW.β = X.rW.β →
  ∀ c : T → ℂ, Y.IsConst W.ψ W.θ c → ∃ κ : ℂ, κ ≠ 0 ∧ X.IsConst W.ψ W.θ (fun t => κ * c t) := by
  intro D T Lc sc G W i j A A' WW X Y hB hS l1 l2 l3 b1 b2 b3 c hc
  have hX := hB.is
  have hY := hS.2.2.2.2.2.2.2
  obtain ⟨a, ha, k1⟩ := ker_eq hX hY hB.std hB.stdW l1 l3 b1 b3
  obtain ⟨a', ha', k2⟩ := ker'_eq hX hY hB.std' hB.stdW l2 l3 b2 b3
  obtain ⟨m, hm, m1⟩ := exists_haar_factor A hX.meas hY.meas
  obtain ⟨m', hm', m2⟩ := exists_haar_factor A' hX.meas' hY.meas'
  obtain ⟨⟨t₀, ht₀⟩, P, P', H⟩ := hc
  obtain ⟨Q, hQ⟩ := k1 P
  obtain ⟨Q', hQ'⟩ := k2 P'
  have e1 : ∀ t h, X.ker W.ψ W.θ t Q h = fun g => a⁻¹ * Y.ker W.ψ W.θ t P h g := fun t h => funext fun g => by
    rw [hQ, inv_mul_cancel_left₀ ha]
  have e2 : ∀ t h, X.ker' W.ψ W.θ t Q' h = fun g => a'⁻¹ * Y.ker' W.ψ W.θ t P' h g := fun t h => funext fun g => by
    rw [hQ', inv_mul_cancel_left₀ ha']
  have i1 : ∀ t h, X.I W.ψ W.θ t Q h = m * a⁻¹ * Y.I W.ψ W.θ t P h := fun t h => by
    rw [Tri.I, (m1 _ (ker_left hX t Q h)).2, e1, integral_const_mul, mul_assoc]; rfl
  have i2 : ∀ t h, X.I' W.ψ W.θ t Q' h = m' * a'⁻¹ * Y.I' W.ψ W.θ t P' h := fun t h => by
    rw [Tri.I', (m2 _ (ker'_left hX t Q' h)).2, e2, integral_const_mul, mul_assoc]; rfl
  have n1 : m * a⁻¹ ≠ 0 := mul_ne_zero hm (inv_ne_zero ha)
  have n2 : m' * a'⁻¹ ≠ 0 := mul_ne_zero hm' (inv_ne_zero ha')
  refine ⟨m * a⁻¹ / (m' * a'⁻¹), div_ne_zero n1 n2, ⟨t₀, mul_ne_zero (div_ne_zero n1 n2) ht₀⟩, Q, Q', fun t =>
    ⟨fun h => ⟨(m1 _ (ker_left hX t Q h)).1 ?_, (m2 _ (ker'_left hX t Q' h)).1 ?_⟩, ?_, fun h => ?_⟩⟩
  · rw [e1]; exact ((H t).1 h).1.const_mul _
  · rw [e2]; exact ((H t).1 h).2.const_mul _
  · obtain ⟨h, hh⟩ := (H t).2.1
    exact ⟨h, by rw [i2]; exact mul_ne_zero n2 hh⟩
  · rw [i1, i2, (H t).2.2 h]
    generalize m * a⁻¹ = u
    generalize m' * a'⁻¹ = v at n2
    field_simp
end GlobalTheory.SqTower
