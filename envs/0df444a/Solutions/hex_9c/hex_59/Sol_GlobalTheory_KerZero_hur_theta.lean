-- Prove2me | solution 1 for GlobalTheory.KerZero.hur_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:25:24.241996+00:00
-- url     : https://prove2.me/submissions/75fdc96a-871f-4460-98cb-96f1e60dc336

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_c7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeriesStatement
import Definitions.hex_e8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramifiedStatement
import Definitions.hex_81.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZero
import Theorems.hex_22.hex_f4.Thm_GlobalTheory_KerZero_hur_exp
import Theorems.hex_8d.hex_22.Thm_GlobalTheory_KerZero_uL_spec
import Theorems.hex_57.hex_b3.Thm_GlobalTheory_KerZero_vL_spec
import Theorems.hex_6f.hex_39.Thm_GlobalTheory_KerZero_xOfZ_false
import Theorems.hex_f2.hex_30.Thm_GlobalTheory_KerZero_xOfZ_true
import Theorems.hex_08.hex_09.Thm_GlobalTheory_KerZero_xOfZ_spec
import Theorems.hex_eb.hex_63.Thm_GlobalTheory_KerZero_hur_addC
import Theorems.hex_7f.hex_d8.Thm_GlobalTheory_KerZero_hur_pair
import Theorems.hex_3b.hex_25.Thm_GlobalTheory_KerZero_subst_sumE
import Theorems.hex_b0.hex_bd.Thm_GlobalTheory_KerZero_cc_sumE
import Theorems.hex_2d.hex_6f.Thm_Formalism_FG_FormalGroupCoefficients_cc_subst
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_20.hex_65.Thm_Formalism_L2_KerInert_Jet_cc_subst
import Theorems.hex_cc.hex_62.Thm_Formalism_L2_KerInert_Jet_fc_of_subset
import Theorems.hex_46.hex_a4.Thm_Formalism_L2_KerInert_Jet_hur_C
import Theorems.hex_50.hex_99.Thm_Formalism_L2_KerInert_Jet_hur_X
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_b7.hex_37.Thm_Formalism_L2_KerInert_Jet_hur_neg
import Theorems.hex_4d.hex_65.Thm_Formalism_L2_KerInert_Jet_hur_of_int
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_a0.hex_10.Thm_Formalism_L2_KerInert_Jet_hur_substInv
import Theorems.hex_7b.hex_16.Thm_Formalism_L2_KerInert_Jet_hur_sum
import Theorems.hex_3d.hex_f8.Thm_Formalism_L2_KerInert_Jet_hur_zero
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_1a.hex_ed.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst
import Theorems.hex_c3.hex_7e.Thm_Formalism_L2_Th1_C_USideB_cc_subst
import Theorems.hex_2a.hex_2e.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_cc_sumE
import Theorems.hex_86.hex_9d.Thm_Formalism_L2_Th1_D_BiextensionSums_subst_sumE
import Theorems.hex_06.hex_cb.Thm_GlobalTheory_AddJet_hur_addC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE expF xOfZ)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob lgF at1)
open Formalism.L2.KerInert.Jet (Hur fc fc_of_subset hur_subst hur_mul hur_sum hur_zero hur_neg hur_C hur_X hur_of_int hur_substInv cc_subst)
open GlobalTheory GlobalTheory.KerZero
variable {l : ℕ} [Fact l.Prime] {d N0 N1 : ℕ} [NeZero d] {ι : Type} [Fintype ι]
namespace GlobalTheory.KerZero
theorem _root_.solution (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (hσ : UnrOK (MaximalUnramifiedExtension l) l σ) (be0 : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l))
    (hb0 : MvPowerSeries.constantCoeff be0 = 0)
    (hj : ∀ n : Fin 2 →₀ ℕ, ‖(((n 0).factorial * (n 1).factorial : ℕ) : MaximalUnramifiedExtension l) * MvPowerSeries.coeff n (addC l be0)‖ ≤ 1)
    (om oms : ι → MaximalUnramifiedExtension l) (hO : ∀ r, ‖om r‖ ≤ 1 ∧ ‖oms r‖ ≤ 1)
    (U0 : MvPowerSeries (Bool × ι × Fin N0 × Fin N1) ℂ_[l]) (hU : Formalism.DworkPowerSeriesWeights.Integral U0) :
    Hur (ball ℂ_[l]) (thetaInZ (d := d) l (MaximalUnramifiedExtension l).subtype σ om oms
      (Formalism.DworkPowerSeriesWeights.mvExp (-(sumE (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0))) * U0)) := by
  have ha0 : ∀ x : Bool × ι × Fin N0 × Fin N1, MvPowerSeries.constantCoeff (xOfZ (d := d) l (MaximalUnramifiedExtension l).subtype σ om oms x) = 0 :=
    fun x => (xOfZ_spec σ hσ om oms hO x).2
  have ha1 : ∀ x : Bool × ι × Fin N0 × Fin N1, Hur (ball ℂ_[l]) (xOfZ (d := d) l (MaximalUnramifiedExtension l).subtype σ om oms x) :=
    fun x => (xOfZ_spec σ hσ om oms hO x).1
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  have hB0 : MvPowerSeries.constantCoeff (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hb0, map_zero]
  have hS0 := cc_sumE (ι := ι) (N0 := N0) (N1 := N1) _ hB0
  have hadd := hur_addC be0 hj
  have hS : Hur (ball ℂ_[l]) (MvPowerSeries.subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l (MaximalUnramifiedExtension l).subtype σ om oms)
      (sumE (ι := ι) (N0 := N0) (N1 := N1) (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0))) := by
    rw [subst_sumE ha0]
    refine hur_sum _ _ _ fun e _ => ?_
    obtain ⟨r, a, b⟩ := e
    rw [xOfZ_false, xOfZ_true]
    have h1 := uL_spec (d := d) hσ (hO r).2 a b
    have h2 := vL_spec (d := d) hσ (hO r).1 a b
    exact hur_pair _ _ h1.1 h1.2 h2.1 h2.2 be0 hadd
  unfold thetaInZ
  rw [MvPowerSeries.subst_mul hs]
  refine hur_mul _ ?_ (hur_subst _ ha0 ha1 (hur_of_int _ hU))
  have hN : MvPowerSeries.constantCoeff (-(sumE (ι := ι) (N0 := N0) (N1 := N1) (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0))) = 0 := by
    rw [map_neg, hS0, neg_zero]
  unfold Formalism.DworkPowerSeriesWeights.mvExp
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hN)) hs]
  have hneg : MvPowerSeries.subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l (MaximalUnramifiedExtension l).subtype σ om oms)
      (-(sumE (ι := ι) (N0 := N0) (N1 := N1) (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0))) =
      -MvPowerSeries.subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l (MaximalUnramifiedExtension l).subtype σ om oms)
        (sumE (ι := ι) (N0 := N0) (N1 := N1) (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0)) := by
    rw [← MvPowerSeries.coe_substAlgHom hs, map_neg]
  refine hur_subst _ (fun _ => ?_) (fun _ => ?_) (hur_exp _)
  · rw [cc_subst ha0, hN]
  · rw [hneg]
    exact hur_neg _ hS
end GlobalTheory.KerZero
