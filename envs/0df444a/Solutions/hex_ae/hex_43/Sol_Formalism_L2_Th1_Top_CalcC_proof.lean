-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcC_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:23:47.430995+00:00
-- url     : https://prove2.me/submissions/1939be85-36f5-405b-ae2d-074ce0a07389

import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Theorems.hex_e0.hex_a1.Thm_Formalism_L2_Th1_Top_PhMap_proof
import Theorems.hex_35.hex_cf.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_cc_map
import Theorems.hex_c4.hex_8d.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_of_closed_int
import Theorems.hex_b7.hex_82.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_endInt
import Theorems.hex_d2.hex_4b.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_phNorm
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_0d.hex_9e.Thm_Formalism_L2_Th1_C_binomClosed
import Theorems.hex_f3.hex_9c.Thm_Formalism_L2_Th1_C_first_level_from_universal_holds
import Theorems.hex_26.hex_f0.Thm_Formalism_L2_Th1_C_intBinomScalar
import Theorems.hex_b3.hex_95.Thm_Formalism_L2_Th1_C_normAdjAll
import Theorems.hex_6b.hex_79.Thm_Formalism_L2_Th1_C_unit_ball_closed
import Theorems.hex_ca.hex_44.Thm_Formalism_L2_Th1_C_zLinClosed
import Theorems.hex_06.hex_ba.Thm_Formalism_L2_Th1_C_zLinInt
import Theorems.hex_b0.hex_5a.Thm_Formalism_L2_Th1_D_BrC_endInt
import Theorems.hex_7f.hex_82.Thm_Formalism_L2_Th1_D_BrC_lawLog
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_39.hex_3e.Thm_Formalism_L2_Th1_D_BrC_norm_unitO
import Theorems.hex_72.hex_d8.Thm_Formalism_L2_Th1_D_BrC_of_closed_int
import Theorems.hex_51.hex_40.Thm_Formalism_L2_Th1_D_BrC_two_units
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_0a.hex_35.Thm_Formalism_L2_Th1_D_FAux_cc_phFF
import Theorems.hex_ed.hex_6e.Thm_Formalism_L2_Th1_D_FAux_norm_coe
import Theorems.hex_df.hex_c7.Thm_Formalism_L2_Th1_D_FAux_thetaS_map
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_94.hex_1f.Thm_Formalism_L2_Th1_D_first_level_on_curve
import Theorems.hex_56.hex_04.Thm_Formalism_L2_Th1_D_frobSq
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.G (unitBall)
open PAdicPowerSeriesCoefficients
namespace Formalism.L2.Th1.Top
theorem _root_.solution : CalcC := by
  intro l _ h5 g2 g3 ε s2 hg2 hg3 hε hth σ hU F _ hN
  have hl : 2 ≤ l := hU.1.two_le
  have hnl : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
    have h : ‖(((l : ℕ) : MaximalUnramifiedExtension l) : ℂ_[l])‖ = (l : ℝ)⁻¹ := hU.2.2.1
    simpa using h
  have hP := BrC.logPair (K := ℂ_[l]) hl
  obtain ⟨F', hF'⟩ := (Formalism.InvariantFactorPaths.G7.Top.lawExists ℂ_[l] l hU.1 hnl).1
  have hph : PowerSeries.constantCoeff (PowerSeries.map (MaximalUnramifiedExtension l).subtype (phFF l g2 g3 s2 ε)) = 0 :=
    cc_map _ (FAux.cc_phFF hl g2 g3 s2 ε)
  have hth' : ∀ n, ‖PowerSeries.coeff n (thetaS l (g2 : ℂ_[l]) (g3 : ℂ_[l]) (ε : ℂ_[l]))‖ ≤ 1 := by
    intro n
    have hm := FAux.thetaS_map (MaximalUnramifiedExtension l).subtype hl g2 g3 ε
    have e : thetaS l (g2 : ℂ_[l]) (g3 : ℂ_[l]) (ε : ℂ_[l]) =
        PowerSeries.map (MaximalUnramifiedExtension l).subtype (thetaS l g2 g3 ε) := hm.symm
    rw [e, PowerSeries.coeff_map]
    exact hth n
  have hF1 : F1 F' (cob F' (PowerSeries.map (MaximalUnramifiedExtension l).subtype (phFF l g2 g3 s2 ε))) := by
    rw [PhMap_proof _ _ (MaximalUnramifiedExtension l).subtype l hl]
    exact first_level_on_curve ℂ_[l] l hU.1 hU.2.1 hnl F' hF' _ _ _ _ hg2 hg3 hε hth'
  obtain ⟨-, hFG, hC1⟩ := Formalism.L2.Th1.C.first_level_from_universal_holds ℂ_[l] F' _ _ _ hP (BrC.lawLog hl hF')
    hph hF1.2.1
  have hFr : Formalism.L2.Th1.C.Frame (unitBall ℂ_[l]) (lgF ℂ_[l] l) (expF ℂ_[l] l)
      (PowerSeries.map (MaximalUnramifiedExtension l).subtype (phFF l g2 g3 s2 ε)) := ⟨hP, hFG, hph⟩
  have hσ : ∀ a : MaximalUnramifiedExtension l, ‖a‖ ≤ 1 → ‖σ a‖ ≤ 1 := (frobSq (MaximalUnramifiedExtension l) l σ hU).2
  have hcl := Formalism.L2.Th1.C.unit_ball_closed ℂ_[l]
  have hbin : ∀ z : MaximalUnramifiedExtension l, ‖z‖ ≤ 1 → σ z = z →
      Formalism.L2.Th1.C.IsBinomScalar (unitBall ℂ_[l]) (z : ℂ_[l]) := fun z hz hs =>
    of_closed_int hU (Formalism.L2.Th1.C.binomClosed ℂ_[l] _ hcl) (Formalism.L2.Th1.C.intBinomScalar ℂ_[l] _)
      hz hs
  let _ : StarRing (BrC.Osub σ) := BrC.starO hσ
  have key := Formalism.L2.Th1.C.normAdjAll ℂ_[l] (unitBall ℂ_[l]) _ _ _ hFr (BrC.Osub σ)
    ((MaximalUnramifiedExtension l).subtype.comp (BrC.Osub σ).subtype)
    (fun α => endInt hU α.2.1 α.2.2)
    (fun z hz => hbin z.1 z.2.1 (congrArg Subtype.val hz))
    (fun z hz => of_closed_int hU
      (Formalism.L2.Th1.C.zLinClosed ℂ_[l] _ hcl _ _ _ hP.1 hP.2.2.1 hph)
      (Formalism.L2.Th1.C.zLinInt ℂ_[l] _ _ _ _ hFr hC1) z.2.1 (congrArg Subtype.val hz))
    hC1
    (by
      show ‖(2 : ℂ_[l])⁻¹‖ ≤ 1
      have h2 : ‖(2 : MaximalUnramifiedExtension l)‖ = 1 := BrC.norm_two hU
      have h3 : ‖(2 : ℂ_[l])‖ = 1 := by rw [← h2, ← FAux.norm_coe, map_ofNat]
      rw [norm_inv, h3, inv_one])
    (by
      have : (2 : BrC.Osub σ) =
          (BrC.unitO (BrC.norm_two hU) (by rw [map_ofNat, map_ofNat]) : (BrC.Osub σ)ˣ) :=
        Subtype.ext rfl
      rw [this]
      exact Units.isUnit _)
    (BrC.two_units hU)
    (fun u => phNorm hl (hN _ (BrC.norm_unitO u) (u : BrC.Osub σ).2.2))
  refine ⟨hFr, hC1, fun α hα hs => ⟨endInt hU hα hs, ?_⟩, hbin⟩
  exact key ⟨α, BrC.mem_Osub.2 ⟨hα, hs⟩⟩
end Formalism.L2.Th1.Top
