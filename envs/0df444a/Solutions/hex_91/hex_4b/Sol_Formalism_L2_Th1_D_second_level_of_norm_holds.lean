-- Prove2me | solution 1 for Formalism.L2.Th1.D.second_level_of_norm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:01.199887+00:00
-- url     : https://prove2.me/submissions/b817ff76-28f9-4509-b2ba-5fa9e476f958

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_5f.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Closure
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_7f.hex_82.Thm_Formalism_L2_Th1_D_BrC_lawLog
import Theorems.hex_b0.hex_5a.Thm_Formalism_L2_Th1_D_BrC_endInt
import Theorems.hex_c0.hex_25.Thm_Formalism_L2_Th1_D_BrC_phNorm_iff
import Theorems.hex_f0.hex_79.Thm_Formalism_L2_Th1_D_BrC_all
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_f5.hex_1f.Thm_Formalism_L2_Th1_C_Dict_subst_cob
import Theorems.hex_29.hex_93.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_fmul_one
import Theorems.hex_06.hex_39.Thm_Formalism_L2_Th1_C_Pts_fmul_add
import Theorems.hex_1a.hex_3f.Thm_Formalism_L2_Th1_C_Pts_fmul_one
import Theorems.hex_e7.hex_e4.Thm_Formalism_L2_Th1_C_Pts_mulBy_eq_fmul
import Theorems.hex_21.hex_9c.Thm_Formalism_L2_Th1_C_adjoint_universal_form
import Theorems.hex_d7.hex_fc.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_symm
import Theorems.hex_bc.hex_2e.Thm_Formalism_L2_Th1_D_Pair_isMul_mulF
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec
import Theorems.hex_56.hex_04.Thm_Formalism_L2_Th1_D_frobSq
import Theorems.hex_88.hex_1a.Thm_Formalism_L2_Th1_D_mulSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog)
open BrC
namespace Formalism.L2.Th1.D
theorem _root_.solution : SecondLevelOfNorm := by
  intro K _ _ _ l σ hU F hF ph hph hF1 hN
  have hl : 2 ≤ l := hU.1.two_le
  have hP := logPair (K := K) hl
  have hσ : ∀ a : K, ‖a‖ ≤ 1 → ‖σ a‖ ≤ 1 := (frobSq K l σ hU).2
  obtain ⟨hFr, hC1, hFe, hall⟩ := all hU hF hph hF1 hN
  refine ⟨?_, fun α hα hs => (phNorm_iff ph α).1 (hall α hα hs).1, ?_⟩
  · intro α hα hs e e' he he'
    have e1 : e = mulS K l α := (mulSpec K l σ hU α).2.1 _ _ he (Pair.isMul_mulF expSpec hl α)
    have e2 : e' = mulS K l (σ α) :=
      (mulSpec K l σ hU (σ α)).2.1 _ _ he' (Pair.isMul_mulF expSpec hl (σ α))
    rw [e1, e2]
    exact C.adjoint_universal_form K F _ _ ph α (σ α) hP (lawLog hl hF) hph (endInt hU hα hs)
      (endInt hU (hσ _ hα) (congrArg σ hs)) (hall α hα hs).2
  · have hX : MvPowerSeries.constantCoeff (PowerSeries.X : MvPowerSeries Unit K) = 0 :=
      PowerSeries.constantCoeff_X
    have h2 := (hall 2 (norm_two hU).le (by rw [map_ofNat, map_ofNat])).1
    have ev : (fun _ : Fin 2 => (PowerSeries.X : PowerSeries K)) =
        ![(PowerSeries.X : MvPowerSeries Unit K), PowerSeries.X] := by
      funext i
      fin_cases i <;> rfl
    have e3 : C.fadd (lgF K l) (expF K l) (PowerSeries.X : MvPowerSeries Unit K) PowerSeries.X =
        C.mulBy (lgF K l) (expF K l) 2 := by
      rw [C.Pts.mulBy_eq_fmul, ← one_add_one_eq_two, C.Pts.fmul_add hP 1 1 hX, C.Pts.fmul_one hP hX]
    rw [ev, hFe, C.Dict.subst_cob hP ph hX hX, C.be0, e3, PowerSeries.X_subst]
    have hsym := InverseCommuting.sim_symm ((phNorm_iff ph 2).1 h2)
    unfold Simeq at hsym ⊢
    rw [map_ofNat] at hsym
    have e4 : MvPowerSeries.C (2 : K) * ph -
        (PowerSeries.subst (C.mulBy (lgF K l) (expF K l) 2) ph - ph - ph) =
        MvPowerSeries.C ((2 : K) * 2) * ph - PowerSeries.subst (mulS K l 2) ph := by
      rw [map_mul]
      show _ = MvPowerSeries.C (2 : K) * MvPowerSeries.C (2 : K) * ph -
        PowerSeries.subst (C.mulBy (lgF K l) (expF K l) 2) ph
      rw [map_ofNat]
      ring
    rw [e4]
    exact hsym
end Formalism.L2.Th1.D
