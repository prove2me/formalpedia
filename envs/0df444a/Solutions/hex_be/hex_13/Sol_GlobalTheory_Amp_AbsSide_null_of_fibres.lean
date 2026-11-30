-- Prove2me | solution 1 for GlobalTheory.Amp.AbsSide.null_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:08:26.362432+00:00
-- url     : https://prove2.me/submissions/bb8c83b9-0013-4d68-a3ea-aa5e39390a67

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_f5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TailMassLeOfMajorantLengthMomentBoundStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodularStatement
import Definitions.hex_72.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfoldingStatement
import Definitions.hex_84.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreVolumeTwoFlagsGeneralPositionStatement
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
import Definitions.hex_48.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationAbsoluteSidePieceBound
import Theorems.hex_13.hex_bc.Thm_GlobalTheory_Amp_AbsSide_continuous_conj
import Theorems.hex_66.hex_45.Thm_GlobalTheory_Amp_AbsSide_mul_mem
import Theorems.hex_dd.hex_e0.Thm_GlobalTheory_Amp_AbsSide_lintegral_muProd
import Theorems.hex_68.hex_4f.Thm_GlobalTheory_Amp_AbsSide_quot_conc
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_98.hex_d1.Thm_GlobalTheory_Amp_OnePiece_continuous_conj
import Theorems.hex_f7.hex_dd.Thm_GlobalTheory_Amp_YInv_mul_mem
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_Mom_InPP_mono
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_Mom_IsRange_mono
import Theorems.hex_70.hex_70.Thm_GlobalTheory_Mom_Setup_mono
import Theorems.hex_e3.hex_43.Thm_GlobalTheory_Mom_Standing_mono
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono
import Theorems.hex_dd.hex_d5.Thm_GlobalTheory_SgInf_continuous_rmulM
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG
import Theorems.hex_c2.hex_db.Thm_GlobalTheory_T_unimodular_besselSubgroups_UW_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.AbsSide
variable {k r : ℕ}
namespace GlobalTheory.Amp.AbsSide
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {μG μW μN νS : Measure (Mt k r)} (hG : IsHaarOn (GG k r) μG)
    (hW : IsHaarOn (UWset k r z) μW) (hW1 : μW Set.univ = 1) (hN : IsHaarOn (Nset k r) μN)
    (hq : IsQuotMeas μG (muProd μW μN) νS) {A : Set (Mt k r)} (hAm : MeasurableSet A)
    (hA : ∀ g ∈ GG k r, μN {n | rmulM g n ∈ A} = 0) : μG A = 0 := by
  haveI := hN.1
  have aeW : ∀ᵐ x ∂μW, Matrix.of x ∈ UWset k r z := ae_iff.2 hW.2.2.1
  have aeS : ∀ᵐ x ∂νS, Matrix.of x ∈ GG k r := ae_iff.2 (quot_conc hG hW hW1 hN hq)
  have hf : Measurable (A.indicator (1 : Mt k r → ℝ≥0∞)) := measurable_one.indicator hAm
  rw [← lintegral_indicator_one hAm, hq _ hf, ← lintegral_zero (μ := νS)]
  refine lintegral_congr_ae (aeS.mono fun x hx => ?_)
  refine (lintegral_muProd hf x).trans ?_
  rw [← lintegral_zero (μ := μW)]
  refine lintegral_congr_ae (aeW.mono fun h hh => ?_)
  have hg : Matrix.of h * Matrix.of x ∈ GG k r := mul_mem hh.1 hx
  have hm2 : Measurable fun n : Mt k r => A.indicator (1 : Mt k r → ℝ≥0∞) (rmulM (Matrix.of h * Matrix.of x) n) :=
    hf.comp (continuous_rmulM _).measurable
  have hc := ((GlobalTheory.T.unimodular_besselSubgroups_UW_N k r z hz hT μN).2.1 hN).2 _ hh
  calc ∫⁻ n, A.indicator (1 : Mt k r → ℝ≥0∞) (rmulM (Matrix.of x) (lmulM (Matrix.of h) n)) ∂μN
      = ∫⁻ n, A.indicator (1 : Mt k r → ℝ≥0∞) (rmulM (Matrix.of h * Matrix.of x) (conjM (Matrix.of h) n)) ∂μN := by
        refine lintegral_congr fun n => ?_
        congr 1
        show Matrix.of h * Matrix.of n * Matrix.of x =
          Matrix.of h * Matrix.of n * (Matrix.of h)⁻¹ * (Matrix.of h * Matrix.of x)
        rw [Matrix.mul_assoc _ (Matrix.of h)⁻¹,
          Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_of_mem_GG hh.1)]
    _ = ∫⁻ n, A.indicator (1 : Mt k r → ℝ≥0∞) (rmulM (Matrix.of h * Matrix.of x) n) ∂μN := by
        refine (lintegral_map hm2 (continuous_conj (Matrix.of h)).measurable).symm.trans ?_
        rw [hc]
    _ = 0 := by
        rw [← hA _ hg]
        exact lintegral_indicator_one (s := {n | rmulM (Matrix.of h * Matrix.of x) n ∈ A})
          ((continuous_rmulM _).measurable hAm)
end GlobalTheory.Amp.AbsSide
