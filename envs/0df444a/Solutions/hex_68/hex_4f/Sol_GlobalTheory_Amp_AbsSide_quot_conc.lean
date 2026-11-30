-- Prove2me | solution 1 for GlobalTheory.Amp.AbsSide.quot_conc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:49:52.371129+00:00
-- url     : https://prove2.me/submissions/7488a898-572b-46f2-989b-f557801a647a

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
import Theorems.hex_a0.hex_cf.Thm_GlobalTheory_Amp_AbsSide_measurableSet_grp
import Theorems.hex_66.hex_45.Thm_GlobalTheory_Amp_AbsSide_mul_mem
import Theorems.hex_38.hex_66.Thm_GlobalTheory_Amp_AbsSide_mem_GG_of_mul
import Theorems.hex_dd.hex_e0.Thm_GlobalTheory_Amp_AbsSide_lintegral_muProd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_63.hex_fa.Thm_GlobalTheory_Amp_OnePiece_measurableSet_grp
import Theorems.hex_4d.hex_92.Thm_GlobalTheory_Amp_OnePiece_mem_GG_of_mul
import Theorems.hex_f7.hex_dd.Thm_GlobalTheory_Amp_YInv_mul_mem
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_Mom_InPP_mono
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_Mom_IsRange_mono
import Theorems.hex_70.hex_70.Thm_GlobalTheory_Mom_Setup_mono
import Theorems.hex_e3.hex_43.Thm_GlobalTheory_Mom_Standing_mono
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono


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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {μG μW μN νS : Measure (Mt k r)} (hG : IsHaarOn (GG k r) μG)
    (hW : IsHaarOn (UWset k r z) μW) (hW1 : μW Set.univ = 1) (hN : IsHaarOn (Nset k r) μN)
    (hq : IsQuotMeas μG (muProd μW μN) νS) : νS {x | Matrix.of x ∉ GG k r} = 0 := by
  haveI := hN.1
  have aeW : ∀ᵐ x ∂μW, Matrix.of x ∈ UWset k r z := ae_iff.2 hW.2.2.1
  have aeN : ∀ᵐ x ∂μN, Matrix.of x ∈ Nset k r := ae_iff.2 hN.2.2.1
  set A : Set (Mt k r) := {x | Matrix.of x ∉ GG k r} with hA
  have hAm : MeasurableSet A := measurableSet_grp.compl
  have hf : Measurable (A.indicator (1 : Mt k r → ℝ≥0∞)) := measurable_one.indicator hAm
  have h0 := hq _ hf
  rw [lintegral_indicator_one hAm, hG.2.2.1] at h0
  have h1 : ∫⁻ x, A.indicator (fun _ => μN Set.univ) x ∂νS ≤ 0 := by
    rw [h0]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, lintegral_muProd hf]
      refine le_of_eq (Eq.symm ?_)
      calc _ = ∫⁻ _, μN Set.univ ∂μW := by
            refine lintegral_congr_ae (aeW.mono fun h hh => ?_)
            rw [← lintegral_one]
            refine lintegral_congr_ae (aeN.mono fun n hn => ?_)
            have : rmulM (Matrix.of x) (lmulM (Matrix.of h) n) ∈ A := fun h' =>
              hx (mem_GG_of_mul (mul_mem hh.1 hn.1) h')
            exact Set.indicator_of_mem this _
        _ = _ := by rw [lintegral_const, hW1, mul_one]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  rw [lintegral_indicator_const hAm, nonpos_iff_eq_zero, mul_eq_zero] at h1
  exact h1.resolve_left fun h => hN.2.1 (Measure.measure_univ_eq_zero.1 h)
end GlobalTheory.Amp.AbsSide
