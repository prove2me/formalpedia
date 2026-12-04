-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpNZTie.normSq_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:16:07.750434+00:00
-- url     : https://prove2.me/submissions/eeef3ea4-168d-4e00-ad4c-a281030cc917

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
import Theorems.hex_3c.hex_f8.Thm_Formalism_L2_S_Pv_AmpNZTie_hsNormSq_eq_norm_hsVec
import Theorems.hex_ce.hex_84.Thm_Formalism_L2_S_Pv_AmpNZTie_JF_congr
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_05.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx8_JF_congr
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_0f.hex_79.Thm_Formalism_MainNotions_S_Pv_LemmaJ_bcWeight_ne
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b3.hex_27.Thm_Formalism_QuantumDeterminants_bigCellMem
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_46.hex_5f.Thm_P2M_Formalism_MainNotions_S_Pv_LemmaJ_hsNormSq_nonneg__a3354090715e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames Formalism.MainNotions.S.Pv.LemmaJ
variable {k r : ℕ}
namespace Formalism.L2.S.Pv.AmpNZTie
theorem _root_.solution {k0 r : ℕ} (hk2 : 2 ≤ k0 + 1) (L : LocBessel (k0 + 1) r) (hc : L.c = cStd)
    (μsec : ℂ → Matrix (Fin (k0 + 1 + 1)) (Fin (k0 + 1 + 1)) ℂ) (hsec : IsSection (k0 + 1) r L.z L.z' μsec)
    (D : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq)
    (hD : D.z = L.z ∧ D.z' = L.z' ∧ D.π = L.π ∧ D.π' = L.π' ∧ D.μW = L.μW ∧ D.μN = L.μN ∧ D.μW' = L.μW' ∧ D.μsec = μsec)
    (F F' : Mx (k0 + 1) r → (L.Wq →L[ℂ] L.Wp)) (hFF : ∀ x ∈ UH (Hpk (k0 + 1) r), F x = F' x) :
    Formalism.FourierDecayAlt.B.normSq D F = jNorm2 L F' μsec := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hD
  unfold Formalism.FourierDecayAlt.B.normSq jNorm2 jNormSq
  rw [h1, h2]
  refine lintegral_congr fun q => ?_
  by_cases hw0 : bcWeight (k0 + 1) r (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') q = 0
  · rw [hw0, zero_mul, zero_mul]
  obtain ⟨hcq, hζ⟩ := bcWeight_ne hk2 hw0
  have hμ := (hsec.2 q.2 hζ).1
  have hgU : bigCell (k0 + 1) r q.1 (μsec q.2) ∈ UH (Hpk (k0 + 1) r) := Formalism.QuantumDeterminants.bigCellMem _ _ _ _ hcq hμ
  congr 2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hsNormSq_nonneg' _),
    hsNormSq_eq_norm_hsVec]
  have hg : Formalism.FourierDecayAlt.B.gq D q = bigCell (k0 + 1) r q.1 (μsec q.2) := by
    unfold Formalism.FourierDecayAlt.B.gq; rw [h8]
  show ‖Formalism.FourierDecayAlt.B.hsVec (Formalism.FourierDecayAlt.B.JF D F (Formalism.FourierDecayAlt.B.gq D q))‖ ^ 2 = _
  rw [hg, JF_congr D hFF hgU]
  congr 2
  unfold Formalism.FourierDecayAlt.B.JF
  rw [h1, h2, h3, h4, h5, h6, h7, ← hc]
  rfl
end Formalism.L2.S.Pv.AmpNZTie
