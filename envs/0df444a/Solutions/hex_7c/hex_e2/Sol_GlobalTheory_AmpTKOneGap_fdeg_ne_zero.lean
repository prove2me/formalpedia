-- Prove2me | solution 1 for GlobalTheory.AmpTKOneGap.fdeg_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:02:32.932549+00:00
-- url     : https://prove2.me/submissions/4b1b5ea3-f271-44a1-8558-6019e3f97d6c

import Mathlib
import Definitions.hex_b9.hex_ce.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPtRepTrDat
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JEqOrbInt
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapDimensionFormula
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_12.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselCoefficientNonzero
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_27.hex_1a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SumNonneg
import Definitions.hex_3f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIdentityTranslatesKFiniteLargeGap
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_85.hex_5a.Thm_GlobalTheory_BesselDegree_schur_fdeg
import Theorems.hex_6a.hex_db.Thm_GlobalTheory_BesselNorm_fdegHC_pos
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_e2.hex_e8.Thm_Gp91_GlobalTheory_BesselDegree_schur_fdeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S BranchingSupport GlobalTheory.CellAmp
noncomputable section
open GlobalTheory GlobalTheory.AmpTKOneGap
open GlobalTheory.AmpOrb GlobalTheory.CellOrbInt GlobalTheory.AmpTK
variable {k r : ℕ}
namespace GlobalTheory.AmpTKOneGap
theorem _root_.solution (H : GlobalTheory.GapIn.Hyp) (L : LocBessel k r) (hDG : (rep L).IsDG L.ε L.lam) {μG : Measure (Mt k r)} (hμ : IsHaarOn (UH (Hpk k r)) μG)
    {w : L.Hs} (hw : w ≠ 0) : (PI.BesselPeriodGGP.fdegH μG L.σ w : ℂ) ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := Gp91.GlobalTheory.BesselDegree.schur_fdeg H.1 k r L.ε μG hμ
  obtain ⟨hd, -⟩ := hc L.lam (rep L) hDG
  have e : PI.BesselPeriodGGP.fdegH μG L.σ w = c * fdegHC L.lam := hd w hw
  rw [e]
  exact_mod_cast (mul_pos hc0 (GlobalTheory.BesselNorm.fdegHC_pos L.lam L.hlam.1.injective)).ne'
end GlobalTheory.AmpTKOneGap
