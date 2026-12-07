-- Prove2me | solution 1 for GlobalTheory.GapAmp.schur_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:21.400845+00:00
-- url     : https://prove2.me/submissions/2781fbb1-d201-4e44-9d85-84eb7cedb979

import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Mathlib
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
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableBcWeight
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapMultipleIsometryLargeGapStatement
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypothesesStatement
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableEmbeddingLmul
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_fc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SchurAlongFamily
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_GapAmp_bessel_schur_gap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_58.hex_fa.Thm_GlobalTheory_Amp_schurSt_of_big_tie
import Theorems.hex_23.hex_c2.Thm_GlobalTheory_T_amplitudeMultOneDecay_of_largeGapHypotheses
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_family_sizes_eventually_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.GapAmp
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace GlobalTheory.GapAmp
theorem _root_.solution : Formalism.HermitianLatticesTheory.SiegelMassRatio → GlobalTheory.GapIn.Hyp → BpJoin.ThmBpDS →
    ∀ Cg cb Cu cT CT C0 C1 : ℝ, ∃ C thr : ℝ, ∀ (eps : ℝ) (Fm : FamP eps), thr ≤ sC' Fm → thr ≤ sCl Fm →
      PX.RanksF Fm C0 Cg cb Cu cT CT →
        OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.adm11 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 C1 C := by
  intro _ hH _ Cg cb Cu cT CT C0 C1
  obtain ⟨C₀, hC⟩ := GlobalTheory.Amp.schurSt_of_big_tie Cg cb Cu cT CT C0 C1
  obtain ⟨m₀, hm⟩ := hC C₀ le_rfl
  obtain ⟨m₁, hL⟩ := GlobalTheory.T.amplitudeMultOneDecay_of_largeGapHypotheses hH Cg cb Cu cT CT C0
  refine ⟨C₀, 1000, fun eps Fm _ h2 _ => ?_⟩
  obtain ⟨x0, hx⟩ := GlobalTheory.family_sizes_eventually_large eps Fm (max (max m₀ m₁) 1)
  refine ⟨x0, fun x hxx i => ?_⟩
  obtain ⟨-, hmM, -, -, hrd, -⟩ := hx x hxx i
  have hm1 : (1 : ℝ) ≤ ((Fm.D x i).R.m : ℝ) := le_trans (le_max_right _ _) hmM
  have hCm : 1 ≤ sCl Fm * ((Fm.D x i).R.m : ℝ) := by nlinarith
  have hBig : ∀ m' : ℝ, m' ≤ max (max m₀ m₁) 1 → GlobalTheory.Amp.Big (Fm.D x i) (Fm.L x i) (sCl Fm) m' :=
    fun m' hm' => ⟨hrd, hCm, le_trans hm' hmM⟩
  exact hm (Fm.D x i) (Fm.L x i) (sC' Fm) (sCl Fm)
    (hBig m₀ (le_trans (le_max_left _ _) (le_max_left _ _))) (Fm.ties x i).cdScale_tie
    (bessel_schur_gap hH _ _ _ _ _ _ _ _ _ _ h2)
    (hL _ _ _ _ (hBig m₁ (le_trans (le_max_right _ _) (le_max_left _ _))))
end GlobalTheory.GapAmp
