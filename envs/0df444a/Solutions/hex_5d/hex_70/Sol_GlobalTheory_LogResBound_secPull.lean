-- Prove2me | solution 1 for GlobalTheory.LogResBound.secPull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:06:12.119917+00:00
-- url     : https://prove2.me/submissions/5f3f2ad0-82f3-4bad-b2b1-89ad9371f0b0

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphicStatement
import Definitions.hex_09.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBoundStatement
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundStatement
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundTwoStatement
import Definitions.hex_c7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResidueChernBoundProjective
import Theorems.hex_1d.hex_16.Thm_GlobalTheory_T_section_pullback_holomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResBound
noncomputable section
theorem solution : ∀ (d n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas d X)
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (L : LocPot X) (s : X → X → ℂ),
    IsSection A L s → IsSection B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) := by
  exact GlobalTheory.T.section_pullback_holomorphic
