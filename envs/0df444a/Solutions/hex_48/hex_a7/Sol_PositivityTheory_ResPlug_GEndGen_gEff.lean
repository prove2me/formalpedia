-- Prove2me | solution 1 for PositivityTheory.ResPlug.GEndGen.gEff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:00:50.52519+00:00
-- url     : https://prove2.me/submissions/cc7d5543-7e04-424b-ac87-4cdd39931815

import Mathlib
import Definitions.hex_b1.hex_96.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroBotOfEff
import Definitions.hex_27.hex_e9.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResIso
import Definitions.hex_ff.hex_c8.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResSnc
import Definitions.hex_eb.hex_d6.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_RqGend
import Theorems.hex_a1.hex_0d.Thm_PositivityTheory_ResPlug_GEndGen_effCartier_of
import Theorems.hex_6e.hex_93.Thm_PositivityTheory_ResPlug_GEndGen_isLocallyGeneratedByNonZeroDivisor_exceptionalProduct
import Theorems.hex_ad.hex_ec.Thm_FunctorialResolution_EmbeddedResolution_IsStrictPullbackBlowupSeq_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.GEndGen
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup FunctorialResolution PositivityTheory.ResPlug.WeightsCompactStabilizer PositivityTheory.ResPlug.FromRes
namespace PositivityTheory.ResPlug.GEndGen
theorem _root_.solution : GEff := by
  intro k _ _ X p _ _ _ I L s hI hL hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htop, -, -⟩ := id hs
  rw [htop]
  exact effCartier_of (isLocallyGeneratedByNonZeroDivisor_exceptionalProduct hs)
end PositivityTheory.ResPlug.GEndGen
