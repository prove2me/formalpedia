-- Prove2me | solution 1 for PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisationCharZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:25:11.896418+00:00
-- url     : https://prove2.me/submissions/d06d8aba-8457-4e70-a3e1-303aac8ce583

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
import Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PrincipalisationOfCharZero
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
import Definitions.hex_27.hex_e9.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResIso
import Definitions.hex_ff.hex_c8.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResSnc
import Definitions.hex_b1.hex_96.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroBotOfEff
import Theorems.hex_10.hex_6b.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_isSncBlowupSeq_of_principalizing
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_51.hex_7b.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_gTransform
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup FunctorialResolution
namespace PositivityTheory.ResPlug.WeightsCompactStabilizer
theorem _root_.solution (H : FPrinc) (hB : GBoundary) (hC : GCentre) (hE : GEnd) :
    PrincipalisationCharZero := by
  intro k _ _ d X g hd hqc hsep I E hI hEsnc
  have : SmoothOfRelativeDimension d g := hd
  have : Smooth g := SmoothOfRelativeDimension.smooth d g
  have : QuasiCompact g := hqc
  obtain ⟨L, hL, hLE⟩ := hB k X g E hEsnc
  obtain ⟨R, hR, -, -⟩ := H
  have hs := hR k X g I hI L hL
  obtain ⟨E', hseq⟩ := isSncBlowupSeq_of_principalizing hC gTransform g E I L hLE _ hs
  obtain ⟨h1, h2, h3⟩ := hE k X g I L _ hI hL hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ := hs
  exact ⟨_, _, E', hseq, hsm _ le_rfl, h1, h2, h3⟩
end PositivityTheory.ResPlug.WeightsCompactStabilizer
