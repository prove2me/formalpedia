-- Prove2me | solution 1 for PositivityTheory.ResPlug.weakResNeed_of_resW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:28.774324+00:00
-- url     : https://prove2.me/submissions/7be08332-a09b-469e-bade-55679c2fc37d

import Mathlib
import Definitions.hex_7c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResKOfResolutionPrincipalisation
import Definitions.hex_89.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIntegralKrullDimEqStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrictStatement
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_d8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIntegralBlowupOfSmooth
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_9a.hex_f1.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_WeakPair
import Theorems.hex_ef.hex_11.Thm_PositivityTheory_ResPlug_isIntegral_of_iso_dense
import Theorems.hex_74.hex_1d.Thm_PositivityTheory_ResPlug_genSmoothDim
import Theorems.hex_27.hex_30.Thm_GlobalTheory_CompanionTheory_Geo_SncCoords_relDim_of_dense
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_ZM_OpenFamily_Covered_dense
import Theorems.hex_b4.hex_60.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ResKSide_relDim_of_dense_3a7f53d0bc5e
import Theorems.hex_8e.hex_c5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ResKSide_relDim_preimage_0e0d35f8f45b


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.ResK ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ResKSide
namespace PositivityTheory.ResPlug
theorem _root_.solution (H : ResW) : WeakResNeed := by
  intro F _ _ W _ p n hp hdim
  obtain ⟨U, hU, hUn⟩ := genSmoothDim F W p n hp hdim
  obtain ⟨M, i, hi, rfl⟩ := hp
  obtain ⟨W', s, hproj, hsm, hiso, hd⟩ := H F M n W i U ⟨hi, inferInstance, U.isOpen.dense hU, hUn⟩
  exact ⟨W', s, U, isIntegral_of_iso_dense s (i ≫ PSpace.str F M) U hU hd,
    relDim_of_dense _ _ hd (relDim_preimage s _ U hUn), hproj, hU, hiso⟩
end PositivityTheory.ResPlug
