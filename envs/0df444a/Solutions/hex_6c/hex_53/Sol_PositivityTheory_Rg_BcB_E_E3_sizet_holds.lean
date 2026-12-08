-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.sizet_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:57:58.454913+00:00
-- url     : https://prove2.me/submissions/f46d8143-094d-4f7c-9797-d050be0c328b

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_bd.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeTor
import Definitions.hex_49.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_SizeBounds_SizetHolds
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_be.Thm_GlobalTheory_CompanionTheory_ConjAtPlaces_conjPlaces
import Theorems.hex_cd.hex_d3.Thm_GlobalTheory_CompanionTheory_Dblock_SzFinProof_szFin
import Theorems.hex_6a.hex_97.Thm_GlobalTheory_CompanionTheory_LogAbs_logAbsBasic
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_CompanionTheory_Size_sizeBasic
import Theorems.hex_89.hex_01.Thm_GlobalTheory_CompanionTheory_TorNorm_torNorm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
namespace PositivityTheory.Rg.BcB.E.E3
theorem _root_.solution : SizeT := by
  intro E _ _ _ N Q₁ Q₂ h₁ h₂
  obtain ⟨hcpt, -, -, c, hc⟩ :=
    GlobalTheory.CompanionTheory.Size.sizeBasic GlobalTheory.CompanionTheory.Dblock.SzFinProof.szFin GlobalTheory.CompanionTheory.ConjAtPlaces.conjPlaces E N
  obtain ⟨r₁, hr₁⟩ := hcpt Q₁ h₁
  obtain ⟨r₂, hr₂⟩ := hcpt Q₂ h₂
  have htor := GlobalTheory.CompanionTheory.TorNorm.torNorm GlobalTheory.CompanionTheory.LogAbs.logAbsBasic E
  have hd : (0 : ℝ) ≤ 2 * Module.finrank ℚ E := by positivity
  refine ⟨|r₁| + |r₂| + 2 * |c| + 2 * Module.finrank ℚ E, by positivity, fun q₁ hq₁ q₂ hq₂ x => ?_⟩
  have e₁ := hc (q₁ * An.tor E x) q₂
  have e₂ := hc q₁ (An.tor E x)
  have e₃ := (htor.2 N x).2
  have a₁ := (hr₁ q₁ hq₁).trans (le_abs_self r₁)
  have a₂ := (hr₂ q₂ hq₂).trans (le_abs_self r₂)
  have a₃ := le_abs_self c
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have m₁ : 0 ≤ (|r₁| + |r₂| + 2 * |c|) * ‖x‖ := mul_nonneg (by positivity) hx
  nlinarith
end PositivityTheory.Rg.BcB.E.E3
