-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.phase_section_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:06.165916+00:00
-- url     : https://prove2.me/submissions/30ec3130-c78f-41a3-ae87-8944422fce3b

import Definitions.hex_7e.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPhaseCut
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Definitions.hex_75.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
import Theorems.hex_8d.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_hA_mem
import Theorems.hex_0e.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_hB_mem
import Theorems.hex_6c.hex_52.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_secB_rot
import Theorems.hex_d2.hex_02.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_hA_zero
import Theorems.hex_23.hex_64.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_hA_perp
import Theorems.hex_a8.hex_ae.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_hA_fix
import Theorems.hex_f4.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_hB_perp
import Theorems.hex_ff.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_hB_fix
import Theorems.hex_b0.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mul
import Theorems.hex_7d.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_emb_mulVec_of
import Theorems.hex_ce.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_herm_of
import Theorems.hex_7f.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_jV_smul
import Theorems.hex_a2.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_section_first_vector_eq
import Theorems.hex_fe.hex_37.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_self
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_d7.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_mul
import Theorems.hex_50.hex_f1.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_self
import Theorems.hex_99.hex_9c.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UWset_iff
import Theorems.hex_30.hex_c2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mul
import Theorems.hex_51.hex_68.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mulVec_jV
import Theorems.hex_63.hex_16.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inWb_jV
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart
import Theorems.hex_40.hex_6c.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_wbPart_jV
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
noncomputable section
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
theorem _root_.solution : PhaseSec := by
  intro k r z z' hk hz hz' hT hT' θ
  have ha := SettingConstruction.herm_self k r z hz
  have hb := SettingConstruction.herm_self k r z' hz'
  refine ⟨embWb k r (PS.hA k (wbPart k r z) (Tz k r z) θ), embWb k r (PS.hB k (wbPart k r z') (Tz k r z') θ),
    (UWset_iff hz _).2 ⟨_, PS.hA_mem hT ha θ, PS.hA_fix hk hT ha θ, rfl⟩,
    (UWset_iff hz' _).2 ⟨_, PS.hB_mem hT' hb θ, PS.hB_fix hT' hb θ, rfl⟩, ?_, ?_⟩
  · intro ζ hζ
    rw [DC.section_first_vector_eq hk hz hz' hT hT' hζ]
    refine ⟨?_, ?_, ?_⟩
    · unfold DC.EE
      rw [emb_mulVec_jV, PS.hA_zero hT ha, DC.jV_smul]
      rfl
    · intro v hv _ hvE
      rw [DC.EE, DC.herm_of hv (inWb_jV _), wbPart_jV] at hvE
      rw [DC.emb_mulVec_of _ hv, PS.hA_perp hk hT ha θ hvE, jV_wbPart hv]
    · show embWb k r (theSecB k (wbPart k r z) (wbPart k r z') (Tz k r z) (Tz k r z') (rot θ ζ)) =
        embWb k r (PS.hA k (wbPart k r z) (Tz k r z) θ) * embWb k r (PS.eP θ • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) *
          embWb k r (theSecB k (wbPart k r z) (wbPart k r z') (Tz k r z) (Tz k r z') ζ) *
          embWb k r (PS.hB k (wbPart k r z') (Tz k r z') θ)
      rw [← emb_mul, ← emb_mul, ← emb_mul, ← PS.secB_rot hk hT hT' ha hb]
  · intro v hv hvz
    rw [DC.herm_of hv hz'] at hvz
    rw [DC.emb_mulVec_of _ hv, PS.hB_perp hT' hb θ hvz, DC.jV_smul, jV_wbPart hv]
    rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
