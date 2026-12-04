-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR.stabilizer_fixes_section_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:52:39.136328+00:00
-- url     : https://prove2.me/submissions/2a8a5396-802c-4a73-b056-a519747ca65d

import Definitions.hex_75.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_27.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHThtRot
import Theorems.hex_d6.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_TR_img_perp_a
import Theorems.hex_b5.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_TR_img_perp_0
import Theorems.hex_ce.hex_d6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_uu_facts
import Theorems.hex_ce.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_herm_of
import Theorems.hex_85.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_section_embedding_eq_matrix
import Theorems.hex_30.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_uu_facts
import Theorems.hex_fe.hex_37.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_self
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_50.hex_f1.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_self
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_63.hex_16.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inWb_jV
import Theorems.hex_40.hex_6c.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_wbPart_jV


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
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR
theorem _root_.solution (hk : 1 ≤ k) (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z') {ζ : ℂ}
    (hζ : Tz k r z * Tz k r z' < Complex.normSq ζ) {h : Q.Mx k r}
    (hfix : ∀ v, inWb k r v → herm (Hpk k r) v z = 0 → herm (Hpk k r) v (DC.EE k r z) = 0 → h *ᵥ v = v) :
    h * SSn.io0 k r z z' (theSection k r z z') ζ = SSn.io0 k r z z' (theSection k r z z') ζ := by
  have ha := SettingConstruction.herm_self k r z hz
  have hb := SettingConstruction.herm_self k r z' hz'
  rw [DC.section_embedding_eq_matrix hk hz hz' hT hT' hζ]
  ext i j
  obtain ⟨h1, h2, h3⟩ := DC.uu_facts (r := r) hk hz' hT' j
  have g2 : herm (Hb k) (wbPart k r (DC.uu k r z' j)) (wbPart k r z') = 0 := by
    rw [← DC.herm_of h1 hz']; exact h2
  have g3 : herm (Hb k) (wbPart k r (DC.uu k r z' j)) ((gB k (wbPart k r z') (Tz k r z'))⁻¹ *ᵥ Pi.single 0 1) = 0 := by
    rw [DC.EE', DC.herm_of h1 (inWb_jV _), wbPart_jV] at h3; exact h3
  have e := hfix (jV k r (gA k (wbPart k r z) (Tz k r z) *ᵥ (gB k (wbPart k r z') (Tz k r z') *ᵥ wbPart k r (DC.uu k r z' j))))
    (inWb_jV _)
    (by rw [DC.herm_of (inWb_jV _) hz, wbPart_jV]; exact img_perp_a hT hT' ha hb g2)
    (by rw [DC.EE, herm_jV]; exact img_perp_0 hT hT' ha hb g3)
  rw [Matrix.mul_apply]
  exact congrFun e i
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR
