-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.omega_local_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:24:02.722112+00:00
-- url     : https://prove2.me/submissions/4b5eeaa4-c2ca-4df4-9a9b-a6ded1564a92

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Theorems.hex_92.hex_c2.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_admissibility_witness_inv_mul
import Theorems.hex_a5.hex_cb.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_dl_last
import Theorems.hex_ef.hex_32.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_isUnit_zhat_fg
import Theorems.hex_04.hex_76.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_sp_frameAct
import Theorems.hex_8a.hex_44.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omLoc_at
import Theorems.hex_7c.hex_ac.Thm_Formalism_L2_SG_Pf_LocModel_plF_nonempty
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open OmL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
theorem solution : OmLoc Zd u u' F0 what₂ := by
  intro _ γ Z _ F'₂ φ φ' hS _ hdZ Ω₂ Ωγ h₂ hγ
  obtain ⟨p⟩ := Formalism.L2.SG.Pf.LocModel.plF_nonempty D
  have hT2 := hS.2.1 p
  have hφ := hS.2.2 p
  have hs := hT2.2.2.2.1.2.2.2.1
  rw [hφ] at hs
  have hunγ := hT2.1.1.2.2.2.1
  rw [dl_last] at hunγ
  refine omLoc_at Zd p F0 (frameAct (frame (repF γ)) (admXi D γ.lam (lf D F0) (repF γ))⁻¹) F'₂.fl.fvec
    (sp_frameAct _ _ (admissibility_witness_inv_mul γ.lam (lf D F0) (repF γ)) hγ.1) h₂.1 hγ.2 h₂.2 hunγ ?_ hs
  apply isUnit_zhat_fg
  have e : (Matrix.of fun a b => (VS D).hT (F0.fvec a) (F'₂.fl.fvec b)) = Z := hS.1
  rw [e]
  exact hdZ
