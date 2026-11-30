-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Restr.Pphi1.phiEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:42.909294+00:00
-- url     : https://prove2.me/submissions/d7bd1396-b597-4579-8269-906ae733eb5a

import Definitions.hex_b5.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PrimIdemZ
import Definitions.hex_56.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PhiEx
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_54.hex_cb.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___emb_4892a6689708
import Theorems.hex_7c.hex_01.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___inj_9f0d281c4c68
import Theorems.hex_5b.hex_4a.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___scal_ad40d3150e37
import Theorems.hex_8c.hex_68.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_coe_Z__c22acd82620b
import Theorems.hex_3f.hex_11.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiE_mu_Z__f6235ed6e114
import Theorems.hex_c5.hex_bb.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiA_fb_exists
import Theorems.hex_50.hex_29.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiB_continuous_eF
import Theorems.hex_a4.hex_49.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiB_continuous_eI
import Theorems.hex_35.hex_7a.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_cen
import Theorems.hex_95.hex_d3.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_cr
import Theorems.hex_6b.hex_44.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_gz
import Theorems.hex_96.hex_3e.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_nil
import Theorems.hex_eb.hex_57.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_roots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.Pphi1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB PositivityTheory.RgUd.TP.Desc.Restr.PphiC PositivityTheory.RgUd.TP.Desc.Restr.PphiE
namespace PositivityTheory.RgUd.TP.Desc.Restr.Pphi1
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    FinDim k → PhiEx k := by
  intro hF p c _ _ n Z hZ hn
  obtain ⟨d, -, ⟨B⟩⟩ := fb_exists hF p c
  exact ⟨n * d, Z' B Z, φ B, e B,
    { inj := φ_inj B
      emb := φ_emb B
      econt := continuous_eF B
      econt' := continuous_eI B
      intertw := fun x v => key B x v
      carrier := coe_Z' B Z
      cen := cen B Z
      gz := gz B Z
      scal := φ_scal B
      cr := cr B Z hZ
      mu := mu_Z' B Z
      roots := roots B Z
      nil := nil B Z hn }⟩
end PositivityTheory.RgUd.TP.Desc.Restr.Pphi1
