-- Prove2me | solution 1 for P2M_Formalism_L2_S_L6_UnitaryStandardVectors_inN_u__3ce5a65e18ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:39:37.530187+00:00
-- url     : https://prove2.me/submissions/fff164e7-1c81-43e2-836b-fc8c0bb277ee

import Mathlib
import Definitions.hex_93.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubOneMulVec
import Definitions.hex_9c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UMatMulInv
import Theorems.hex_f6.hex_55.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_map_span_G
import Theorems.hex_5f.hex_28.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_T_sub
import Theorems.hex_1e.hex_5f.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_G_eq
import Theorems.hex_8f.hex_59.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_TG_comb
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_22.hex_57.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_hJ_adj
import Theorems.hex_93.hex_b1.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_Yc_perpG
import Theorems.hex_c5.hex_e9.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_comb_mem
import Theorems.hex_fc.hex_56.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_e_eq
import Theorems.hex_c6.hex_6e.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_frm_castSucc
import Theorems.hex_39.hex_e4.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_frm_last
import Theorems.hex_01.hex_3a.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_gram_frm
import Theorems.hex_00.hex_da.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_hGG_w
import Theorems.hex_99.hex_01.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_hJs_l
import Theorems.hex_74.hex_16.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_hZ_w
import Theorems.hex_c1.hex_81.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_hgap_w
import Theorems.hex_00.hex_0d.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_isUB_Cw
import Theorems.hex_b3.hex_ac.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_lt_last_set
import Theorems.hex_52.hex_65.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_piW_anti
import Theorems.hex_f4.hex_8b.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_piW_blk
import Theorems.hex_07.hex_71.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_piW_invol
import Theorems.hex_5a.hex_09.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_span_frm_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_94.hex_5d.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix Topology
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
  (v : InfinitePlace X.B.I.F)
variable (hw : OkPt X u u' w)
include hw
namespace Formalism.L2.S.L6.UnitaryStandardVectors
theorem _root_.solution (c : FreeE w → ℂ) :
    InN (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))
      (uMat ((gamW X u u' w v)⁻¹ * yU X u u' w v c hw * gamW X u u' w v)) := by
  have hC := isUB_Cw w c
  refine ⟨⟨fun a => ?_, ?_⟩, fun x hx => ?_⟩
  · show (uMat ((gamW X u u' w v)⁻¹ * yU X u u' w v c hw * gamW X u u' w v) - 1) *ᵥ rv X.B.I v (X.eR a) ∈ _
    rw [T_sub, e_eq X u' v a, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub, Matrix.mulVec_smul,
      ← G_eq, TG_comb X u u' w v hw c]
    exact Submodule.smul_mem _ _ (span_frm_le X u' v a.1 a.2.le (comb_mem X u' v hC a.castSucc))
  · rw [T_sub, ← frm_last X u' v, ← G_eq, TG_comb X u u' w v hw c]
    exact span_frm_le X u' v D.R.rS le_rfl (comb_mem X u' v hC (Fin.last D.R.rS))
  · rw [T_sub]
    have hperp := Yc_perpG _ _ _ (Tw u) (Tw u') (piW w) (blkW w) (gram_frm X v u _) (hGG_w X u u' w v) (piW_invol w)
      (piW_blk w) (piW_anti w) (hZ_w X u u' w hw v) (hgap_w X u u' w v hw) hC (uMat (gamW X u u' w v) *ᵥ x)
      (fun b hb => by
        obtain ⟨b0, rfl⟩ : ∃ b0 : Fin D.R.rS, b = b0.castSucc := ⟨⟨b.1, Fin.val_lt_last hb⟩, Fin.ext rfl⟩
        rw [G_eq, Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.hJ_adj (gamW X u u' w v), Matrix.mulVec_mulVec,
          Formalism.L2.SG.RealObj.InfCut.uMat_inv_mul', Matrix.one_mulVec, frm_castSucc, hJs_l, hx b0, mul_zero])
    have h2 := map_span_G X v (gamW X u u' w v) (frm X u' D.host.rdE v) _ _ hperp
    rw [lt_last_set] at h2
    exact span_frm_le X u' v D.R.rS le_rfl h2
end Formalism.L2.S.L6.UnitaryStandardVectors
