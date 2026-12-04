-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss7.size_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:32:22.359471+00:00
-- url     : https://prove2.me/submissions/c6e00a21-bd2b-4307-8837-3268f221456d

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss7
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.SmallOrderPrimeLosses Formalism.L2.GlobalTheoryTheory.Loss
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss7
theorem _root_.solution (sN : SizeN L) (sM : SizeM L) (sTT : SizeTT L) (h24 : 24 ≤ L.sc.x ^ ((1 : ℝ) / 4)) :
    (2 / L.sc.x ^ (-L.sc.eps) + 4) * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)) *
      (2 * L.sc.x ^ (L.sc.eps / 3)) ≤ L.sc.x ^ (-9 : ℝ) := by
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have he0 : 0 < L.sc.eps := L.sc.eps_pos
  have he1 : L.sc.eps < 1 / 52 := L.sc.eps_lt
  have hδ : L.sc.delta1 = L.sc.x ^ (-(L.sc.eps / 8)) := rfl
  have hA : 2 / L.sc.x ^ (-L.sc.eps) + 4 ≤ 6 * L.sc.x ^ L.sc.eps := by
    rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
    have : 1 ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow hx1.le he0.le
    linarith
  have hm : (D.R.m : ℝ) ≤ L.sc.x ^ (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) := by
    have h := sM.2
    unfold szTh at h
    rw [hδ] at h
    have hs : Real.sqrt (L.sc.x * L.sc.x ^ (-(L.sc.eps / 8))) = L.sc.x ^ ((1 - L.sc.eps / 8) / 2) := by
      rw [Real.sqrt_eq_rpow, show L.sc.x * L.sc.x ^ (-(L.sc.eps / 8)) = L.sc.x ^ (1 - L.sc.eps / 8) by
        rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one], ← Real.rpow_mul hx0.le]
      congr 1
      ring
    rw [hs, ← Real.rpow_add hx0] at h
    exact h
  have hT : (D.host.TT.card : ℝ) ≤ 2 * L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100) * L.sc.x ^ (-(L.sc.eps / 8)) := by
    have h1 := sTT.2
    have h2 := sN.2
    unfold szNst at h1
    unfold szTh at h2
    rw [hδ] at h1
    calc _ ≤ _ := h1
      _ ≤ _ := by gcongr
  have hprod : L.sc.x ^ L.sc.eps * L.sc.x ^ (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) *
      L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100) * L.sc.x ^ (-(L.sc.eps / 8)) * L.sc.x ^ (-12 : ℝ) *
      L.sc.x ^ (L.sc.eps / 3) =
      L.sc.x ^ (L.sc.eps + (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) + (2 + 8 * L.sc.eps + L.sc.eps / 100) +
        -(L.sc.eps / 8) + (-12 : ℝ) + L.sc.eps / 3) := by
    simp only [Real.rpow_add hx0]
  have hexp : (1 / 4 : ℝ) + (L.sc.eps + (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) + (2 + 8 * L.sc.eps + L.sc.eps / 100) +
      -(L.sc.eps / 8) + (-12 : ℝ) + L.sc.eps / 3) ≤ -9 := by linarith
  calc (2 / L.sc.x ^ (-L.sc.eps) + 4) * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)) *
        (2 * L.sc.x ^ (L.sc.eps / 3))
      ≤ (6 * L.sc.x ^ L.sc.eps) * (L.sc.x ^ (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) *
          (2 * L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100) * L.sc.x ^ (-(L.sc.eps / 8))) * L.sc.x ^ (-12 : ℝ)) *
        (2 * L.sc.x ^ (L.sc.eps / 3)) := by gcongr
    _ = 24 * (L.sc.x ^ L.sc.eps * L.sc.x ^ (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) *
      L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100) * L.sc.x ^ (-(L.sc.eps / 8)) * L.sc.x ^ (-12 : ℝ) *
      L.sc.x ^ (L.sc.eps / 3)) := by ring
    _ ≤ L.sc.x ^ ((1 : ℝ) / 4) * (L.sc.x ^ L.sc.eps * L.sc.x ^ (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) *
      L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100) * L.sc.x ^ (-(L.sc.eps / 8)) * L.sc.x ^ (-12 : ℝ) *
      L.sc.x ^ (L.sc.eps / 3)) := by gcongr
    _ = L.sc.x ^ ((1 : ℝ) / 4 + (L.sc.eps + (L.sc.eps / 100 + (1 - L.sc.eps / 8) / 2) +
        (2 + 8 * L.sc.eps + L.sc.eps / 100) + -(L.sc.eps / 8) + (-12 : ℝ) + L.sc.eps / 3)) := by
      rw [hprod, ← Real.rpow_add hx0]
    _ ≤ L.sc.x ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hexp
end Formalism.L2.GlobalTheoryTheory.Loss7
