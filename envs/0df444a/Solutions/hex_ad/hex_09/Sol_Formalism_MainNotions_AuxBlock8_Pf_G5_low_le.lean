-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.low_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:10:33.131195+00:00
-- url     : https://prove2.me/submissions/38de56fe-097f-425e-bb1e-cbb058314296

import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_cand_of_mem
import Theorems.hex_48.hex_64.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_dfc_le
import Theorems.hex_84.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_dropI_nonneg
import Theorems.hex_2a.hex_91.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_fl_bounds
import Theorems.hex_77.hex_a5.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_io_le
import Theorems.hex_10.hex_56.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_lo_bounds
import Theorems.hex_4d.hex_9e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_lp_nonneg
import Theorems.hex_21.hex_58.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_mem_prB
import Theorems.hex_af.hex_f8.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sdiff_le
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (P : ParameterChoice' D L) (C bo : ℝ) (hC : 0 ≤ C) (hbo : 0 ≤ bo)
    {a b : HH D → ℤ} (h : InWin L a b) (hG : GainBoundAt X K C bo a b)
    (hSig : ∀ p, Cand D L K p → 0 ≤ Sig X K a b p)
    {A3 A4 PS : Finset ℕ} {badf : ℕ → ℝ} (T : Sets X K A3 A4 PS badf)
    (p : ℕ) (hp : p.Prime) (hc0 : IsResidueClassZero D p) (hpX : (p : ℝ) ≤ L.sc.X'' D.R.n) :
    Real.log p * max 0 (Dfc X K a b p) ≤ E1 X K C bo a b A3 A4 PS badf p := by
  have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have ha := sc_one_lt_a L.sc
  have hm : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
  obtain ⟨hlo0, hlo⟩ := lo_bounds K hK.1 L C bo hC hbo p hp hc0
  obtain ⟨hfl0, hfl⟩ := fl_bounds D L.sc C hC p hp
  have hio := io_le X K hK P h hSig p
  have hsd := sdiff_le X K hSig A3 A4 PS badf T.hA3 T.hA4 T.hPS T.hbad T.hbad0 p hp hc0
  have hd := dfc_le P X K C bo h hG p hp hc0 hpX hlo0
  have m1 : p ∈ prB (L.sc.X'' D.R.n + 1) := mem_prB.2 ⟨hp, by linarith⟩
  have hsd0 : 0 ≤ Real.log p / p * ((D.host.TT \ TTP X K a b p).card : ℝ) :=
    mul_nonneg (lp_nonneg p) (Nat.cast_nonneg _)
  have hiob : 0 ≤ (if p ∈ candF D L K then Real.log p / p * (2 * dropI X K a b p + 4 * Sig X K a b p) else 0) *
        (((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a) := by
    split_ifs with hc
    · have := hSig p (cand_of_mem hc)
      have := dropI_nonneg X K a b p
      have := lp_nonneg p
      positivity
    · simp
  have k1 := mul_le_mul_of_nonneg_left hsd (by positivity : (0 : ℝ) ≤ 3 * (D.R.m : ℝ) * L.sc.a)
  have k2 := mul_le_mul_of_nonneg_left hlo (mul_nonneg hm hN)
  have k3 := mul_le_mul_of_nonneg_left hfl hm
  have k4 := mul_le_mul_of_nonneg_left hd hl
  have k10 : 0 ≤ 3 * (D.R.m : ℝ) * L.sc.a * (Real.log p / p * ((D.host.TT \ TTP X K a b p).card : ℝ)) :=
    mul_nonneg (by positivity) hsd0
  have k20 : 0 ≤ (D.R.m : ℝ) * (D.host.TT.card : ℝ) * (Real.log p * lo K L C bo p) :=
    mul_nonneg (mul_nonneg hm hN) (mul_nonneg hl hlo0)
  have k30 : 0 ≤ (D.R.m : ℝ) * (Real.log p * fl D L.sc C p) := mul_nonneg hm (mul_nonneg hl hfl0)
  have e : Real.log p * ((D.R.m : ℝ) * (((D.host.TT \ TTP X K a b p).card : ℝ) * (3 * L.sc.a / p)) +
      (D.R.m : ℝ) * ((D.host.TT.card : ℝ) * lo K L C bo p) + (D.R.m : ℝ) * fl D L.sc C p + ioP X K a b p) =
      3 * (D.R.m : ℝ) * L.sc.a * (Real.log p / p * ((D.host.TT \ TTP X K a b p).card : ℝ)) +
      (D.R.m : ℝ) * (D.host.TT.card : ℝ) * (Real.log p * lo K L C bo p) +
      (D.R.m : ℝ) * (Real.log p * fl D L.sc C p) + Real.log p * ioP X K a b p := by ring
  rw [e] at k4
  rw [mul_max_of_nonneg _ _ hl, mul_zero]
  unfold E1
  rw [if_pos m1]
  apply max_le <;> linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
