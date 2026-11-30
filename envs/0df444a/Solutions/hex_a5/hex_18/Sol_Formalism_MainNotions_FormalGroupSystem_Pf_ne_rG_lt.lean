-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ne_rG_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:13:59.170131+00:00
-- url     : https://prove2.me/submissions/16c25f49-368a-4bd6-8c5c-b944147b5464

import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hS : Formalism.MainNotions.SizesAt L) (h : 34 < L.sc.x * L.sc.eps) : Formalism.MainNotions.G.rG L.sc < D.R.k := by
  have he := L.sc.eps_pos
  have he2 := L.sc.eps_lt
  have hx1 := L.sc.one_lt_alt
  have hK : Formalism.MainNotions.SizeK L := hS.2.2.1
  obtain ⟨hk, -⟩ := hK
  have hexp : (2 : ℝ) ≤ 9 / 2 + 10 * L.sc.eps - Formalism.MainNotions.szTh L := by
    simp only [Formalism.MainNotions.szTh]; linarith
  have hx2 : L.sc.x ^ (2 : ℝ) ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps - Formalism.MainNotions.szTh L) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le hexp
  have hsq : L.sc.x ^ (2 : ℝ) = L.sc.x * L.sc.x := by rw [Real.rpow_two, sq]
  set E := 1 / L.sc.eps with hE
  have hEpos : 0 < E := by positivity
  have hxe : 34 * E < L.sc.x := by
    rw [hE, mul_one_div, div_lt_iff₀ he]; linarith
  have hinv : 52 < E := by
    rw [hE, lt_div_iff₀ he]; linarith
  have hsq2 : 34 * E * (34 * E) ≤ L.sc.x * L.sc.x :=
    mul_self_le_mul_self (by positivity) hxe.le
  have hv : 8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps = 32 * E + 64 := by
    rw [hE]; simp only [Formalism.MainNotions.G.hG]; field_simp; ring
  have hv0 : 0 ≤ 8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps := by rw [hv]; positivity
  have hc := Nat.ceil_lt_add_one hv0
  have hq : 32 * E + 66 ≤ 34 * E * (34 * E) := by nlinarith
  have h1 : (⌈8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps⌉₊ : ℝ) + 1 < 32 * E + 66 := by
    linarith [hc, hv]
  have h2 : 32 * E + 66 ≤ (D.R.k : ℝ) := by
    calc 32 * E + 66 ≤ 34 * E * (34 * E) := hq
      _ ≤ L.sc.x * L.sc.x := hsq2
      _ = L.sc.x ^ (2 : ℝ) := hsq.symm
      _ ≤ _ := hx2
      _ ≤ _ := hk
  unfold Formalism.MainNotions.G.rG Formalism.MainNotions.G.KG
  have hfin : ((⌈8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps⌉₊ + 1 : ℕ) : ℝ) < (D.R.k : ℝ) := by
    push_cast
    exact lt_of_lt_of_le h1 h2
  exact_mod_cast hfin
end Formalism.MainNotions.FormalGroupSystem.Pf
