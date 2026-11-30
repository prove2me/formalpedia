-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.windows_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:45:14.286122+00:00
-- url     : https://prove2.me/submissions/d8cbdbc7-cf57-4c38-9397-62a1ccfa7e81

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_8b.hex_dd.Thm_Formalism_MainNotions_G_Joints_Sc_le
import Theorems.hex_fa.hex_e3.Thm_Formalism_MainNotions_G_Joints_Ib_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ee.hex_fb.Thm_P2M_Formalism_BasicNotions_ParameterChoice__Sc_le_dd78745ba45d
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c
import Theorems.hex_7b.hex_e9.Thm_P2M_Formalism_BasicNotions_SizeData__aT_le__0d4e8a9cebce
import Theorems.hex_6c.hex_27.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_two_b__le_a__099453677d16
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {D : D7} (L : SizeData₂ D) (K : Consts) (hK : K.Nonneg) (hS : Formalism.MainNotions.SizesAt L)
    (hLa : La K L.sc = L.LaG) (hrho : rho D K L.sc ≤ 1 / 7) (hx : 24 ≤ L.sc.x) (p : ℕ) (t0 : HH D) :
    (∀ s ∈ topsPos D p t0, wPos D p t0 (aL L) s ∈ winA D L.sc ∧ wPos D p t0 (bL L) s ∈ winB D K L.sc) ∧
    (∀ s ∈ topsPos D p t0, (L.sc.a - cG L) + (⌊cG L⌋₊ : ℝ) ≤ (wPos D p t0 (aL L) s : ℝ) ∧
      (wPos D p t0 (aL L) s : ℝ) ≤ 2 * (L.sc.a - cG L) - (⌊cG L⌋₊ : ℝ) ∧
      (wPos D p t0 (bL L) s : ℝ) + 2 * (⌊cG L⌋₊ : ℝ) ≤ c0num L) := by
  have hSc := Sc_le L hS
  have hS' := hS
  unfold Formalism.MainNotions.SizesAt at hS'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hBot, -⟩ := hS'
  unfold Formalism.MainNotions.SizeBot at hBot
  have hIb := Ib_le L K hK hrho
  have hb0 : 0 < L.sc.b' := Formalism.BasicNotions.Scale.b'_pos (s := L.sc)
  have h2b := Formalism.MainNotions.G.TopChoiceBounds.two_b'_le_a₂ L.sc
  have hcG0 : 0 ≤ cG L := by
    unfold cG
    linarith [L.Sc_pos]
  have hcG : cG L ≤ L.sc.b' / 6 := by
    unfold cG
    have h24 : L.sc.b' / L.sc.x ≤ L.sc.b' / 24 :=
      div_le_div_of_nonneg_left hb0.le (by norm_num) hx
    linarith
  have hfl : (⌊cG L⌋₊ : ℝ) ≤ cG L := Nat.floor_le hcG0
  have hbT : ∀ t : D.host.TT, (L.bT t : ℝ) ≤
      L.sc.b' + Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc * L.sc.b' / D.R.k := by
    intro t
    rw [hLa]
    exact hBot t
  have hmem : ∀ s ∈ topsPos D p t0, t0 + (s : ℕ) • hP D p ∈ D.host.TT := fun s hs =>
    (Finset.mem_filter.mp hs).2
  have haw : ∀ s (hs : s ∈ topsPos D p t0), wPos D p t0 (aL L) s = L.aT ⟨_, hmem s hs⟩ := by
    intro s hs
    simp only [wPos, aL, dif_pos (hmem s hs)]
  have hbw : ∀ s (hs : s ∈ topsPos D p t0), wPos D p t0 (bL L) s = L.bT ⟨_, hmem s hs⟩ := by
    intro s hs
    simp only [wPos, bL, dif_pos (hmem s hs)]
  refine ⟨fun s hs => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · rw [haw s hs]
    obtain ⟨h1, h2⟩ := L.aT_win ⟨_, hmem s hs⟩
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  · rw [hbw s hs]
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (L.bT_ge _), Int.le_floor.mpr (hbT _)⟩
  · rw [haw s hs]
    have h1 := (L.aT_win ⟨_, hmem s hs⟩).1
    linarith
  · rw [haw s hs]
    have h1 := L.aT_le' ⟨_, hmem s hs⟩
    linarith
  · rw [hbw s hs]
    have h1 := hbT ⟨_, hmem s hs⟩
    unfold c0num
    linarith
end Formalism.MainNotions.G.Joints
