-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.kink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:48:55.812399+00:00
-- url     : https://prove2.me/submissions/b404500d-ca9a-4f2f-82bc-21deec689469

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_cd.hex_52.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_dMinus_spec
import Theorems.hex_2f.hex_7f.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_posAdd_back
import Theorems.hex_21.hex_53.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_dMinus_odd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_af.hex_a7.Thm_Formalism_MainNotions_AuxBlock8_Pf_summable_if_of_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
open Classical
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution {n' : ℕ} (hn : Even n') (TT : Finset (Fin n')) (q : ℝ) (hq : 2 ≤ q) (a W : Fin n' → ℝ)
    (ha : ∀ x ∈ TT, 0 ≤ a x) (hW : ∀ x, 0 ≤ W x) :
    ∑ y ∈ TT.filter (fun y => ¬ IsTypeV y),
      (if dMinus TT y = 0 then 0 else min (W y) (a (posAdd y (n' - dMinus TT y)) / q ^ dMinus TT y)) ≤
    ∑ x ∈ TT.filter (fun x => IsTypeV x),
      ∑' e : ℕ, (if Odd e then min (a x / q ^ e) (W (posAdd x e)) else 0) := by
  set S := (TT.filter (fun y => ¬ IsTypeV y)).filter (fun y => dMinus TT y ≠ 0) with hS
  set xm : Fin n' → Fin n' := fun y => posAdd y (n' - dMinus TT y) with hxm
  set g : Fin n' → ℕ → ℝ := fun x e => min (a x / q ^ e) (W (posAdd x e)) with hg
  have h1 : ∑ y ∈ TT.filter (fun y => ¬ IsTypeV y),
      (if dMinus TT y = 0 then 0 else min (W y) (a (xm y) / q ^ dMinus TT y)) =
      ∑ y ∈ S, g (xm y) (dMinus TT y) := by
    symm
    rw [hS, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hd : dMinus TT y = 0
    · rw [if_pos hd, if_neg (not_not.2 hd)]
    · rw [if_neg hd, if_pos hd]
      simp only [hg, hxm]
      rw [posAdd_back y _ (dMinus_spec TT y hd).2.1, min_comm]
  rw [h1]
  have hmaps : ∀ y ∈ S, xm y ∈ TT.filter (fun x => IsTypeV x) := by
    intro y hy
    have hd := (Finset.mem_filter.1 hy).2
    obtain ⟨_, _, h3, h4⟩ := dMinus_spec TT y hd
    exact Finset.mem_filter.2 ⟨h3, h4⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro x hx
  have hxT := (Finset.mem_filter.1 hx).1
  set Fb := S.filter (fun y => xm y = x) with hFb
  have hinj : ∀ y ∈ Fb, ∀ y' ∈ Fb, dMinus TT y = dMinus TT y' → y = y' := by
    intro y hy y' hy' hdd
    have e1 : xm y = x := (Finset.mem_filter.1 hy).2
    have e2 : xm y' = x := (Finset.mem_filter.1 hy').2
    have d1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2
    have d2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy').1).2
    have b1 : posAdd (xm y) (dMinus TT y) = y := posAdd_back y _ (dMinus_spec TT y d1).2.1
    have b2 : posAdd (xm y') (dMinus TT y') = y' := posAdd_back y' _ (dMinus_spec TT y' d2).2.1
    calc y = posAdd (xm y) (dMinus TT y) := b1.symm
      _ = posAdd (xm y') (dMinus TT y') := by rw [e1, e2, hdd]
      _ = y' := b2
  have h2 : ∑ y ∈ Fb, g (xm y) (dMinus TT y) =
      ∑ e ∈ Fb.image (dMinus TT), (if Odd e then g x e else 0) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro y hy
    have e1 : xm y = x := (Finset.mem_filter.1 hy).2
    have hyS := (Finset.mem_filter.1 hy).1
    have d1 := (Finset.mem_filter.1 hyS).2
    have o1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hyS).1).2
    rw [if_pos (dMinus_odd hn TT y o1 d1), e1]
  rw [h2]
  have hg0 : ∀ e, 0 ≤ g x e := fun e => le_min (div_nonneg (ha x hxT) (by positivity)) (hW _)
  apply Summable.sum_le_tsum
  · intro e _
    split_ifs
    · exact hg0 e
    · exact le_rfl
  · exact summable_if_of_le q (a x) hq _ _ hg0 (fun e => min_le_left _ _)
end Formalism.MainNotions.AuxBlock8.Pf.St
