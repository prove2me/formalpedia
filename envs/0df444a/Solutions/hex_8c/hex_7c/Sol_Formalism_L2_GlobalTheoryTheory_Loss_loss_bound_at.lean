-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.loss_bound_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:15.616139+00:00
-- url     : https://prove2.me/submissions/44bf5c37-5ef9-4e7c-89b4-d93181afbca7

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_60.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_mem_Ps
import Theorems.hex_b7.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_served_iff
import Theorems.hex_38.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_Loss_served_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_08.hex_49.Thm_Formalism_MainNotions_Lnk_place_over
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) (hT : ∀ u, ¬ InertK D (D.mem u).A.T)
    (hask : ∀ j ∈ SizeData₂.lifts D, ∀ (t : D.host.TT) (p : ℕ), p.Prime → InertK D p →
      askAt ((ldAt X K C bo).Iex j t.1.val p) ((ldAt X K C bo).at_ t.1.val) p ((ldAt X K C bo).wz j t.1.val p) = L.vonMangoldtClassSum j t p)
    (hG : LinkG_at X K C bo) (p : ℕ) (hp : p ∈ PsAt L) (h : clAt X K p = PClass.served) :
    Formalism.LFunctionChainParameters.DeficitSplitLemmas.SizeData₂ (SizeData₂.lifts D) (TTv D) (ldAt X K C bo).TTp
      (fun j t p => askAt ((ldAt X K C bo).Iex j t p) ((ldAt X K C bo).at_ t) p ((ldAt X K C bo).wz j t p))
      (ldAt X K C bo).gain (ldAt X K C bo).tau (ldAt X K C bo).lo (ldAt X K C bo).fl p := by
  classical
  obtain ⟨-, hpp, hI⟩ := pc_mem_Ps.1 hp
  have hle := served_le X K Cr H hT p hp h
  have hnd : p ∉ L.drop := (pc_served_iff X K p).1 h
  obtain ⟨w, hw⟩ := Lnk.place_over D p hpp
  obtain ⟨-, -, hG2, -, -⟩ := hG
  obtain ⟨-, hled⟩ := hG2 w (by rw [hw]; exact hI) (by rw [hw]; exact hle)
  rw [hw] at hled
  obtain ⟨-, -, fT, fg, ft, -, -⟩ := H.fills w
  simp only [hw] at fT fg ft
  have hws : w ∈ L.supp := H.supp_sat w (by rw [hw]; exact hle)
  have hI' : G.IsResidueClassZero D p ∨ G.IsSg D p := hI.symm
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
    refine Finset.mem_image_of_mem _ ?_
    rw [← fT, Finset.mem_map] at ht
    obtain ⟨s, -, rfl⟩ := ht
    exact s.2
  · have e1 : ∀ j ∈ SizeData₂.lifts D,
        ∑ t ∈ (ldAt X K C bo).TTp p,
          (askAt ((ldAt X K C bo).Iex j t p) ((ldAt X K C bo).at_ t) p ((ldAt X K C bo).wz j t p) - (ldAt X K C bo).lo p) =
        ∑ t ∈ L.TTw w, (L.vonMangoldtClassSum j t p - loG L C bo p) := by
      intro j hj
      show ∑ t ∈ (G.TTP X K (G.aL L) (G.bL L) p).image Formalism.HC.Frame.A.val, _ = _
      rw [Finset.sum_image (fun a _ b _ hab => Formalism.HC.Frame.A.val_injective _ hab), ← fT, Finset.sum_map]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have := hask j hj t p hpp hI
      show askAt ((ldAt X K C bo).Iex j t.1.val p) ((ldAt X K C bo).at_ t.1.val) p ((ldAt X K C bo).wz j t.1.val p) -
        loG L C bo p = _
      rw [this]
    have e2 : ∑ j ∈ SizeData₂.lifts D, (ldAt X K C bo).gain j p = ∑ j ∈ SizeData₂.lifts D, L.gain j w := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      show gainQ X K j p = _
      unfold gainQ
      rw [if_neg hnd, fg hws hI' j hj]
    have e3 : ((SizeData₂.lifts D).card : ℝ) = (D.R.m : ℝ) := by
      unfold SizeData₂.lifts
      rw [Nat.card_Icc]
      simp
    rw [Finset.sum_congr rfl e1, e2, e3]
    show _ - (D.R.m : ℝ) * flG L C p ≤ _ - G.tauP X K (G.aL L) (G.bL L) p
    rw [← ft]
    exact hled
end Formalism.L2.GlobalTheoryTheory.Loss
