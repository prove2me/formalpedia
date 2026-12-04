-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.framesStep_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:32:25.047776+00:00
-- url     : https://prove2.me/submissions/41fa310e-172c-45a0-be18-f785b9ffc9d4

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Theorems.hex_3b.hex_83.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isLattice_between
import Theorems.hex_19.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_T_smul_of_disc
import Theorems.hex_bc.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_M_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a4.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_frames_of_tie
import Theorems.hex_e0.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_stepLevel_mem
import Theorems.hex_e1.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLat_int
import Theorems.hex_38.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dualSub_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : FullTied D) (u : D.what₂.Word) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m)
    (hgen : GenMod (dualL D.sp.cm (D.sp.X i) (X.base.lev u i h1 hm).Lb)
      (Formalism.MainNotions.flipTwoThree.Tu D u * D.host.g 0 * D.host.g 1)) : FramesStep D u i := by
  set lev := X.base.lev u i h1 hm
  have hT0 : (D.mem u).A.T ≠ 0 := (D.mem u).A.T_prime.ne_zero
  have hLb : Submodule.IsLattice D.host.E lev.Lb := ⟨Module.Finite.iff_fg.1 lev.Lb_fin, lev.Lb_span⟩
  have hLbd : IsLat (dualL D.sp.cm (D.sp.X i) lev.Lb) := by
    have := isLattice_between lev.Lb _ hLb lev.Lb_int _ hT0 lev.Lb_dual
    exact ⟨Module.Finite.iff_fg.2 this.fg, this.span_eq_top⟩
  have hΔ : ∀ c, Submodule.IsLattice D.host.E (Formalism.HermitianLatticesTheory.dual (D.sp.X i).hT (D.clsLat u i c)) := by
    intro c
    refine isLattice_between _ _ (D.clsLat_lat u i c) ?_ _ hT0
      (T_smul_of_disc _ _ _ ((X.atT u).disc i hm c))
    intro x hx
    have := clsLat_int X u i hm c x hx
    rw [dualSub_eq] at this
    exact this
  obtain ⟨e, he, hsep⟩ := frames_of_tie (X.base.cls u i h1 hm) hLbd hΔ _ (M_ne_zero D u) hgen
    (fun k hkU hst hcg => stepLevel_mem lev k hkU hst hcg)
  have hr : (D.sp.X i).rank = D.R.N i := D.sp.X_rank i hm
  refine ⟨fun c a => e c (Fin.cast hr.symm a), fun c a => he c _, fun c c' h => hsep c c' ?_⟩
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := h
  refine ⟨γ, hγ1, hγ2, fun a => ?_⟩
  have := hγ3 (Fin.cast hr a)
  simpa using this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
