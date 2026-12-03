-- Prove2me | solution 1 for Formalism.L2.SG.Corank.scalarEquivT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:52.852512+00:00
-- url     : https://prove2.me/submissions/37818030-064b-4c10-94f5-5f04abd29cc1

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Corank
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.L2.SG.Corank
theorem _root_.solution {D : D7} {u u' : D.what₂.Word} (hEq : TermEqIff D u u') (hE : ScalarEquiv D u u')
    (hR : ScalarRepFree D u u') : ScalarEquivT D u u' := by
  intro F0 what₂ hrows
  refine ⟨fun t => ?_, fun {t₁ t₂} h => ?_, fun {t₁ t₂ t₃} h₁ h₂ => ?_⟩
  · obtain ⟨⟨lam, mem, cls⟩, hG⟩ := t
    have hΛ := hrows.1 lam mem
    have hx : Gval (lf D F0) (Quot.out cls).1 ≠ 0 := hG
    obtain ⟨β, hp, hs, hsc⟩ := (hE F0 lam hΛ).refl ⟨Quot.out cls, hx⟩
    refine ⟨⟨lam, mem, Quot.out cls, Quot.out cls, hx, hx, β, hp⟩, ?_, ?_, hs, hsc⟩
    · simp only [Pair.pfst]; congr 1; exact Quot.out_eq cls
    · simp only [Pair.psnd]; congr 1; exact Quot.out_eq cls
  · obtain ⟨p, h1, h2, hs, hsc⟩ := h
    have hΛ := hrows.1 p.lam p.mem
    obtain ⟨β, hp, hs', hsc'⟩ := (hE F0 p.lam hΛ).symm (x := ⟨p.fst, p.G_fst⟩) (y := ⟨p.snd, p.G_snd⟩)
      ⟨p.beta, p.isPair, hs, hsc⟩
    exact ⟨⟨p.lam, p.mem, p.snd, p.fst, p.G_snd, p.G_fst, β, hp⟩, h2, h1, hs', hsc'⟩
  · obtain ⟨p, hp1, hp2, hps, hpsc⟩ := h₁
    obtain ⟨q, hq1, hq2, hqs, hqsc⟩ := h₂
    have hpq : p.psnd = q.pfst := hp2.trans hq1.symm
    obtain ⟨lp, mp, p1, p2, gp1, gp2, bp, ip⟩ := p
    obtain ⟨lq, mq, q1, q2, gq1, gq2, bq, iq⟩ := q
    simp only [Pair.psnd, Pair.pfst, Term.mk.injEq] at hpq
    obtain ⟨rfl, hcls⟩ := hpq
    have hcls' : TermDef.mk lp (lf D F0) (PD D lp (lf D F0) u') p2 = TermDef.mk lp (lf D F0) (PD D lp (lf D F0) u') q1 :=
      eq_of_heq hcls
    have hΛ := hrows.1 lp mp
    have hrel := (hEq F0 lp hΛ p2 q1).1 hcls'
    have a1 : ScalRelD D u' F0 lp ⟨p1, gp1⟩ ⟨p2, gp2⟩ := ⟨bp, ip, hps, hpsc⟩
    have a2 : ScalRelD D u' F0 lp ⟨p1, gp1⟩ ⟨q1, gq1⟩ := hR F0 lp hΛ ⟨p1, gp1⟩ ⟨p2, gp2⟩ ⟨q1, gq1⟩ hrel a1
    have a3 : ScalRelD D u' F0 lp ⟨q1, gq1⟩ ⟨q2, gq2⟩ := ⟨bq, iq, hqs, hqsc⟩
    obtain ⟨β, hb, hs, hsc⟩ := (hE F0 lp hΛ).trans a2 a3
    exact ⟨⟨lp, mp, p1, q2, gp1, gq2, β, hb⟩, hp1, hq2, hs, hsc⟩
end Formalism.L2.SG.Corank
