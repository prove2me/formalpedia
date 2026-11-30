-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.twist_membership_iff_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:54:43.143864+00:00
-- url     : https://prove2.me/submissions/82ec49c9-480d-42c6-916f-5e4b5ea03f98

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_50.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_cj_mem
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f5.hex_14.Thm_Formalism_MainNotions_BridgeLemma_typed_iff
import Theorems.hex_07.hex_2d.Thm_Formalism_MainNotions_BridgeLemma_gpart_none
import Theorems.hex_0d.hex_2e.Thm_Formalism_MainNotions_BridgeLemma_gpart_some
import Theorems.hex_a8.hex_af.Thm_Formalism_MainNotions_BridgeLemma_twist_none
import Theorems.hex_c0.hex_4e.Thm_Formalism_MainNotions_BridgeLemma_twist_some
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : PlF D) (Mp : Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hO : Mp.L.O = (D.s.atP p).O)
    (hm : (Mp.split = none ∧ (D.s.atP p).split = none) ∨
      ∃ g sg, Mp.split = some g ∧ (D.s.atP p).split = some sg ∧ g.e = sg.e ∧ g.q = sg.q) (s : ℕ) (X : (D.s.atP p).Ep) :
    twist p s X * algebraMap _ _ (((gpart p : ℕ) : (D.s.atP p).Fp)⁻¹) ∈ Mp.R ↔
      algebraMap _ _ (((gpart p : ℕ) : (D.s.atP p).Fp)⁻¹) * X ∈ (D.s.atP p).O ∧
      algebraMap _ _ ((((gpart p : ℕ) : (D.s.atP p).Fp) ^ 2)⁻¹) * (X - (-1) ^ s * (D.s.atP p).cj X) ∈ (D.s.atP p).O := by
  rcases hm with ⟨h1, h2⟩ | ⟨g, sg, h1, h2, he, hq⟩
  · rw [twist_none p s X h2, gpart_none p h2]
    simp only [Nat.cast_one, inv_one, one_pow, map_one, mul_one, one_mul]
    have hR : Mp.R = (D.s.atP p).O := by
      simp only [Loc.Model.R, h1]
      exact hO
    rw [hR]
    constructor
    · intro hX
      exact ⟨hX, sub_mem hX (mul_mem (pow_mem (neg_mem (one_mem _)) s) (cj_mem (D.s.atP p) X hX))⟩
    · exact fun h => h.1
  · rw [twist_some p s X sg h2, gpart_some p sg h2, ← sg.q_eq, ← typed_iff (D.s.atP p) sg s X]
    have key : ∀ Y : (D.s.atP p).Ep, Y ∈ Mp.R ↔
        sg.e Y ∈ Formalism.FourierDecayAlt.I.orderR (𝒪[(D.s.atP p).Fp]) ((sg.q : (D.s.atP p).Fp)) := by
      intro Y
      simp only [Loc.Model.R, h1, Formalism.FourierDecayAlt.I.orderR, Set.mem_setOf_eq]
      rw [he, ← hq, Subring.mem_comap, Subring.mem_map]
      constructor
      · rintro ⟨w, hw, hwY⟩
        have hw' : Ideal.Quotient.mk (Ideal.span {g.q}) w.1 = Ideal.Quotient.mk (Ideal.span {g.q}) w.2 := hw
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hw'
        obtain ⟨c, hc⟩ := hw'
        have e1 : (sg.e Y).1 = (w.1 : (D.s.atP p).Fp) := (congrArg Prod.fst hwY).symm
        have e2 : (sg.e Y).2 = (w.2 : (D.s.atP p).Fp) := (congrArg Prod.snd hwY).symm
        refine ⟨by rw [e1]; exact w.1.2, by rw [e2]; exact w.2.2, (c : (D.s.atP p).Fp), c.2, ?_⟩
        rw [e1, e2]
        have hc' := congrArg Subtype.val hc
        push_cast at hc'
        first
        | linear_combination -hc'
        | (rw [← hc']; ring)
      · rintro ⟨hy1, hy2, t, ht, hteq⟩
        refine ⟨(⟨(sg.e Y).1, hy1⟩, ⟨(sg.e Y).2, hy2⟩), ?_, ?_⟩
        · show Ideal.Quotient.mk (Ideal.span {g.q}) ⟨(sg.e Y).1, hy1⟩ =
            Ideal.Quotient.mk (Ideal.span {g.q}) ⟨(sg.e Y).2, hy2⟩
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
          refine ⟨⟨t, ht⟩, ?_⟩
          apply Subtype.ext
          show t * (g.q : (D.s.atP p).Fp) = (sg.e Y).1 - (sg.e Y).2
          linear_combination -hteq
        · rfl
    exact key _
end Formalism.MainNotions.BridgeLemma
