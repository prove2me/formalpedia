-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.MemConj.mem_closure_of_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:13.385513+00:00
-- url     : https://prove2.me/submissions/af34a816-69ab-4e25-a43d-2d04c162b383

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
import Theorems.hex_3f.hex_91.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_mul_qinv
import Theorems.hex_37.hex_fd.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_qinv_mul
import Theorems.hex_36.hex_9c.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_qinv_unique
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_conj_mem_SuppAt
import Theorems.hex_b2.hex_e7.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_conj_mem_closure
import Theorems.hex_d7.hex_d1.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_continuous_psi
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_psi_proj
import Theorems.hex_aa.hex_53.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_qmap_proj_rat
import Theorems.hex_09.hex_ad.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_continuous_qn
import Theorems.hex_06.hex_92.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_continuousAt_qinv
import Theorems.hex_44.hex_88.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_denseRange_rat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b1.hex_be.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_mul
import Theorems.hex_2a.hex_00.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_one
import Theorems.hex_d3.hex_ac.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_qmap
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.MemConj
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.MemConj
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F), (∀ x : Q d β F, qn x = 0 → x = 0) →
    ∀ s w : Pl F, ∀ a ∈ SuppAt d β {w}, ∀ c : (Q d β (AF F))ˣ,
      ((c⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) * a * (c : Q d β (AF F)) ∈ closure (SAQ d β s) →
      a ∈ closure (SAQ d β s) := by
  intro F _ _ d β _ s w a ha c hc
  have ha' : ((c⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) * a * (c : Q d β (AF F)) ∈ SuppAt d β {w} :=
    conj_mem_SuppAt c.inv_mul ha
  obtain ⟨a', ea'⟩ : ∃ a' : Q d β (AF F),
      a' = ((c⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) * a * (c : Q d β (AF F)) := ⟨_, rfl⟩
  rw [← ea'] at ha' hc
  obtain ⟨y, ey⟩ : ∃ y : Q d β (Kp w), y = qmap (proj w) a' := ⟨_, rfl⟩
  obtain ⟨cw, ecw⟩ : ∃ cw : Q d β (Kp w), cw = qmap (proj w) (c : Q d β (AF F)) := ⟨_, rfl⟩
  obtain ⟨cw', ecw'⟩ : ∃ cw' : Q d β (Kp w),
      cw' = qmap (proj w) ((c⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) := ⟨_, rfl⟩
  have h1 : cw * cw' = 1 := by rw [ecw, ecw', ← map_mul, c.mul_inv, map_one]
  have h2 : cw' * cw = 1 := by rw [ecw, ecw', ← map_mul, c.inv_mul, map_one]
  have hq : qn cw ≠ 0 := by
    intro h0
    have := congrArg qn h1
    rw [qn_mul, h0, zero_mul, qn_one] at this
    exact zero_ne_one this
  have hinv : qinv cw = cw' := qinv_unique hq h2
  have hy : y = cw' * qmap (proj w) a * cw := by rw [ey, ea', map_mul, map_mul, ecw, ecw']
  have hga : psi w (cw * y * qinv cw) = a := by
    have : cw * y * qinv cw = qmap (proj w) a := by
      rw [hinv, hy]
      calc cw * (cw' * qmap (proj w) a * cw) * cw'
          = (cw * cw') * qmap (proj w) a * (cw * cw') := by simp only [mul_assoc]
        _ = qmap (proj w) a := by rw [h1, one_mul, mul_one]
    rw [this, psi_proj ha]
  have hcont : ContinuousAt (fun e : Q d β (Kp w) => psi w (e * y * qinv e)) cw :=
    (continuous_psi w).continuousAt.comp
      ((continuousAt_id.mul continuousAt_const).mul (continuousAt_qinv hq))
  have hcl : cw ∈ closure (Set.range (rat : Q d β F → Q d β (Kp w))) := denseRange_rat w cw
  haveI : (𝓝[Set.range (rat : Q d β F → Q d β (Kp w))] cw).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hcl
  have htend : Filter.Tendsto (fun e : Q d β (Kp w) => psi w (e * y * qinv e))
      (𝓝[Set.range (rat : Q d β F → Q d β (Kp w))] cw) (𝓝 a) := by
    have := hcont.tendsto
    rw [hga] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hopen : IsOpen {e : Q d β (Kp w) | qn e ≠ 0} :=
    isOpen_ne.preimage continuous_qn
  rw [← closure_closure]
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hq)] with e he he0
  obtain ⟨δ, rfl⟩ := he
  have hδ : qn δ ≠ 0 := by
    intro h0
    apply he0
    rw [rat, qn_qmap, h0, map_zero]
  have i1 : δ * qinv δ = 1 := mul_qinv hδ
  have i2 : qinv δ * δ = 1 := qinv_mul hδ
  have r1 : (rat δ : Q d β (AF F)) * rat (qinv δ) = 1 := by rw [← map_mul, i1, map_one]
  have hmem := conj_mem_closure s i1 i2 hc
  have hsupp := conj_mem_SuppAt r1 ha'
  have hw : (qinv (rat δ : Q d β (Kp w))) = rat (qinv δ) :=
    qinv_unique he0 (by rw [← map_mul, i2, map_one])
  have : psi w ((rat δ : Q d β (Kp w)) * y * qinv (rat δ : Q d β (Kp w))) =
      (rat δ : Q d β (AF F)) * a' * rat (qinv δ) := by
    rw [hw, ey, ← qmap_proj_rat w δ, ← qmap_proj_rat w (qinv δ), ← map_mul, ← map_mul]
    exact psi_proj hsupp
  rw [this]
  exact hmem
end GlobalTheory.CompanionTheory.PlaneSA.MemConj
