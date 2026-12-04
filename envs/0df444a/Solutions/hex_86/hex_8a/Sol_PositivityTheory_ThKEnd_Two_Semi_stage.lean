-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Semi.stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:05:51.671325+00:00
-- url     : https://prove2.me/submissions/cca035f0-1df0-48f1-96b3-6ddeac48e666

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_50.hex_08.Thm_PositivityTheory_ThKEnd_Two_Lat_right
import Theorems.hex_bd.hex_70.Thm_PositivityTheory_ThKEnd_Two_Lat_pair
import Theorems.hex_1e.hex_67.Thm_PositivityTheory_ThKEnd_Two_int_indep
import Theorems.hex_67.hex_7c.Thm_PositivityTheory_ThKEnd_Two_Lat_bound
import Theorems.hex_95.hex_32.Thm_PositivityTheory_ThKEnd_Two_Semi_p_mul
import Theorems.hex_5b.hex_78.Thm_P2M_PositivityTheory_ThKEnd_Two_Semi_p___56ce291d2528
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {S A B : Type} [Group S] [Group A] [Group B] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
  {Γ : Subgroup S} {ΓA : Subgroup A} {ΓB : Subgroup B} {j : A →* S} {ι : B →* S} {p : S → A} {π : S →* B}
variable [IsTopologicalGroup S] [IsTopologicalGroup A] [IsTopologicalGroup B] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSpace B] [BorelSpace S] [BorelSpace A] [BorelSpace B] [LocallyCompactSpace S] [LocallyCompactSpace A]
  [LocallyCompactSpace B] [SecondCountableTopology S] [SecondCountableTopology A] [SecondCountableTopology B]
  [T2Space S] [T2Space A] [T2Space B]
namespace PositivityTheory.ThKEnd.Two
namespace Semi
theorem _root_.solution (h : Semi Γ ΓA ΓB j ι p π) (L : Lat Γ) (LA : Lat ΓA) (LB : Lat ΓB) {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {inc : S →* G} (hi : Continuous inc) {f cA c : G → ℂ} (hc : Continuous f)
    (hf : ∀ γ ∈ Γ, ∀ x, f (inc γ * x) = f x) (h1 : IsAv ΓA (fun a => inc (j a)) f cA) (h2 : IsAv ΓB (fun b => inc (ι b)) cA c) :
    IsAv Γ inc f c := by
  have := L.cnt
  have := LA.cnt
  have := LB.cnt
  obtain ⟨μA, 𝓐, a1, a2, a3, a4⟩ := LA.pair
  obtain ⟨μB, 𝓑, b1, b2, b3, b4⟩ := LB.pair
  have := LA.right μA
  have := LB.right μB
  have cj := h.cj
  have cι := h.cι
  have cp := h.cp
  have cπ := h.cπ
  let e : B × A ≃ₜ S :=
    { toFun := fun x => j x.2 * ι x.1
      invFun := fun s => (π s, p s)
      left_inv := fun x => by simp [h.πj, h.πι, h.p_mul, h.p_ι]
      right_inv := h.dec
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hm := e.measurableEmbedding
  let ν : Measure S := (μB.prod μA).map e
  have : ν.IsMulRightInvariant := ⟨fun s => by
    have m1 : MeasurePreserving (fun x : B × A => (x.1 * π s, x.2 * p (ι x.1 * j (p s) * (ι x.1)⁻¹))) (μB.prod μA) (μB.prod μA) :=
      (measurePreserving_mul_right μB (π s)).skew_product (g := fun b a => a * p (ι b * j (p s) * (ι b)⁻¹))
        (Continuous.measurable (by fun_prop)) (.of_forall fun b => map_mul_right_eq_self μA _)
    rw [Measure.map_map (measurable_mul_const s) hm.measurable]
    conv_rhs => rw [show ν = (μB.prod μA).map e from rfl, ← m1.map_eq, Measure.map_map hm.measurable m1.measurable]
    congr 1
    funext x
    have e1 := h.dec (ι x.1 * j (p s) * (ι x.1)⁻¹)
    rw [map_mul π, map_mul π, map_inv, h.πj, mul_one, mul_inv_cancel, map_one, mul_one] at e1
    change j x.2 * ι x.1 * s = j (x.2 * _) * ι (x.1 * π s)
    rw [map_mul, map_mul, e1]
    conv_lhs => rw [← h.dec s]
    group⟩
  have : IsFiniteMeasureOnCompacts ν := Measure.IsFiniteMeasureOnCompacts.map _ e
  have : ν.IsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  have hinv : ν.inv.IsHaarMeasure := {}
  have := L.right ν.inv
  have : ν.IsMulLeftInvariant := by rw [← Measure.inv_inv ν]; infer_instance
  have hν : ν.IsHaarMeasure := {}
  have hF : MeasurableSet (e.symm ⁻¹' 𝓑 ×ˢ 𝓐) := e.symm.continuous.measurable (b2.prod a2)
  have hpre : e ⁻¹' (e.symm ⁻¹' 𝓑 ×ˢ 𝓐) = 𝓑 ×ˢ 𝓐 := by ext x; simp
  have hfd : IsFundamentalDomain Γ (e.symm ⁻¹' 𝓑 ×ˢ 𝓐) ν := .mk' hF.nullMeasurableSet fun s => by
    obtain ⟨β, h3, h4⟩ := b3 (π s)
    obtain ⟨α, h5, h6⟩ := a3 (p (ι β * s))
    refine ⟨⟨j α * ι β, mul_mem ((h.hA _).2 α.2) (h.hB _ β.2)⟩, ⟨?_, ?_⟩, fun γ hγ => ?_⟩
    · change π (j α * ι β * s) ∈ 𝓑
      rwa [map_mul, map_mul, h.πj, h.πι, one_mul]
    · change p (j α * ι β * s) ∈ 𝓐
      rwa [mul_assoc, h.p_mul]
    · have e1 := congrArg Subtype.val (h4 ⟨π γ, h.hπ _ γ.2⟩ (by
        have : π (γ * s) ∈ 𝓑 := hγ.1
        rwa [map_mul] at this))
      have e2 : j (p γ) * ι β = γ := by rw [← e1]; exact h.dec _
      have e3 := congrArg Subtype.val (h6 ⟨p γ, (h.hA _).1 (by
        rw [eq_mul_inv_of_mul_eq e2]; exact mul_mem γ.2 (inv_mem (h.hB _ β.2)))⟩ (by
          have : p (γ * s) ∈ 𝓐 := hγ.2
          rwa [← e2, mul_assoc, h.p_mul] at this))
      exact Subtype.ext (by rw [← e2]; exact congrArg (fun z => j z * ι β) e3)
  have hν1 : ν (e.symm ⁻¹' 𝓑 ×ˢ 𝓐) = 1 := by
    rw [Measure.map_apply hm.measurable hF, hpre, Measure.prod_prod, a4, b4, mul_one]
  intro μ 𝓕 c1 c2 c3 x
  obtain ⟨M, hM⟩ := L.bound hi hc hf (isCompact_singleton (x := x))
  rw [int_indep c2 hfd c3 hν1 (f := fun u => f (inc u * x)) fun γ hγ y => by rw [map_mul, mul_assoc, hf γ hγ],
    hm.setIntegral_map, hpre, setIntegral_prod, h2 μB 𝓑 b1 (.mk' b2.nullMeasurableSet b3) b4]
  · congr 1
    funext b
    rw [h1 μA 𝓐 a1 (.mk' a2.nullMeasurableSet a3) a4]
    congr 1
    funext a
    rw [← mul_assoc, ← map_mul]; rfl
  · exact Measure.integrableOn_of_bounded (M := M) (by rw [Measure.prod_prod, a4, b4]; simp)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => hM _ _ rfl)
end Semi
end PositivityTheory.ThKEnd.Two
