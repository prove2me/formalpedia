-- Prove2me | solution 1 for GlobalTheory.TrivWedge.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:14:17.759742+00:00
-- url     : https://prove2.me/submissions/a1d16292-ec74-4b01-85cd-298987bc8af5

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_f8.hex_32.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParametersStatement
import Definitions.hex_99.hex_d8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUniqueStatement
import Definitions.hex_35.hex_f1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParameters
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
import Theorems.hex_1e.hex_bd.Thm_GlobalTheory_TrivWedge_smMap_zero
import Theorems.hex_ea.hex_0d.Thm_GlobalTheory_TrivWedge_isInvForm_of_smMap
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f5.hex_2f.Thm_Gp91_GlobalTheory_T_discreteSeries_unitary_smooth_basic
import Theorems.hex_60.hex_81.Thm_Gp91_GlobalTheory_T_discrete_series_parameter_unique
import Theorems.hex_9e.hex_8c.Thm_Gp91_GlobalTheory_T_smooth_maps_closure
import Theorems.hex_93.hex_de.Thm_Gp91_GlobalTheory_TensOrth_SmMap_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace GlobalTheory.TrivWedge
theorem _root_.solution (hH : HypsG) {ε : Fin (2 * r + k + 1) → Bool} {κ ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ : Mx k r → Matrix ι ι ℂ} {S : Rep k r} {mS : Fin (2 * r + k + 1) → ℝ}
    (hS : S.IsDG ε mS) {RI1 RI2 : κ → Rep k r} {io1 : ∀ I, ι → (RI1 I).H → S.H} {pr1 : ∀ I, ι → S.H → (RI1 I).H}
    {io2 : ∀ I, ι → (RI2 I).H → S.H} {pr2 : ∀ I, ι → S.H → (RI2 I).H}
    (h1 : TensRaw ρ S RI1 io1 pr1) (h2 : TensRaw ρ S RI2 io2 pr2) {m1 m2 : κ → Fin (2 * r + k + 1) → ℝ}
    (hd1 : ∀ I, (RI1 I).IsDG ε (m1 I)) (hd2 : ∀ I, (RI2 I).IsDG ε (m2 I)) (a : κ)
    (hne : ∀ s, s ≠ a → m1 a ≠ m2 s) :
    ∃ U : (RI1 a).H ≃ₗᵢ[ℂ] (RI2 a).H, ∀ g ∈ GG k r, ∀ x, U ((RI1 a).σ g x) = (RI2 a).σ g (U x) := by
  have hK : PI.KFinSmooth := hH.1.2.2.1
  have hP : PoulsenG := hH.2.2.2.2.2.1
  have hTs : ∀ s, SmMap (RI1 a) (RI2 s) (fun y => ∑ c, pr2 s c (io1 a c y)) := by
    intro s
    have hc : ∀ c, SmMap (RI1 a) (RI2 s) (fun y => pr2 s c (io1 a c y)) := fun c =>
      (Gp91.GlobalTheory.T.smooth_maps_closure hK k r ε (m1 a) mS (m2 s) (RI1 a) S (RI2 s) (hd1 a) hS (hd2 s)).2.1 _ _
        (h1.io_sm a c) (h2.pr_sm s c)
    have key : ∀ t : Finset ι, SmMap (RI1 a) (RI2 s) (fun y => ∑ c ∈ t, pr2 s c (io1 a c y)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using smMap_zero (RI1 a) (RI2 s)
      | insert c t hc' ih =>
        have := (Gp91.GlobalTheory.T.smooth_maps_closure hK k r ε (m1 a) (m2 s) (m2 s) (RI1 a) (RI2 s) (RI2 s) (hd1 a) (hd2 s)
          (hd2 s)).2.2.1 _ _ 1 (hc c) ih
        simpa [Finset.sum_insert hc'] using this
    exact key univ
  have hTg : ∀ s, ∀ g ∈ GG k r, ∀ y ∈ (RI1 a).sm,
      ∑ c, pr2 s c (io1 a c ((RI1 a).σ g y)) = (RI2 s).σ g (∑ c, pr2 s c (io1 a c y)) := by
    intro s g hg y hy
    have e := h1.io_eq a g hg y hy
    have e' : ∀ c, io1 a c ((RI1 a).σ g y) = act ρ S g (fun c => io1 a c y) c := fun c => congrFun e c
    simp_rw [e']
    exact h2.pr_eq s g hg _ fun c => (h1.io_sm a c).mem y hy
  by_contra hno
  have hzero : ∀ s, ∀ y ∈ (RI1 a).sm, ∑ c, pr2 s c (io1 a c y) = 0 := by
    intro s y hy
    have hB := isInvForm_of_smMap hK (hd2 s) (hTs s) (hTg s)
    rcases (hP k r ε (m1 a) (m2 s) (RI1 a) (RI2 s) (hd1 a) (hd2 s)).2 _ hB with h0 | ⟨U, hU⟩
    · exact inner_self_eq_zero.mp (h0 y hy _ ((hTs s).mem y hy))
    · by_cases hs : s = a
      · subst hs
        exact absurd ⟨U, hU⟩ hno
      · exact absurd (Gp91.GlobalTheory.T.discrete_series_parameter_unique hH k r ε _ _ _ _ (hd1 a) (hd2 s) U hU) (hne s hs)
  obtain ⟨-, -, -, -, h5, -, h7, ⟨w, hw, hwK, -⟩, -⟩ := Gp91.GlobalTheory.T.discreteSeries_unitary_smooth_basic hK k r ε _ _ (hd1 a)
  have hwsm : w ∈ (RI1 a).sm := h5 w (h7 w hwK)
  have hx : ∀ c, io1 a c w ∈ S.sm := fun c => (h1.io_sm a c).mem w hwsm
  have hio : ∀ c, io1 a c w = 0 := by
    intro c
    rw [← h2.sum_io_pr _ hx c]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hzero s w hwsm]
    exact Gp91.GlobalTheory.TensOrth.SmMap_zero (h2.io_sm s c)
  have h3 := h1.pr_io a w hwsm
  simp only [hio, Gp91.GlobalTheory.TensOrth.SmMap_zero (h1.pr_sm a _), Finset.sum_const_zero] at h3
  rw [← h3, norm_zero] at hw
  exact zero_ne_one hw
end GlobalTheory.TrivWedge
