-- Prove2me | solution 1 for Formalism.L2.SG.Pf.gf_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:14:36.039258+00:00
-- url     : https://prove2.me/submissions/4033dfdb-5acd-4350-922a-51a06f261d45

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_3e.hex_5a.Thm_Formalism_L2_SG_Pf_nt_int_eq_zero
import Theorems.hex_d4.hex_4d.Thm_Formalism_L2_SG_Pf_nt_Lf_denom
import Theorems.hex_f4.hex_a4.Thm_Formalism_L2_SG_Pf_kset_open
import Theorems.hex_47.hex_48.Thm_Formalism_L2_SG_Pf_one_mem_kset
import Theorems.hex_21.hex_c1.Thm_Formalism_L2_SG_Pf_mat_eq_one_of_fix
import Theorems.hex_03.hex_80.Thm_Formalism_L2_SG_Pf_psi_eq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : DiscreteTopology (Formalism.MainNotions.LeviCoordinates.rr_GF I) := by
  classical
  obtain ⟨s, hs⟩ := I.L_fg
  obtain ⟨c, hc0, hc⟩ := nt_Lf_denom I
  have hsL : ∀ l ∈ s, l ∈ I.L := fun l hl => hs ▸ Submodule.subset_span hl
  have hspan : Submodule.span I.E (s : Set (Fin I.n → I.E)) = ⊤ := by
    rw [eq_top_iff, ← I.L_span, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, ← hs] at hx
    exact Submodule.span_le_restrictScalars (𝓞 I.E) I.E _ hx
  let Ψ : InfinitePlace I.F → (Fin I.n → I.E) → Fin I.n → I.Ginf → ℂ := fun v l i y =>
    (c : ℂ) * ((I.P v * (uMat (y v) - 1) * (I.P v)⁻¹) *ᵥ (fun k => I.φ v (l k))) i
  have hΨc : ∀ v l i, Continuous (Ψ v l i) := by
    intro v l i
    have hu : Continuous fun y : I.Ginf => uMat (y v) :=
      Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply v))
    have hm : Continuous fun y : I.Ginf => I.P v * (uMat (y v) - 1) * (I.P v)⁻¹ :=
      (continuous_const.matrix_mul (hu.sub continuous_const)).matrix_mul continuous_const
    exact continuous_const.mul ((continuous_apply i).comp (hm.matrix_mulVec continuous_const))
  have hΨ1 : ∀ v l i, Ψ v l i 1 = 0 := by
    intro v l i
    simp [Ψ, uMat]
  let U : Set I.GA := {x | (∀ v, ∀ l ∈ s, ∀ i, ‖Ψ v l i x.1‖ < 1) ∧ x.2 ∈ I.Kset}
  have hUo : IsOpen U := by
    have e : U = (⋂ v, ⋂ l ∈ s, ⋂ i, {x : I.GA | ‖Ψ v l i x.1‖ < 1}) ∩ Prod.snd ⁻¹' I.Kset := by
      ext x; simp [U]
    rw [e]
    refine IsOpen.inter ?_ ((kset_open I).preimage continuous_snd)
    refine isOpen_iInter_of_finite fun v => isOpen_biInter_finset fun l _ => isOpen_iInter_of_finite fun i => ?_
    exact isOpen_lt ((hΨc v l i).norm.comp continuous_fst) continuous_const
  have h1U : (1 : I.GA) ∈ U := ⟨fun v l _ i => by rw [Prod.fst_one, hΨ1]; simp, one_mem_kset I⟩
  have key : ∀ γ ∈ I.GFset, γ ∈ U → γ = 1 := by
    rintro γ ⟨M, -, h1, h2⟩ hU
    have hLf : ∀ l ∈ I.L, Formalism.L2.SG.HidaSetting.incl I l ∈ I.Lf := fun l hl =>
      Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
    have hML : ∀ l ∈ I.L, Formalism.L2.SG.HidaSetting.incl I ((M : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ l) ∈ I.Lf := by
      intro l hl
      have e : Formalism.L2.SG.HidaSetting.incl I ((M : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ l) =
          I.fmat γ.2 *ᵥ Formalism.L2.SG.HidaSetting.incl I l := by
        rw [h2]; funext i
        simp only [Formalism.L2.SG.HidaSetting.incl, RingHom.map_mulVec]
        rfl
      rw [e]
      exact (hU.2 (Formalism.L2.SG.HidaSetting.incl I l)).1 (hLf l hl)
    have hfix : ∀ l ∈ (s : Set (Fin I.n → I.E)), (M : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ l = l := by
      intro l hl
      funext i
      have hint : IsIntegral ℤ ((c : I.E) * (((M : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ l) i - l i)) := by
        rw [mul_sub]
        exact (hc _ (hML l (hsL l hl)) i).sub (hc _ (hLf l (hsL l hl)) i)
      have h0 := nt_int_eq_zero I ⟨_, hint⟩ fun v => by
        show ‖I.φ v ((c : I.E) * (((M : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ l) i - l i))‖ < 1
        rw [psi_eq I v _ γ.1 (h1 v) l i c]
        exact hU.1 v l hl i
      have h0' : (c : I.E) * (((M : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ l) i - l i) = 0 :=
        congrArg Subtype.val h0
      have hc' : (c : I.E) ≠ 0 := Int.cast_ne_zero.2 hc0
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0').resolve_left hc')
    have hM1 := mat_eq_one_of_fix I hspan hfix
    refine Prod.ext (funext fun v => ?_) ?_
    · apply Subtype.ext; apply Units.ext
      have := h1 v
      rw [hM1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at this
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v))] at this
      exact this
    · apply Subtype.ext; apply Units.ext
      have : I.fmat γ.2 = 1 := by
        rw [h2, hM1, Matrix.map_one _ (map_zero _) (map_one _)]
      exact this
  apply discreteTopology_of_isOpen_singleton_one
  have e : ({1} : Set (Formalism.MainNotions.LeviCoordinates.rr_GF I)) = Subtype.val ⁻¹' U := by
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · intro h
      have := congrArg Subtype.val h
      simp only [OneMemClass.coe_one] at this
      rw [this]; exact h1U
    · intro h
      exact Subtype.ext (key x hx h)
  rw [e]
  exact hUo.preimage continuous_subtype_val
end Formalism.L2.SG.Pf
