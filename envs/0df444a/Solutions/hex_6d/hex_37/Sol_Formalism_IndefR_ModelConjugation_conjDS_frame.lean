-- Prove2me | solution 1 for Formalism.IndefR.ModelConjugation.conjDS_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T17:04:46.759325+00:00
-- url     : https://prove2.me/submissions/127f79a2-20cc-48d6-aaf4-6e7f23d9a1a7

import Mathlib
import Definitions.hex_2b.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DiscreteSeriesHolds
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Theorems.hex_a5.hex_71.Thm_Formalism_IndefR_ModelConjugation_conjDS_unique
import Theorems.hex_cb.hex_c0.Thm_Formalism_IndefR_ModelConjugation_revM_eq_Rm
import Theorems.hex_31.hex_4b.Thm_Formalism_IndefR_ModelConjugation_Rm_mul_self
import Theorems.hex_5a.hex_e2.Thm_Formalism_IndefR_ModelConjugation_Rm_conjTranspose
import Theorems.hex_95.hex_89.Thm_Formalism_IndefR_ModelConjugation_lowKSub_kStable
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_28.hex_a3.Thm_P2M_PI_ZuckTensorWork_revM_mem_UJset__7a93c3174ea3
import Theorems.hex_d7.hex_03.Thm_PI_ZuckTensorWork_Cj_mk_un
import Theorems.hex_b2.hex_b3.Thm_PI_ZuckTensorWork_Cj_un_mk
import Theorems.hex_fa.hex_98.Thm_PI_ZuckTensorWork_revM_Jm
import Theorems.hex_5b.hex_b9.Thm_PI_ZuckTensorWork_revM_mem_Kset
import Theorems.hex_45.hex_e0.Thm_PI_ZuckTensorWork_revM_revM
import Theorems.hex_6e.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_G2_discrete_series_props_large_gap
import Theorems.hex_cf.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hw_kset_subset
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
attribute [local simp] PI.ZuckTensorWork.Cj.mk_un
attribute [local simp] PI.ZuckTensorWork.Cj.un_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
open PI.ZuckTensorWork
variable {n : ℕ}
namespace Formalism.IndefR.ModelConjugation
theorem _root_.solution {N : ℕ} (hN : N = n) (εX : Fin n → Bool) (lamX : Fin n → ℝ) (hlam : Formalism.QuantumDeterminants.IsHCParam lamX)
    (h : ℝ) (hgap : Formalism.QuantumDeterminants.GapAtLeast εX lamX h) (hbig : 2 * (n : ℝ) < h)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : Formalism.MainNotions.S.IsDS εX lamX σ)
    (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (σ' : Matrix (Fin N) (Fin N) ℂ → (H' →L[ℂ] H')) (εM : Fin N → Bool) (lamM : Fin N → ℝ)
    (hσ' : Formalism.MainNotions.S.IsDS εM lamM σ')
    (hε : ∀ a, εM a = εX (Fin.rev (finCongr hN a))) (hl : ∀ a, lamM a = -lamX (Fin.rev (finCongr hN a)))
    (A : Matrix (Fin N) (Fin n) ℂ) (A' : Matrix (Fin n) (Fin N) ℂ) (h1 : A * A' = 1) (h2 : A' * A = 1)
    (hJ : Aᴴ * PI.UpqRep.Jm εM * A = PI.UpqRep.Jm εX) :
    ∃ U : H ≃ₗᵢ⋆[ℂ] H', (∀ m ∈ Formalism.MainNotions.S.UJset εX, ∀ x, U (σ m x) = σ' (A * m * A') (U x)) ∧
      ∃ k ∈ Formalism.MainNotions.S.UJset εM, ∃ W : Submodule ℂ H', FiniteDimensional ℂ W ∧ Formalism.MainNotions.S.IsKStableOn εM σ' W ∧
        ∀ w ∈ Formalism.MainNotions.S.lowKSub εX lamX σ, ∃ w' ∈ W, U w = σ' k w' := by
  subst hN
  have eε : εM = revE εX := funext fun a => by rw [hε a]; rfl
  have el : lamM = revP lamX := funext fun a => by rw [hl a]; rfl
  subst eε el
  obtain ⟨U0, hU0⟩ := conjDS_unique εX lamX hlam h hgap hbig H σ hσ H' σ' hσ'

  set k : Matrix (Fin N) (Fin N) ℂ := A * Rm N with hk
  set k' : Matrix (Fin N) (Fin N) ℂ := Rm N * A' with hk'
  have hkk' : k * k' = 1 := by
    rw [hk, hk', Matrix.mul_assoc, ← Matrix.mul_assoc (Rm N), Rm_mul_self, Matrix.one_mul, h1]
  have hk'k : k' * k = 1 := by
    rw [hk, hk', Matrix.mul_assoc, ← Matrix.mul_assoc A', h2, Matrix.one_mul, Rm_mul_self]
  have hkU : k ∈ Formalism.MainNotions.S.UJset (revE εX) := by
    show kᴴ * PI.UpqRep.Jm (revE εX) * k = PI.UpqRep.Jm (revE εX)
    rw [hk, conjTranspose_mul, Rm_conjTranspose]
    calc Rm N * Aᴴ * PI.UpqRep.Jm (revE εX) * (A * Rm N) = Rm N * (Aᴴ * PI.UpqRep.Jm (revE εX) * A) * Rm N := by
          simp only [Matrix.mul_assoc]
      _ = PI.UpqRep.Jm (revE εX) := by rw [hJ, ← revM_eq_Rm, revM_Jm]
  have ujMul : ∀ a b : Matrix (Fin N) (Fin N) ℂ, a ∈ Formalism.MainNotions.S.UJset (revE εX) → b ∈ Formalism.MainNotions.S.UJset (revE εX) →
      a * b ∈ Formalism.MainNotions.S.UJset (revE εX) := by
    intro a b ha hb
    have ha' : aᴴ * PI.UpqRep.Jm (revE εX) * a = PI.UpqRep.Jm (revE εX) := ha
    have hb' : bᴴ * PI.UpqRep.Jm (revE εX) * b = PI.UpqRep.Jm (revE εX) := hb
    show (a * b)ᴴ * PI.UpqRep.Jm (revE εX) * (a * b) = PI.UpqRep.Jm (revE εX)
    calc (a * b)ᴴ * PI.UpqRep.Jm (revE εX) * (a * b) = bᴴ * (aᴴ * PI.UpqRep.Jm (revE εX) * a) * b := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = PI.UpqRep.Jm (revE εX) := by rw [ha', hb']
  have hk'U : k' ∈ Formalism.MainNotions.S.UJset (revE εX) := by
    have hk0 : kᴴ * PI.UpqRep.Jm (revE εX) * k = PI.UpqRep.Jm (revE εX) := hkU
    show k'ᴴ * PI.UpqRep.Jm (revE εX) * k' = PI.UpqRep.Jm (revE εX)
    calc k'ᴴ * PI.UpqRep.Jm (revE εX) * k' = k'ᴴ * (kᴴ * PI.UpqRep.Jm (revE εX) * k) * k' := by rw [hk0]
      _ = (k * k')ᴴ * PI.UpqRep.Jm (revE εX) * (k * k') := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = PI.UpqRep.Jm (revE εX) := by rw [hkk', conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hrep := hσ'.2.2.1
  have hmul : ∀ a b, a ∈ Formalism.MainNotions.S.UJset (revE εX) → b ∈ Formalism.MainNotions.S.UJset (revE εX) → ∀ y,
      σ' (a * b) y = σ' a (σ' b y) := by
    intro a b ha hb y
    rw [hrep.1.2 a ha b hb]
    rfl
  have hone : ∀ y, σ' 1 y = y := by intro y; rw [hrep.1.1]; rfl

  let Lk : H' →ₗᵢ[ℂ] H' := ⟨(σ' k : H' →ₗ[ℂ] H'), hrep.2.1 k hkU⟩
  have hLk : Function.Surjective Lk := fun y => ⟨σ' k' y, by
    show σ' k (σ' k' y) = y
    rw [← hmul k k' hkU hk'U, hkk', hone]⟩
  refine ⟨U0.trans (LinearIsometryEquiv.ofSurjective Lk hLk), ?_, ?_⟩
  · intro m hm x
    have hmr : revM m ∈ Formalism.MainNotions.S.UJset (revE εX) := revM_mem_UJset' hm
    have hAm : A * m * A' = k * revM m * k' := by
      rw [revM_eq_Rm, hk, hk']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Rm N) (Rm N), Rm_mul_self, Matrix.one_mul, ← Matrix.mul_assoc (Rm N) (Rm N),
        Rm_mul_self, Matrix.one_mul]
    show σ' k (U0 (σ m x)) = σ' (A * m * A') (σ' k (U0 x))
    rw [hU0 m hm x, hAm, ← hmul _ _ (ujMul _ _ (ujMul _ _ hkU hmr) hk'U) hkU, Matrix.mul_assoc (k * revM m),
      hk'k, Matrix.mul_one, hmul _ _ hkU hmr]
  · refine ⟨k, hkU, (Formalism.MainNotions.S.lowKSub εX lamX σ).map (U0 : H →ₛₗ[starRingEnd ℂ] H'), ?_, ?_, ?_⟩
    · have hfin := (ReciprocityTheory.ChartRestriction.DS.G2.discrete_series_props_large_gap _ εX lamX hlam h hgap hbig H σ hσ).2.2.1
        (Formalism.QuantumDeterminants.lowK εX lamX)
      have hfg : (Formalism.MainNotions.S.lowKSub εX lamX σ).FG := (Submodule.fg_iff_finiteDimensional _).2 hfin
      exact (Submodule.fg_iff_finiteDimensional _).1 (hfg.map _)
    · rintro g hg _ ⟨x, hx, rfl⟩
      have hm : revM g ∈ Formalism.REAL.Kset εX := revM_mem_Kset hg
      have hmU : revM g ∈ Formalism.MainNotions.S.UJset εX := ReciprocityTheory.ChartRestriction.DS.HW.hw_kset_subset εX hm
      refine ⟨σ (revM g) x, lowKSub_kStable εX lamX σ (revM g) hm x hx, ?_⟩
      show U0 (σ (revM g) x) = σ' g (U0 x)
      rw [hU0 _ hmU x, revM_revM]
    · intro w hw
      exact ⟨U0 w, Submodule.mem_map_of_mem hw, rfl⟩
end Formalism.IndefR.ModelConjugation
