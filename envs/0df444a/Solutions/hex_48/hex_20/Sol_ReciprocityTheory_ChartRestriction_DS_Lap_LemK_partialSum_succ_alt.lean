-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.partialSum_succ_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:56:44.469012+00:00
-- url     : https://prove2.me/submissions/cfe5a6a8-dfd9-4eb2-b70a-02dfd771c1d9

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Theorems.hex_3d.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tensorAction_apply_eq
import Theorems.hex_ab.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_nonneg_rootCone
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (hU : IsKUnitary ε E) {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {B : Fin n → Fin n → Module.End ℂ Y} (g : (Fin n → D) →ₗ[ℂ] Y) {S : Submodule ℂ (Fin n → D)}
    (hfd : FiniteDimensional ℂ S) (hS : IsKStableSub ε (tensV E) S)
    (hg : ∀ a b, ε a = ε b → ∀ x ∈ S, g (tensV E a b x) = B a b (g x))
    {x₀ : Fin n → D} (hx₀ : x₀ ∈ S) {μ : Fin n → ℝ} (hy : IsKHWVec ε B μ (g x₀)) :
    ∃ x ∈ S, IsKHWVec ε (tensV E) μ x ∧ g x = g x₀ := by
  classical
  have hTe : ∀ a b, ε a = ε b → ∀ v : Fin n → D, k3aT ε E a b ((WithLp.linearEquiv 2 ℂ (Fin n → D)).symm v) = (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm (tensV E a b v) := by
    intro a b hab v
    apply (WithLp.linearEquiv 2 ℂ (Fin n → D)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact tensorAction_apply_eq hab _
  haveI hKfd : FiniteDimensional ℂ (S ⊓ LinearMap.ker g : Submodule ℂ (Fin n → D)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ (WithLp 2 (Fin n → D)),
      K = (S ⊓ LinearMap.ker g).map ((WithLp.linearEquiv 2 ℂ (Fin n → D)).symm.toLinearMap) := ⟨_, rfl⟩
  haveI : FiniteDimensional ℂ K := by rw [hK]; infer_instance
  have hmemK : ∀ v, v ∈ S → g v = 0 → (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm v ∈ K := by
    intro v hv hfv
    rw [hK]
    exact Submodule.mem_map_of_mem (Submodule.mem_inf.mpr ⟨hv, LinearMap.mem_ker.mpr hfv⟩)
  have hKmem : ∀ u ∈ K, (WithLp.linearEquiv 2 ℂ (Fin n → D)) u ∈ S ∧ g ((WithLp.linearEquiv 2 ℂ (Fin n → D)) u) = 0 := by
    intro u hu
    rw [hK] at hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    have hv' := Submodule.mem_inf.mp hv
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact ⟨hv'.1, LinearMap.mem_ker.mp hv'.2⟩
  have hKst : ∀ a b, ε a = ε b → ∀ u ∈ K, k3aT ε E a b u ∈ K := by
    intro a b hab u hu
    obtain ⟨h1, h2⟩ := hKmem u hu
    have e1 : k3aT ε E a b u = (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm (tensV E a b ((WithLp.linearEquiv 2 ℂ (Fin n → D)) u)) := by
      rw [← hTe a b hab, LinearEquiv.symm_apply_apply]
    rw [e1]
    exact hmemK _ (hS a b hab _ h1) (by rw [hg a b hab _ h1, h2, map_zero])
  have hUT := partialSum_nonneg_rootCone hU
  have hperp : ∀ a b, ε a = ε b → ∀ v ∈ Kᗮ, k3aT ε E a b v ∈ Kᗮ := by
    intro a b hab v hv
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← hUT b a hab.symm u v]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (hKst b a hab.symm u hu)
  obtain ⟨k, hk, c, hc, hkc⟩ := K.exists_add_mem_mem_orthogonal ((WithLp.linearEquiv 2 ℂ (Fin n → D)).symm x₀)
  obtain ⟨hkS, hkf⟩ := hKmem k hk
  have hx : (WithLp.linearEquiv 2 ℂ (Fin n → D)) c = x₀ - (WithLp.linearEquiv 2 ℂ (Fin n → D)) k := by
    have h3 := congrArg (WithLp.linearEquiv 2 ℂ (Fin n → D)) hkc
    rw [LinearEquiv.apply_symm_apply, map_add] at h3
    rw [h3]
    abel
  have hxS : (WithLp.linearEquiv 2 ℂ (Fin n → D)) c ∈ S := by
    rw [hx]
    exact S.sub_mem hx₀ hkS
  have hfx : g ((WithLp.linearEquiv 2 ℂ (Fin n → D)) c) = g x₀ := by rw [hx, map_sub, hkf, sub_zero]
  have hzero : ∀ w, w ∈ S → g w = 0 → (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm w ∈ Kᗮ → w = 0 := by
    intro w hw hfw hpw
    have hm : (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm w ∈ K ⊓ Kᗮ := Submodule.mem_inf.mpr ⟨hmemK w hw hfw, hpw⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
    exact (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm.injective (hm.trans (map_zero _).symm)
  refine ⟨(WithLp.linearEquiv 2 ℂ (Fin n → D)) c, hxS, ⟨fun a => ?_, fun a b hab he => ?_⟩, hfx⟩
  · have hw : tensV E a a ((WithLp.linearEquiv 2 ℂ (Fin n → D)) c) - (μ a : ℂ) • (WithLp.linearEquiv 2 ℂ (Fin n → D)) c ∈ S := S.sub_mem (hS a a rfl _ hxS) (S.smul_mem _ hxS)
    have hfw : g (tensV E a a ((WithLp.linearEquiv 2 ℂ (Fin n → D)) c) - (μ a : ℂ) • (WithLp.linearEquiv 2 ℂ (Fin n → D)) c) = 0 := by
      rw [map_sub, map_smul, hg a a rfl _ hxS, hfx, hy.1 a, sub_self]
    have hp : (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm (tensV E a a ((WithLp.linearEquiv 2 ℂ (Fin n → D)) c) - (μ a : ℂ) • (WithLp.linearEquiv 2 ℂ (Fin n → D)) c) ∈ Kᗮ := by
      rw [map_sub, map_smul, ← hTe a a rfl, LinearEquiv.symm_apply_apply]
      exact Kᗮ.sub_mem (hperp a a rfl c hc) (Kᗮ.smul_mem _ hc)
    exact sub_eq_zero.mp (hzero _ hw hfw hp)
  · have hw : tensV E a b ((WithLp.linearEquiv 2 ℂ (Fin n → D)) c) ∈ S := hS a b he _ hxS
    have hfw : g (tensV E a b ((WithLp.linearEquiv 2 ℂ (Fin n → D)) c)) = 0 := by rw [hg a b he _ hxS, hfx, hy.2 a b hab he]
    have hp : (WithLp.linearEquiv 2 ℂ (Fin n → D)).symm (tensV E a b ((WithLp.linearEquiv 2 ℂ (Fin n → D)) c)) ∈ Kᗮ := by
      rw [← hTe a b he, LinearEquiv.symm_apply_apply]
      exact hperp a b he c hc
    exact hzero _ hw hfw hp
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
