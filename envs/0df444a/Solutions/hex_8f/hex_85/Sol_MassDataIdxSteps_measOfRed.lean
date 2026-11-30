-- Prove2me | solution 1 for MassDataIdxSteps.measOfRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:34.455+00:00
-- url     : https://prove2.me/submissions/6fdd919a-65b1-40f6-8feb-a96eddbd5d91

import Mathlib
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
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
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology
open scoped ENNReal
namespace MassDataIdxSteps
theorem _root_.solution (hH : HaarIdx) (hR : RedIdx) {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (hT : ContinuousMul G ∧ BorelSpace G) (μ : Measure G) [μ.IsMulLeftInvariant]
    (K : Subgroup G) {Q : Type} [Group Q] [Finite Q] (ρ : K →* Q) (hρ : Function.Surjective ρ)
    (Kg : Set G) (hKg : IsOpen Kg) (hKgK : Kg ⊆ K) (hker : ∀ x : K, ρ x = 1 ↔ (x : G) ∈ Kg)
    (A : Subgroup K) (hA : ρ.ker ≤ A) :
    IsOpen (Subtype.val '' (A : Set K)) ∧ Subtype.val '' (A : Set K) ⊆ K ∧
      μ (K : Set G) = (A.index : ℝ≥0∞) * μ (Subtype.val '' (A : Set K)) ∧
      A.index * Nat.card (A.map ρ) = Nat.card Q := by
  obtain ⟨hcm, hbo⟩ := hT
  have hone : (1 : G) ∈ Kg := by
    have := (hker 1).1 (map_one ρ)
    simpa using this
  have hsub : Subtype.val '' (A : Set K) ⊆ K := by
    rintro _ ⟨a, _, rfl⟩
    exact a.2
  have hopen : IsOpen (Subtype.val '' (A : Set K)) := by
    have heq : Subtype.val '' (A : Set K) = ⋃ a ∈ (A : Set K), (fun y => (a : G) * y) '' Kg := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact Set.mem_biUnion ha ⟨1, hone, by simp⟩
      · intro hx
        obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_iUnion₂.1 hx
        have hyK : y ∈ K := hKgK hy
        have hyA : (⟨y, hyK⟩ : K) ∈ A := hA ((hker ⟨y, hyK⟩).2 hy)
        exact ⟨a * ⟨y, hyK⟩, A.mul_mem ha hyA, rfl⟩
    rw [heq]
    refine isOpen_biUnion fun a _ => ?_
    exact (Homeomorph.mulLeft (a : G)).isOpenMap _ hKg
  refine ⟨hopen, hsub, ?_, hR K Q ρ hρ A hA⟩
  have hidx : A.index ≠ 0 := by
    haveI : Nonempty Q := ⟨1⟩
    have h1 : ρ.ker.index ≠ 0 := by
      rw [Subgroup.index_ker]
      exact Nat.card_pos.ne'
    exact fun h0 => h1 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hA))
  have hmap : ((A.map K.subtype : Subgroup G) : Set G) = Subtype.val '' (A : Set K) := by
    rw [Subgroup.coe_map]
    rfl
  have hrel : (A.map K.subtype).relIndex K = A.index := by
    rw [Subgroup.relIndex]
    show (Subgroup.comap K.subtype (A.map K.subtype)).index = _
    rw [Subgroup.comap_map_eq_self_of_injective K.subtype_injective]
  have hle : A.map K.subtype ≤ K := by
    intro x hx
    rw [← SetLike.mem_coe, hmap] at hx
    exact hsub hx
  have key := hH G μ K (A.map K.subtype) hle (by rw [hmap]; exact hopen) (by rw [hrel]; exact hidx)
  rw [key, hrel, hmap]
end MassDataIdxSteps
