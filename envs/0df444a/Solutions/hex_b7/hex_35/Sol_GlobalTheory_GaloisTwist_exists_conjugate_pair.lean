-- Prove2me | solution 1 for GlobalTheory.GaloisTwist.exists_conjugate_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:47:21.300345+00:00
-- url     : https://prove2.me/submissions/28d8e828-8881-4c1e-9b58-1fe0c32719d2

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7c.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiffSmulMem
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLattice
import Theorems.hex_d3.hex_93.Thm_GlobalTheory_GaloisTwist_comp_mulVec
import Theorems.hex_dc.hex_ef.Thm_GlobalTheory_GaloisTwist_smul_mem_twist
import Theorems.hex_71.hex_4d.Thm_GlobalTheory_GaloisTwist_isSDLat_twist
import Theorems.hex_dc.hex_bb.Thm_GlobalTheory_GaloisTwist_map_mem_YYl
import Theorems.hex_8a.hex_90.Thm_GlobalTheory_GaloisTwist_gal_comm
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_GaloisTwist_exists_twisting_ideal
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b3.hex_b2.Thm_Formalism_HC_HostRaw_gal_comm
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.GaloisTwist
namespace GlobalTheory.GaloisTwist
theorem _root_.solution : ∀ (D : D7) (σ : D.host.E ≃ₐ[ℚ] D.host.E), (∀ a : D.host.K, σ (a : D.host.E) = (a : D.host.E)) → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), SD D L → SD D L' → ∃ (L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), SD D L₁ ∧ SD D L₁' ∧ ∀ A : Matrix (Fin N') (Fin N) D.host.E, A ∈ YYl D L L' ↔ A.map σ ∈ YYl D L₁ L₁' := by
  intro D σ _ N N' L L' hL hL'
  letI := D.host.cmStar
  have h : ∀ x : D.host.E, star x = D.host.conj x := bridge_star_holds D.R D.host
  obtain ⟨C, h1, ⟨ι, _, c, d, hc, hd, h2⟩, h3, h4⟩ := exists_twisting_ideal D σ
  simp only [← h] at h1 h2 h3
  have hs : ∀ x, σ (star x) = star (σ x) := fun x => by
    rw [h, h, ← AlgEquiv.mul_apply, gal_comm, AlgEquiv.mul_apply]
  have h0 : ∀ c ∈ ({1} : Set D.host.E), ∀ d ∈ ({1} : Set D.host.E),
      star c * d ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    rintro _ rfl _ rfl
    exact ⟨1, by simp⟩
  refine ⟨twist σ {1} L, twist σ C L',
    isSDLat_twist σ hs h0 (ι := Unit) (c := fun _ => 1) (d := fun _ => 1) (fun _ => rfl) (fun _ => rfl)
      (by simp) hL, isSDLat_twist σ hs h1 hc hd h2 hL', fun A => ⟨fun hA => ?_, fun hA => ?_⟩⟩
  · refine map_mem_YYl D σ (fun a ha A hA => ?_) hA
    have e : (a • A).map σ = ∑ i, (σ a * star (c i)) • (d i • A.map σ) := by
      simp only [smul_smul, mul_assoc]
      rw [← Finset.sum_smul, ← Finset.mul_sum, h2, mul_one]
      ext i j; simp
    rw [e]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨_, h3 a ha _ (hc i), _, Submodule.subset_span fun x hx => ?_, rfl⟩
    have hx' := hx 1 rfl
    rw [star_one, one_smul] at hx'
    have := smul_mem_twist σ h1 (hd i) (hA _ hx')
    rw [comp_mulVec] at this
    rw [Matrix.smul_mulVec]
    convert this using 3
    funext k; simp
  · have : (A.map σ).map σ.symm ∈ YYl D L L' := by
      refine map_mem_YYl D σ.symm (fun a ha A hA => ?_) hA
      have e : (a • A).map σ.symm = ∑ i, σ.symm (a * d i) • (star (c i) • A).map σ.symm := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_mul, ← map_sum]
        conv_lhs => rw [← mul_one (a * A p q), ← h2, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i _ =>
          (by ring : a * A p q * (star (c i) * d i) = a * d i * (star (c i) * A p q))]
      rw [e]
      refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
        ⟨_, h4 a ha _ (hd i), _, Submodule.subset_span fun x hx => ?_, rfl⟩
      have hx' := smul_mem_twist σ h0 rfl hx
      rw [one_smul] at hx'
      have := hA _ hx' _ (hc i)
      rw [← Matrix.smul_mulVec, comp_mulVec] at this
      convert this using 2
      funext k; simp
    convert this using 1
    ext i j; simp
end GlobalTheory.GaloisTwist
