-- Prove2me | solution 1 for GlobalTheory.ConjPoint.isStar_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:03.504942+00:00
-- url     : https://prove2.me/submissions/44c235b3-0a3b-4852-a0e6-fdcc4da79b1c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Theorems.hex_d6.hex_e9.Thm_GlobalTheory_ConjPoint_exists_conjEquiv
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_13.hex_da.Thm_GlobalTheory_ConjPoint_IsRat_isConj
import Theorems.hex_3a.hex_2e.Thm_GlobalTheory_ConjPoint_isRat_of_forall_isConj
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_31.hex_21.Thm_GlobalTheory_ConjPoint_IsConj_nsmul_mem_iff
import Theorems.hex_ec.hex_06.Thm_GlobalTheory_ConjPoint_exists_ringEquiv_isStar
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_71.hex_d3.Thm_GlobalTheory_latticePoint_eq_iff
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ConjPoint
open PeriodPair Polynomial WeierstrassCurve
variable {L L' : PeriodPair} {σ : ℂ ≃+* ℂ}
variable {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
namespace GlobalTheory.ConjPoint
theorem _root_.solution (m₂ : L.g₂ ∈ M) (m₃ : L.g₃ ∈ M) (h₂ : L'.g₂ = cj M ρ L.g₂)
    (h₃ : L'.g₃ = cj M ρ L.g₃) :
    (∀ t, IsRat L M t → ∃ t', IsStar L L' M ρ t t') ∧
    (∀ t t₁ t₂, IsStar L L' M ρ t t₁ → (IsStar L L' M ρ t t₂ ↔ t₁ - t₂ ∈ L'.lattice)) ∧
    (∀ t t' u u', IsStar L L' M ρ t t' → IsStar L L' M ρ u u' →
      IsStar L L' M ρ (t + u) (t' + u')) ∧
    (∀ α ∈ M, (∀ l ∈ L.lattice, α * l ∈ L.lattice) → ∀ t t', IsStar L L' M ρ t t' →
      IsStar L L' M ρ (α * t) (cj M ρ α * t')) ∧
    (∀ (n : ℕ) t t', IsStar L L' M ρ t t' →
      ((n : ℂ) * t ∈ L.lattice ↔ (n : ℂ) * t' ∈ L'.lattice)) ∧
    (∀ n : ℕ, 0 < n → (∀ t, (n : ℂ) * t ∈ L.lattice → IsRat L M t) →
      ∀ t', (n : ℂ) * t' ∈ L'.lattice → ∃ t, (n : ℂ) * t ∈ L.lattice ∧ IsStar L L' M ρ t t') := by
  refine ⟨fun t ht ↦ ?_, fun t t₁ t₂ h ↦ ?_, fun t t' u u' ht hu ↦ ?_, fun α mα hα t t' ht ↦ ?_,
    fun n t t' ht ↦ ?_, fun n hn hr t' ht' ↦ ?_⟩
  · obtain ⟨σ, e₂, e₃, -, hσ⟩ := exists_ringEquiv_isStar m₂ m₃ h₂ h₃ M.zero_mem
      (Set.countable_singleton t)
    obtain ⟨s, -, hc⟩ := exists_conjEquiv e₂ e₃
    obtain ⟨t', ht'⟩ := latticePoint_surjective L' (s (latticePoint L t))
    exact ⟨t', (hσ t rfl t').2 ⟨ht, (hc _ _).2 ht'.symm⟩⟩
  · obtain ⟨σ, e₂, e₃, -, hσ⟩ := exists_ringEquiv_isStar m₂ m₃ h₂ h₃ M.zero_mem
      (Set.countable_singleton t)
    obtain ⟨s, -, hc⟩ := exists_conjEquiv e₂ e₃
    rw [hσ t rfl, hc] at h
    rw [hσ t rfl, hc, h.2, latticePoint_eq_iff, and_iff_right h.1]
  · obtain ⟨σ, e₂, e₃, -, hσ⟩ := exists_ringEquiv_isStar m₂ m₃ h₂ h₃ M.zero_mem
      (T := {t, u, t + u}) (Set.toFinite _).countable
    rw [hσ _ (by simp)] at ht hu ⊢
    exact ⟨isRat_of_forall_isConj fun τ hτ ↦ IsConj.add (hτ _ m₂).symm (hτ _ m₃).symm
      (ht.1.isConj hτ) (hu.1.isConj hτ), IsConj.add e₂ e₃ ht.2 hu.2⟩
  · obtain ⟨σ, e₂, e₃, eα, hσ⟩ := exists_ringEquiv_isStar m₂ m₃ h₂ h₃ mα
      (T := {t, α * t}) (Set.toFinite _).countable
    rw [hσ _ (by simp)] at ht ⊢
    refine ⟨isRat_of_forall_isConj fun τ hτ ↦ ?_, eα ▸ IsConj.mul e₂ e₃ hα ht.2⟩
    have := IsConj.mul (hτ _ m₂).symm (hτ _ m₃).symm hα (ht.1.isConj hτ)
    rwa [hτ _ mα] at this
  · obtain ⟨σ, e₂, e₃, -, hσ⟩ := exists_ringEquiv_isStar m₂ m₃ h₂ h₃ M.zero_mem
      (Set.countable_singleton t)
    exact ((hσ t rfl t').1 ht).2.nsmul_mem_iff e₂ e₃ n
  · have hL : (L.lattice : Set ℂ).Countable := by
      refine (Set.countable_range fun p : ℤ × ℤ ↦ p.1 * L.ω₁ + p.2 * L.ω₂).mono fun x hx ↦ ?_
      obtain ⟨a, b, h⟩ := L.mem_lattice.1 hx
      exact ⟨(a, b), h⟩
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    obtain ⟨σ, e₂, e₃, -, hσ⟩ := exists_ringEquiv_isStar m₂ m₃ h₂ h₃ M.zero_mem
      (T := (fun t ↦ (n : ℂ) * t) ⁻¹' (L.lattice : Set ℂ))
      (hL.preimage (mul_right_injective₀ hn'))
    obtain ⟨s, -, hc⟩ := exists_conjEquiv e₂ e₃
    obtain ⟨P, hP⟩ := s.surjective (latticePoint L' t')
    obtain ⟨t, rfl⟩ := latticePoint_surjective L P
    have h := (hc _ _).2 hP
    have hnt := (h.nsmul_mem_iff e₂ e₃ n).2 ht'
    exact ⟨t, hnt, (hσ t hnt t').2 ⟨hr t hnt, h⟩⟩
end GlobalTheory.ConjPoint
