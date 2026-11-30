-- Prove2me | solution 1 for GlobalTheory.ConjPoint.IsConj.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:28:39.852768+00:00
-- url     : https://prove2.me/submissions/542fa86e-ca55-467e-9f67-a3c29ff935b1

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
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_b2.Thm_GlobalTheory_derivWeierstrassP_eq_zero_iff
import Theorems.hex_f1.hex_47.Thm_GlobalTheory_derivWeierstrassP_mul_eq
import Theorems.hex_5d.hex_46.Thm_GlobalTheory_exists_eq_latticeIsogeny
import Theorems.hex_85.hex_01.Thm_GlobalTheory_exists_latticeIsogeny_eq_div
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
namespace GlobalTheory.ConjPoint
namespace IsConj
theorem _root_.solution (h₂ : L'.g₂ = σ L.g₂) (h₃ : L'.g₃ = σ L.g₃) {α : ℂ}
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) {t t' : ℂ} (ht : IsConj L L' σ t t') :
    IsConj L L' σ (α * t) (σ α * t') := by
  rcases eq_or_ne α 0 with rfl | hα0
  · left; simp
  obtain ⟨s, hs, hc⟩ := exists_conjEquiv h₂ h₃
  obtain ⟨A, D, -, -, hD, -, -, -, -, hAD⟩ := exists_latticeIsogeny_eq_div hα0 hα ⊤ trivial trivial
    trivial (fun _ _ _ ↦ trivial)
  let φ : (latticeCurve L').toAffine.Point →+ (latticeCurve L').toAffine.Point :=
    (s.toAddMonoidHom.comp (latticeIsogeny α hα)).comp s.symm.toAddMonoidHom
  have hφs : ∀ P, φ (s P) = s (latticeIsogeny α hα P) := fun P ↦ by simp [φ]
  let A' := A.map (σ : ℂ →+* ℂ)
  let D' := D.map (σ : ℂ →+* ℂ)
  have ev : ∀ (Q : ℂ[X]) (x : ℂ), (Q.map (σ : ℂ →+* ℂ)).eval (σ x) = σ (Q.eval x) := fun Q x ↦ by
    rw [eval_map]; exact eval₂_at_apply (σ : ℂ →+* ℂ) x
  have hφ : ∀ (x y : ℂ) (h : (latticeCurve L').toAffine.Nonsingular x y),
      (D'.eval x = 0 → φ (.some x y h) = 0) ∧
      (D'.eval x ≠ 0 → ∃ h', φ (.some x y h) = .some (A'.eval x / D'.eval x)
        ((σ α)⁻¹ * ((derivative A' * D' - A' * derivative D').eval x / D'.eval x ^ 2) * y) h') := by
    intro x y h
    obtain ⟨P, hP⟩ := s.surjective (.some x y h)
    rcases P with _ | ⟨x₀, y₀, h₀⟩
    · exact (Affine.Point.some_ne_zero _ (hP.symm.trans (map_zero s))).elim
    obtain ⟨h₁, e⟩ := hs _ _ h₀
    rw [← hP, hφs]
    rw [e, Affine.Point.some.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have e1 : (derivative A' * D' - A' * derivative D') =
        (derivative A * D - A * derivative D).map (σ : ℂ →+* ℂ) := by
      simp [A', D', Polynomial.map_sub, Polynomial.map_mul, derivative_map]
    rw [e1]
    simp only [A', D', ev, map_eq_zero, ne_eq]
    refine ⟨fun h0 ↦ by rw [(hAD _ _ h₀).1 h0, map_zero], fun h0 ↦ ?_⟩
    obtain ⟨h', e'⟩ := (hAD _ _ h₀).2 h0
    obtain ⟨h'', e''⟩ := hs _ _ h'
    rw [e', e'']
    simp only [← map_inv₀, ← map_div₀, ← map_pow, ← map_mul]
    exact ⟨h'', trivial⟩
  obtain ⟨β, hβ, hβ0, hφβ⟩ := exists_eq_latticeIsogeny φ A' 0 D' (hD.map _).ne_zero (by
    intro x y h h0
    obtain ⟨h', e⟩ := (hφ x y h).2 h0
    simp only [eval_zero, zero_mul, add_zero]
    exact ⟨_, h', e⟩)
  have key : ∀ z, β * z ∉ L'.lattice → D'.eval (℘[L'] z) ≠ 0 ∧
      ℘[L'] (β * z) = A'.eval (℘[L'] z) / D'.eval (℘[L'] z) ∧
      ℘'[L'] (β * z) / 2 = (σ α)⁻¹ * ((derivative A' * D' - A' * derivative D').eval (℘[L'] z) /
        D'.eval (℘[L'] z) ^ 2) * (℘'[L'] z / 2) := by
    intro z hz
    have hz' : z ∉ L'.lattice := fun h ↦ hz (hβ z h)
    have := hφ _ _ (latticeCurve_nonsingular L' hz')
    rw [← latticePoint_of_notMem L' hz', hφβ, latticeIsogeny_latticePoint,
      latticePoint_eq_zero_iff] at this
    have h0 : D'.eval (℘[L'] z) ≠ 0 := fun h ↦ hz (this.1 h)
    obtain ⟨h', e⟩ := this.2 h0
    rw [latticePoint_of_notMem L' hz, Affine.Point.some.injEq] at e
    exact ⟨h0, e⟩
  have hβα : β = σ α := by
    have hσ : σ α ≠ 0 := by simpa using hα0
    have e : β * (L'.ω₁ / 4 / β) = L'.ω₁ / 4 := by field_simp
    have h2 : L'.ω₁ / 4 + L'.ω₁ / 4 ∉ L'.lattice := by
      rw [show L'.ω₁ / 4 + L'.ω₁ / 4 = L'.ω₁ / 2 by ring]
      exact L'.ω₁_div_two_notMem_lattice
    have h1 : β * (L'.ω₁ / 4 / β) ∉ L'.lattice := by
      rw [e]; exact fun h ↦ h2 (add_mem h h)
    obtain ⟨k0, -, k2⟩ := key _ h1
    have k3 := derivWeierstrassP_mul_eq hβ (fun z hz ↦ (key z hz).2.1) h1 k0
    have k4 : ℘'[L'] (β * (L'.ω₁ / 4 / β)) ≠ 0 := by
      rw [Ne, derivWeierstrassP_eq_zero_iff L' h1, e]; exact h2
    rw [mul_assoc, ← mul_div_assoc _ _ (2 : ℂ), ← k3] at k2
    generalize ℘'[L'] (β * (L'.ω₁ / 4 / β)) = c at k2 k4
    field_simp at k2
    exact k2.symm
  rw [hc] at ht ⊢
  rw [← latticeIsogeny_latticePoint hα, ← hφs, ht, hφβ, latticeIsogeny_latticePoint, hβα]
end IsConj
end GlobalTheory.ConjPoint
