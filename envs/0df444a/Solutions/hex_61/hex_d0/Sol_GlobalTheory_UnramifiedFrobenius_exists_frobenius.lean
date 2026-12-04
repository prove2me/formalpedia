-- Prove2me | solution 1 for GlobalTheory.UnramifiedFrobenius.exists_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:17.146674+00:00
-- url     : https://prove2.me/submissions/f42c312f-e57b-4daf-902c-c2983b5f6645

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompleteDvrPrimitiveRoot
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Definitions.hex_bd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrime
import Theorems.hex_0f.hex_90.Thm_Formalism_FrobeniusOrbits_Decomp_mem_stab_of
import Theorems.hex_79.hex_63.Thm_Formalism_FrobeniusOrbits_Decomp_smul_mem_iff_of_stab
import Theorems.hex_06.hex_eb.Thm_Formalism_FrobeniusOrbits_Decomp_stab_eq_inertia_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e3.hex_1c.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_card_under
import Theorems.hex_8b.hex_f5.Thm_GlobalTheory_CyclotomicCompletion_exists_place_above
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
open scoped Pointwise
open GlobalTheory GlobalTheory.UnramifiedFrobenius
namespace GlobalTheory.UnramifiedFrobenius
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ), p.Prime → Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) → ∃ (Q : HeightOneSpectrum (𝓞 E)) (φ : E ≃ₐ[ℚ] E), ((p : ℕ) : 𝓞 E) ∈ Q.asIdeal ∧ ((p : ℕ) : 𝓞 E) ∉ Q.asIdeal ^ 2 ∧ (∀ x : 𝓞 E, φ • x - x ^ p ∈ Q.asIdeal) ∧ Nat.card (𝓞 E ⧸ Q.asIdeal) = p ^ orderOf φ ∧ (∀ g : E ≃ₐ[ℚ] E, (∀ x : 𝓞 E, g • x ∈ Q.asIdeal ↔ x ∈ Q.asIdeal) ↔ g ∈ Subgroup.zpowers φ) ∧ ∀ Q' : HeightOneSpectrum (𝓞 E), ((p : ℕ) : 𝓞 E) ∈ Q'.asIdeal → ∃ g : E ≃ₐ[ℚ] E, ∀ x : 𝓞 E, x ∈ Q'.asIdeal ↔ g • x ∈ Q.asIdeal := by
  intro E _ _ _ p hp hunr
  have : Fact p.Prime := ⟨hp⟩
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : IsGaloisGroup (E ≃ₐ[ℚ] E) ℤ (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ E
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).2 hpz
  have hover : ∀ R : HeightOneSpectrum (𝓞 E), ((p : ℕ) : 𝓞 E) ∈ R.asIdeal →
      R.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := fun R hR =>
    (Ideal.liesOver_span_iff R.isPrime.ne_top hpz).mpr (by simpa using hR)
  obtain ⟨Q, hQ⟩ := GlobalTheory.CyclotomicCompletion.exists_place_above E hp
  have := Q.isPrime
  have hQo := hover Q hQ
  have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  obtain ⟨φ, hφ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (E ≃ₐ[ℚ] E) Q.asIdeal
  have he : Q.asIdeal.ramificationIdx ℤ = 1 := hunr.ramificationIdx_eq_one hQo
  have hin : Nat.card (Q.asIdeal.inertia (E ≃ₐ[ℚ] E)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := E ≃ₐ[ℚ] E) (Ideal.span {(p : ℤ)}) Q.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) Q.asIdeal (E ≃ₐ[ℚ] E), he]
  have hbot : Q.asIdeal.inertia (E ≃ₐ[ℚ] E) = ⊥ := Subgroup.eq_bot_of_card_eq _ hin
  have hstab : MulAction.stabilizer (E ≃ₐ[ℚ] E) Q.asIdeal = Subgroup.zpowers φ := by
    refine le_antisymm (fun σ hσ => ?_) (Subgroup.zpowers_le.2 hφ.mem_stabilizer)
    obtain ⟨k, ρ, hρ, rfl⟩ := Formalism.FrobeniusOrbits.Decomp.stab_eq_inertia_mul p Q.asIdeal φ σ hφ hσ
    have h1 : ρ ∈ Q.asIdeal.inertia (E ≃ₐ[ℚ] E) := hρ
    rw [hbot, Subgroup.mem_bot] at h1
    rw [h1, one_mul]
    exact Subgroup.npow_mem_zpowers φ k
  refine ⟨Q, φ, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · intro h2
    have hmap : Ideal.map (algebraMap ℤ (𝓞 E)) (Ideal.span {(p : ℤ)}) =
        Ideal.span {((p : ℕ) : 𝓞 E)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) Q.asIdeal
      (by simpa using hp.ne_zero)] at he
    refine (Ideal.ramificationIdx'_ne_one_iff ?_).2 ?_ he
    · rw [hmap]; exact (Ideal.span_singleton_le_iff_mem _).2 hQ
    · rw [hmap]; exact (Ideal.span_singleton_le_iff_mem _).2 h2
  · intro x
    have h1 := hφ x
    rw [Formalism.TwoAdicCyclotomicDecomposition.odd_card_under p Q.asIdeal] at h1
    exact h1
  · have h1 := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := E ≃ₐ[ℚ] E)
      (Ideal.span {(p : ℤ)}) Q.asIdeal
    rw [hin, one_mul, hstab, Nat.card_zpowers] at h1
    rw [h1, Ideal.pow_inertiaDeg p Q.asIdeal, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro g
    rw [← hstab]
    exact ⟨Formalism.FrobeniusOrbits.Decomp.mem_stab_of g Q.asIdeal,
      Formalism.FrobeniusOrbits.Decomp.smul_mem_iff_of_stab g Q.asIdeal⟩
  · intro Q' hQ'
    have := Q'.isPrime
    have := hover Q' hQ'
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) Q'.asIdeal
      Q.asIdeal (E ≃ₐ[ℚ] E)
    refine ⟨g, fun x => ?_⟩
    rw [← hg]
    exact Ideal.smul_mem_pointwise_smul_iff.symm
end GlobalTheory.UnramifiedFrobenius
