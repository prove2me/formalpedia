-- Prove2me | solution 1 for GlobalTheory.ConjCurve.exists_crv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:52:28.666209+00:00
-- url     : https://prove2.me/submissions/361144f8-ab38-4d0b-b856-53511385e209

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionaryStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Theorems.hex_8f.hex_f0.Thm_GlobalTheory_ConjCurve_exists_equiv_comaximal
import Theorems.hex_ce.hex_1b.Thm_GlobalTheory_ConjCurve_coprime_absNorm
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_ConjCurve_exists_ideal
import Theorems.hex_ec.hex_20.Thm_GlobalTheory_ConjCurve_discr_smul
import Theorems.hex_fe.hex_02.Thm_GlobalTheory_ConjCurve_embK_injective
import Theorems.hex_3f.hex_f6.Thm_GlobalTheory_ConjCurve_mem_lamOf
import Theorems.hex_a7.hex_e5.Thm_GlobalTheory_ConjCurve_exists_not_int
import Theorems.hex_6c.hex_d9.Thm_GlobalTheory_CurveLattice_mem_lamOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjCurve
namespace GlobalTheory.ConjCurve
theorem _root_.solution (D : D7) (Λ : AddSubgroup ℂ) (w₁ w₂ : ℂ)
    (hw : w₁ ≠ 0) (hΛ : ∀ z, z ∈ Λ ↔ ∃ m n : ℤ, m * w₁ + n * w₂ = z)
    (hst : ∀ r, ∀ z ∈ Λ, embK D r * z ∈ Λ) (hd : TaylorLogMetric.discr Λ = 1) (n : ℕ) (hn : 0 < n) :
    ∃ (cc' : Ideal (𝓞 D.host.K)) (δ' : ℂ), Crv D cc' δ' ∧ Nat.Coprime (Ideal.absNorm cc') n ∧
      Λ = lamOf D cc' δ' := by
  obtain ⟨s, hs⟩ := exists_not_int D
  obtain ⟨I, δ, hI, hδ, hmem⟩ := exists_ideal (embK D) Λ w₁ w₂ hw hΛ hst s hs
  have hN : 2 * D.host.d * n ≠ 0 := by
    have := D.host.hyp.2.1.pos
    positivity
  obtain ⟨a, a', B, ha, ha', hB, hsup, hEq⟩ := exists_equiv_comaximal I
    (Ideal.span {((2 * D.host.d * n : ℕ) : 𝓞 D.host.K)}) hI
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hN)
  have hco := coprime_absNorm B hB _ hsup
  have hfa : embK D a ≠ 0 := (map_ne_zero_iff _ (embK_injective D)).mpr ha
  have hfa' : embK D a' ≠ 0 := (map_ne_zero_iff _ (embK_injective D)).mpr ha'
  set δ' := δ * embK D a / embK D a' with hδ'
  have hδ0 : δ' ≠ 0 := div_ne_zero (mul_ne_zero hδ hfa) hfa'
  have hL : Λ = lamOf D B δ' := by
    ext z
    rw [hmem, mem_lamOf]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have : a' * c ∈ Ideal.span {a} * B := by
        rw [hEq]; exact Ideal.mem_span_singleton_mul.mpr ⟨c, hc, rfl⟩
      obtain ⟨b, hb, hab⟩ := Ideal.mem_span_singleton_mul.mp this
      refine ⟨b, hb, ?_⟩
      have := congrArg (embK D) hab
      rw [map_mul, map_mul] at this
      rw [hδ']
      field_simp
      linear_combination -this
    · rintro ⟨b, hb, rfl⟩
      have : a * b ∈ Ideal.span {a'} * I := by
        rw [← hEq]; exact Ideal.mem_span_singleton_mul.mpr ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac⟩ := Ideal.mem_span_singleton_mul.mp this
      refine ⟨c, hc, ?_⟩
      have := congrArg (embK D) hac
      rw [map_mul, map_mul] at this
      rw [hδ']
      field_simp
      linear_combination -this
  refine ⟨B, δ', ⟨⟨hB, Nat.Coprime.coprime_mul_right_right hco⟩, ?_⟩,
    Nat.Coprime.coprime_mul_left_right hco, hL⟩
  unfold IsDiscriminantTwelfthRootOfIdealLattice
  rw [discr_smul (lamOf D B 1) Λ δ' hδ0, hd, mul_one]
  intro z
  rw [hL, mem_lamOf, mem_lamOf]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by rw [one_mul]; exact mul_left_cancel₀ hδ0 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by rw [h, one_mul]⟩
end GlobalTheory.ConjCurve
