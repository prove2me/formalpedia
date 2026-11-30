-- Prove2me | solution 1 for GlobalTheory.IdemCompare.differentClaim_iff_vp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:19.61292+00:00
-- url     : https://prove2.me/submissions/adfb0d4f-4e77-491d-9275-14a2c4dfa95d

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_57.hex_47.Thm_GlobalTheory_IdemCompare_trDual_ratBasis
import Theorems.hex_a7.hex_0b.Thm_GlobalTheory_IdemCompare_mul_idem_mem_iff
import Theorems.hex_dd.hex_86.Thm_GlobalTheory_IdemCompare_different_iff
import Theorems.hex_2d.hex_f4.Thm_GlobalTheory_IdemCompare_integer_mem
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_IdemCompare_val_pow_le
import Theorems.hex_56.hex_18.Thm_GlobalTheory_IdemCompare_val_eq_one
import Theorems.hex_93.hex_c9.Thm_GlobalTheory_IdemCompare_exists_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) :
    DifferentClaim b τ ↔ DifferentClaim_vp b τ := by
  classical
  have hD : differentIdeal ℤ (𝓞 E) ≠ ⊥ := differentIdeal_ne_bot
  rw [← different_iff, trDual_ratBasis]
  constructor
  · intro h p hp O hO w hw c hc
    rw [mul_idem_mem_iff]
    intro i
    have := w.isMaximal
    have hp0 : Ideal.span {(p : 𝓞 E)} ≠ ⊥ := by simpa using hp.ne_zero
    obtain ⟨J, hJ, hJ'⟩ := Ideal.eq_prime_pow_mul_coprime hD w.asIdeal
    obtain ⟨K, hK, hK'⟩ := Ideal.eq_prime_pow_mul_coprime hp0 w.asIdeal
    change _ = w.asIdeal ^ differentExp_vw w * J at hJ'
    change _ = w.asIdeal ^ ramExp p w * K at hK'
    have hpw : (p : 𝓞 E) ∈ w.asIdeal := (hw _).2 (by simpa using hO)
    have he : ramExp p w ≠ 0 := by
      intro h0
      obtain ⟨s, hs, hs'⟩ := exists_not_mem hK
      rw [h0, pow_zero, one_mul] at hK'
      rw [← hK'] at hs
      exact hs' ((Ideal.span_singleton_le_iff_mem _).2 hpw hs)
    obtain ⟨s, hs, hs'⟩ := exists_not_mem hJ
    have h1 : ∀ x ∈ w.asIdeal ^ differentExp_vw w,
        O.valuation (τ (x : E)) * O.valuation (τ (dualBasis b i)) ≤ 1 := by
      intro x hx
      have := (O.valuation_le_one_iff _).2
        (integer_mem O τ (h (x * s) (by rw [hJ']; exact Ideal.mul_mem_mul hx hs) i))
      simpa only [map_mul, val_eq_one hw hs', mul_one] using this
    have hpe : (p : 𝓞 E) ∈ w.asIdeal ^ ramExp p w :=
      Ideal.mul_le_left (by rw [← hK']; exact Ideal.mem_span_singleton_self _)
    have h2 := val_pow_le O τ _ _ h1 (ramExp p w) ((p : 𝓞 E) ^ differentExp_vw w) (by
      rw [← pow_mul, mul_comm, pow_mul]; exact Ideal.pow_mem_pow hpe _)
    simp only [map_pow, map_natCast] at h2
    have h3 : (O.valuation (c * τ (dualBasis b i))) ^ ramExp p w ≤ 1 := by
      rw [map_mul, mul_pow]
      exact (mul_le_mul_left hc _).trans h2
    exact (O.valuation_le_one_iff _).1 ((pow_le_one_iff he).1 h3)
  · intro h δ hδ i
    by_contra hx
    have hx' : τ ((δ : E) * dualBasis b i) ∉ (integralClosure ℤ C).toSubring := fun hh =>
      hx ((isIntegral_algHom_iff τ.toIntAlgHom τ.injective).1 hh)
    have : IsIntegrallyClosedIn (integralClosure ℤ C).toSubring C :=
      Subring.isIntegrallyClosedIn_iff.mpr fun x hx =>
        isIntegral_trans (R := ℤ) (A := integralClosure ℤ C) x hx
    obtain ⟨O, -, hO⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
    obtain ⟨p, hp, hpO⟩ : ∃ p : ℕ, p.Prime ∧ O.valuation (p : C) < 1 := by
      by_contra hh
      push Not at hh
      have hn : ∀ n : ℕ, n ≠ 0 → O.valuation (n : C) = 1 := by
        intro n
        induction n using induction_on_primes with
        | zero => simp
        | one => simp
        | prime_mul p a hp ih =>
          intro h0
          rw [Nat.cast_mul, map_mul, ih (right_ne_zero_of_mul h0), mul_one]
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O p)) (hh p hp)
      obtain ⟨k, hk, hki⟩ := exists_integral_multiples ℤ ℚ ({(δ : E) * dualBasis b i} : Finset E)
      have h1 := (O.valuation_le_one_iff _).2
        (integer_mem O τ (hki _ (Finset.mem_singleton_self _)))
      have h2 : O.valuation (k : C) = 1 := by
        have := hn k.natAbs (by simpa using hk)
        rcases Int.natAbs_eq k with h3 | h3
        · rw [h3]; simpa using this
        · rw [h3]; simpa using this
      rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, h2, one_mul] at h1
      exact hO ((O.valuation_le_one_iff _).1 h1)
    let φ : 𝓞 E →+* O := (τ.comp (algebraMap (𝓞 E) E)).codRestrict O
      fun a => integer_mem O τ a.isIntegral_coe
    have hφ : ∀ a : 𝓞 E, a ∈ (IsLocalRing.maximalIdeal O).comap φ ↔
        O.valuation (τ (a : E)) < 1 := fun a => by
      rw [Ideal.mem_comap, O.valuation_lt_one_iff]; rfl
    have hpw : (p : 𝓞 E) ∈ (IsLocalRing.maximalIdeal O).comap φ := (hφ _).2 (by simpa using hpO)
    let w : HeightOneSpectrum (𝓞 E) := ⟨(IsLocalRing.maximalIdeal O).comap φ, inferInstance,
      fun h0 => hp.ne_zero (by rw [h0] at hpw; simpa using hpw)⟩
    have hw : Induces O τ w := hφ
    have := w.isMaximal
    have hp0 : Ideal.span {(p : 𝓞 E)} ≠ ⊥ := by simpa using hp.ne_zero
    obtain ⟨J, hJ, hJ'⟩ := Ideal.eq_prime_pow_mul_coprime hD w.asIdeal
    obtain ⟨K, hK, hK'⟩ := Ideal.eq_prime_pow_mul_coprime hp0 w.asIdeal
    change _ = w.asIdeal ^ differentExp_vw w * J at hJ'
    change _ = w.asIdeal ^ ramExp p w * K at hK'
    obtain ⟨s, hs, hs'⟩ := exists_not_mem hK
    have hδw : δ ∈ w.asIdeal ^ differentExp_vw w := Ideal.mul_le_left (by rwa [← hJ'])
    have hmem : δ ^ ramExp p w * s ^ differentExp_vw w ∈
        Ideal.span {(p : 𝓞 E) ^ differentExp_vw w} := by
      rw [← Ideal.span_singleton_pow, hK', mul_pow, ← pow_mul, mul_comm (ramExp p w), pow_mul]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hδw _) (Ideal.pow_mem_pow hs _)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
    have hv : ValGeDifferent_vp O p w (τ (δ : E)) := by
      have h1 := congrArg (fun a : 𝓞 E => O.valuation (τ (a : E))) ht
      simp only [map_mul, map_pow, map_natCast, val_eq_one hw hs', one_pow, mul_one] at h1
      unfold ValGeDifferent_vp
      rw [← h1]
      exact mul_le_of_le_one_left'
        ((O.valuation_le_one_iff _).2 (integer_mem O τ t.isIntegral_coe))
    have := (mul_idem_mem_iff b τ _ _).1 (h p hp O hpO w hw _ hv) i
    exact hO (by rw [map_mul]; exact this)
end GlobalTheory.IdemCompare
