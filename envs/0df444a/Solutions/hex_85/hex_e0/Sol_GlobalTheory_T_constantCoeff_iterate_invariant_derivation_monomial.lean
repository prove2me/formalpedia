-- Prove2me | solution 1 for GlobalTheory.T.constantCoeff_iterate_invariant_derivation_monomial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:38:20.656191+00:00
-- url     : https://prove2.me/submissions/70953867-8627-4eb0-bbb1-38faf3894a13

import Mathlib
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomialStatement
import Theorems.hex_f2.hex_05.Thm_GlobalTheory_LawDer_MonoIter_constantCoeff_invDer_X
import Theorems.hex_16.hex_c3.Thm_GlobalTheory_LawDer_MonoIter_degree_tsub
import Theorems.hex_ac.hex_b9.Thm_GlobalTheory_LawDer_MonoIter_iterate_order
import Theorems.hex_7c.hex_db.Thm_GlobalTheory_T_invariantDerivationFormalGroupLaw_isLinear
import Theorems.hex_19.hex_ac.Thm_GlobalTheory_T_invariantDerivationFormalGroupLaw_leibniz
import Theorems.hex_33.hex_ac.Thm_P2M_GlobalTheory_LawDer_MonoIter_degree_add__8e7ef92b8b00
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LawDer.MonoIter
variable {R : Type} [CommRing R] {d : ℕ}
theorem invDer_monomial (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hc : ∀ i, constantCoeff (μ i) = 0)
    (hunit : op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = fun i => X i)
    (hswap : ∀ i, swap (μ i) = μ i) (u : Fin d → R) :
    ∀ (n : ℕ) (α : Fin d →₀ ℕ), α.degree = n → ∃ G : MvPowerSeries (Fin d) R,
      (∀ β : Fin d →₀ ℕ, β.degree < n → coeff β G = 0) ∧
      invDer μ u (monomial α 1) =
        ∑ j, ((α j : R) * u j) • monomial (α - Finsupp.single j 1) (1 : R) + G := by
  obtain ⟨hadd, hsmul, hC⟩ := GlobalTheory.T.invariantDerivationFormalGroupLaw_isLinear R d μ hc u
  intro n
  induction n with
  | zero =>
    intro α hα
    have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα
    subst this
    refine ⟨0, fun β hβ => by simp, ?_⟩
    rw [monomial_zero_eq_C_apply, hC]
    simp
  | succ n ih =>
    intro α hα
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra h
      push_neg at h
      have : α = 0 := Finsupp.ext h
      subst this
      simp at hα
    obtain ⟨α', hα'⟩ : ∃ α', α' = α - Finsupp.single i 1 := ⟨_, rfl⟩
    have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    have hsplit : α = α' + Finsupp.single i 1 := by rw [hα', tsub_add_cancel_of_le hle]
    have hdeg : α'.degree = n := by
      have := congrArg Finsupp.degree hsplit
      rw [degree_add', Finsupp.degree_single, hα] at this
      omega
    obtain ⟨G, hG, hD⟩ := ih α' hdeg
    set Ri := invDer μ u (X i) - C (u i) with hRi
    have hR : constantCoeff Ri = 0 := by
      simp [Ri, constantCoeff_invDer_X μ hc hunit hswap]
    have hmono : monomial α (1 : R) = monomial α' 1 * X i := by
      rw [X_def, monomial_mul_monomial, mul_one, ← hsplit]
    have hterm : ∀ j, ((α' j : R) * u j) • monomial (α' - Finsupp.single j 1) (1 : R) * X i +
        (if j = i then u i • monomial α' (1 : R) else 0) =
        ((α j : R) * u j) • monomial (α - Finsupp.single j 1) 1 := by
      intro j
      have hαj : α j = α' j + if j = i then 1 else 0 := by
        conv_lhs => rw [hsplit]
        rw [Finsupp.add_apply, Finsupp.single_apply]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      by_cases h0 : α' j = 0
      · by_cases hji : j = i
        · subst hji
          rw [← hα', hαj, h0]
          simp
        · simp [h0, hαj, hji]
      · have hle' : Finsupp.single j 1 ≤ α' :=
          Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
        have hm : monomial (α' - Finsupp.single j 1) (1 : R) * X i =
            monomial (α - Finsupp.single j 1) 1 := by
          have he : α' - Finsupp.single j 1 + Finsupp.single i 1 = α - Finsupp.single j 1 := by
            rw [hsplit]
            ext k
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            have := Nat.one_le_iff_ne_zero.2 h0
            by_cases hk : j = k
            · subst hk
              split_ifs <;> omega
            · split_ifs <;> omega
          rw [X_def, monomial_mul_monomial, mul_one, he]
        rw [smul_mul_assoc, hm, hαj]
        split_ifs with hji
        · subst hji
          rw [← hα']
          push_cast
          rw [add_mul, one_mul, add_smul]
        · simp
    refine ⟨G * X i + monomial α' 1 * Ri, ?_, ?_⟩
    · intro β hβ
      rw [map_add, X_def, coeff_mul_monomial, coeff_monomial_mul]
      have h1 : (if Finsupp.single i 1 ≤ β then coeff (β - Finsupp.single i 1) G * 1 else 0) = 0 := by
        split_ifs with h
        · have := degree_add' (β - Finsupp.single i 1) (Finsupp.single i 1)
          rw [tsub_add_cancel_of_le h, Finsupp.degree_single] at this
          rw [hG _ (by omega), zero_mul]
        · rfl
      have h2 : (if α' ≤ β then 1 * coeff (β - α') Ri else 0) = 0 := by
        split_ifs with h
        · have h3 : β - α' = 0 := by
            rw [← Finsupp.degree_eq_zero_iff, degree_tsub h]
            omega
          rw [h3, coeff_zero_eq_constantCoeff_apply, hR, mul_zero]
        · rfl
      rw [h1, h2, add_zero]
    · have hXi : invDer μ u (X i) = C (u i) + Ri := by rw [hRi]; ring
      rw [hmono, GlobalTheory.T.invariantDerivationFormalGroupLaw_leibniz R d μ hc hunit u, hD, hXi, ← Finset.sum_congr rfl (fun j _ => hterm j),
        Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
      rw [add_mul, Finset.sum_mul, smul_eq_C_mul (monomial α' (1 : R)) (u i)]
      ring
end GlobalTheory.LawDer.MonoIter
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LawDer.MonoIter
theorem constantCoeff_iterate_invDer_monomial : ∀ (R : Type) [CommRing R] (d : ℕ)
    (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) →
    op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = (fun i => X i) →
    (∀ i, swap (μ i) = μ i) → ∀ (u : Fin d → R) (α : Fin d →₀ ℕ),
    constantCoeff ((invDer μ u)^[α.degree] (monomial α (1 : R))) =
      (α.degree.factorial : R) * ∏ i, u i ^ α i := by
  intro R _ d μ hc hunit hswap u
  obtain ⟨hadd, hsmul, hC⟩ := GlobalTheory.T.invariantDerivationFormalGroupLaw_isLinear R d μ hc u
  let L : Module.End R (MvPowerSeries (Fin d) R) :=
    { toFun := invDer μ u, map_add' := hadd, map_smul' := hsmul }
  have hL : ∀ (k : ℕ) (F : MvPowerSeries (Fin d) R), (invDer μ u)^[k] F = (L ^ k) F :=
    fun k F => (Module.End.pow_apply L k F).symm
  suffices h : ∀ (n : ℕ) (α : Fin d →₀ ℕ), α.degree = n →
      constantCoeff ((invDer μ u)^[n] (monomial α (1 : R))) = (n.factorial : R) * ∏ i, u i ^ α i from
    fun α => h _ α rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα
    subst this
    simp [monomial_zero_eq_C_apply]
  | succ n ih =>
    intro α hα
    obtain ⟨G, hG, hD⟩ := invDer_monomial μ hc hunit hswap u (n + 1) α hα
    have hG0 : constantCoeff ((invDer μ u)^[n] G) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact iterate_order μ hc u n 1 G (fun β hβ => hG β (by omega)) 0 (by simp)
    have hterm : ∀ j, constantCoeff ((invDer μ u)^[n]
        (((α j : R) * u j) • monomial (α - Finsupp.single j 1) (1 : R))) =
        (α j : R) * ((n.factorial : R) * ∏ i, u i ^ α i) := by
      intro j
      rw [hL, map_smul, ← hL, smul_eq_C_mul, map_mul, constantCoeff_C]
      by_cases h0 : α j = 0
      · simp [h0]
      · have hle' : Finsupp.single j 1 ≤ α :=
          Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
        have hdeg : (α - Finsupp.single j 1).degree = n := by
          rw [degree_tsub hle', Finsupp.degree_single, hα]
          rfl
        rw [ih _ hdeg]
        have hp : ∏ i, u i ^ α i = u j * ∏ i, u i ^ (α - Finsupp.single j 1 : Fin d →₀ ℕ) i := by
          conv_lhs => rw [← tsub_add_cancel_of_le hle']
          simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
          rw [mul_comm]
          congr 1
          rw [Finset.prod_eq_single j]
          · simp
          · intro b _ hb
            simp [Finsupp.single_apply, Ne.symm hb]
          · simp
        rw [hp]
        ring
    rw [Function.iterate_succ_apply, hD, hL, map_add, map_sum, ← hL, map_add, map_sum]
    simp only [← hL]
    rw [hG0, add_zero, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul]
    have hs : (∑ j, (α j : R)) = ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum, hα]
    rw [hs, Nat.factorial_succ]
    push_cast
    ring
end GlobalTheory.LawDer.MonoIter
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = (fun i => X i) → (∀ i, swap (μ i) = μ i) → ∀ (u : Fin d → R) (α : Fin d →₀ ℕ), constantCoeff ((invDer μ u)^[α.degree] (monomial α (1 : R))) = (α.degree.factorial : R) * ∏ i, u i ^ α i := by
  first | exact @GlobalTheory.LawDer.MonoIter.constantCoeff_iterate_invDer_monomial | exact GlobalTheory.LawDer.MonoIter.constantCoeff_iterate_invDer_monomial | (intros; apply GlobalTheory.LawDer.MonoIter.constantCoeff_iterate_invDer_monomial <;> assumption)
