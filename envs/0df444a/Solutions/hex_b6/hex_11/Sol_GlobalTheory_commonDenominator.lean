-- Prove2me | solution 1 for GlobalTheory.commonDenominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:50:06.146488+00:00
-- url     : https://prove2.me/submissions/9b03b455-6b35-444a-aeed-86a6462f7eb6

import Mathlib
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomials
import Theorems.hex_27.hex_65.Thm_GlobalTheory_commonDenom_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (d m : ℕ) (t : Fin d → C) (θ : C)
      (x : Fin m → C), IsAlgebraic (IntermediateField.adjoin k (Set.range t)) θ →
      (∀ j, x j ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range t)) {θ}) →
      ∃ (Δ : MvPolynomial (Fin d) k) (Q : Fin m → Polynomial (MvPolynomial (Fin d) k)),
        MvPolynomial.aeval t Δ ≠ 0 ∧
        ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) =
          MvPolynomial.aeval t Δ * x j := by
  intro k C _ _ _ d m t θ x hθ hx
  classical
  set K0 := IntermediateField.adjoin k (Set.range t) with hK0
  have hp : ∀ j, ∃ p : K0[X], Polynomial.aeval θ p = x j := by
    intro j
    have h := hx j
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ,
      Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp⟩
  choose p hpx using hp
  let F : Finset C := Finset.univ.biUnion
    (fun j => (p j).support.image (fun i => (((p j).coeff i : K0) : C)))
  have hF : ∀ y ∈ F, y ∈ K0 := by
    intro y hy
    simp only [F, Finset.mem_biUnion, Finset.mem_image] at hy
    obtain ⟨j, -, i, -, rfl⟩ := hy
    exact ((p j).coeff i).2
  obtain ⟨Δ, hΔ, hΔF⟩ := commonDenom_finset t F hF
  have hQ : ∀ j, ∃ Q : Polynomial (MvPolynomial (Fin d) k),
      Q.map (MvPolynomial.aeval t).toRingHom =
        Polynomial.C (MvPolynomial.aeval t Δ) * (p j).map K0.val.toRingHom := by
    intro j
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hn : n ∈ (p j).support
    · obtain ⟨r, hr⟩ := hΔF _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨n, hn, rfl⟩⟩)
      exact ⟨r, by simpa using hr⟩
    · rw [Polynomial.notMem_support_iff.1 hn]
      exact ⟨0, by simp⟩
  choose Q hQ using hQ
  refine ⟨Δ, Q, hΔ, ?_⟩
  intro j
  rw [← Polynomial.eval_map, hQ j, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
    ← hpx j, Polynomial.aeval_def]
  rfl
end GlobalTheory
