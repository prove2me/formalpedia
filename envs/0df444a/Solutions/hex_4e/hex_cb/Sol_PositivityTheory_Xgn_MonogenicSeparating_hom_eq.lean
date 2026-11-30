-- Prove2me | solution 1 for PositivityTheory.Xgn.MonogenicSeparating.hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:55.499112+00:00
-- url     : https://prove2.me/submissions/78de8f89-9c9d-4889-94f6-ba55cb5c90e5

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
namespace PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
private theorem ringHom_aeval_int_eq_eval_map_lemma {O B : Type} [CommRing O] [CommRing B] (φ : O →+* B)
    (a : O) (h : ℤ[X]) : φ (aeval a h) = (h.map (Int.castRingHom B)).eval (φ a) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
  congr 1
  exact RingHom.ext_int _ _
end PositivityTheory.Xgn.MonogenicSeparating
end

set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
namespace PositivityTheory.Xgn.MonogenicSeparating
theorem _root_.solution {O B : Type} [CommRing O] [CommRing B] (P : Ideal O) (π : O)
    (hsep : ∀ a : O, ∃ h : ℤ[X], aeval a h ∈ P ∧ aeval a (derivative h) ∉ P)
    (hπ : ∀ b ∈ P, ∃ t, t ∉ P ∧ π ∣ t * b)
    (φ ψ : O →+* B) (h0 : φ π = 0) (h1 : ∀ b ∈ P, ψ b = 0) (h2 : ∀ b, b ∉ P → IsUnit (ψ b))
    (h3 : ∀ a, IsNilpotent (φ a - ψ a)) (a : O) : φ a = ψ a := by
  have hunit : ∀ b, b ∉ P → IsUnit (φ b) := by
    intro b hb
    have := (h3 b).isUnit_add_left_of_commute (h2 b hb) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hP : ∀ b ∈ P, φ b = 0 := by
    intro b hb
    obtain ⟨t, ht, s, hs⟩ := hπ b hb
    have hts : φ t * φ b = 0 := by rw [← map_mul, hs, map_mul, h0, zero_mul]
    exact ((hunit t ht).mul_right_eq_zero).mp hts
  obtain ⟨h, hha, hhd⟩ := hsep a
  have e1 : (h.map (Int.castRingHom B)).eval (φ a) = 0 := by
    rw [← ringHom_aeval_int_eq_eval_map_lemma]
    exact hP _ hha
  have e2 : (h.map (Int.castRingHom B)).eval (ψ a) = 0 := by
    rw [← ringHom_aeval_int_eq_eval_map_lemma]
    exact h1 _ hha
  have hu : IsUnit ((derivative (h.map (Int.castRingHom B))).eval (ψ a)) := by
    rw [Polynomial.derivative_map, ← ringHom_aeval_int_eq_eval_map_lemma]
    exact h2 _ hhd
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  obtain ⟨w, hw⟩ := Polynomial.binomExpansion (h.map (Int.castRingHom B)) (ψ a) (φ a - ψ a)
  rw [add_sub_cancel, e1, e2, zero_add] at hw
  have hδ : φ a - ψ a = (φ a - ψ a) * (-(v * w) * (φ a - ψ a)) := by
    linear_combination (-v) * hw - (φ a - ψ a) * hv
  have key : ∀ k : ℕ, φ a - ψ a = (φ a - ψ a) * (-(v * w) * (φ a - ψ a)) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← ih]
      exact hδ
  obtain ⟨n, hn⟩ := h3 a
  have hkey := key n
  rw [mul_pow, hn, mul_zero, mul_zero] at hkey
  exact sub_eq_zero.mp hkey
end PositivityTheory.Xgn.MonogenicSeparating
