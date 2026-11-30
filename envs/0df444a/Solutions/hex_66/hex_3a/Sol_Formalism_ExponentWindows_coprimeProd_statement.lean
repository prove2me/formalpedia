-- Prove2me | solution 1 for Formalism.ExponentWindows.coprimeProd_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:30.838405+00:00
-- url     : https://prove2.me/submissions/a0a549c9-1acf-4b44-a2d1-46968017804e

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Theorems.hex_db.hex_86.Thm_Formalism_ExponentWindows_C_dvd_of_C_dvd_mul
import Theorems.hex_d3.hex_53.Thm_Formalism_ExponentWindows_map_ne_zero_of_unitDist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.ExponentWindows
open PowerSeries
section Helpers
variable {O : Type} [CommRing O] [IsDomain O]
end Helpers
private theorem mem_span_of_C_pow_mul_mem_span {O : Type} [CommRing O] [IsDomain O] (ϖ : O)
    [(Ideal.span {ϖ}).IsMaximal] (hϖ0 : ϖ ≠ 0) (q : PowerSeries O)
    (hq : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) q ≠ 0) :
    ∀ (N : ℕ) (z : PowerSeries O), C (ϖ ^ N) * z ∈ Ideal.span {q} → z ∈ Ideal.span {q} := by
  have hC : (C ϖ : PowerSeries O) ≠ 0 := fun h =>
    hϖ0 (by simpa using congrArg PowerSeries.constantCoeff h)
  intro N
  induction N with
  | zero =>
    intro z hz
    simpa using hz
  | succ N ih =>
    intro z hz
    apply ih
    rw [Ideal.mem_span_singleton] at hz ⊢
    obtain ⟨y, hy⟩ := hz
    have hdiv : C ϖ ∣ q * y := ⟨C (ϖ ^ N) * z, by rw [← hy, pow_succ, map_mul]; ring⟩
    obtain ⟨y', rfl⟩ := C_dvd_of_C_dvd_mul ϖ q y hq hdiv
    refine ⟨y', ?_⟩
    apply mul_left_cancel₀ hC
    rw [pow_succ, map_mul] at hy
    linear_combination hy
private theorem coprimeRat_symm' {O : Type} [CommRing O] {ϖ : O} {x y : PowerSeries O}
    (h : CoprimeRat ϖ x y) : CoprimeRat ϖ y x := by
  unfold CoprimeRat at h ⊢
  obtain ⟨N, A, A', hA⟩ := h
  exact ⟨N, A', A, by rw [← hA]; ring⟩
private theorem coprimeRat_mul_left' {O : Type} [CommRing O] {ϖ : O} {x x' y : PowerSeries O}
    (h1 : CoprimeRat ϖ x y) (h2 : CoprimeRat ϖ x' y) : CoprimeRat ϖ (x * x') y := by
  unfold CoprimeRat at h1 h2 ⊢
  obtain ⟨N, A, A', hA⟩ := h1
  obtain ⟨M, B, B', hB⟩ := h2
  refine ⟨N + M, A * B, A * x * B' + A' * (B * x' + B' * y), ?_⟩
  rw [pow_add, map_mul, ← hA, ← hB]
  ring
private theorem coprimeRat_pow_left' {O : Type} [CommRing O] {ϖ : O} {x y : PowerSeries O}
    (h : CoprimeRat ϖ x y) (a : ℕ) : CoprimeRat ϖ (x ^ a) y := by
  induction a with
  | zero =>
    unfold CoprimeRat
    exact ⟨0, 1, 0, by simp⟩
  | succ a ih =>
    rw [pow_succ]
    exact coprimeRat_mul_left' ih h
end Formalism.ExponentWindows
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
namespace Formalism.ExponentWindows
theorem _root_.solution : CoprimeProd := by
  intro O _ _ _ ϖ hϖ d d' p p' hp hp' hcop a b z hza hzb
  have := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have hc : CoprimeRat ϖ (p ^ a) (p' ^ b) :=
    coprimeRat_symm' (coprimeRat_pow_left' (coprimeRat_symm' (coprimeRat_pow_left' hcop a)) b)
  unfold CoprimeRat at hc
  obtain ⟨M, B, B', hB⟩ := hc
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hza
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hzb
  have hq : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) (p ^ a * p' ^ b) ≠ 0 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero a (map_ne_zero_of_unitDist ϖ d p hp))
      (pow_ne_zero b (map_ne_zero_of_unitDist ϖ d' p' hp'))
  refine mem_span_of_C_pow_mul_mem_span ϖ hϖ.ne_zero _ hq M z
    (Ideal.mem_span_singleton'.mpr ⟨B * t + B' * s, ?_⟩)
  rw [← hB]
  linear_combination (B * p ^ a) * ht + (B' * p' ^ b) * hs
end Formalism.ExponentWindows
