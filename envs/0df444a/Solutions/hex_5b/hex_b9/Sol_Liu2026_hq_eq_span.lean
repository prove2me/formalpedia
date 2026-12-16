-- Prove2me | solution 1 for Liu2026.hq_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:36:30.339743+00:00
-- url     : https://prove2.me/submissions/b0ab35f8-4777-4c7a-8745-9754358fa663

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem smul2 (r a b c d : ℂ) :
    r • (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![r * a, r * b; r * c, r * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem add2 (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) + !![e, f; g, h] =
      !![a + e, b + f; c + g, d + h] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem eq2 {a b c d e f g h : ℂ} (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![e, f; g, h] := by
  subst h1 h2 h3 h4; rfl

theorem U4_0 : U4 0 = !![1, 0; 0, 1] := by simp [U4, Matrix.one_fin_two]
theorem U4_1 : U4 1 = !![0, Complex.I; Complex.I, 0] := by
  simp [U4, σ1]
theorem U4_2 : U4 2 = !![0, 1; -1, 0] := by
  simp [U4, σ2]
theorem U4_3 : U4 3 = !![Complex.I, 0; 0, -Complex.I] := by
  simp [U4, σ3]


theorem hq_eq_span_arch :
    Hq = {h | ∃ c : Fin 4 → ℝ, h = ∑ i, (c i : ℂ) • U4 i} := by
  ext h
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_four, U4_0, U4_1, U4_2, U4_3, smul2, add2]
  constructor
  · rintro ⟨α, β, rfl⟩
    refine ⟨![α.re, β.im, β.re, α.im], ?_⟩
    apply eq2 <;> apply Complex.ext <;> simp
  · rintro ⟨c, rfl⟩
    refine ⟨(c 0 : ℂ) + (c 3 : ℂ) * Complex.I, (c 2 : ℂ) + (c 1 : ℂ) * Complex.I, ?_⟩
    apply eq2 <;> apply Complex.ext <;> simp

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution :
    Hq = {h | ∃ c : Fin 4 → ℝ, h = ∑ i, (c i : ℂ) • U4 i} := by
  apply Liu2026.hq_eq_span_arch <;> assumption
