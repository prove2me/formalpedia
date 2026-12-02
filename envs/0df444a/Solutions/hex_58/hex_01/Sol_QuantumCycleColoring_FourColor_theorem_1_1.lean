-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:48:57.575203+00:00
-- url     : https://prove2.me/submissions/1892e195-00f6-47b3-973c-57a660c1307c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f3.hex_38.Def_QuantumCycleColoring_FourColor_CycleAlgorithm
import Theorems.hex_c3.hex_f4.Thm_QuantumCycleColoring_FourColor_theorem_6_5
import Theorems.hex_7b.hex_d0.Thm_QuantumCycleColoring_FourColor_normal_form_eq_26
import Theorems.hex_a2.hex_46.Thm_QuantumCycleColoring_FourColor_collision_eq_energy

section
open scoped Kronecker ComplexOrder

namespace QuantumCycleColoring.FourColor

theorem chk_theorem_1_1 : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ρ : Matrix (a × b) (a × b) ℂ), IsDensityMatrix ρ →
      ∀ (P : Fin 4 → Matrix (b × a) (b × a) ℂ), FuchsVdGraaf.IsPOVM P →
      ∀ i : ZMod n, C ≤ collisionProb n ρ P i := by
  obtain ⟨c, hc, h⟩ := (theorem_6_5).1
  refine ⟨c, hc, ?_⟩
  intro n _ hn a b _ _ _ _ ρ hρ P hP i
  obtain ⟨N, Λ, P', hΛ, hF, hP', heq⟩ := normal_form_eq_26 4 (by norm_num) a b ρ hρ P hP
  have step : collisionProb n ρ P i
      = ∑ k : Fin 4, energy Λ (P' k) := by
    unfold collisionProb
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : ZMod n → Fin 4 => x i = x (i + 1)), outputProb n ρ P x
        = ∑ x ∈ Finset.univ.filter (fun x : ZMod n → Fin 4 => x i = x (i + 1)),
            outputProb n (vecConjState Λ) P' x :=
      Finset.sum_congr rfl (fun x _ => heq n hn x)
    rw [h1, ← Finset.sum_fiberwise (Finset.univ.filter (fun x : ZMod n → Fin 4 => x i = x (i + 1)))
      (fun x => x i)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← collision_eq_energy 4 (by norm_num) Λ hΛ hF P' hP' n hn i k]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  rw [step]
  exact h (Fin N) P' hP' Λ hΛ hF

end QuantumCycleColoring.FourColor
end

theorem solution : type_of% @QuantumCycleColoring.FourColor.chk_theorem_1_1 := @QuantumCycleColoring.FourColor.chk_theorem_1_1
