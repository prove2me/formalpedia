-- Prove2me | solution 2 for QuantumCycleColoring.FourColor.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:55:48.102508+00:00
-- url     : https://prove2.me/submissions/80e4baa9-a1e5-4f3a-8eed-36745796b227
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f3.hex_38.Def_QuantumCycleColoring_FourColor_CycleAlgorithm
import Theorems.hex_a2.hex_46.Thm_QuantumCycleColoring_FourColor_collision_eq_energy
import Theorems.hex_7b.hex_d0.Thm_QuantumCycleColoring_FourColor_normal_form_eq_26
import Theorems.hex_c3.hex_f4.Thm_QuantumCycleColoring_FourColor_theorem_6_5

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor
open Matrix Filter Topology

namespace QuantumCycleColoring.FourColor.T11

/-- The collision probability on an edge of a normal-form algorithm is its total energy. -/
lemma collision_sum {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    [NeZero n] (hn : 3 ≤ n) (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) (ℓ : ZMod n) :
    collisionProb n (vecConjState Λ) P ℓ = ∑ i, energy Λ (P i) := by
  unfold collisionProb
  rw [← Finset.sum_fiberwise _ (fun c : ZMod n → Fin q => c ℓ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← QuantumCycleColoring.FourColor.collision_eq_energy q hq Λ hΛ hΛF P hP n hn ℓ i,
    Finset.filter_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h2 ▸ h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h2.symm, h1⟩

end QuantumCycleColoring.FourColor.T11

open QuantumCycleColoring.FourColor.T11

/-- Theorem 1.1, p.4 (Gur–Li, STOC 2027 #515). There is a universal constant `C > 0` such
that for every directed `n`-cycle (`n ≥ 3`) and every one-way one-round anonymous quantum
algorithm assigning each node a colour in `[4]` (every node prepares the same state `ρ` on a kept
register `A` and a message register `B`, sends `B` to its successor, and measures the same
4-outcome POVM `P` on the received `B` and its own `A`), `Pr[c_i = c_{i+1}] ≥ C` for every edge
`i ∈ ℤ_n`. -/
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ρ : Matrix (a × b) (a × b) ℂ), IsDensityMatrix ρ →
      ∀ (P : Fin 4 → Matrix (b × a) (b × a) ℂ), FuchsVdGraaf.IsPOVM P →
      ∀ i : ZMod n, C ≤ collisionProb n ρ P i := by 
  obtain ⟨C, hC, hbound⟩ := QuantumCycleColoring.FourColor.theorem_6_5.1
  refine ⟨C, hC, fun n _ hn a b _ _ _ _ ρ hρ P hP i => ?_⟩
  obtain ⟨N, Λ, P', hΛ, hΛF, hP', hlaw⟩ :=
    QuantumCycleColoring.FourColor.normal_form_eq_26 4 (by norm_num) a b ρ hρ P hP
  have h1 : collisionProb n ρ P i = collisionProb n (vecConjState Λ) P' i := by
    unfold collisionProb
    exact Finset.sum_congr rfl fun c _ => hlaw n hn c
  rw [h1, collision_sum (by norm_num) n hn Λ hΛ hΛF P' hP' i]
  exact hbound (Fin N) P' hP' Λ hΛ hΛF
