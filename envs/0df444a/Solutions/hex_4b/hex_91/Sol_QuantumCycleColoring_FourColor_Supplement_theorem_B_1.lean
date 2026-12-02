-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.Supplement.theorem_B_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:01:57.283579+00:00
-- url     : https://prove2.me/submissions/1b4220a3-c4b5-4482-a76b-090aa6a00d04
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_66.hex_4f.Thm_QuantumCycleColoring_FourColor_fact_4_8
import Theorems.hex_05.hex_13.Thm_QuantumCycleColoring_FourColor_Supplement_lemma_B_2
import Theorems.hex_d4.hex_dd.Thm_QuantumCycleColoring_FourColor_Supplement_lemma_B_3

section
open scoped Kronecker ComplexOrder

namespace QuantumCycleColoring.FourColor.Supplement.Dev.B1

open QuantumCycleColoring.FourColor Matrix

variable {d : Type} [Fintype d] [DecidableEq d]

theorem frob_sq_c {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    ((frobNorm X ^ 2 : ℝ) : ℂ) = Matrix.trace (X * Xᴴ) := by
  unfold frobNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem energy_zero (Λ : Matrix d d ℂ) : energy Λ 0 = 0 := by
  have hA : ptraceA (0 : Matrix (d × d) (d × d) ℂ) = 0 := by ext; simp [ptraceA]
  have hB : ptraceB (0 : Matrix (d × d) (d × d) ℂ) = 0 := by ext; simp [ptraceB]
  simp [energy, energyA, energyB, hA, hB]

theorem energy_nonneg {P : Matrix (d × d) (d × d) ℂ} (hP : P.PosSemidef) {Λ : Matrix d d ℂ}
    (hΛ : Λ.PosSemidef) : 0 ≤ energy Λ P := by
  have := fact_4_8 0 P Matrix.PosSemidef.zero hP Λ hΛ (by simpa using hP)
  rwa [energy_zero] at this

theorem mass_sum {q : ℕ} (Λ : Matrix d d ℂ) (P : Fin q → Matrix (d × d) (d × d) ℂ) :
    mass Λ (∑ i, P i) = ∑ i, mass Λ (P i) := by
  simp [mass, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem mass_one {Λ : Matrix d d ℂ} (hΛ : Λ.PosSemidef) (hF : frobNorm Λ = 1) :
    mass Λ 1 = 1 := by
  have hH : Λᴴ = Λ := hΛ.isHermitian.eq
  have h1 : Matrix.trace (Λ * Λ) = 1 := by
    have := frob_sq_c Λ
    rw [hF, hH] at this
    simpa using this.symm
  have h2 : Matrix.trace (conjM Λ * conjM Λ) = 1 := by
    have : conjM Λ * conjM Λ = (Λ * Λ).map star := by
      ext i j; simp [conjM, Matrix.mul_apply]
    rw [this]
    have : Matrix.trace ((Λ * Λ).map star) = star (Matrix.trace (Λ * Λ)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, star_sum]
    rw [this, h1]; simp
  simp [mass, Matrix.trace_kronecker, h1, h2]

end QuantumCycleColoring.FourColor.Supplement.Dev.B1

namespace QuantumCycleColoring.FourColor.Supplement

open QuantumCycleColoring.FourColor Matrix Dev.B1

theorem exists_big {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} (hq : 0 < q)
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) :
    ∃ j, 1 / (q : ℝ) ≤ mass Λ (P j) ∧ (P j).PosSemidef ∧ (1 - P j).PosSemidef := by
  have hsum : ∑ i, mass Λ (P i) = 1 := by
    rw [← mass_sum, hP.2, mass_one hΛ hΛF]
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Fin q => 1 / (q : ℝ))
    (g := fun i => mass Λ (P i)) Finset.univ_nonempty (by
      rw [hsum]; simp; exact le_of_eq (mul_inv_cancel₀ (by positivity)))
  refine ⟨j, hj, (hP.1 j), ?_⟩
  have : (1 : Matrix (d × d) (d × d) ℂ) - P j = ∑ i ∈ Finset.univ.erase j, P i := by
    rw [← hP.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; abel
  rw [this]
  exact Finset.sum_induction _ (fun M : Matrix (d × d) (d × d) ℂ => M.PosSemidef) (fun _ _ => Matrix.PosSemidef.add)
    Matrix.PosSemidef.zero (fun i _ => hP.1 i)

theorem chk_theorem_B_1 {d : Type} [Fintype d] [DecidableEq d]
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (∀ P : Fin 2 → Matrix (d × d) (d × d) ℂ, FuchsVdGraaf.IsPOVM P →
      (1 / 8 : ℝ) ≤ ∑ i, energy Λ (P i)) ∧
    (∀ P : Fin 3 → Matrix (d × d) (d × d) ℂ, FuchsVdGraaf.IsPOVM P →
      (1 / 2916 : ℝ) ≤ ∑ i, energy Λ (P i)) := by
  constructor
  · intro P hP
    obtain ⟨j, hm, hPj, hPI⟩ := exists_big (by norm_num) Λ hΛ hΛF P hP
    have hm' : (1 / 2 : ℝ) ≤ mass Λ (P j) := by simpa using hm
    have h2 := lemma_B_2 (P j) hPj hPI Λ hΛ hΛF (by linarith)
    have hle : energy Λ (P j) ≤ ∑ i, energy Λ (P i) :=
      Finset.single_le_sum (f := fun i => energy Λ (P i)) (fun i _ => energy_nonneg (hP.1 i) hΛ)
        (Finset.mem_univ j)
    nlinarith
  · intro P hP
    obtain ⟨j, hm, hPj, hPI⟩ := exists_big (by norm_num) Λ hΛ hΛF P hP
    have hm' : (1 / 3 : ℝ) ≤ mass Λ (P j) := by simpa using hm
    have hle : energy Λ (P j) ≤ ∑ i, energy Λ (P i) :=
      Finset.single_le_sum (f := fun i => energy Λ (P i)) (fun i _ => energy_nonneg (hP.1 i) hΛ)
        (Finset.mem_univ j)
    have : (1 / 2916 : ℝ) ≤ energy Λ (P j) := by
      rcases le_or_gt (mass Λ (P j)) (1 / 2) with h | h
      · have h3 := lemma_B_3 (P j) hPj hPI Λ hΛ hΛF hm' h
        set m := mass Λ (P j)
        have a1 : (1 / 81 : ℝ) ≤ m ^ 4 := by
          have : (1 / 3 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm' 4
          norm_num at this; linarith
        have a2 : (1 / 9 : ℝ) ≤ (4 * m - 1) ^ 2 := by
          have : (1 / 3 : ℝ) ^ 2 ≤ (4 * m - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
          norm_num at this; linarith
        have : (1 / 81 : ℝ) * (1 / 9) ≤ m ^ 4 * (4 * m - 1) ^ 2 :=
          mul_le_mul a1 a2 (by norm_num) (by positivity)
        linarith
      · have h2 := lemma_B_2 (P j) hPj hPI Λ hΛ hΛF (by linarith)
        nlinarith
    linarith

end QuantumCycleColoring.FourColor.Supplement
end

theorem solution : type_of% @QuantumCycleColoring.FourColor.Supplement.chk_theorem_B_1 := @QuantumCycleColoring.FourColor.Supplement.chk_theorem_B_1
