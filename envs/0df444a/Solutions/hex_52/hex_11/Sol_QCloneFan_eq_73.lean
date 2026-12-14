-- Prove2me | solution 1 for QCloneFan.eq_73
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:03.696967+00:00
-- url     : https://prove2.me/submissions/17a56353-b3d2-4f1a-a200-32d48c6a60be

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

open QCloneFan Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

private theorem firstReduction (a b : ℝ) (hab : a ^ 2 + a * b + b ^ 2 = 1)
    (ψ : Fin 2 → ℂ) :
    let v := asymOut a b ψ
    let F : ℝ := 1 - b ^ 2 / 2
    QAlgorithms.traceRight (QAlgorithms.traceRight (ketbra v v)) =
      (F : ℂ) • ketbra ψ ψ + ((1 - F : ℝ) : ℂ) • ketbra (perpQubit ψ) (perpQubit ψ) := by
  let c := (Real.sqrt 2 : ℂ)⁻¹
  have hc : c ^ 2 = 1 / 2 := by
    rw [show c = (Real.sqrt 2 : ℂ)⁻¹ from rfl, inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hconj : conj c = c := by simp [c]
  have hbell (i j : Fin 2) : bell 2 0 0 (i, j) = if j = i then c else 0 := by
    simp [bell, c]
  have hF : 1 - b ^ 2 / 2 = a ^ 2 + a * b + b ^ 2 / 2 := by linarith
  dsimp only
  rw [show 1 - (1 - b ^ 2 / 2) = b ^ 2 / 2 by ring, hF]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [QAlgorithms.traceRight, ketbra, Fin.sum_univ_two, asymOut, hbell, hconj,
      perpQubit] <;>
    ring_nf <;> rw [hc] <;> ring

private theorem unitFromReduction (v : (Fin 2 × Fin 2) × Fin 2 → ℂ)
    (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) (F : ℝ)
    (h : QAlgorithms.traceRight (QAlgorithms.traceRight (ketbra v v)) =
      (F : ℂ) • ketbra ψ ψ + ((1 - F : ℝ) : ℂ) • ketbra (perpQubit ψ) (perpQubit ψ)) :
    IsUnitVec v := by
  unfold IsUnitVec at *
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Complex.ofReal_pow, ← Complex.mul_conj']
  change (∑ i, QAlgorithms.traceRight (QAlgorithms.traceRight (ketbra v v)) i i) = 1
  rw [h]
  have hn := congrArg Complex.ofReal hψ
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
    ← Complex.mul_conj', Fin.sum_univ_two] at hn
  simp [ketbra, perpQubit, Fin.sum_univ_two]
  linear_combination hn

theorem solution (a b : ℝ) (hab : a ^ 2 + a * b + b ^ 2 = 1) (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) :
    let v := asymOut a b ψ
    let FA : ℝ := 1 - b ^ 2 / 2
    let FB : ℝ := 1 - a ^ 2 / 2
    IsUnitVec v ∧
    QAlgorithms.traceRight (QAlgorithms.traceRight (ketbra v v)) =
      (FA : ℂ) • ketbra ψ ψ + ((1 - FA : ℝ) : ℂ) • ketbra (perpQubit ψ) (perpQubit ψ) ∧
    QAlgorithms.traceLeft (QAlgorithms.traceRight (ketbra v v)) =
      (FB : ℂ) • ketbra ψ ψ + ((1 - FB : ℝ) : ℂ) • ketbra (perpQubit ψ) (perpQubit ψ) ∧
    Real.sqrt ((1 - FA) * (1 - FB)) ≥ FA + FB - 3 / 2 := by
  intro v FA FB
  have hA := firstReduction a b hab ψ
  refine ⟨unitFromReduction v ψ hψ FA hA, hA, ?_, ?_⟩
  · have hswap (i j r : Fin 2) : v ((i, j), r) = asymOut b a ψ ((j, i), r) := by
      exact add_comm _ _
    refine Eq.trans ?_ (firstReduction b a (by linarith) ψ)
    ext i j
    simp only [QAlgorithms.traceLeft, QAlgorithms.traceRight, ketbra, Matrix.of_apply, hswap]
  · have hs : (1 - FA) * (1 - FB) = (a * b / 2) ^ 2 := by unfold FA FB; ring
    rw [hs, Real.sqrt_sq_eq_abs]
    unfold FA FB
    linarith [le_abs_self (a * b / 2)]
