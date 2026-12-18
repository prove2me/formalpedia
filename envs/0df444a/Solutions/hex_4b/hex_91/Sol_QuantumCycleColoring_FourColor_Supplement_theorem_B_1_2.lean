-- Prove2me | solution 2 for QuantumCycleColoring.FourColor.Supplement.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:46:31.716492+00:00
-- url     : https://prove2.me/submissions/252fe04f-57ea-4c11-b705-582b8b296511

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_cd.hex_60.Thm_QuantumCycleColoring_FourColor_lemma_4_2
import Theorems.hex_05.hex_13.Thm_QuantumCycleColoring_FourColor_Supplement_lemma_B_2
import Theorems.hex_d4.hex_dd.Thm_QuantumCycleColoring_FourColor_Supplement_lemma_B_3

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor.Supplement
open QuantumCycleColoring.FourColor Matrix

namespace QuantumCycleColoring.FourColor.Supplement.TB1

variable {d : Type} [Fintype d] [DecidableEq d]

lemma trace_self_mul (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) :
    (Λ * Λ).trace = ((frobNorm Λ ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0]
  conv_lhs => rw [show Λ * Λ = Λ * Λᴴ by rw [hΛh]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- The masses of a POVM sum to one. -/
lemma mass_sum {q : ℕ} (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) :
    ∑ i, mass Λ (P i) = 1 := by
  have hΛh : Λᴴ = Λ := hΛ.1
  simp only [mass]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP.2, Matrix.one_mul,
    Matrix.trace_kronecker, trace_self_mul Λ hΛh, hΛF]
  have hc : (conjM Λ * conjM Λ).trace = star (Λ * Λ).trace := by
    simp [conjM, Matrix.trace, Matrix.mul_apply, map_sum]
  rw [hc, trace_self_mul Λ hΛh, hΛF]
  simp

/-- Energies of PSD operators are nonnegative (Lemma 4.2). -/
lemma energy_nonneg (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef)
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) : 0 ≤ energy Λ P := by
  obtain ⟨hform, K, M, hdec⟩ := QuantumCycleColoring.FourColor.lemma_4_2 P hP Λ hΛ
  rw [hform K M hdec]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _

lemma povm_le_one {q : ℕ} (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P)
    (i : Fin q) : (1 - P i).PosSemidef := by
  have h : 1 - P i = ∑ k ∈ Finset.univ.erase i, P k := by
    rw [← hP.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hP.1 k)

/-- One outcome carries all the energy bound. -/
lemma energy_le_sum {q : ℕ} (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) (i : Fin q) :
    energy Λ (P i) ≤ ∑ k, energy Λ (P k) :=
  Finset.single_le_sum (fun k _ => energy_nonneg Λ hΛ (P k) (hP.1 k)) (Finset.mem_univ i)

/-- Lemma B.2 at mass `≥ 1/2` gives energy `≥ 1/8`. -/
lemma big_mass (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (hm : 1 / 2 ≤ mass Λ P) : 1 / 8 ≤ energy Λ P := by
  have h := QuantumCycleColoring.FourColor.Supplement.lemma_B_2 P hP hPI Λ hΛ hΛF (by linarith)
  nlinarith

end QuantumCycleColoring.FourColor.Supplement.TB1

open QuantumCycleColoring.FourColor.Supplement.TB1

/-- Theorem B.1, p.53 (Gur–Li, STOC 2027 #515). Fix `q ∈ {2, 3}`. For every POVM `{P_i}_{i∈[q]}`
on `ℂ^N ⊗ ℂ^N` and every PSD `Λ` with `‖Λ‖_F = 1`, `∑_{i=1}^q E_Λ(P_i) ≥ C_q`, where
`C_2 = 1/8` and `C_3 = 1/2916`. -/
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (∀ P : Fin 2 → Matrix (d × d) (d × d) ℂ, FuchsVdGraaf.IsPOVM P →
      (1 / 8 : ℝ) ≤ ∑ i, energy Λ (P i)) ∧
    (∀ P : Fin 3 → Matrix (d × d) (d × d) ℂ, FuchsVdGraaf.IsPOVM P →
      (1 / 2916 : ℝ) ≤ ∑ i, energy Λ (P i)) := by
  constructor
  · intro P hP
    have hs := mass_sum Λ hΛ hΛF P hP
    rw [Fin.sum_univ_two] at hs
    -- some outcome has mass at least 1/2
    obtain ⟨i, hi⟩ : ∃ i, 1 / 2 ≤ mass Λ (P i) := by
      by_contra h
      push_neg at h
      have h0 := h 0
      have h1 := h 1
      linarith
    exact (big_mass Λ hΛ hΛF (P i) (hP.1 i) (povm_le_one P hP i) hi).trans
      (energy_le_sum Λ hΛ P hP i)
  · intro P hP
    have hs := mass_sum Λ hΛ hΛF P hP
    rw [Fin.sum_univ_three] at hs
    obtain ⟨i, hi⟩ : ∃ i, 1 / 3 ≤ mass Λ (P i) := by
      by_contra h
      push_neg at h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      linarith
    refine le_trans ?_ (energy_le_sum Λ hΛ P hP i)
    by_cases hbig : 1 / 2 ≤ mass Λ (P i)
    · have := big_mass Λ hΛ hΛF (P i) (hP.1 i) (povm_le_one P hP i) hbig
      linarith
    · push_neg at hbig
      have h := QuantumCycleColoring.FourColor.Supplement.lemma_B_3 (P i) (hP.1 i)
        (povm_le_one P hP i) Λ hΛ hΛF hi hbig.le
      set m := mass Λ (P i)
      have h4 : (1 / 3 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hi 4
      have h5 : (1 / 3 : ℝ) ≤ 4 * m - 1 := by linarith
      have h6 : (1 / 3 : ℝ) ^ 2 ≤ (4 * m - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
      have h7 : (1 / 3 : ℝ) ^ 4 * (1 / 3) ^ 2 ≤ m ^ 4 * (4 * m - 1) ^ 2 :=
        mul_le_mul h4 h6 (by positivity) (by positivity)
      have h8 : (1 / 2916 : ℝ) = (1 / 3) ^ 4 * (1 / 3) ^ 2 / 4 := by norm_num
      rw [h8]
      linarith
