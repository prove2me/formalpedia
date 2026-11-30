-- Prove2me | solution 1 for QSPHamSim.Main.pauli_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T12:06:31.999029+00:00
-- url     : https://prove2.me/submissions/2c0b42d7-e2fb-468f-8318-618bf089b666

import Definitions.hex_b0.hex_5f.Def_QSPHamSim_Main_Setting

open QSPHamSim.Main
open Complex

open scoped Matrix.Norms.Elementwise ComplexConjugate

noncomputable section

private def rotationAlgebra : Subalgebra ℚ QubitMatrix where
  carrier := {M | M 1 1 = conj (M 0 0) ∧ M 1 0 = -conj (M 0 1)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change A 1 1 + B 1 1 = _ ∧ A 1 0 + B 1 0 = _
    simp [ha, ha', hb, hb']; ring
  mul_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change (A * B) 1 1 = conj ((A * B) 0 0) ∧
      (A * B) 1 0 = -conj ((A * B) 0 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, ha', hb, hb', map_add, map_mul,
      map_neg, conj_conj]
    constructor <;> ring
  algebraMap_mem' q := by
    change algebraMap ℚ QubitMatrix q 1 1 = conj (algebraMap ℚ QubitMatrix q 0 0) ∧
      algebraMap ℚ QubitMatrix q 1 0 = -conj (algebraMap ℚ QubitMatrix q 0 1)
    simp [Matrix.algebraMap_eq_diagonal]

private theorem rotation_mem (φ θ : ℝ) : R φ θ ∈ rotationAlgebra := by
  unfold R
  apply NormedSpace.exp_mem (R := ℚ)
  · change IsClosed {M : QubitMatrix | _ ∧ _}
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  · change
      ((-(I * ((θ / 2 : ℝ) : ℂ))) •
        (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) 1 1 =
      conj (((-(I * ((θ / 2 : ℝ) : ℂ))) •
        (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) 0 0) ∧ _
    simp [sigmaX, sigmaY, Matrix.smul_apply, Complex.real_smul,
      -Complex.ofReal_cos, -Complex.ofReal_sin, map_ofNat]

private theorem sequence_mem (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    qspSeq N φ θ ∈ rotationAlgebra := by
  unfold qspSeq
  apply rotationAlgebra.list_prod_mem
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨i, rfl⟩ := hM
  exact rotation_mem (φ i) θ

theorem solution (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    let M := qspSeq N φ θ
    M = (compA M : ℂ) • (1 : QubitMatrix) +
      (Complex.I * (compB M : ℂ)) • sigmaZ +
      (Complex.I * (compC M : ℂ)) • sigmaX +
      (Complex.I * (compD M : ℂ)) • sigmaY := by
  dsimp only
  generalize hM : qspSeq N φ θ = M
  have h := sequence_mem N φ θ
  rw [hM] at h
  change M 1 1 = conj (M 0 0) ∧ M 1 0 = -conj (M 0 1) at h
  obtain ⟨hd, ho⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compA, compB, compC, compD, sigmaX, sigmaY, sigmaZ, hd, ho,
      Complex.ext_iff, Complex.div_re, Complex.normSq_apply, Complex.mul_im, Complex.mul_re] <;>
    constructor <;> ring_nf <;> simp [Complex.ofReal_im]
