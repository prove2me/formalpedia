-- Prove2me | solution 1 for OptLindbladSim.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:52:52.395946+00:00
-- url     : https://prove2.me/submissions/910d224d-1434-46e9-9d92-f13480772aa9

import Definitions.hex_d9.hex_95.Def_OptLindbladSim_Amplification

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation
open scoped Matrix.Norms.L2Operator

namespace Lemma71Aux

lemma spectral_eq {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) :
    spectral A = ‖A‖ := by
  unfold spectral
  congr

lemma norm_one_le {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

lemma isometry_norm_le {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (X : Matrix a b ℂ) (h : Xᴴ * X = 1) : ‖X‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [h] at h1
  have h2 := norm_one_le (n := b)
  nlinarith [norm_nonneg X]

end Lemma71Aux

open Lemma71Aux in
theorem solution {Wk ι P : Type} [Fintype Wk] [Fintype ι] [Fintype P] [DecidableEq Wk]
    [DecidableEq ι] [DecidableEq P] (V : Op Wk) (ιin : Matrix Wk ι ℂ) (ιout : Matrix Wk P ℂ)
    (Wt : Matrix P ι ℂ) (hV : IsProjUnitaryEnc V ιin ιout 2 Wt) :
    ιoutᴴ * (Uamp V ιin ιout * ιin) = (3 / 2 : ℂ) • Wt - (1 / 2 : ℂ) • (Wt * (Wtᴴ * Wt)) ∧
    ∀ (W : Matrix P ι ℂ) (η : ℝ), IsIsometry W → spectral (Wt - W) ≤ η → η ≤ 1 / 8 →
      spectral (Uamp V ιin ιout * ιin - ιout * W) ≤ 5 * η := by
  obtain ⟨⟨hVV, hVV'⟩, hin, hout, henc⟩ := hV
  have hin' : ιinᴴ * ιin = 1 := hin
  have hout' : ιoutᴴ * ιout = 1 := hout
  have hA : ιoutᴴ * (V * ιin) = (1 / 2 : ℂ) • Wt := by
    rw [← Matrix.mul_assoc, henc]
    norm_num
  have hAH : ιinᴴ * (Vᴴ * ιout) = (1 / 2 : ℂ) • Wtᴴ := by
    have h := congrArg Matrix.conjTranspose hA
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul] at h
    rw [← Matrix.mul_assoc, h]
    norm_num
  have s1 : ((2 : ℂ) • (ιout * ιoutᴴ) - 1) * (V * ιin) = ιout * Wt - V * ιin := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hA, Matrix.mul_smul,
      smul_smul]
    norm_num
  have s2 : Vᴴ * (ιout * Wt - V * ιin) = Vᴴ * ιout * Wt - ιin := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have e1 : ιin * ιinᴴ * (Vᴴ * ιout * Wt) = (1 / 2 : ℂ) • (ιin * (Wtᴴ * Wt)) := by
    rw [show ιin * ιinᴴ * (Vᴴ * ιout * Wt) = ιin * ((ιinᴴ * (Vᴴ * ιout)) * Wt) by
      simp only [Matrix.mul_assoc]]
    rw [hAH, Matrix.smul_mul, Matrix.mul_smul]
  have e2 : ιin * ιinᴴ * ιin = ιin := by rw [Matrix.mul_assoc, hin', Matrix.mul_one]
  have s3 : ((2 : ℂ) • (ιin * ιinᴴ) - 1) * (Vᴴ * ιout * Wt - ιin) =
      ιin * (Wtᴴ * Wt) - ιin - Vᴴ * ιout * Wt := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, e1, e2]
    module
  have s4 : V * (ιin * (Wtᴴ * Wt) - ιin - Vᴴ * ιout * Wt) =
      V * ιin * (Wtᴴ * Wt) - V * ιin - ιout * Wt := by
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ,
      ← Matrix.mul_assoc V Vᴴ, hVV', Matrix.one_mul]
  have key : Uamp V ιin ιout * ιin = V * ιin - V * ιin * (Wtᴴ * Wt) + ιout * Wt := by
    unfold Uamp
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [s1, s2, s3, s4]
    simp only [Matrix.mul_assoc]
    abel
  refine ⟨?_, ?_⟩
  · rw [key, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc ιoutᴴ (V * ιin) (Wtᴴ * Wt), hA,
      ← Matrix.mul_assoc ιoutᴴ ιout Wt, hout', Matrix.one_mul, Matrix.smul_mul]
    module
  · intro W η hW hE hη
    rw [spectral_eq] at hE ⊢
    have hWW : Wᴴ * W = 1 := hW
    set E := Wt - W with hEdef
    have hWt : Wt = W + E := by rw [hEdef]; abel
    have hdiff : Uamp V ιin ιout * ιin - ιout * W = (V * ιin) * (1 - Wtᴴ * Wt) + ιout * E := by
      rw [key, Matrix.mul_sub, Matrix.mul_one, hEdef, Matrix.mul_sub]
      abel
    have hgram : 1 - Wtᴴ * Wt = -(Wᴴ * E + Eᴴ * W + Eᴴ * E) := by
      rw [hWt, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hWW]
      abel
    have hη0 : 0 ≤ η := le_trans (norm_nonneg E) hE
    have hVin : (V * ιin)ᴴ * (V * ιin) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV,
        Matrix.one_mul, hin']
    have nVin : ‖V * ιin‖ ≤ 1 := isometry_norm_le _ hVin
    have nout : ‖ιout‖ ≤ 1 := isometry_norm_le _ hout'
    have nW : ‖W‖ ≤ 1 := isometry_norm_le _ hWW
    have nWH : ‖Wᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact nW
    have nEH : ‖Eᴴ‖ = ‖E‖ := Matrix.l2_opNorm_conjTranspose E
    have ngram : ‖1 - Wtᴴ * Wt‖ ≤ 2 * η + η ^ 2 := by
      rw [hgram, norm_neg]
      have t1 : ‖Wᴴ * E‖ ≤ ‖Wᴴ‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      have t2 : ‖Eᴴ * W‖ ≤ ‖Eᴴ‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
      have t3 : ‖Eᴴ * E‖ ≤ ‖Eᴴ‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      have tri : ‖Wᴴ * E + Eᴴ * W + Eᴴ * E‖ ≤ ‖Wᴴ * E‖ + ‖Eᴴ * W‖ + ‖Eᴴ * E‖ :=
        le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
      rw [nEH] at t2 t3
      have hE0 : 0 ≤ ‖E‖ := norm_nonneg _
      have hW0 : 0 ≤ ‖W‖ := norm_nonneg _
      have hWH0 : 0 ≤ ‖Wᴴ‖ := norm_nonneg _
      nlinarith [mul_le_mul nWH hE (norm_nonneg _) zero_le_one,
        mul_le_mul hE nW hW0 hη0, mul_le_mul hE hE hE0 hη0]
    rw [hdiff]
    have b1 : ‖(V * ιin) * (1 - Wtᴴ * Wt)‖ ≤ ‖V * ιin‖ * ‖1 - Wtᴴ * Wt‖ :=
      Matrix.l2_opNorm_mul _ _
    have b2 : ‖ιout * E‖ ≤ ‖ιout‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
    have b3 := norm_add_le ((V * ιin) * (1 - Wtᴴ * Wt)) (ιout * E)
    have g0 : 0 ≤ ‖1 - Wtᴴ * Wt‖ := norm_nonneg _
    have e0 : 0 ≤ ‖E‖ := norm_nonneg _
    nlinarith [mul_le_mul nVin ngram g0 zero_le_one, mul_le_mul nout hE e0 zero_le_one]
