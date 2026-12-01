-- Prove2me | solution 1 for CopylessCRA.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:28:51.998529+00:00
-- url     : https://prove2.me/submissions/b6e0d9e5-5afd-46b1-b056-d05ff19a6ef2

import Mathlib
import Definitions.hex_8d.hex_b5.Def_CopylessCRA_IsRep
import Definitions.hex_35.hex_32.Def_CopylessCRA_IsSplitTorusQ

open CopylessCRA Matrix
set_option autoImplicit false

private theorem nexp_eq_exp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ}
    (h : IsNilpotent A) : nexp A = IsNilpotent.exp A := by
  have hc := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have he := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hc)
  have hA := Matrix.aeval_self_charpoly A
  rw [he] at hA
  have hp : A ^ d = 0 := by simpa using hA
  simpa [nexp] using (IsNilpotent.exp_eq_sum hp).symm

private theorem nexp_conj {d : ℕ} (t : (Matrix (Fin d) (Fin d) ℚ)ˣ)
    (A : Matrix (Fin d) (Fin d) ℚ) :
    nexp ((↑t⁻¹ : Matrix (Fin d) (Fin d) ℚ) * A * (↑t : Matrix (Fin d) (Fin d) ℚ)) =
      (↑t⁻¹ : Matrix (Fin d) (Fin d) ℚ) * nexp A * (↑t : Matrix (Fin d) (Fin d) ℚ) := by
  unfold nexp
  simp_rw [Finset.mul_sum, Finset.sum_mul, Units.conj_pow', mul_smul_comm, smul_mul_assoc]

private theorem telescope {α : Type*} {d : ℕ} (M : α → Matrix (Fin d) (Fin d) ℚ)
    {F : Type*} [Group F]
    (φ : FreeMonoid α →* F) (R : F → Matrix (Fin d) (Fin d) ℚ)
    (hR : ∀ g, IsUnit (R g)) (w : List α) (g : F) :
    (List.ofFn fun i : Fin w.length =>
      R (g * φ (FreeMonoid.ofList (w.take i))) * M (w.get i) *
        (R ((g * φ (FreeMonoid.ofList (w.take i))) * φ (FreeMonoid.of (w.get i))))⁻¹).prod *
      R (g * φ (FreeMonoid.ofList w)) = R g * wordMat M w := by
  induction w generalizing g with
  | nil => simp [FreeMonoid.ofList_nil, wordMat]
  | cons a w ih =>
    let f := φ (FreeMonoid.of a)
    let C := R g * M a * (R (g * f))⁻¹
    have hmul : C * R (g * f) = R g * M a := by
      dsimp [C]
      rw [mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hR (g * f))), mul_one]
    rw [List.ofFn_succ]
    change (R (g * φ (FreeMonoid.ofList [])) * M a *
        (R ((g * φ (FreeMonoid.ofList [])) * f))⁻¹ *
      (List.ofFn fun i : Fin w.length =>
        R (g * φ (FreeMonoid.ofList (a :: w.take i))) * M (w.get i) *
        (R ((g * φ (FreeMonoid.ofList (a :: w.take i))) * φ (FreeMonoid.of (w.get i))))⁻¹).prod) *
        R (g * φ (FreeMonoid.ofList (a :: w))) = R g * wordMat M (a :: w)
    simp only [FreeMonoid.ofList_nil, map_one, mul_one, FreeMonoid.ofList_cons, map_mul, ← mul_assoc]
    change C * _ * R (g * f * φ (FreeMonoid.ofList w)) = R g * wordMat M (a :: w)
    rw [mul_assoc C, ih (g * f), ← mul_assoc, hmul]
    simp only [wordMat, List.map_cons, List.prod_cons, mul_assoc]


theorem solution {α : Type*} {d : ℕ} (M : α → Matrix (Fin d) (Fin d) ℚ) (hM : ∀ a, IsUnit (M a))
    {F : Type*} [Group F] (φ : FreeMonoid α →* F) (rw : F → List α) (hr1 : rw 1 = []) :
    (∀ w : List α, wordMat M w =
      (List.ofFn fun i : Fin w.length =>
        wordMat M (rw (φ (FreeMonoid.ofList (w.take i)))) * M (w.get i) *
          (wordMat M (rw (φ (FreeMonoid.ofList (w.take i)) * φ (FreeMonoid.of (w.get i)))))⁻¹).prod *
        wordMat M (rw (φ (FreeMonoid.ofList w)))) ∧
    ∀ (𝔲 : Submodule ℚ (Matrix (Fin d) (Fin d) ℚ)), (∀ Y ∈ 𝔲, IsNilpotent Y) →
      (∀ Y ∈ 𝔲, ∀ Y' ∈ 𝔲, Commute Y Y') →
      ∀ (tt : ℕ → (Matrix (Fin d) (Fin d) ℚ)ˣ) (X : ℕ → Matrix (Fin d) (Fin d) ℚ),
      (∀ i, X i ∈ 𝔲) →
      (∀ i, ∀ Y ∈ 𝔲, (((tt i)⁻¹ : (Matrix (Fin d) (Fin d) ℚ)ˣ) : Matrix (Fin d) (Fin d) ℚ) * Y *
        (tt i : Matrix (Fin d) (Fin d) ℚ) ∈ 𝔲) →
      ∀ (τ Z : ℕ → Matrix (Fin d) (Fin d) ℚ), τ 0 = 1 → Z 0 = 0 →
      (∀ i, τ (i + 1) = τ i * (tt (i + 1) : Matrix (Fin d) (Fin d) ℚ)) →
      (∀ i, Z (i + 1) = (((tt (i + 1))⁻¹ : (Matrix (Fin d) (Fin d) ℚ)ˣ) : Matrix (Fin d) (Fin d) ℚ) *
          Z i * (tt (i + 1) : Matrix (Fin d) (Fin d) ℚ) + X (i + 1)) →
      ∀ i, ((List.range i).map fun k =>
          (tt (k + 1) : Matrix (Fin d) (Fin d) ℚ) * nexp (X (k + 1))).prod = τ i * nexp (Z i) := by
  constructor
  · have hunit (w : List α) : IsUnit (wordMat M w) := by
      induction w with
      | nil => simp [wordMat]
      | cons a w ih =>
        simpa [wordMat] using (hM a).mul ih
    intro w
    symm
    simpa [hr1, wordMat] using
      telescope M φ (fun g => wordMat M (rw g)) (fun g => hunit (rw g)) w 1
  · intro U hnil hcomm tt X hX hnorm τ Z hτ0 hZ0 hτ hZ
    have hmem (i : ℕ) : Z i ∈ U := by
      induction i with
      | zero => rw [hZ0]; exact U.zero_mem
      | succ i ih => rw [hZ]; exact U.add_mem (hnorm (i + 1) (Z i) ih) (hX (i + 1))
    have hadd {A B : Matrix (Fin d) (Fin d) ℚ} (hA : A ∈ U) (hB : B ∈ U) :
        nexp (A + B) = nexp A * nexp B := by
      rw [nexp_eq_exp (hnil _ (U.add_mem hA hB)), nexp_eq_exp (hnil _ hA),
        nexp_eq_exp (hnil _ hB), IsNilpotent.exp_add_of_commute (hcomm _ hA _ hB)
          (hnil _ hA) (hnil _ hB)]
    intro i
    induction i with
    | zero =>
      have hz := hnil 0 U.zero_mem
      simp [hτ0, hZ0, nexp_eq_exp hz, IsNilpotent.exp_zero]
    | succ i ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ih, hτ, hZ]
      let t := tt (i + 1)
      let Y := (↑t⁻¹ : Matrix (Fin d) (Fin d) ℚ) * Z i * (↑t : Matrix (Fin d) (Fin d) ℚ)
      change τ i * nexp (Z i) * ((↑t : Matrix (Fin d) (Fin d) ℚ) * nexp (X (i + 1))) =
        τ i * (↑t : Matrix (Fin d) (Fin d) ℚ) * nexp (Y + X (i + 1))
      rw [hadd (hnorm (i + 1) (Z i) (hmem i)) (hX (i + 1))]
      have hc : (↑t : Matrix (Fin d) (Fin d) ℚ) * nexp Y =
          nexp (Z i) * (↑t : Matrix (Fin d) (Fin d) ℚ) := by
        dsimp only [Y]
        rw [nexp_conj]
        simp only [← mul_assoc, Units.mul_inv, one_mul]
      let T : Matrix (Fin d) (Fin d) ℚ := ↑t
      let E := nexp (X (i + 1))
      calc
        τ i * nexp (Z i) * (T * E) = τ i * (nexp (Z i) * T) * E := by simp only [mul_assoc]
        _ = τ i * (T * nexp Y) * E := by
          change τ i * (nexp (Z i) * T) * E = τ i * ((↑t : Matrix (Fin d) (Fin d) ℚ) * nexp Y) * E
          rw [hc]
        _ = τ i * T * (nexp Y * E) := by simp only [mul_assoc]
