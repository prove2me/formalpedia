-- Prove2me | solution 1 for HarrowNielsenRobust.eq_37
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:03:26.408144+00:00
-- url     : https://prove2.me/submissions/70a6d999-6281-4723-ab58-1de4a7aed40a

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma piKronMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → Type*} [∀ i, Fintype (c i)]
    (A B : ∀ i, Matrix (c i) (c i) ℂ) :
    piKronMat A * piKronMat B = piKronMat (fun i => A i * B i) := by
  ext x y
  simp only [piKronMat, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

lemma piKronMat_conjTranspose {ι : Type*} [Fintype ι] {c : ι → Type*}
    (A : ∀ i, Matrix (c i) (c i) ℂ) :
    (piKronMat A)ᴴ = piKronMat (fun i => (A i)ᴴ) := by
  ext x y
  simp [piKronMat, Matrix.conjTranspose_apply, star_prod]

lemma sepMulti_zero {ι : Type*} [Fintype ι] {c : ι → Type*} :
    IsSepOpMulti (0 : Matrix (∀ i, c i) (∀ i, c i) ℂ) :=
  ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp⟩

lemma sepMulti_add {ι : Type*} [Fintype ι] {c : ι → Type*} {X Y : Matrix (∀ i, c i) (∀ i, c i) ℂ}
    (hX : IsSepOpMulti X) (hY : IsSepOpMulti Y) : IsSepOpMulti (X + Y) := by
  obtain ⟨N, P, hP, rfl⟩ := hX
  obtain ⟨M, Q, hQ, rfl⟩ := hY
  refine ⟨N + M, Fin.append P Q, ?_, ?_⟩
  · intro j i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hP j i
    · simpa using hQ j i
  · rw [Fin.sum_univ_add]; simp

lemma sepMulti_sum {ι : Type*} [Fintype ι] {c : ι → Type*} {κ : Type*} [Fintype κ]
    (X : κ → Matrix (∀ i, c i) (∀ i, c i) ℂ) (h : ∀ j, IsSepOpMulti (X j)) :
    IsSepOpMulti (∑ j, X j) :=
  Finset.sum_induction X _ (fun _ _ => sepMulti_add) sepMulti_zero (fun j _ => h j)

lemma sepMulti_single {ι : Type*} [Fintype ι] {c : ι → Type*} (P : ∀ i, Matrix (c i) (c i) ℂ)
    (hP : ∀ i, (P i).PosSemidef) : IsSepOpMulti (piKronMat P) :=
  ⟨1, fun _ => P, fun _ i => hP i, by simp⟩

lemma sepMulti_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → Type*} (i₀ : ι) {s : ℂ}
    (hs : 0 ≤ s) {X : Matrix (∀ i, c i) (∀ i, c i) ℂ} (hX : IsSepOpMulti X) :
    IsSepOpMulti (s • X) := by
  obtain ⟨N, P, hP, rfl⟩ := hX
  rw [Finset.smul_sum]
  refine sepMulti_sum _ (fun j => ?_)
  have : s • piKronMat (P j) = piKronMat (fun i => (if i = i₀ then s else 1) • P j i) := by
    ext x y
    simp only [piKronMat, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  rw [this]
  exact sepMulti_single _ (fun i => (hP j i).smul (by split_ifs <;> simp [hs]))

lemma sepMulti_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → Type*}
    [∀ i, Fintype (c i)] (hι : IsEmpty ι)
    (X : Matrix (∀ i, c i) (∀ i, c i) ℂ) (hX : X.trace = 1) : IsSepOpMulti X := by
  refine ⟨1, fun _ i => isEmptyElim i, fun _ i => isEmptyElim i, ?_⟩
  ext x y
  have hx : x = y := Subsingleton.elim _ _
  subst hx
  have : X.trace = X x x := by
    simp [Matrix.trace, Subsingleton.elim _ x]
  simp [piKronMat, ← this, hX]

lemma adU_eq_conj {n m : Type*} [Fintype n] (K : Matrix m n ℂ) : adU K = MatrixMap.conj K :=
  LinearMap.ext fun _ => rfl

lemma cp_smul {n : Type*} [Fintype n] [DecidableEq n] {M : MatrixMap n n ℂ}
    (hM : M.IsCompletelyPositive) {t : ℝ} (ht : 0 ≤ t) :
    (((t : ℝ) : ℂ) • M).IsCompletelyPositive := by
  have h : ((t : ℝ) : ℂ) • M =
      MatrixMap.conj (((Real.sqrt t : ℝ) : ℂ) • (1 : Matrix n n ℂ)) ∘ₗ M := by
    ext X : 1
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, MatrixMap.conj_apply,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  rw [h]
  exact hM.comp (MatrixMap.conj_isCompletelyPositive _)

lemma channel_combo {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ} (w : Fin N → ℝ)
    (E : Fin N → MatrixMap n n ℂ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hE : ∀ i, IsChannel (E i)) : IsChannel (∑ i, ((w i : ℝ) : ℂ) • E i) := by
  refine ⟨MatrixMap.IsCompletelyPositive.finset_sum (fun i => cp_smul (hE i).1 (hw i)), ?_⟩
  intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum,
    Matrix.trace_smul, (hE _).2 X, smul_eq_mul, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, hsum]; simp

lemma sp_combo {k d N : ℕ} (w : Fin N → ℝ)
    (E : Fin N → MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hE : ∀ i, IsSPMulti (c := fun _ => Fin d) (E i)) :
    IsSPMulti (c := fun _ => Fin d) (∑ i, ((w i : ℝ) : ℂ) • E i) := by
  have hch := channel_combo w E hw hsum (fun i => (hE i).1)
  refine ⟨hch, fun ρ hρ hsep => ?_⟩
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i₀⟩⟩
  · exact sepMulti_of_isEmpty hk _ ((hch.2 ρ).trans hρ.2)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact sepMulti_sum _ (fun i =>
      sepMulti_smul i₀ (Complex.zero_le_real.mpr (hw i)) ((hE i).2 ρ hρ hsep))

lemma sp_pair {k d : ℕ} (E F : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ)
    (hE : IsSPMulti (c := fun _ => Fin d) E) (hF : IsSPMulti (c := fun _ => Fin d) F)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsSPMulti (c := fun _ => Fin d) (((t : ℝ) : ℂ) • E + ((1 - t : ℝ) : ℂ) • F) := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hch : IsChannel (((t : ℝ) : ℂ) • E + ((1 - t : ℝ) : ℂ) • F) := by
    refine ⟨(cp_smul hE.1.1 ht0).add (cp_smul hF.1.1 h1t), fun X => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add, Matrix.trace_smul,
      hE.1.2 X, hF.1.2 X, smul_eq_mul, ← add_mul]
    push_cast; ring
  refine ⟨hch, fun ρ hρ hsep => ?_⟩
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i₀⟩⟩
  · exact sepMulti_of_isEmpty hk _ ((hch.2 ρ).trans hρ.2)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact sepMulti_add (sepMulti_smul i₀ (Complex.zero_le_real.mpr ht0) (hE.2 ρ hρ hsep))
      (sepMulti_smul i₀ (Complex.zero_le_real.mpr h1t) (hF.2 ρ hρ hsep))

lemma sp_comp {k d : ℕ} (E F : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ)
    (hE : IsSPMulti (c := fun _ => Fin d) E) (hF : IsSPMulti (c := fun _ => Fin d) F) :
    IsSPMulti (c := fun _ => Fin d) (E ∘ₗ F) := by
  refine ⟨⟨hF.1.1.comp hE.1.1, hF.1.2.comp hE.1.2⟩, fun ρ hρ hsep => ?_⟩
  have hFρ : IsDensity (F ρ) := ⟨hF.1.1.IsPositive hρ.1, by rw [hF.1.2 ρ]; exact hρ.2⟩
  exact hE.2 _ hFρ (hF.2 ρ hρ hsep)

lemma sp_of_separable {k d : ℕ} (E : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ)
    (hE : IsChannel E) (hs : IsSeparableOpMulti (c := fun _ => Fin d) E) :
    IsSPMulti (c := fun _ => Fin d) E := by
  refine ⟨hE, fun ρ _ hsep => ?_⟩
  obtain ⟨N, K, hK⟩ := hs
  obtain ⟨M, P, hP, rfl⟩ := hsep
  rw [hK]
  refine sepMulti_sum _ (fun l => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sepMulti_sum _ (fun j => ?_)
  rw [piKronMat_mul, piKronMat_conjTranspose, piKronMat_mul]
  exact sepMulti_single _ (fun i => (hP j i).mul_mul_conjTranspose_same _)

lemma permMat_conj {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (π : Equiv.Perm (Fin k))
    (X : Matrix (Fin k → n) (Fin k → n) ℂ) :
    permMat n π * X * (permMat n π)ᴴ = X.submatrix (fun x => x ∘ π) (fun x => x ∘ π) := by
  have hp : ∀ x y : Fin k → n, permMat n π x y = if y = x ∘ π then 1 else 0 := by
    intro x y
    simp only [permMat]
    congr 1
    apply propext
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  ext x y
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hp]

lemma sp_perm {k d : ℕ} (π : Equiv.Perm (Fin k)) :
    IsSPMulti (c := fun _ => Fin d) (adU (permMat (Fin d) π)) := by
  let e : (Fin k → Fin d) ≃ (Fin k → Fin d) :=
    ⟨fun x => x ∘ π, fun x => x ∘ π.symm, fun x => by funext i; simp,
      fun x => by funext i; simp⟩
  have hadU : ∀ X, adU (permMat (Fin d) π) X = X.submatrix e e := fun X => permMat_conj π X
  refine ⟨⟨by rw [adU_eq_conj]; exact MatrixMap.conj_isCompletelyPositive _, fun X => ?_⟩,
    fun ρ _ hsep => ?_⟩
  · rw [hadU]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun x => X x x)
  · obtain ⟨M, P, hP, rfl⟩ := hsep
    rw [map_sum]
    refine sepMulti_sum _ (fun j => ?_)
    rw [hadU]
    have : (piKronMat (P j)).submatrix e e =
        piKronMat (c := fun _ => Fin d) (fun i => P j (π.symm i)) := by
      ext x y
      simp only [piKronMat, Matrix.submatrix_apply]
      rw [← Equiv.prod_comp π (fun i => P j (π.symm i) (x i) (y i))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have h : π.symm (π i) = i := π.symm_apply_apply i
      rw [h]
      rfl
    rw [this]
    exact sepMulti_single _ (fun i => hP j _)

end HarrowNielsenRobust

open HarrowNielsenRobust in
theorem solution (k d : ℕ) :
    (∀ E : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ, IsChannel E →
      IsSeparableOpMulti (c := fun _ => Fin d) E → IsSPMulti (c := fun _ => Fin d) E) ∧
    (∀ π : Equiv.Perm (Fin k), IsSPMulti (c := fun _ => Fin d) (adU (permMat (Fin d) π))) ∧
    (∀ E F : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ,
      IsSPMulti (c := fun _ => Fin d) E → IsSPMulti (c := fun _ => Fin d) F →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsSPMulti (c := fun _ => Fin d) (((t : ℝ) : ℂ) • E + ((1 - t : ℝ) : ℂ) • F)) ∧
    (∀ E F : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ,
      IsSPMulti (c := fun _ => Fin d) E → IsSPMulti (c := fun _ => Fin d) F →
        IsSPMulti (c := fun _ => Fin d) (E ∘ₗ F)) ∧
    (∀ (N : ℕ) (w : Fin N → ℝ) (E : Fin N → MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ)
      (π : Fin N → Equiv.Perm (Fin k)), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, IsChannel (E i) ∧ IsSeparableOpMulti (c := fun _ => Fin d) (E i)) →
      IsSPMulti (c := fun _ => Fin d)
        (∑ i, ((w i : ℝ) : ℂ) • (E i ∘ₗ adU (permMat (Fin d) (π i))))) := by
  refine ⟨sp_of_separable, sp_perm, sp_pair, sp_comp, ?_⟩
  intro N w E π hw hsum hE
  exact sp_combo w _ hw hsum (fun i =>
    sp_comp _ _ (sp_of_separable _ (hE i).1 (hE i).2) (sp_perm (π i)))
