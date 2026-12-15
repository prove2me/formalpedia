-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P29.polar_normalization_covariant
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:43:27.25649+00:00
-- url     : https://prove2.me/submissions/46dd4e97-bc00-40d3-b5a7-f172e33335fe

import Definitions.hex_17.hex_ef.Def_QAlgorithms_Papers_Independent_Extend50_P29

noncomputable section

open MeasureTheory MeasureTheory.Measure

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

open scoped MatrixOrder

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P29

open QAlgorithms.Papers.Independent.Information100.P32 (evolution)

open QAlgorithms.Papers.Independent.Next46.P39 (inverseSqrt rectAct)

open QAlgorithms.Papers.Independent.Support21.P09 (groupLeftRegular)

lemma glr_apply' {K : Type} [Group K] [DecidableEq K] (g h t : K) :
    groupLeftRegular g h t = if t = g⁻¹ * h then 1 else 0 := by
  simp only [groupLeftRegular]
  congr 1
  apply propext
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

lemma glr_mul_left {K J : Type} [Group K] [Fintype K] [DecidableEq K] (g : K)
    (M : Matrix K J ℂ) (z : K) (x : J) :
    (groupLeftRegular g * M) z x = M (g⁻¹ * z) x := by
  simp [Matrix.mul_apply, glr_apply']

lemma glr_mul_right {K J : Type} [Group K] [Fintype K] [DecidableEq K] (g : K)
    (M : Matrix J K ℂ) (z : J) (x : K) :
    (M * groupLeftRegular g) z x = M z (g * x) := by
  simp [Matrix.mul_apply, groupLeftRegular]

lemma glr_mulVec {K : Type} [Group K] [Fintype K] [DecidableEq K] (g : K)
    (v : K → ℂ) (z : K) :
    (groupLeftRegular g).mulVec v z = v (g⁻¹ * z) := by
  simp [Matrix.mulVec, dotProduct, glr_apply']

lemma glr_unitary {K : Type} [Group K] [Fintype K] [DecidableEq K] (g : K) :
    (groupLeftRegular g)ᴴ * groupLeftRegular g = 1 := by
  ext a b
  rw [glr_mul_right]
  simp [Matrix.conjTranspose_apply, groupLeftRegular, Matrix.one_apply]
  by_cases h : a = b <;> simp [h, Ne.symm]

lemma glr_unitary' {K : Type} [Group K] [Fintype K] [DecidableEq K] (g : K) :
    groupLeftRegular g * (groupLeftRegular g)ᴴ = 1 := by
  ext a b
  rw [glr_mul_left]
  simp [Matrix.conjTranspose_apply, groupLeftRegular, Matrix.one_apply]
  by_cases h : a = b <;> simp [h, Ne.symm]

lemma ltm_glr {G : Type} [Group G] {m : ℕ} (g : G) :
    localTensorMatrix (fun _ : Fin m => groupLeftRegular g) =
      groupLeftRegular (G := Fin m → G) (fun _ => g) := by
  ext x y
  simp only [localTensorMatrix, groupLeftRegular]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp [funext_iff]

theorem solution
    {G : Type} [Group G] [Fintype G] {n : ℕ} (hn : 1 ≤ n)
    (ψ : EuclideanSpace ℂ (Fin (n + 1) → G))
    (hstate : IsState ψ) (hinv : RegularInvariant ψ)
    (hfull : ((reshapedEncoder ψ)ᴴ * reshapedEncoder ψ).PosDef) :
    (polarEncoder ψ)ᴴ * polarEncoder ψ = 1 ∧
    (∀ g, localTensorMatrix (fun _ : Fin n => groupLeftRegular g) * reshapedEncoder ψ =
      reshapedEncoder ψ * groupLeftRegular g) ∧
    (∀ g, localTensorMatrix (fun _ : Fin n => groupLeftRegular g) * polarEncoder ψ =
      polarEncoder ψ * groupLeftRegular g) := by
  set E := reshapedEncoder ψ with hE
  set A := Eᴴ * E with hA
  have hAsa : IsSelfAdjoint A := hfull.isHermitian
  have hspec : ∀ x ∈ spectrum ℝ A, 0 < x :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A).1 hfull.isStrictlyPositive
  -- invariance pointwise
  have hpt : ∀ g : G, ∀ y : Fin (n + 1) → G, ψ y = ψ (fun i => g⁻¹ * y i) := by
    intro g y
    have h := congrArg (fun v => v y) (hinv g)
    simp only [act, ltm_glr] at h
    rw [← h]
    change (groupLeftRegular (G := Fin (n+1) → G) (fun _ => g)).mulVec (WithLp.ofLp ψ) y = _
    rw [glr_mulVec]
    rfl
  have hcov : ∀ g : G, groupLeftRegular (G := Fin n → G) (fun _ => g) * E =
      E * groupLeftRegular g := by
    intro g
    ext z x
    rw [glr_mul_left, glr_mul_right]
    simp only [hE, reshapedEncoder]
    congr 1
    rw [hpt g (Fin.cons (g * x) z)]
    have : (Fin.cons x ((fun _ => g)⁻¹ * z) : Fin (n+1) → G) =
        fun i => g⁻¹ * (Fin.cons (g * x) z : Fin (n+1) → G) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [this]
  have hpolar : ∀ g : G, groupLeftRegular (G := Fin n → G) (fun _ => g) * (E * inverseSqrt A) =
      (E * inverseSqrt A) * groupLeftRegular g := by
    intro g
    have hLA : Commute A (groupLeftRegular g) := by
      have h1 : (groupLeftRegular g)ᴴ * A * groupLeftRegular g = A := by
        calc (groupLeftRegular g)ᴴ * A * groupLeftRegular g
            = (E * groupLeftRegular g)ᴴ * (E * groupLeftRegular g) := by
              simp only [hA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (groupLeftRegular (G := Fin n → G) (fun _ => g) * E)ᴴ *
              (groupLeftRegular (G := Fin n → G) (fun _ => g) * E) := by rw [hcov g]
          _ = A := by
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ E,
                glr_unitary, Matrix.one_mul]
      calc A * groupLeftRegular g = groupLeftRegular g * ((groupLeftRegular g)ᴴ * A * groupLeftRegular g) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, glr_unitary', Matrix.one_mul]
        _ = groupLeftRegular g * A := by rw [h1]
    have hSL : Commute (inverseSqrt A) (groupLeftRegular g) := hLA.cfc_real _
    rw [← Matrix.mul_assoc, hcov g, Matrix.mul_assoc, Matrix.mul_assoc, hSL.eq]
  refine ⟨?_, fun g => by rw [ltm_glr]; exact hcov g, fun g => by
    rw [ltm_glr]; exact hpolar g⟩
  · simp only [polarEncoder]
    rw [← hE, ← hA]
    set S := inverseSqrt A with hS
    have hSh : Sᴴ = S := by
      have : IsSelfAdjoint S := by simp only [hS, inverseSqrt]; exact cfc_predicate _ _
      exact this
    rw [Matrix.conjTranspose_mul, hSh]
    have : S * Eᴴ * (E * S) = S * A * S := by simp only [hA, Matrix.mul_assoc]
    rw [this]
    have hc : ContinuousOn (fun x : ℝ => (Real.sqrt x)⁻¹) (spectrum ℝ A) := by
      apply ContinuousOn.inv₀ (Real.continuous_sqrt.continuousOn)
      intro x hx; exact (Real.sqrt_pos.2 (hspec x hx)).ne'
    rw [hS]
    calc inverseSqrt A * A * inverseSqrt A = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) A := by
          rw [cfc_mul _ _ A (by fun_prop) hc, cfc_mul _ _ A hc (by fun_prop), cfc_id' ℝ A]
          rfl
      _ = cfc (fun _ : ℝ => (1 : ℝ)) A := by
          apply cfc_congr
          intro x hx
          have h0 := hspec x hx
          have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0.le
          have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h0).ne'
          field_simp
          linarith [hs]
      _ = 1 := by rw [cfc_const_one ℝ A]
