-- Prove2me | solution 1 for LatticeLindbladSim.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:44.960481+00:00
-- url     : https://prove2.me/submissions/3ca4b38c-0e75-49e5-bf81-ceb1c9cd2e4c

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision

set_option autoImplicit false

open Matrix
open scoped Matrix Kronecker

open LatticeLindbladSim

open scoped ComplexOrder

namespace L311Aux

/-- The power series of `sinc`. -/
lemma hasSum_sinc (x : ℝ) :
    HasSum (fun m : ℕ => (-1) ^ m * x ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) (Real.sinc x) := by
  by_cases hx : x = 0
  · subst hx
    rw [Real.sinc_zero]
    have : (fun m : ℕ => (-1 : ℝ) ^ m * (0 : ℝ) ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) =
        fun m => if m = 0 then 1 else 0 := by
      funext m
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp
      · rw [if_neg (by omega), zero_pow (by omega)]; simp
    rw [this]
    exact hasSum_ite_eq 0 1
  · rw [Real.sinc_of_ne_zero hx]
    have h := (Real.hasSum_sin x).div_const x
    refine h.congr_fun (fun m => ?_)
    rw [pow_succ]
    field_simp

/-- The cosine series in the variable `μ = x²/t²`: `Σ (-1)^m t^{2m} μ^m/(2m)! = cos(t√μ)`. -/
lemma hasSum_cos_sqrt (t μ : ℝ) (hμ : 0 ≤ μ) :
    HasSum (fun m : ℕ => (-1) ^ m * t ^ (2 * m) / ((2 * m).factorial : ℝ) * μ ^ m)
      (Real.cos (t * Real.sqrt μ)) := by
  have h := Real.hasSum_cos (t * Real.sqrt μ)
  refine h.congr_fun (fun m => ?_)
  rw [mul_pow, pow_mul (Real.sqrt μ), Real.sq_sqrt hμ]
  ring

lemma hasSum_sinc_sqrt (t μ : ℝ) (hμ : 0 ≤ μ) :
    HasSum (fun m : ℕ => (-1) ^ m * t ^ (2 * m) / ((2 * m + 1).factorial : ℝ) * μ ^ m)
      (Real.sinc (t * Real.sqrt μ)) := by
  have h := hasSum_sinc (t * Real.sqrt μ)
  refine h.congr_fun (fun m => ?_)
  rw [mul_pow, pow_mul (Real.sqrt μ), Real.sq_sqrt hμ]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If `g` is given on the spectrum of the Hermitian matrix `H` by a power series with real
coefficients `c`, then the series `Σ c_m H^m` sums to `cfc g H`. -/
lemma hasSum_cfc (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (c : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : ∀ k, HasSum (fun m => c m * hH.eigenvalues k ^ m) (g (hH.eigenvalues k))) :
    HasSum (fun m => (c m : ℂ) • H ^ m) (cfc g H) := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hpow : ∀ m : ℕ, H ^ m = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal ((RCLike.ofReal ∘ hH.eigenvalues) ^ m) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    intro m
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]
  have hdiag : HasSum (fun m => diagonal (fun k => (c m : ℂ) * ((hH.eigenvalues k : ℂ)) ^ m))
      (diagonal (RCLike.ofReal ∘ g ∘ hH.eigenvalues)) := by
    apply HasSum.matrix_diagonal
    rw [Pi.hasSum]
    intro k
    have h1 := Complex.hasSum_ofReal.mpr (hg k)
    exact h1.congr_fun (fun m => by push_cast; rfl)
  have h2 := (hdiag.mul_left (hH.eigenvectorUnitary : Matrix ι ι ℂ)).mul_right
    (star (hH.eigenvectorUnitary : Matrix ι ι ℂ))
  refine h2.congr_fun (fun m => ?_)
  rw [hpow m, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 3

/-- Kronecker product with a fixed matrix on the right preserves sums. -/
lemma hasSum_kronecker_right {f : ℕ → Matrix ι ι ℂ} {a : Matrix ι ι ℂ} (hf : HasSum f a)
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    HasSum (fun m => f m ⊗ₖ P) (a ⊗ₖ P) := by
  let φ : Matrix ι ι ℂ →+ Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
    { toFun := fun X => X ⊗ₖ P
      map_zero' := Matrix.zero_kronecker P
      map_add' := fun X Y => Matrix.add_kronecker X Y P }
  have hφ : Continuous φ := by
    apply continuous_matrix
    rintro ⟨i, x⟩ ⟨j, y⟩
    exact (continuous_id.matrix_elem i j).mul continuous_const
  exact hf.map φ hφ

lemma exp_hasSum' {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ))⁻¹ • X ^ k) (NormedSpace.exp X) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

end L311Aux

open L311Aux in
/-- **Lemma 3.11** (arXiv:2609.36203v1, p. 16). On `H_S ⊗ ℂ²` (`H_S` finite-dimensional) let
`V = L ⊗ σ† + L† ⊗ σ` with `σ = |0⟩⟨1|`. For every operator `L` and every `δ ≥ 0`,
`e^{−i√δ V} = ∑_{a,b ∈ {0,1}} (√δ)^{a ⊕ b} R^(δ)_{a,b}(L) ⊗ |a⟩⟨b|` with
`R_{0,0} = cos(√δ √(L†L))`, `R_{1,0} = −i L sinc(√δ √(L†L))`, `R_{1,1} = cos(√δ √(LL†))`,
`R_{0,1} = −i L† sinc(√δ √(LL†))`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (L : Op ι) (δ : ℝ) (hδ : 0 ≤ δ) :
    NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) •
        (L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ + Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        ((Real.sqrt δ : ℂ) ^ (if a = b then 0 else 1)) • (Rblk δ L a b ⊗ₖ Matrix.single a b (1 : ℂ)) := by
  -- notation
  set t : ℝ := Real.sqrt δ with ht
  set E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1 with hE01
  set E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1 with hE10
  set P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1 with hP0
  set P1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1 with hP1
  have hσ : E01ᴴ = E10 := by
    rw [hE01, hE10, Matrix.conjTranspose_single, star_one]
  rw [hσ]
  set A : Matrix ι ι ℂ := Lᴴ * L with hA
  set D : Matrix ι ι ℂ := L * Lᴴ with hD
  set V : Matrix (ι × Fin 2) (ι × Fin 2) ℂ := L ⊗ₖ E10 + Lᴴ ⊗ₖ E01 with hV
  -- products of matrix units
  have u1 : E10 * E10 = 0 := by rw [hE10]; simp
  have u2 : E10 * E01 = P1 := by rw [hE10, hE01, single_mul_single_same, mul_one]
  have u3 : E01 * E10 = P0 := by rw [hE10, hE01, single_mul_single_same, mul_one]
  have u4 : E01 * E01 = 0 := by rw [hE01]; simp
  have u5 : P0 * P0 = P0 := by rw [hP0, single_mul_single_same, mul_one]
  have u6 : P1 * P1 = P1 := by rw [hP1, single_mul_single_same, mul_one]
  have u7 : P0 * P1 = 0 := by rw [hP0, hP1]; simp
  have u8 : P1 * P0 = 0 := by rw [hP0, hP1]; simp
  have u9 : P0 * E01 = E01 := by rw [hP0, hE01, single_mul_single_same, mul_one]
  have u10 : P0 * E10 = 0 := by rw [hP0, hE10]; simp
  have u11 : P1 * E10 = E10 := by rw [hP1, hE10, single_mul_single_same, mul_one]
  have u12 : P1 * E01 = 0 := by rw [hP1, hE01]; simp
  have u13 : P0 + P1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hP0, hP1, Matrix.single_apply]
  -- powers of V
  have hVV : V * V = A ⊗ₖ P0 + D ⊗ₖ P1 := by
    rw [hV]
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, u1, u2, u3, u4,
      Matrix.kronecker_zero, add_zero, zero_add]
    rw [add_comm]
  have heven : ∀ m : ℕ, V ^ (2 * m) = (A ^ m) ⊗ₖ P0 + (D ^ m) ⊗ₖ P1 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.mul_zero, pow_zero]
      rw [← Matrix.kronecker_add, u13, Matrix.one_kronecker_one]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_two, hVV, ih]
      simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, u5, u6, u7, u8,
        Matrix.kronecker_zero, add_zero, zero_add, ← pow_succ]
  have hodd : ∀ m : ℕ, V ^ (2 * m + 1) = (A ^ m * Lᴴ) ⊗ₖ E01 + (D ^ m * L) ⊗ₖ E10 := by
    intro m
    rw [pow_succ, heven m, hV]
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, u9, u10, u11, u12,
      Matrix.kronecker_zero, add_zero, zero_add]
    rw [add_comm]
  have hAL : ∀ m : ℕ, A ^ m * Lᴴ = Lᴴ * D ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc A ^ (m + 1) * Lᴴ = A ^ m * (Lᴴ * L * Lᴴ) := by rw [pow_succ, Matrix.mul_assoc]
        _ = (A ^ m * Lᴴ) * D := by rw [hD]; simp only [Matrix.mul_assoc]
        _ = Lᴴ * D ^ (m + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]
  have hDL : ∀ m : ℕ, D ^ m * L = L * A ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc D ^ (m + 1) * L = D ^ m * (L * Lᴴ * L) := by rw [pow_succ, Matrix.mul_assoc]
        _ = (D ^ m * L) * A := by rw [hA]; simp only [Matrix.mul_assoc]
        _ = L * A ^ (m + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]
  -- positivity of A and D
  have hApsd : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self L
  have hDpsd : D.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose L
  -- the series for the blocks
  set cm : ℕ → ℝ := fun m => (-1) ^ m * t ^ (2 * m) / ((2 * m).factorial : ℝ) with hcm
  set sm : ℕ → ℝ := fun m => (-1) ^ m * t ^ (2 * m) / ((2 * m + 1).factorial : ℝ) with hsm
  have hcosA : HasSum (fun m => (cm m : ℂ) • A ^ m)
      (cfc (fun x : ℝ => Real.cos (t * Real.sqrt x)) A) :=
    hasSum_cfc A hApsd.1 cm _ (fun k => hasSum_cos_sqrt t _ (hApsd.eigenvalues_nonneg k))
  have hcosD : HasSum (fun m => (cm m : ℂ) • D ^ m)
      (cfc (fun x : ℝ => Real.cos (t * Real.sqrt x)) D) :=
    hasSum_cfc D hDpsd.1 cm _ (fun k => hasSum_cos_sqrt t _ (hDpsd.eigenvalues_nonneg k))
  have hsincA : HasSum (fun m => (sm m : ℂ) • A ^ m)
      (cfc (fun x : ℝ => Real.sinc (t * Real.sqrt x)) A) :=
    hasSum_cfc A hApsd.1 sm _ (fun k => hasSum_sinc_sqrt t _ (hApsd.eigenvalues_nonneg k))
  have hsincD : HasSum (fun m => (sm m : ℂ) • D ^ m)
      (cfc (fun x : ℝ => Real.sinc (t * Real.sqrt x)) D) :=
    hasSum_cfc D hDpsd.1 sm _ (fun k => hasSum_sinc_sqrt t _ (hDpsd.eigenvalues_nonneg k))
  -- coefficients
  have hI2 : (-Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
    rw [mul_pow, neg_pow, Complex.I_sq]; ring
  have hceven : ∀ m : ℕ, ((2 * m).factorial : ℂ)⁻¹ * (-Complex.I * (t : ℂ)) ^ (2 * m) =
      (cm m : ℂ) := by
    intro m
    rw [pow_mul, hI2, hcm]
    push_cast
    rw [neg_pow, ← pow_mul]
    ring
  have hcodd : ∀ m : ℕ, ((2 * m + 1).factorial : ℂ)⁻¹ * (-Complex.I * (t : ℂ)) ^ (2 * m + 1) =
      (sm m : ℂ) * (-Complex.I * (t : ℂ)) := by
    intro m
    rw [pow_succ, pow_mul, hI2, hsm]
    push_cast
    rw [neg_pow, ← pow_mul]
    ring
  -- the exponential series
  have hexp : HasSum (fun k : ℕ => ((k.factorial : ℂ))⁻¹ • ((-Complex.I * (t : ℂ)) • V) ^ k)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • V)) := exp_hasSum' _
  -- even and odd parts
  have hE : HasSum (fun m : ℕ => ((((2 * m).factorial : ℕ) : ℂ))⁻¹ •
      ((-Complex.I * (t : ℂ)) • V) ^ (2 * m))
      (cfc (fun x : ℝ => Real.cos (t * Real.sqrt x)) A ⊗ₖ P0 +
        cfc (fun x : ℝ => Real.cos (t * Real.sqrt x)) D ⊗ₖ P1) := by
    refine ((hasSum_kronecker_right hcosA P0).add (hasSum_kronecker_right hcosD P1)).congr_fun
      (fun m => ?_)
    rw [smul_pow, smul_smul, hceven m, heven m, smul_add, Matrix.smul_kronecker,
      Matrix.smul_kronecker]
  have hO : HasSum (fun m : ℕ => ((((2 * m + 1).factorial : ℕ) : ℂ))⁻¹ •
      ((-Complex.I * (t : ℂ)) • V) ^ (2 * m + 1))
      (((-Complex.I * (t : ℂ)) • (Lᴴ * cfc (fun x : ℝ => Real.sinc (t * Real.sqrt x)) D)) ⊗ₖ E01 +
        ((-Complex.I * (t : ℂ)) • (L * cfc (fun x : ℝ => Real.sinc (t * Real.sqrt x)) A)) ⊗ₖ E10) := by
    refine ((hasSum_kronecker_right ((hsincD.mul_left Lᴴ).const_smul (-Complex.I * (t : ℂ))) E01).add
      (hasSum_kronecker_right ((hsincA.mul_left L).const_smul (-Complex.I * (t : ℂ))) E10)).congr_fun
      (fun m => ?_)
    rw [smul_pow, smul_smul, hcodd m, mul_comm (sm m : ℂ), hodd m, hAL m, hDL m, smul_add]
    simp only [Matrix.mul_smul, Matrix.smul_kronecker, smul_smul]
  have hsum := HasSum.even_add_odd
    (f := fun k : ℕ => ((k.factorial : ℂ))⁻¹ • ((-Complex.I * (t : ℂ)) • V) ^ k) hE hO
  rw [hexp.unique hsum]
  clear hsum hexp hE hO hcosA hcosD hsincA hsincD hceven hcodd hI2 hAL hDL heven hodd hVV u1 u2 u3
    u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 hApsd hDpsd hcm hsm
  -- compare with the block form
  simp only [Fin.sum_univ_two, Rblk]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, one_ne_zero,
    zero_ne_one, pow_zero, one_smul, pow_one]
  rw [← hP0, ← hP1, ← hE01, ← hE10]
  simp only [Matrix.smul_kronecker, smul_smul]
  rw [← ht, ← hA, ← hD, mul_comm (t : ℂ) (-Complex.I)]
  abel
