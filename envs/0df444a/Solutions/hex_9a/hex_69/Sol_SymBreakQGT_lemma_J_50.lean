-- Prove2me | solution 1 for SymBreakQGT.lemma_J_50
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:57:41.355696+00:00
-- url     : https://prove2.me/submissions/8956e6a5-fc9b-45cd-b4ff-f5318626615d

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

open SymBreakQGT

namespace J50

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

lemma two_pow_le_factorial (n : ℕ) : (2 : ℝ) ^ (n + 1) ≤ ((n + 2).factorial : ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Nat.factorial_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    have h3 : (2 : ℝ) ≤ (k : ℝ) + 2 + 1 := by
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    calc (2 : ℝ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      _ ≤ ((k : ℝ) + 2 + 1) * ((k + 2).factorial : ℝ) := by nlinarith

lemma norm_exp_sub_one_sub_le (Z : 𝔸) (hZ : ‖Z‖ ≤ 1) :
    ‖NormedSpace.exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 := by
  have hs : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • Z ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) Z
  have hexp : NormedSpace.exp Z = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • Z ^ n := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hs1 : Summable (fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹) • Z ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  have h1 : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • Z ^ n) =
      ((Nat.factorial 0 : ℝ)⁻¹) • Z ^ 0 +
        ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • Z ^ (n + 1) := hs.tsum_eq_zero_add
  have h2 : (∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • Z ^ (n + 1)) =
      ((Nat.factorial (0 + 1) : ℝ)⁻¹) • Z ^ (0 + 1) +
        ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • Z ^ (n + 2) := hs1.tsum_eq_zero_add
  have key : NormedSpace.exp Z - 1 - Z =
      ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • Z ^ (n + 2) := by
    rw [hexp, h1, h2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, zero_add,
      Nat.factorial_one, pow_one]
    abel
  rw [key]
  have hg : HasSum (fun n : ℕ => ‖Z‖ ^ 2 / 2 / 2 ^ n) (‖Z‖ ^ 2) := hasSum_geometric_two' (‖Z‖ ^ 2)
  refine tsum_of_norm_bounded hg (fun n => ?_)
  rw [norm_smul]
  have hpow : ‖Z ^ (n + 2)‖ ≤ ‖Z‖ ^ (n + 2) := norm_pow_le' Z (by omega)
  have hZn : ‖Z‖ ^ (n + 2) ≤ ‖Z‖ ^ 2 := by
    calc ‖Z‖ ^ (n + 2) = ‖Z‖ ^ 2 * ‖Z‖ ^ n := by ring
      _ ≤ ‖Z‖ ^ 2 * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hZ
      _ = ‖Z‖ ^ 2 := by ring
  have hf : ‖(((n + 2).factorial : ℝ)⁻¹)‖ ≤ 1 / 2 / 2 ^ n := by
    rw [Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have h := two_pow_le_factorial n
    have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have : (1 : ℝ) / 2 / 2 ^ n = (2 ^ (n + 1))⁻¹ := by
      rw [pow_succ]; field_simp
    rw [this]
    exact inv_anti₀ hpos h
  calc ‖(((n + 2).factorial : ℝ)⁻¹)‖ * ‖Z ^ (n + 2)‖ ≤ (1 / 2 / 2 ^ n) * ‖Z‖ ^ 2 := by
        apply mul_le_mul hf (hpow.trans hZn) (norm_nonneg _) (by positivity)
    _ = ‖Z‖ ^ 2 / 2 / 2 ^ n := by ring

lemma norm_exp_sub_one_le (Z : 𝔸) (hZ : ‖Z‖ ≤ 1) :
    ‖NormedSpace.exp Z - 1‖ ≤ 2 * ‖Z‖ := by
  have e := norm_exp_sub_one_sub_le Z hZ
  have : NormedSpace.exp Z - 1 = (NormedSpace.exp Z - 1 - Z) + Z := by abel
  rw [this]
  calc _ ≤ ‖NormedSpace.exp Z - 1 - Z‖ + ‖Z‖ := norm_add_le _ _
    _ ≤ ‖Z‖ ^ 2 + ‖Z‖ := by linarith
    _ ≤ 2 * ‖Z‖ := by nlinarith [norm_nonneg Z]

lemma norm_exp_le (Z : 𝔸) (hZ : ‖Z‖ ≤ 1) :
    ‖NormedSpace.exp Z‖ ≤ ‖(1 : 𝔸)‖ + 2 := by
  have e := norm_exp_sub_one_le Z hZ
  have : NormedSpace.exp Z = (NormedSpace.exp Z - 1) + 1 := by abel
  rw [this]
  calc _ ≤ ‖NormedSpace.exp Z - 1‖ + ‖(1 : 𝔸)‖ := norm_add_le _ _
    _ ≤ ‖(1 : 𝔸)‖ + 2 := by linarith

lemma norm_exp_mul_exp_sub_le (Z₁ Z₂ : 𝔸) (h1 : ‖Z₁‖ ≤ 1) (h2 : ‖Z₂‖ ≤ 1) :
    ‖NormedSpace.exp Z₁ * NormedSpace.exp Z₂ - 1 - (Z₁ + Z₂)‖ ≤
      (‖(1 : 𝔸)‖ + 2) * (‖Z₁‖ + ‖Z₂‖) ^ 2 := by
  have e1 := norm_exp_sub_one_sub_le Z₁ h1
  have e2 := norm_exp_sub_one_sub_le Z₂ h2
  have e2' := norm_exp_sub_one_le Z₂ h2
  have e2'' := norm_exp_le Z₂ h2
  have hid : NormedSpace.exp Z₁ * NormedSpace.exp Z₂ - 1 - (Z₁ + Z₂) =
      (NormedSpace.exp Z₁ - 1 - Z₁) * NormedSpace.exp Z₂ + (NormedSpace.exp Z₂ - 1 - Z₂) +
        Z₁ * (NormedSpace.exp Z₂ - 1) := by
    noncomm_ring
  rw [hid]
  have n1 := norm_mul_le (NormedSpace.exp Z₁ - 1 - Z₁) (NormedSpace.exp Z₂)
  have n2 := norm_mul_le Z₁ (NormedSpace.exp Z₂ - 1)
  have hc : 0 ≤ ‖(1 : 𝔸)‖ := norm_nonneg _
  have a0 := norm_nonneg Z₁
  have b0 := norm_nonneg Z₂
  have m1 : ‖NormedSpace.exp Z₁ - 1 - Z₁‖ * ‖NormedSpace.exp Z₂‖ ≤ ‖Z₁‖ ^ 2 * (‖(1 : 𝔸)‖ + 2) :=
    mul_le_mul e1 e2'' (norm_nonneg _) (by positivity)
  have m2 : ‖Z₁‖ * ‖NormedSpace.exp Z₂ - 1‖ ≤ ‖Z₁‖ * (2 * ‖Z₂‖) :=
    mul_le_mul_of_nonneg_left e2' a0
  calc _ ≤ ‖(NormedSpace.exp Z₁ - 1 - Z₁) * NormedSpace.exp Z₂ + (NormedSpace.exp Z₂ - 1 - Z₂)‖ +
        ‖Z₁ * (NormedSpace.exp Z₂ - 1)‖ := norm_add_le _ _
    _ ≤ ‖(NormedSpace.exp Z₁ - 1 - Z₁) * NormedSpace.exp Z₂‖ + ‖NormedSpace.exp Z₂ - 1 - Z₂‖ +
        ‖Z₁ * (NormedSpace.exp Z₂ - 1)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖Z₁‖ ^ 2 * (‖(1 : 𝔸)‖ + 2) + ‖Z₂‖ ^ 2 + ‖Z₁‖ * (2 * ‖Z₂‖) := by linarith
    _ ≤ (‖(1 : 𝔸)‖ + 2) * (‖Z₁‖ + ‖Z₂‖) ^ 2 := by nlinarith [mul_nonneg a0 b0, mul_nonneg hc (mul_nonneg a0 b0), mul_nonneg hc (sq_nonneg ‖Z₂‖)]


section PinchPart

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The unitary whose columns are the vectors of the orthonormal basis `e`. -/
noncomputable def Vm (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) : Matrix d d ℂ :=
  Matrix.of fun i k => (e k).ofLp i

/-- Entrywise mask keeping the entries `(k, l)` with `μ k = μ l`. -/
noncomputable def msk (μ : d → ℝ) (N : Matrix d d ℂ) : Matrix d d ℂ :=
  Matrix.of fun k l => if μ k = μ l then N k l else 0

lemma Vm_unitary (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) : (Vm e)ᴴ * Vm e = 1 := by
  ext k l
  have h := orthonormal_iff_ite.mp e.orthonormal k l
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  simp only [Vm, conjTranspose_apply, of_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma conj_mul (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (M₁ M₂ : Matrix d d ℂ) :
    Vm e * M₁ * (Vm e)ᴴ * (Vm e * M₂ * (Vm e)ᴴ) = Vm e * (M₁ * M₂) * (Vm e)ᴴ := by
  have hV := Vm_unitary e
  calc Vm e * M₁ * (Vm e)ᴴ * (Vm e * M₂ * (Vm e)ᴴ)
      = Vm e * M₁ * ((Vm e)ᴴ * Vm e) * M₂ * (Vm e)ᴴ := by simp only [Matrix.mul_assoc]
    _ = Vm e * (M₁ * M₂) * (Vm e)ᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma pinch_eq (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (X : Matrix d d ℂ) :
    pinch μ e X = Vm e * msk μ ((Vm e)ᴴ * X * Vm e) * (Vm e)ᴴ := by
  have hb : ∀ k l, braket (e k).ofLp X (e l).ofLp = ((Vm e)ᴴ * X * Vm e) k l := by
    intro k l
    simp only [braket, dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Vm, of_apply,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  simp only [pinch, hb]
  generalize (Vm e)ᴴ * X * Vm e = N
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  by_cases h : μ k = μ l
  · simp only [h, if_true, msk, Vm, ketbra, of_apply, conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · simp [h, msk]

lemma msk_add (μ : d → ℝ) (N₁ N₂ : Matrix d d ℂ) : msk μ (N₁ + N₂) = msk μ N₁ + msk μ N₂ := by
  ext k l; by_cases h : μ k = μ l <;> simp [msk, h]

lemma msk_neg (μ : d → ℝ) (N : Matrix d d ℂ) : msk μ (-N) = -msk μ N := by
  ext k l; by_cases h : μ k = μ l <;> simp [msk, h]

lemma msk_smul (μ : d → ℝ) (c : ℂ) (N : Matrix d d ℂ) : msk μ (c • N) = c • msk μ N := by
  ext k l; by_cases h : μ k = μ l <;> simp [msk, h]

lemma msk_rsmul (μ : d → ℝ) (c : ℝ) (N : Matrix d d ℂ) : msk μ (c • N) = c • msk μ N := by
  ext k l; by_cases h : μ k = μ l <;> simp [msk, h]

lemma msk_msk (μ : d → ℝ) (N : Matrix d d ℂ) : msk μ (msk μ N) = msk μ N := by
  ext k l; by_cases h : μ k = μ l <;> simp [msk, h]

lemma msk_conjTranspose (μ : d → ℝ) (N : Matrix d d ℂ) : msk μ Nᴴ = (msk μ N)ᴴ := by
  ext k l
  simp only [msk, of_apply, conjTranspose_apply]
  by_cases h : μ k = μ l
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

lemma pinch_add (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (X Y : Matrix d d ℂ) :
    pinch μ e (X + Y) = pinch μ e X + pinch μ e Y := by
  simp only [pinch_eq, Matrix.mul_add, Matrix.add_mul, msk_add]

lemma pinch_neg (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (X : Matrix d d ℂ) :
    pinch μ e (-X) = -pinch μ e X := by
  simp only [pinch_eq, Matrix.mul_neg, Matrix.neg_mul, msk_neg]

lemma pinch_sub (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (X Y : Matrix d d ℂ) :
    pinch μ e (X - Y) = pinch μ e X - pinch μ e Y := by
  rw [sub_eq_add_neg, pinch_add, pinch_neg, ← sub_eq_add_neg]

lemma pinch_rsmul (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (c : ℝ)
    (X : Matrix d d ℂ) : pinch μ e (c • X) = c • pinch μ e X := by
  simp only [pinch_eq, Matrix.mul_smul, Matrix.smul_mul, msk_rsmul]

lemma pinch_pinch (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (X : Matrix d d ℂ) :
    pinch μ e (pinch μ e X) = pinch μ e X := by
  have hV := Vm_unitary e
  have h1 : ∀ N : Matrix d d ℂ, (Vm e)ᴴ * (Vm e * N * (Vm e)ᴴ) * Vm e = N := by
    intro N
    simp only [← Matrix.mul_assoc]
    rw [hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [pinch_eq μ e (pinch μ e X), pinch_eq μ e X, h1, msk_msk]

lemma pinch_conjTranspose (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (X : Matrix d d ℂ) : pinch μ e Xᴴ = (pinch μ e X)ᴴ := by
  rw [pinch_eq, pinch_eq]
  have : (Vm e)ᴴ * Xᴴ * Vm e = ((Vm e)ᴴ * X * Vm e)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [this, msk_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma rho_eq (ρ₀ : Matrix d d ℂ) (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (he : IsEigenDecomp ρ₀ μ e) :
    ρ₀ = Vm e * diagonal (fun k => (μ k : ℂ)) * (Vm e)ᴴ := by
  rw [he]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, ketbra, of_apply,
    smul_eq_mul, Vm, conjTranspose_apply]
  refine Finset.sum_congr rfl (fun k _ => by ring)

lemma pinch_comm (ρ₀ : Matrix d d ℂ) (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (he : IsEigenDecomp ρ₀ μ e) (X : Matrix d d ℂ) :
    pinch μ e X * ρ₀ = ρ₀ * pinch μ e X := by
  rw [pinch_eq, rho_eq ρ₀ μ e he, conj_mul, conj_mul]
  congr 2
  ext k l
  simp only [mul_diagonal, diagonal_mul, msk, of_apply]
  by_cases h : μ k = μ l
  · rw [if_pos h, h]; ring
  · rw [if_neg h]; ring

end PinchPart

section MainPart

open scoped Matrix.Norms.L2Operator

variable {d : Type} [Fintype d] [DecidableEq d]

noncomputable def ahL : Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ where
  toFun X := (1 / 2 : ℂ) • (X - Xᴴ)
  map_add' X Y := by
    ext i j
    simp [conjTranspose_apply]
    ring
  map_smul' r X := by
    ext i j
    simp [conjTranspose_apply]
    ring

noncomputable def hmL : Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ where
  toFun X := (1 / 2 : ℂ) • (X + Xᴴ)
  map_add' X Y := by
    ext i j
    simp [conjTranspose_apply]
    ring
  map_smul' r X := by
    ext i j
    simp [conjTranspose_apply]
    ring

lemma ahL_apply (X : Matrix d d ℂ) : ahL X = (1 / 2 : ℂ) • (X - Xᴴ) := rfl

lemma hmL_apply (X : Matrix d d ℂ) : hmL X = (1 / 2 : ℂ) • (X + Xᴴ) := rfl

lemma ahL_anti (X : Matrix d d ℂ) : (ahL X)ᴴ = -ahL X := by
  ext i j
  simp [ahL_apply, conjTranspose_apply]
  ring

lemma hmL_herm (X : Matrix d d ℂ) : (hmL X)ᴴ = hmL X := by
  ext i j
  simp [hmL_apply, conjTranspose_apply]
  ring

lemma ahL_fix (A : Matrix d d ℂ) (hA : Aᴴ = -A) : ahL A = A := by
  rw [ahL_apply, hA]
  ext i j
  simp
  ring

lemma ahL_add_hmL (X : Matrix d d ℂ) : ahL X + hmL X = X := by
  ext i j
  simp [ahL_apply, hmL_apply]
  ring

noncomputable def verL (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) :
    Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ where
  toFun X := pinch μ e (ahL X)
  map_add' X Y := by rw [map_add, pinch_add]
  map_smul' r X := by rw [map_smul, pinch_rsmul]; rfl

noncomputable def horL (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) :
    Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ := ahL - verL μ e

lemma unit_of_anti (Z : Matrix d d ℂ) (hZ : Zᴴ = -Z) :
    (NormedSpace.exp Z)ᴴ * NormedSpace.exp Z = 1 ∧
      NormedSpace.exp Z * (NormedSpace.exp Z)ᴴ = 1 := by
  rw [← Matrix.exp_conjTranspose, hZ]
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl Z).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl Z).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]

lemma prod_unit (Z₁ Z₂ : Matrix d d ℂ) (h1 : Z₁ᴴ = -Z₁) (h2 : Z₂ᴴ = -Z₂) :
    (NormedSpace.exp Z₁ * NormedSpace.exp Z₂)ᴴ * (NormedSpace.exp Z₁ * NormedSpace.exp Z₂) = 1 := by
  rw [conjTranspose_mul]
  obtain ⟨hp1, _⟩ := unit_of_anti Z₁ h1
  obtain ⟨hq1, _⟩ := unit_of_anti Z₂ h2
  calc (NormedSpace.exp Z₂)ᴴ * (NormedSpace.exp Z₁)ᴴ * (NormedSpace.exp Z₁ * NormedSpace.exp Z₂)
      = (NormedSpace.exp Z₂)ᴴ * ((NormedSpace.exp Z₁)ᴴ * NormedSpace.exp Z₁) *
          NormedSpace.exp Z₂ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hp1, Matrix.mul_one, hq1]

theorem main (ρ₀ : Matrix d d ℂ) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e) :
    ∃ s₀ CH : ℝ, 0 < s₀ ∧ 0 < CH ∧ ∀ A B : Matrix d d ℂ,
      Aᴴ = -A → pinch μ e A = 0 → Bᴴ = -B → pinch μ e B = 0 → opNorm A + opNorm B ≤ s₀ →
      ∃ (Mh h : Matrix d d ℂ), Mhᴴ = -Mh ∧ pinch μ e Mh = 0 ∧
        h ∈ Matrix.unitaryGroup d ℂ ∧ h * ρ₀ = ρ₀ * h ∧
        NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp Mh * h ∧
        opNorm (Mh - (A + B)) ≤ CH * (opNorm A + opNorm B) ^ 2 := by
  classical
  have hop : ∀ X : Matrix d d ℂ, opNorm X = ‖X‖ := fun X => rfl
  simp only [hop]
  obtain ⟨T1, hT1⟩ : ∃ T : Matrix d d ℂ →L[ℝ] Matrix d d ℂ,
      ∀ X, T X = ahL X - pinch μ e (ahL X) :=
    ⟨LinearMap.toContinuousLinearMap (horL μ e), fun X => rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : Matrix d d ℂ →L[ℝ] Matrix d d ℂ, ∀ X, T X = pinch μ e (ahL X) :=
    ⟨LinearMap.toContinuousLinearMap (verL μ e), fun X => rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T : Matrix d d ℂ →L[ℝ] Matrix d d ℂ, ∀ X, T X = hmL X :=
    ⟨LinearMap.toContinuousLinearMap hmL, fun X => rfl⟩
  have hsum : ∀ X, T1 X + T2 X + T3 X = X := by
    intro X
    rw [hT1, hT2, hT3, sub_add_cancel, ahL_add_hmL]
  have hexp : ∀ T : Matrix d d ℂ →L[ℝ] Matrix d d ℂ,
      HasStrictFDerivAt (fun X => NormedSpace.exp (T X)) T 0 := by
    intro T
    have h1 : HasStrictFDerivAt (NormedSpace.exp : Matrix d d ℂ → Matrix d d ℂ)
        (1 : Matrix d d ℂ →L[ℝ] Matrix d d ℂ) (T 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
    have h2 := h1.comp (0 : Matrix d d ℂ) T.hasStrictFDerivAt
    have h3 : (1 : Matrix d d ℂ →L[ℝ] Matrix d d ℂ).comp T = T := by
      refine ContinuousLinearMap.ext (fun X => ?_); simp
    rw [h3] at h2
    exact h2
  obtain ⟨f, hfdef⟩ : ∃ f : Matrix d d ℂ → Matrix d d ℂ, f = fun X =>
      NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X) * NormedSpace.exp (T3 X) := ⟨_, rfl⟩
  have hf0 : f 0 = 1 := by rw [hfdef]; simp
  have hfd : HasStrictFDerivAt f
      ((ContinuousLinearEquiv.refl ℝ (Matrix d d ℂ) : Matrix d d ℂ →L[ℝ] Matrix d d ℂ)) 0 := by
    rw [hfdef]
    refine (((hexp T1).mul' (hexp T2)).mul' (hexp T3)).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun X => ?_)
    have hs := hsum X
    simp
    calc _ = T1 X + T2 X + T3 X := by abel
      _ = X := hs
  have hG0 := hfd.localInverse_apply_image
  have hGd := hfd.to_localInverse
  have hright := hfd.eventually_right_inverse
  obtain ⟨G, hGdef⟩ : ∃ G : Matrix d d ℂ → Matrix d d ℂ,
      G = hfd.localInverse f ((ContinuousLinearEquiv.refl ℝ (Matrix d d ℂ))) 0 := ⟨_, rfl⟩
  rw [← hGdef] at hG0 hGd hright
  obtain ⟨c, hc⟩ := hGd.hasFDerivAt.isBigO_sub.bound
  rw [hf0] at hright hc hG0
  have hev : ∀ᶠ y in 𝓝 (1 : Matrix d d ℂ), f (G y) = y ∧ ‖G y‖ ≤ c * ‖y - 1‖ := by
    filter_upwards [hright, hc] with y h1 h2
    rw [hG0, sub_zero] at h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖T1‖ + ‖T2‖ + ‖T3‖ + 1 := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; positivity
  have hN1 : ‖T1‖ ≤ N := by rw [hN]; linarith [norm_nonneg T1, norm_nonneg T2, norm_nonneg T3]
  have hN2 : ‖T2‖ ≤ N := by rw [hN]; linarith [norm_nonneg T1, norm_nonneg T2, norm_nonneg T3]
  have hN3 : ‖T3‖ ≤ N := by rw [hN]; linarith [norm_nonneg T1, norm_nonneg T2, norm_nonneg T3]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ‖(1 : Matrix d d ℂ)‖ + 2 := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; positivity
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = max c 1 := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁def]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcc₁ : c ≤ c₁ := by rw [hc₁def]; exact le_max_left _ _
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = min δ (1 / (4 * N * c₁)) := ⟨_, rfl⟩
  have hδ' : 0 < δ' := by rw [hδ'def]; exact lt_min hδ (by positivity)
  have hδ'1 : δ' ≤ δ := by rw [hδ'def]; exact min_le_left _ _
  have hδ'2 : δ' ≤ 1 / (4 * N * c₁) := by rw [hδ'def]; exact min_le_right _ _
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ, s₀ = min 1 (δ' / (2 * (κ + 1))) := ⟨_, rfl⟩
  have hs₀ : 0 < s₀ := by rw [hs₀def]; exact lt_min one_pos (by positivity)
  have hs₀1 : s₀ ≤ 1 := by rw [hs₀def]; exact min_le_left _ _
  have hs₀2 : s₀ ≤ δ' / (2 * (κ + 1)) := by rw [hs₀def]; exact min_le_right _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = κ * (2 * N * c₁ * (κ + 1)) ^ 2 + κ := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = ‖T1‖ * K + 1 := ⟨_, rfl⟩
  have hCHpos : 0 < CH := by rw [hCH]; positivity
  refine ⟨s₀, CH, hs₀, hCHpos, ?_⟩
  intro A B hA hpA hB hpB hs
  have hs1 : ‖A‖ + ‖B‖ ≤ 1 := hs.trans hs₀1
  have hA1 : ‖A‖ ≤ 1 := by linarith [norm_nonneg B]
  have hB1 : ‖B‖ ≤ 1 := by linarith [norm_nonneg A]
  have hs0 : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  obtain ⟨Y, hYdef⟩ : ∃ Y : Matrix d d ℂ, Y = NormedSpace.exp A * NormedSpace.exp B := ⟨_, rfl⟩
  have hY4 : ‖Y - 1 - (A + B)‖ ≤ κ * (‖A‖ + ‖B‖) ^ 2 := by
    rw [hYdef, hκ]; exact norm_exp_mul_exp_sub_le A B hA1 hB1
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ‖A‖ + ‖B‖ := ⟨_, rfl⟩
  rw [← hsdef] at hY4 hs1 hs0 hs ⊢
  have hY1 : ‖Y - 1‖ ≤ (κ + 1) * s := by
    have hAB : ‖A + B‖ ≤ s := by rw [hsdef]; exact norm_add_le _ _
    calc ‖Y - 1‖ = ‖(Y - 1 - (A + B)) + (A + B)‖ := by congr 1; abel
      _ ≤ ‖Y - 1 - (A + B)‖ + ‖A + B‖ := norm_add_le _ _
      _ ≤ κ * s ^ 2 + s := add_le_add hY4 hAB
      _ ≤ (κ + 1) * s := by nlinarith [mul_nonneg hκpos.le hs0]
  have hY2 : ‖Y - 1‖ ≤ δ' / 2 := by
    calc ‖Y - 1‖ ≤ (κ + 1) * s := hY1
      _ ≤ (κ + 1) * (δ' / (2 * (κ + 1))) := by gcongr; exact hs.trans hs₀2
      _ = δ' / 2 := by field_simp
  have hYδ : dist Y 1 < δ := by
    rw [dist_eq_norm]
    calc _ ≤ δ' / 2 := hY2
      _ < δ' := by linarith
      _ ≤ δ := hδ'1
  obtain ⟨hfG, hGb⟩ := hball hYδ
  obtain ⟨X, hXdef⟩ : ∃ X : Matrix d d ℂ, X = G Y := ⟨_, rfl⟩
  rw [← hXdef] at hfG hGb
  have hX : ‖X‖ ≤ c₁ * ‖Y - 1‖ :=
    hGb.trans (mul_le_mul_of_nonneg_right hcc₁ (norm_nonneg _))
  have hXsmall : ‖X‖ ≤ 1 / (4 * N) := by
    calc ‖X‖ ≤ c₁ * ‖Y - 1‖ := hX
      _ ≤ c₁ * δ' := by gcongr; linarith
      _ ≤ c₁ * (1 / (4 * N * c₁)) := by gcongr
      _ = 1 / (4 * N) := by field_simp
  have hTb : ∀ T : Matrix d d ℂ →L[ℝ] Matrix d d ℂ, ‖T‖ ≤ N → ‖T X‖ ≤ 1 / 4 := by
    intro T hT
    calc ‖T X‖ ≤ ‖T‖ * ‖X‖ := T.le_opNorm X
      _ ≤ N * (1 / (4 * N)) := mul_le_mul hT hXsmall (norm_nonneg _) hNpos.le
      _ = 1 / 4 := by field_simp
  have hP := hTb T1 hN1
  have hQ := hTb T2 hN2
  have hR := hTb T3 hN3
  have hfX : NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X) * NormedSpace.exp (T3 X) = Y := by
    rw [hfdef] at hfG; exact hfG
  have hPanti : (T1 X)ᴴ = -T1 X := by
    rw [hT1, conjTranspose_sub, ← pinch_conjTranspose, ahL_anti, pinch_neg]; abel
  have hQanti : (T2 X)ᴴ = -T2 X := by
    rw [hT2, ← pinch_conjTranspose, ahL_anti, pinch_neg]
  have hRherm : (T3 X)ᴴ = T3 X := by rw [hT3, hmL_herm]
  have hW := prod_unit (T1 X) (T2 X) hPanti hQanti
  have hW' := mul_eq_one_comm.mp hW
  have hYu : Yᴴ * Y = 1 := by rw [hYdef]; exact prod_unit A B hA hB
  have hexpR : NormedSpace.exp (T3 X) =
      (NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X))ᴴ * Y := by
    rw [← hfX, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hR2 : NormedSpace.exp (T3 X + T3 X) = 1 := by
    rw [Matrix.exp_add_of_commute _ _ (Commute.refl (T3 X))]
    have hRh : (NormedSpace.exp (T3 X))ᴴ = NormedSpace.exp (T3 X) := by
      rw [← Matrix.exp_conjTranspose, hRherm]
    calc NormedSpace.exp (T3 X) * NormedSpace.exp (T3 X)
        = (NormedSpace.exp (T3 X))ᴴ * NormedSpace.exp (T3 X) := by rw [hRh]
      _ = ((NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X))ᴴ * Y)ᴴ *
            ((NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X))ᴴ * Y) := by rw [hexpR]
      _ = Yᴴ * ((NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X)) *
            (NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X))ᴴ) * Y := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW', Matrix.mul_one, hYu]
  have hRR : ‖T3 X + T3 X‖ ≤ 1 / 2 := by
    calc ‖T3 X + T3 X‖ ≤ ‖T3 X‖ + ‖T3 X‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hR hR
      _ = 1 / 2 := by norm_num
  have hR0 : T3 X = 0 := by
    have h := norm_exp_sub_one_sub_le (T3 X + T3 X) (by linarith)
    rw [hR2, sub_self, zero_sub, norm_neg] at h
    have ht0 := norm_nonneg (T3 X + T3 X)
    have hRR' := hRR
    generalize hτ : ‖T3 X + T3 X‖ = τ at h hRR' ht0
    have hmul : τ * τ ≤ τ * (1 / 2) := mul_le_mul_of_nonneg_left hRR' ht0
    have hsq : τ ^ 2 = τ * τ := sq τ
    have h0' : τ = 0 := le_antisymm (by linarith) ht0
    have h0 : ‖T3 X + T3 X‖ = 0 := by rw [hτ]; exact h0'
    have h1 : T3 X + T3 X = 0 := norm_eq_zero.mp h0
    have h2 : (2 : ℂ) • T3 X = 0 := by rw [two_smul]; exact h1
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hY' : Y = NormedSpace.exp (T1 X) * NormedSpace.exp (T2 X) := by
    rw [← hfX, hR0, NormedSpace.exp_zero, Matrix.mul_one]
  have hXPQ : X = T1 X + T2 X := by
    have := hsum X
    rw [hR0, add_zero] at this
    exact this.symm
  have hE : ‖Y - 1 - X‖ ≤ κ * (‖T1 X‖ + ‖T2 X‖) ^ 2 := by
    have h := norm_exp_mul_exp_sub_le (T1 X) (T2 X) (by linarith) (by linarith)
    rw [← hY', ← hXPQ, ← hκ] at h
    exact h
  have hPQ : ‖T1 X‖ + ‖T2 X‖ ≤ 2 * N * ‖X‖ := by
    have h1 := T1.le_opNorm X
    have h2 := T2.le_opNorm X
    have h3 : ‖T1‖ * ‖X‖ ≤ N * ‖X‖ := mul_le_mul_of_nonneg_right hN1 (norm_nonneg _)
    have h4 : ‖T2‖ * ‖X‖ ≤ N * ‖X‖ := mul_le_mul_of_nonneg_right hN2 (norm_nonneg _)
    linarith
  have hXs : ‖X‖ ≤ c₁ * (κ + 1) * s := by
    calc ‖X‖ ≤ c₁ * ‖Y - 1‖ := hX
      _ ≤ c₁ * ((κ + 1) * s) := by gcongr
      _ = c₁ * (κ + 1) * s := by ring
  have hXAB : ‖X - (A + B)‖ ≤ K * s ^ 2 := by
    have hsplit : X - (A + B) = (Y - 1 - (A + B)) - (Y - 1 - X) := by abel
    rw [hsplit]
    have hPQ' : ‖T1 X‖ + ‖T2 X‖ ≤ 2 * N * (c₁ * (κ + 1) * s) :=
      hPQ.trans (by gcongr)
    have hPQ0 : 0 ≤ ‖T1 X‖ + ‖T2 X‖ := by positivity
    have hsq : (‖T1 X‖ + ‖T2 X‖) ^ 2 ≤ (2 * N * (c₁ * (κ + 1) * s)) ^ 2 :=
      pow_le_pow_left₀ hPQ0 hPQ' 2
    calc ‖(Y - 1 - (A + B)) - (Y - 1 - X)‖ ≤ ‖Y - 1 - (A + B)‖ + ‖Y - 1 - X‖ := norm_sub_le _ _
      _ ≤ κ * s ^ 2 + κ * (‖T1 X‖ + ‖T2 X‖) ^ 2 := add_le_add hY4 hE
      _ ≤ κ * s ^ 2 + κ * (2 * N * (c₁ * (κ + 1) * s)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq hκpos.le
          linarith
      _ = K * s ^ 2 := by rw [hK]; ring
  have hT1AB : T1 (A + B) = A + B := by
    have hah : ahL (A + B) = A + B := ahL_fix (A + B) (by rw [conjTranspose_add, hA, hB, neg_add])
    rw [hT1, hah, pinch_add, hpA, hpB, add_zero, sub_zero]
  have hMest : ‖T1 X - (A + B)‖ ≤ CH * s ^ 2 := by
    have h : T1 X - (A + B) = T1 (X - (A + B)) := by rw [map_sub, hT1AB]
    rw [h]
    have hK0 : 0 ≤ K * s ^ 2 := by positivity
    calc ‖T1 (X - (A + B))‖ ≤ ‖T1‖ * ‖X - (A + B)‖ := T1.le_opNorm _
      _ ≤ ‖T1‖ * (K * s ^ 2) := mul_le_mul_of_nonneg_left hXAB (norm_nonneg _)
      _ = (‖T1‖ * K) * s ^ 2 := by ring
      _ ≤ CH * s ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [hCH]; linarith
  refine ⟨T1 X, NormedSpace.exp (T2 X), hPanti, ?_, ?_, ?_, ?_, hMest⟩
  · rw [hT1, pinch_sub, pinch_pinch, sub_self]
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact (unit_of_anti (T2 X) hQanti).2
  · have hc : Commute (T2 X) ρ₀ := by
      rw [hT2]; exact pinch_comm ρ₀ μ e he (ahL X)
    exact hc.exp_left
  · rw [← hYdef]; exact hY'

end MainPart

end J50

/-- **Lemma J.50** (local splitting of products in `U(H)`). -/
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e) :
    ∃ s₀ CH : ℝ, 0 < s₀ ∧ 0 < CH ∧ ∀ A B : Matrix d d ℂ,
      Aᴴ = -A → pinch μ e A = 0 → Bᴴ = -B → pinch μ e B = 0 → opNorm A + opNorm B ≤ s₀ →
      ∃ (Mh h : Matrix d d ℂ), Mhᴴ = -Mh ∧ pinch μ e Mh = 0 ∧
        h ∈ Matrix.unitaryGroup d ℂ ∧ h * ρ₀ = ρ₀ * h ∧
        NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp Mh * h ∧
        opNorm (Mh - (A + B)) ≤ CH * (opNorm A + opNorm B) ^ 2 :=
  J50.main ρ₀ μ e he
