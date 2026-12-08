-- Prove2me | solution 1 for SmallBiasPRF.theorem_32
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:03:30.176494+00:00
-- url     : https://prove2.me/submissions/4c8d1e35-ee78-44e4-a3e1-fb155cfaa6c7

import Mathlib
import Definitions.hex_3d.hex_b1.Def_SmallBiasPRF_IsSpectralExpander

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator Matrix MatrixOrder

namespace T32

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

lemma psd_factor (M : Matrix Ω Ω ℝ) (hM : M.PosSemidef) :
    ∃ S : Matrix Ω Ω ℝ, Sᵀ = S ∧ S * S = M := by
  have h0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM
  refine ⟨CFC.sqrt M, ?_, CFC.sqrt_mul_sqrt_self M h0⟩
  have hsa : IsSelfAdjoint (CFC.sqrt M) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)
  have : (CFC.sqrt M)ᴴ = CFC.sqrt M := hsa
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- expansion of the squared norm of a real combination -/
lemma norm_comb_sq (a : Ω → ℝ) (g : Ω → E) :
    ‖∑ j, ((a j : ℝ) : 𝕜) • g j‖ ^ 2 =
      ∑ j, ∑ k, a j * a k * RCLike.re (inner 𝕜 (g j) (g k)) := by
  rw [← @inner_self_eq_norm_sq 𝕜, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
  ring

lemma rows_sq (B : Matrix Ω Ω ℝ) (g : Ω → E) :
    ∑ i, ‖∑ j, ((B i j : ℝ) : 𝕜) • g j‖ ^ 2 =
      ∑ j, ∑ k, (Bᵀ * B) j k * RCLike.re (inner 𝕜 (g j) (g k)) := by
  simp only [norm_comb_sq (𝕜 := 𝕜)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply]

/-- A real matrix bound lifts to Hilbert-space valued functions. -/
lemma lift (A : Matrix Ω Ω ℝ) (c : ℝ)
    (hA : ∀ x : Ω → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) (g : Ω → E) :
    ∑ i, ‖∑ j, ((A i j : ℝ) : 𝕜) • g j‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖g j‖ ^ 2 := by
  have hM : (c ^ 2 • (1 : Matrix Ω Ω ℝ) - Aᵀ * A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, smul_eq_mul]
      linarith [hA x]
  obtain ⟨S, hSt, hSS⟩ := psd_factor _ hM
  have h1 := rows_sq (𝕜 := 𝕜) S g
  rw [hSt, hSS] at h1
  have h2 := rows_sq (𝕜 := 𝕜) A g
  have h3 : ∑ j, ∑ k, (c ^ 2 • (1 : Matrix Ω Ω ℝ) - Aᵀ * A) j k *
        RCLike.re (inner 𝕜 (g j) (g k)) =
      c ^ 2 * ∑ j, ‖g j‖ ^ 2 - ∑ j, ∑ k, (Aᵀ * A) j k * RCLike.re (inner 𝕜 (g j) (g k)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [inner_self_eq_norm_sq]
  have h4 : 0 ≤ ∑ i, ‖∑ j, ((S i j : ℝ) : 𝕜) • g j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [h1, h3, ← h2] at h4
  linarith

end T32


namespace T32

set_option linter.unusedSectionVars false

section ops
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `L²(Ω; E)` -/
abbrev V (Ω : Type*) [Fintype Ω] (E : Type*) [NormedAddCommGroup E] : Type _ :=
  PiLp 2 (fun _ : Ω => E)

/-- pointwise application of operators -/
def Fop (φ : Ω → (E →L[𝕜] E)) : V Ω E →ₗ[𝕜] V Ω E where
  toFun g := WithLp.toLp 2 (fun y => φ y (g y))
  map_add' g h := by ext y; simp
  map_smul' t g := by ext y; simp

/-- `A ⊗ I` for a real matrix `A` -/
def Mop (A : Matrix Ω Ω ℝ) : V Ω E →ₗ[𝕜] V Ω E where
  toFun g := WithLp.toLp 2 (fun y => ∑ y', ((A y y' : ℝ) : 𝕜) • g y')
  map_add' g h := by ext y; simp [Finset.sum_add_distrib]
  map_smul' t g := by
    ext y
    show ∑ y', ((A y y' : ℝ) : 𝕜) • (t • g) y' = t • ∑ y', ((A y y' : ℝ) : 𝕜) • g y'
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [PiLp.smul_apply, smul_comm]

lemma Fop_apply (φ : Ω → (E →L[𝕜] E)) (g : V Ω E) (y : Ω) : Fop φ g y = φ y (g y) := rfl

lemma Mop_apply (A : Matrix Ω Ω ℝ) (g : V Ω E) (y : Ω) :
    Mop (𝕜 := 𝕜) A g y = ∑ y', ((A y y' : ℝ) : 𝕜) • g y' := rfl

lemma Fop_bd (φ : Ω → (E →L[𝕜] E)) (hφ : ∀ y, ‖φ y‖ ≤ 1) (g : V Ω E) : ‖Fop φ g‖ ≤ ‖g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Fop_apply]
  have h := (φ y).le_opNorm (g y)
  have h2 : ‖φ y (g y)‖ ≤ ‖g y‖ := h.trans (mul_le_of_le_one_left (norm_nonneg _) (hφ y))
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2


lemma nsq (y : Ω → ℝ) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ Ω)‖ ^ 2 = y ⬝ᵥ y := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma bridge1 (A : Matrix Ω Ω ℝ) (x : Ω → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have h0 : 0 ≤ ‖(EuclideanSpace.equiv Ω ℝ).symm (A *ᵥ (WithLp.toLp 2 x))‖ := norm_nonneg _
  have h2 := pow_le_pow_left₀ h0 h 2
  have e : ‖(EuclideanSpace.equiv Ω ℝ).symm (A *ᵥ (WithLp.toLp 2 x))‖ ^ 2
      = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := nsq (A *ᵥ x)
  rw [mul_pow, nsq x, e] at h2
  exact h2

/-- the averaging matrix -/
noncomputable def Um (Ω : Type*) [Fintype Ω] : Matrix Ω Ω ℝ := fun _ _ => (Fintype.card Ω : ℝ)⁻¹

lemma Um_mulVec (v : Ω → ℝ) (i : Ω) :
    (Um Ω *ᵥ v) i = (Fintype.card Ω : ℝ)⁻¹ * ∑ j, v j := by
  simp [Um, Matrix.mulVec, dotProduct, Finset.mul_sum]

lemma sum_shift_sq (w : Ω → ℝ) (t : ℝ) :
    ∑ i, (w i + t) * (w i + t) =
      ∑ i, w i * w i + 2 * t * ∑ i, w i + (Fintype.card Ω : ℝ) * t ^ 2 := by
  calc ∑ i, (w i + t) * (w i + t) = ∑ i, (w i * w i + 2 * t * w i + t ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]

lemma P_mulVec_sum (P : Matrix Ω Ω ℝ) (hsym : Pᵀ = P) (hrow : ∀ x, ∑ y, P x y = 1)
    (x : Ω → ℝ) : ∑ i, (P *ᵥ x) i = ∑ j, x j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  have h : ∑ i, P i j = 1 := by
    rw [← hrow j]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (congrFun hsym j) i
  rw [h, one_mul]

lemma U_scalar [Nonempty Ω] (x : Ω → ℝ) :
    (Um Ω *ᵥ x) ⬝ᵥ (Um Ω *ᵥ x) ≤ 1 ^ 2 * (x ⬝ᵥ x) := by
  have hc : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Ω)) (f := x)
  rw [Finset.card_univ] at h1
  simp only [dotProduct, Um_mulVec, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_pow,
    one_mul]
  have h2 : (Fintype.card Ω : ℝ) * (((Fintype.card Ω : ℝ)⁻¹ * (∑ j, x j)) *
      ((Fintype.card Ω : ℝ)⁻¹ * (∑ j, x j))) = (Fintype.card Ω : ℝ)⁻¹ * (∑ j, x j) ^ 2 := by
    field_simp
  have h3 : ∑ i, x i * x i = ∑ i, x i ^ 2 := Finset.sum_congr rfl fun i _ => (sq (x i)).symm
  rw [h2, h3, inv_mul_le_iff₀ hc]
  exact h1

lemma key_scalar [Nonempty Ω] (P : Matrix Ω Ω ℝ) (hsym : Pᵀ = P) (hrow : ∀ x, ∑ y, P x y = 1)
    (lam : ℝ) (hexp : ‖P - Um Ω‖ ≤ lam) (x : Ω → ℝ) :
    ((P - (1 - lam) • Um Ω) *ᵥ x) ⬝ᵥ ((P - (1 - lam) • Um Ω) *ᵥ x) ≤ lam ^ 2 * (x ⬝ᵥ x) := by
  have hc : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlam : 0 ≤ lam := (norm_nonneg _).trans hexp
  set c : ℝ := (Fintype.card Ω : ℝ) with hcdef
  set s : ℝ := ∑ j, x j with hs
  set m : ℝ := c⁻¹ * s with hm
  have hcm : c * m = s := by rw [hm]; field_simp
  have hz : ∀ i, ((P - Um Ω) *ᵥ (fun j => x j + -m)) i = (P *ᵥ x) i + -m := by
    intro i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Um_mulVec, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hs, ← hcdef]
    have h1 : (P *ᵥ fun j => x j + -m) i = (P *ᵥ x) i + -m := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hrow i, one_mul]
    rw [h1]
    have : c⁻¹ * (s + c * -m) = 0 := by
      rw [mul_neg, hcm, add_neg_cancel, mul_zero]
    rw [this, sub_zero]
  have hB : ∀ i, ((P - (1 - lam) • Um Ω) *ᵥ x) i = ((P *ᵥ x) i + -m) + lam * m := by
    intro i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, Um_mulVec, ← hs,
      ← hcdef, ← hm, smul_eq_mul]
    ring
  have hA := bridge1 (P - Um Ω) (fun j => x j + -m)
  have hn : ‖P - Um Ω‖ ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hexp 2
  have S1 : ∑ i, ((P *ᵥ x) i + -m) = 0 := by
    rw [Finset.sum_add_distrib, P_mulVec_sum P hsym hrow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hs, ← hcdef, mul_neg, hcm, add_neg_cancel]
  have e1 : ((P - (1 - lam) • Um Ω) *ᵥ x) ⬝ᵥ ((P - (1 - lam) • Um Ω) *ᵥ x) =
      ∑ i, ((P *ᵥ x) i + -m) * ((P *ᵥ x) i + -m) + c * (lam * m) ^ 2 := by
    simp only [dotProduct, hB]
    rw [sum_shift_sq, S1, mul_zero, add_zero]
  have e2 : ((P - Um Ω) *ᵥ (fun j => x j + -m)) ⬝ᵥ ((P - Um Ω) *ᵥ (fun j => x j + -m)) =
      ∑ i, ((P *ᵥ x) i + -m) * ((P *ᵥ x) i + -m) := by
    simp only [dotProduct, hz]
  have e3 : (fun j => x j + -m) ⬝ᵥ (fun j => x j + -m) = x ⬝ᵥ x - c * m ^ 2 := by
    simp only [dotProduct]
    rw [sum_shift_sq, ← hs, ← hcdef, ← hcm]
    ring
  rw [e2, e3] at hA
  rw [e1]
  have h5 : ‖P - Um Ω‖ ^ 2 * (x ⬝ᵥ x - c * m ^ 2) ≤ lam ^ 2 * (x ⬝ᵥ x - c * m ^ 2) := by
    refine mul_le_mul_of_nonneg_right hn ?_
    rw [← e3]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [hA, h5]

end ops
end T32


namespace T32

set_option linter.unusedSectionVars false

section vlevel
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

lemma Mop_bd (A : Matrix Ω Ω ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ x : Ω → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) (g : V Ω E) :
    ‖Mop (𝕜 := 𝕜) A g‖ ≤ c * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact lift (𝕜 := 𝕜) A c hA (fun y => g y)

lemma Uop_apply (g : V Ω E) (y : Ω) :
    Mop (𝕜 := 𝕜) (Um Ω) g y = ((Fintype.card Ω : 𝕜))⁻¹ • ∑ y', g y' := by
  rw [Mop_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  unfold Um
  rw [RCLike.ofReal_inv, RCLike.ofReal_natCast]

lemma Uop_bd (g : V Ω E) : ‖Mop (𝕜 := 𝕜) (Um Ω) g‖ ≤ ‖g‖ := by
  have h := Mop_bd (𝕜 := 𝕜) (Um Ω) 1 zero_le_one U_scalar g
  rwa [one_mul] at h

lemma Mop_sub_smul (P : Matrix Ω Ω ℝ) (t : ℝ) (g : V Ω E) :
    Mop (𝕜 := 𝕜) (P - t • Um Ω) g = Mop (𝕜 := 𝕜) P g - ((t : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g := by
  ext y
  rw [Mop_apply, PiLp.sub_apply, PiLp.smul_apply, Mop_apply, Mop_apply, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RCLike.ofReal_sub, RCLike.ofReal_mul,
    sub_smul, mul_smul]

/-- A "letter": an operator of the form `(1 - l) Ũ + R` with `‖R‖ ≤ l ≤ lam`. -/
def Letter (lam : ℝ) (X : V Ω E →ₗ[𝕜] V Ω E) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧ l ≤ lam ∧
    ∀ g, ‖X g - ((1 - l : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g‖ ≤ l * ‖g‖

lemma letter_U (lam : ℝ) (hlam : 0 ≤ lam) :
    Letter (E := E) lam (Mop (𝕜 := 𝕜) (Um Ω)) :=
  ⟨0, le_rfl, hlam, fun g => by simp⟩

lemma letter_P (P : Matrix Ω Ω ℝ) (hsym : Pᵀ = P) (hrow : ∀ x, ∑ y, P x y = 1) (lam : ℝ)
    (hexp : ‖P - Um Ω‖ ≤ lam) : Letter (E := E) lam (Mop (𝕜 := 𝕜) P) := by
  have hlam : 0 ≤ lam := (norm_nonneg _).trans hexp
  refine ⟨lam, hlam, le_rfl, fun g => ?_⟩
  rw [← Mop_sub_smul]
  exact Mop_bd _ lam hlam (key_scalar P hsym hrow lam hexp) g

lemma letter_bd (lam : ℝ) (hlam1 : lam ≤ 1) (X : V Ω E →ₗ[𝕜] V Ω E) (hX : Letter lam X)
    (g : V Ω E) : ‖X g‖ ≤ ‖g‖ := by
  obtain ⟨l, hl0, hl, h⟩ := hX
  have e : X g = (X g - ((1 - l : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g) +
      ((1 - l : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g := by rw [sub_add_cancel]
  have h2 : ‖((1 - l : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g‖ ≤ (1 - l) * ‖g‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (Uop_bd g) (by linarith)
  calc ‖X g‖ ≤ ‖X g - ((1 - l : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g‖ +
        ‖((1 - l : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g‖ := by
        conv_lhs => rw [e]
        exact norm_add_le _ _
    _ ≤ l * ‖g‖ + (1 - l) * ‖g‖ := add_le_add (h g) h2
    _ = ‖g‖ := by ring

lemma UFU (φ : Ω → (E →L[𝕜] E)) (γ : ℝ)
    (hγ : ‖((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ y‖ ≤ γ) (g : V Ω E) :
    ‖Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (Mop (𝕜 := 𝕜) (Um Ω) g))‖ ≤ γ * ‖g‖ := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hγ
  have hc : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  set u : E := ((Fintype.card Ω : 𝕜))⁻¹ • ∑ y', g y' with hu
  have h1 : ∀ y, Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (Mop (𝕜 := 𝕜) (Um Ω) g)) y =
      (((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ y) u := by
    intro y
    rw [Uop_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Fop_apply, Uop_apply]
  have h2 : ‖Mop (𝕜 := 𝕜) (Um Ω) g‖ ^ 2 = (Fintype.card Ω : ℝ) * ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Uop_apply, ← hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : ‖Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (Mop (𝕜 := 𝕜) (Um Ω) g))‖ ^ 2 ≤
      γ ^ 2 * ‖Mop (𝕜 := 𝕜) (Um Ω) g‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 := (((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ y).le_opNorm u
    have h5 : ‖(((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ y) u‖ ≤ γ * ‖u‖ :=
      h4.trans (mul_le_mul_of_nonneg_right hγ (norm_nonneg _))
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [mul_pow] at h6
    calc (Fintype.card Ω : ℝ) * ‖(((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ y) u‖ ^ 2
        ≤ (Fintype.card Ω : ℝ) * (γ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left h6 hc
      _ = γ ^ 2 * ((Fintype.card Ω : ℝ) * ‖u‖ ^ 2) := by ring
  have h7 : ‖Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (Mop (𝕜 := 𝕜) (Um Ω) g))‖ ≤
      γ * ‖Mop (𝕜 := 𝕜) (Um Ω) g‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hγ0 (norm_nonneg _))
    rw [mul_pow]
    exact h3
  exact h7.trans (mul_le_mul_of_nonneg_left (Uop_bd g) hγ0)

lemma block (lam γ : ℝ) (hlam1 : lam ≤ 1) (hγ1 : γ ≤ 1) (φ : Ω → (E →L[𝕜] E))
    (hφ : ∀ y, ‖φ y‖ ≤ 1) (hγ : ‖((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ y‖ ≤ γ)
    (X1 X2 : V Ω E →ₗ[𝕜] V Ω E) (h1 : Letter lam X1) (h2 : Letter lam X2) (g : V Ω E) :
    ‖X1 (Fop φ (X2 g))‖ ≤ (1 - (1 - lam) ^ 2 * (1 - γ)) * ‖g‖ := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hγ
  have hw : ‖Fop φ (X2 g)‖ ≤ ‖g‖ := (Fop_bd φ hφ _).trans (letter_bd lam hlam1 X2 h2 g)
  have hX1 := h1
  obtain ⟨l1, hl10, hl1, hr1⟩ := h1
  obtain ⟨l2, hl20, hl2, hr2⟩ := h2
  have hr2g := hr2 g
  have e2 : X2 g = ((1 - l2 : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g +
      (X2 g - ((1 - l2 : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g) := by rw [add_sub_cancel]
  have eUw : Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (X2 g)) =
      ((1 - l2 : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (Mop (𝕜 := 𝕜) (Um Ω) g)) +
      Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (X2 g - ((1 - l2 : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) g)) := by
    conv_lhs => rw [e2]
    rw [map_add, map_smul, map_add, map_smul]
  have hUw : ‖Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (X2 g))‖ ≤ (1 - l2) * (γ * ‖g‖) + l2 * ‖g‖ := by
    rw [eUw]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (UFU φ γ hγ g) (by linarith)
    · exact ((Uop_bd _).trans (Fop_bd φ hφ _)).trans hr2g
  have hr1w := hr1 (Fop φ (X2 g))
  have e1 : X1 (Fop φ (X2 g)) =
      (X1 (Fop φ (X2 g)) - ((1 - l1 : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (X2 g))) +
      ((1 - l1 : ℝ) : 𝕜) • Mop (𝕜 := 𝕜) (Um Ω) (Fop φ (X2 g)) := by rw [sub_add_cancel]
  have h3 : ‖X1 (Fop φ (X2 g))‖ ≤ l1 * ‖g‖ + (1 - l1) * ((1 - l2) * (γ * ‖g‖) + l2 * ‖g‖) := by
    conv_lhs => rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hr1w.trans (mul_le_mul_of_nonneg_left hw hl10)
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hUw (by linarith)
  have hprod : (1 - lam) ^ 2 ≤ (1 - l1) * (1 - l2) := by nlinarith
  have hg : 0 ≤ ‖g‖ := norm_nonneg _
  have h4 : l1 * ‖g‖ + (1 - l1) * ((1 - l2) * (γ * ‖g‖) + l2 * ‖g‖) =
      (1 - (1 - l1) * (1 - l2) * (1 - γ)) * ‖g‖ := by ring
  rw [h4] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hg)
  nlinarith [mul_le_mul_of_nonneg_right hprod (by linarith : (0:ℝ) ≤ 1 - γ)]

end vlevel
end T32

namespace T32

set_option linter.unusedSectionVars false

section walk
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- the alternating product `F₀ P̃ F₁ P̃ ⋯ P̃ F_d` -/
def Op (P : Matrix Ω Ω ℝ) : (d : ℕ) → (Fin (d + 1) → Ω → (E →L[𝕜] E)) → (V Ω E →ₗ[𝕜] V Ω E)
  | 0, φ => Fop (φ 0)
  | d + 1, φ => Fop (φ 0) ∘ₗ Mop P ∘ₗ Op P d (fun j => φ j.succ)

lemma Op_zero (P : Matrix Ω Ω ℝ) (φ : Fin 1 → Ω → (E →L[𝕜] E)) :
    Op P 0 φ = Fop (φ 0) := rfl

lemma Op_succ (P : Matrix Ω Ω ℝ) (d : ℕ) (φ : Fin (d + 2) → Ω → (E →L[𝕜] E)) (g : V Ω E) :
    Op P (d + 1) φ g = Fop (φ 0) (Mop (𝕜 := 𝕜) P (Op P d (fun j => φ j.succ) g)) := rfl

/-- path weight -/
def wtl (P : Matrix Ω Ω ℝ) (m : ℕ) (y : Fin m → Ω) : ℝ :=
  ∏ i : Fin m, if h : i.val + 1 < m then P (y i) (y ⟨i.val + 1, h⟩) else 1

lemma wtl_one (P : Matrix Ω Ω ℝ) (y : Fin 1 → Ω) : wtl P 1 y = 1 := by
  simp [wtl]

lemma wtl_cons (P : Matrix Ω Ω ℝ) (d : ℕ) (a : Ω) (y : Fin (d + 1) → Ω) :
    wtl P (d + 2) (Fin.cons a y : Fin (d + 2) → Ω) = P a (y 0) * wtl P (d + 1) y := by
  unfold wtl
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i.val + 1 < d + 1
  · have h' : (i.succ : Fin (d + 2)).val + 1 < d + 2 := by simp; omega
    rw [dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ (i.succ : Fin (d + 2)).val + 1 < d + 2 := by simp; omega
    rw [dif_neg h, dif_neg h']

/-- constant function -/
def iota (v : E) : V Ω E := WithLp.toLp 2 (fun _ => v)

lemma iota_apply (v : E) (y : Ω) : (iota v : V Ω E) y = v := rfl

lemma sum_cons {M : Type*} [AddCommMonoid M] (d : ℕ) (F : (Fin (d + 1) → Ω) → M) :
    ∑ y : Fin (d + 1) → Ω, F y = ∑ a : Ω, ∑ y' : Fin d → Ω, F (Fin.cons a y') := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Ω)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma walk_eq (P : Matrix Ω Ω ℝ) : ∀ (d : ℕ) (φ : Fin (d + 1) → Ω → (E →L[𝕜] E)) (v : E) (a : Ω),
    Op P d φ (iota v) a = ∑ y' : Fin d → Ω,
      ((wtl P (d + 1) (Fin.cons a y' : Fin (d + 1) → Ω) : ℝ) : 𝕜) •
        (List.ofFn fun j => φ j ((Fin.cons a y' : Fin (d + 1) → Ω) j)).prod v := by
  intro d
  induction d with
  | zero =>
    intro φ v a
    rw [Op_zero, Fop_apply, iota_apply]
    simp [wtl_one]
  | succ d ih =>
    intro φ v a
    rw [Op_succ, Fop_apply, Mop_apply, sum_cons, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun y'' _ => ?_
    have e : (List.ofFn fun j => φ j ((Fin.cons a (Fin.cons b y'' : Fin (d + 1) → Ω) :
          Fin (d + 2) → Ω) j)).prod =
        φ 0 a * (List.ofFn fun j : Fin (d + 1) =>
          φ j.succ ((Fin.cons b y'' : Fin (d + 1) → Ω) j)).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    rw [wtl_cons, e, ContinuousLinearMap.mul_apply, map_smul, map_smul, smul_smul,
      ← RCLike.ofReal_mul]
    rfl

lemma iota_norm_sq (v : E) : ‖(iota v : V Ω E)‖ ^ 2 = (Fintype.card Ω : ℝ) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [iota_apply]

lemma card_ne : ((Fintype.card Ω : 𝕜)) ≠ 0 := by
  have : Fintype.card Ω ≠ 0 := Fintype.card_ne_zero
  exact_mod_cast this

lemma U_iota (v : E) : Mop (𝕜 := 𝕜) (Um Ω) (iota v) = (iota v : V Ω E) := by
  ext y
  rw [Uop_apply]
  simp only [iota_apply, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ card_ne, one_smul]

/-- the walk average, lifted to constants -/
lemma walk_iota (P : Matrix Ω Ω ℝ) (d : ℕ) (φ : Fin (d + 1) → Ω → (E →L[𝕜] E)) (v : E) :
    (iota ((∑ y : Fin (d + 1) → Ω, ((((Fintype.card Ω : ℝ)⁻¹ * wtl P (d + 1) y : ℝ)) : 𝕜) •
        (List.ofFn fun j => φ j (y j)).prod) v) : V Ω E) =
      Mop (𝕜 := 𝕜) (Um Ω) (Op P d φ (Mop (𝕜 := 𝕜) (Um Ω) (iota v))) := by
  ext y
  rw [U_iota, Uop_apply, iota_apply, ContinuousLinearMap.sum_apply, sum_cons, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [walk_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [ContinuousLinearMap.smul_apply, smul_smul, RCLike.ofReal_mul, RCLike.ofReal_inv,
    RCLike.ofReal_natCast]

end walk

section greedy
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- the shifted index set -/
def shiftJ {d : ℕ} (J : Finset (Fin (d + 2))) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i => i.succ ∈ J

lemma mem_shiftJ {d : ℕ} (J : Finset (Fin (d + 2))) (i : Fin (d + 1)) :
    i ∈ shiftJ J ↔ i.succ ∈ J := by simp [shiftJ]

lemma card_shiftJ {d : ℕ} (J : Finset (Fin (d + 2))) :
    J.card = (if (0 : Fin (d + 2)) ∈ J then 1 else 0) + (shiftJ J).card := by
  have h1 : J.card = ∑ i : Fin (d + 2), if i ∈ J then 1 else 0 := by simp
  rw [h1, Fin.sum_univ_succ]
  congr 1
  simp [shiftJ]

lemma rpow_anti (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    θ ^ y ≤ θ ^ x := Real.rpow_le_rpow_of_exponent_ge' h0 h1 hx hxy

lemma greedy (P : Matrix Ω Ω ℝ) (lam γ : ℝ) (hlam1 : lam ≤ 1) (hγ1 : γ ≤ 1) (hγ0 : 0 ≤ γ)
    (hP : Letter (𝕜 := 𝕜) (E := E) lam (Mop (𝕜 := 𝕜) P)) :
    ∀ (d : ℕ) (φ : Fin (d + 1) → Ω → (E →L[𝕜] E)) (_ : ∀ j y, ‖φ j y‖ ≤ 1)
      (J : Finset (Fin (d + 1)))
      (_ : ∀ j ∈ J, ‖((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ j y‖ ≤ γ),
      (∀ (X : V Ω E →ₗ[𝕜] V Ω E), Letter lam X → ∀ g : V Ω E,
        ‖X (Op P d φ (Mop (𝕜 := 𝕜) (Um Ω) g))‖ ≤
          (1 - (1 - lam) ^ 2 * (1 - γ)) ^ ((J.card : ℝ) / 2) * ‖g‖) ∧
      (∀ g : V Ω E, ‖Op P d φ (Mop (𝕜 := 𝕜) (Um Ω) g)‖ ≤
          (1 - (1 - lam) ^ 2 * (1 - γ)) ^ (((J.card - 1 : ℕ) : ℝ) / 2) * ‖g‖) := by
  have hlam0 : 0 ≤ lam := by
    obtain ⟨l, hl0, hl, _⟩ := hP
    linarith
  set θ : ℝ := 1 - (1 - lam) ^ 2 * (1 - γ) with hθ
  have hθ0 : 0 ≤ θ := by
    have h1 : (1 - lam) ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 - lam) ^ 2 * (1 - γ) ≤ 1 := by nlinarith [sq_nonneg (1 - lam)]
    linarith
  have hθ1 : θ ≤ 1 := by
    have : 0 ≤ (1 - lam) ^ 2 * (1 - γ) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  intro d
  induction d with
  | zero =>
    intro φ hφ J hJ
    have hcard : J.card ≤ 1 := by
      have := Finset.card_le_univ J
      simpa using this
    constructor
    · intro X hX g
      rw [Op_zero]
      by_cases h0 : (0 : Fin 1) ∈ J
      · have hb := block lam γ hlam1 hγ1 (φ 0) (hφ 0) (hJ 0 h0) X _ hX (letter_U lam hlam0) g
        refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have h2 : θ ^ ((J.card : ℝ) / 2) ≥ θ ^ (1 : ℝ) := by
          refine rpow_anti θ hθ0 hθ1 _ _ (by positivity) ?_
          have : (J.card : ℝ) ≤ 1 := by exact_mod_cast hcard
          linarith
        rw [Real.rpow_one] at h2
        exact h2
      · have hJ0 : J.card = 0 := by
          rw [Finset.card_eq_zero]
          ext i
          have : i = 0 := Fin.ext (by omega)
          subst this
          simp [h0]
        rw [hJ0, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
        exact (letter_bd lam hlam1 X hX _).trans
          ((Fop_bd _ (hφ 0) _).trans (Uop_bd g))
    · intro g
      have hJ0 : J.card - 1 = 0 := by omega
      rw [Op_zero, hJ0, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
      exact (Fop_bd _ (hφ 0) _).trans (Uop_bd g)
  | succ d ih =>
    intro φ hφ J hJ
    have hφ' : ∀ (j : Fin (d + 1)) y, ‖φ j.succ y‖ ≤ 1 := fun j y => hφ j.succ y
    have hJ' : ∀ j ∈ shiftJ J, ‖((Fintype.card Ω : 𝕜))⁻¹ • ∑ y, φ j.succ y‖ ≤ γ :=
      fun j hj => hJ j.succ ((mem_shiftJ J j).mp hj)
    obtain ⟨ihA, ihB⟩ := ih (fun j => φ j.succ) hφ' (shiftJ J) hJ'
    have hc := card_shiftJ J
    have hAP : ∀ g : V Ω E,
        ‖Mop (𝕜 := 𝕜) P (Op P d (fun j => φ j.succ) (Mop (𝕜 := 𝕜) (Um Ω) g))‖ ≤
          θ ^ (((shiftJ J).card : ℝ) / 2) * ‖g‖ := fun g => ihA _ hP g
    constructor
    · intro X hX g
      rw [Op_succ]
      by_cases h0 : (0 : Fin (d + 2)) ∈ J
      · rw [if_pos h0] at hc
        have hb := block lam γ hlam1 hγ1 (φ 0) (hφ 0) (hJ 0 h0) X _ hX hP
          (Op P d (fun j => φ j.succ) (Mop (𝕜 := 𝕜) (Um Ω) g))
        have hB := ihB g
        have h3 : θ * θ ^ ((((shiftJ J).card - 1 : ℕ) : ℝ) / 2) ≤ θ ^ ((J.card : ℝ) / 2) := by
          have e : θ * θ ^ ((((shiftJ J).card - 1 : ℕ) : ℝ) / 2) =
              θ ^ (1 + (((shiftJ J).card - 1 : ℕ) : ℝ) / 2) := by
            rw [Real.rpow_add' hθ0 (by positivity), Real.rpow_one]
          rw [e]
          refine rpow_anti θ hθ0 hθ1 _ _ (by positivity) ?_
          rw [hc]
          push_cast
          have : ((shiftJ J).card : ℝ) ≤ (((shiftJ J).card - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : (shiftJ J).card ≤ ((shiftJ J).card - 1) + 1)
          linarith
        calc _ ≤ θ * ‖Op P d (fun j => φ j.succ) (Mop (𝕜 := 𝕜) (Um Ω) g)‖ := hb
          _ ≤ θ * (θ ^ ((((shiftJ J).card - 1 : ℕ) : ℝ) / 2) * ‖g‖) :=
              mul_le_mul_of_nonneg_left hB hθ0
          _ = (θ * θ ^ ((((shiftJ J).card - 1 : ℕ) : ℝ) / 2)) * ‖g‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      · rw [if_neg h0, zero_add] at hc
        rw [hc]
        exact (letter_bd lam hlam1 X hX _).trans ((Fop_bd _ (hφ 0) _).trans (hAP g))
    · intro g
      rw [Op_succ]
      refine ((Fop_bd _ (hφ 0) _).trans (hAP g)).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine rpow_anti θ hθ0 hθ1 _ _ (by positivity) ?_
      have : (((J.card - 1 : ℕ)) : ℝ) ≤ ((shiftJ J).card : ℝ) := by
        exact_mod_cast (by split_ifs at hc <;> omega : J.card - 1 ≤ (shiftJ J).card)
      linarith

end greedy
end T32

namespace T32

open SmallBiasPRF in
lemma adj_sym {Ω₀ : Type*} [Fintype Ω₀] [DecidableEq Ω₀] {d₀ : ℕ} (NB₀ : Ω₀ → Fin d₀ → Ω₀)
    (hund : IsUndirected NB₀) : (adjMatrix NB₀)ᵀ = adjMatrix NB₀ := by
  ext x y
  rw [Matrix.transpose_apply]
  unfold adjMatrix
  rw [hund y x]

open SmallBiasPRF in
lemma adj_row {Ω₀ : Type*} [Fintype Ω₀] [DecidableEq Ω₀] {d₀ : ℕ} [NeZero d₀]
    (NB₀ : Ω₀ → Fin d₀ → Ω₀) (x : Ω₀) : ∑ y, adjMatrix NB₀ x y = 1 := by
  unfold adjMatrix
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h : ∑ y : Ω₀, (Finset.univ.filter fun e => NB₀ x e = y).card = d₀ := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin d₀)))
      (t := (Finset.univ : Finset Ω₀)) (f := NB₀ x) (fun _ _ => Finset.mem_univ _)
    rw [← this, Finset.card_univ, Fintype.card_fin]
  rw [h]
  have : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
  exact div_self this

end T32

open SmallBiasPRF in
theorem solution {Ω₀ : Type*} [Fintype Ω₀] [DecidableEq Ω₀] [Nonempty Ω₀] {d₀ : ℕ} [NeZero d₀]
    (NB₀ : Ω₀ → Fin d₀ → Ω₀) (hund : IsUndirected NB₀) (lam₀ : ℝ)
    (hspec : IsSpectralExpander NB₀ lam₀) (hlam₀ : lam₀ ≤ 1) (m : ℕ) (hm : 1 ≤ m)
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (f : Fin m → Ω₀ → (E →L[𝕜] E)) (hf : ∀ j y, ‖f j y‖ ≤ 1)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (J₀ : Finset (Fin m)) (hJ₀ : J₀.Nonempty)
    (hJ : ∀ j ∈ J₀, ‖((Fintype.card Ω₀ : 𝕜)⁻¹) • ∑ y, f j y‖ ≤ γ) :
    ‖∑ y : Fin m → Ω₀, ((walkLaw NB₀ m y : ℝ) : 𝕜) • (List.ofFn fun j => f j (y j)).prod‖ ≤
      (1 - (1 - lam₀) ^ 2 * (1 - γ)) ^ ((J₀.card : ℝ) / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hexp : ‖adjMatrix NB₀ - T32.Um Ω₀‖ ≤ lam₀ := hspec
  have hP : T32.Letter (𝕜 := 𝕜) (E := E) lam₀ (T32.Mop (𝕜 := 𝕜) (adjMatrix NB₀)) :=
    T32.letter_P _ (T32.adj_sym NB₀ hund) (T32.adj_row NB₀) lam₀ hexp
  have hlam0 : 0 ≤ lam₀ := (norm_nonneg _).trans hexp
  have hK : 0 ≤ (1 - (1 - lam₀) ^ 2 * (1 - γ)) ^ ((J₀.card : ℝ) / 2) := by
    refine Real.rpow_nonneg ?_ _
    have h1 : (1 - lam₀) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - lam₀)]
  obtain ⟨hA, -⟩ := T32.greedy (𝕜 := 𝕜) (E := E) (adjMatrix NB₀) lam₀ γ hlam₀ hγ₁ hγ₀ hP d f hf J₀ hJ
  have hc : (0 : ℝ) < (Fintype.card Ω₀ : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  have hw : (∑ y : Fin (d + 1) → Ω₀, ((walkLaw NB₀ (d + 1) y : ℝ) : 𝕜) •
      (List.ofFn fun j => f j (y j)).prod) =
      ∑ y : Fin (d + 1) → Ω₀, ((((Fintype.card Ω₀ : ℝ)⁻¹ * T32.wtl (adjMatrix NB₀) (d + 1) y : ℝ)) : 𝕜) •
        (List.ofFn fun j => f j (y j)).prod := rfl
  rw [hw]
  have h1 := hA _ (T32.letter_U lam₀ hlam0) (T32.iota v)
  rw [← T32.walk_iota] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, T32.iota_norm_sq, T32.iota_norm_sq] at h2
  refine le_of_sq_le_sq ?_ (mul_nonneg hK (norm_nonneg _))
  rw [mul_pow]
  have h3 : (Fintype.card Ω₀ : ℝ) * ‖(∑ y : Fin (d + 1) → Ω₀,
      ((((Fintype.card Ω₀ : ℝ)⁻¹ * T32.wtl (adjMatrix NB₀) (d + 1) y : ℝ)) : 𝕜) •
        (List.ofFn fun j => f j (y j)).prod) v‖ ^ 2 ≤ (Fintype.card Ω₀ : ℝ) *
      (((1 - (1 - lam₀) ^ 2 * (1 - γ)) ^ ((J₀.card : ℝ) / 2)) ^ 2 * ‖v‖ ^ 2) := by
    refine h2.trans (le_of_eq ?_)
    ring
  exact le_of_mul_le_mul_left h3 hc
