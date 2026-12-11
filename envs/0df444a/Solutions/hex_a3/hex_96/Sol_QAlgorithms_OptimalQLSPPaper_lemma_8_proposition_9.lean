-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.lemma_8_proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T20:17:21.252968+00:00
-- url     : https://prove2.me/submissions/a30ebabc-5dc0-4e8b-af55-5e84a12275eb

import Mathlib
import Definitions.hex_02.hex_8f.Def_QAlgorithms_OptimalQLSPPaper_EnlargedSystem
import Theorems.hex_c3.hex_5a.Thm_QAlgorithms_OptimalQLSPPaper_proposition_7

set_option autoImplicit false

open scoped Matrix ComplexConjugate

namespace Lemma8Prop9Proof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped ComplexOrder Matrix.Norms.L2Operator

private lemma specNorm_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    specNorm (1 : Matrix ι ι ℂ) = 1 := by
  change ‖(1 : Matrix ι ι ℂ)‖ = 1
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]

private lemma rowSupport_card {N d : ℕ} {ν : Fin N → Fin d → Fin N}
    (hν_inj : ∀ i, Function.Injective (ν i)) (j : Fin N) :
    (rowSupport ν j).card = d := by
  unfold rowSupport
  rw [Finset.card_image_of_injective _ (hν_inj j), Finset.card_fin]

private lemma col_sq_sum_le_specNorm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    ∑ i : Fin N, ‖A i j‖ ^ 2 ≤ specNorm A ^ 2 := by
  let e : EuclideanSpace ℂ (Fin N) := PiLp.single 2 j (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hmv : ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ≤ specNorm A := by
    have hle := A.l2_opNorm_mulVec e
    change ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ≤ specNorm A * ‖e‖ at hle
    simpa [he] using hle
  have hsq : ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ^ 2 ≤ specNorm A ^ 2 :=
    by nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))]
  have hcol : ∑ i : Fin N, ‖A i j‖ ^ 2 =
      ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (A *ᵥ WithLp.ofLp e) i = A i j := by
      change (A *ᵥ Pi.single j (1 : ℂ)) i = A i j
      rw [Matrix.mulVec_single_one]
      rfl
    simp [h1]
  linarith

private lemma entry_norm_le_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (h1 : specNorm A ≤ 1) (i j : Fin N) : ‖A i j‖ ≤ 1 := by
  have hsq : ‖A i j‖ ^ 2 ≤ 1 := by
    calc ‖A i j‖ ^ 2 ≤ ∑ i' : Fin N, ‖A i' j‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ‖A i' j‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
      _ ≤ specNorm A ^ 2 := col_sq_sum_le_specNorm_sq A j
      _ ≤ 1 ^ 2 := by nlinarith [show 0 ≤ specNorm A from norm_nonneg A]
      _ = 1 := one_pow 2
  nlinarith [norm_nonneg (A i j)]

private lemma one_le_kappa {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} {kappa : ℝ}
    (hA : IsUnit A) (h1 : specNorm A ≤ 1) (hk : specNorm A⁻¹ ≤ kappa) :
    1 ≤ kappa := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have h1le : (1 : ℝ) ≤ specNorm A * specNorm A⁻¹ := by
    calc (1 : ℝ) = specNorm (1 : Matrix (Fin N) (Fin N) ℂ) := specNorm_one_eq_one.symm
      _ = specNorm (A * A⁻¹) := by rw [hAAinv]
      _ ≤ specNorm A * specNorm A⁻¹ := Matrix.l2_opNorm_mul A A⁻¹
  have hnnA : 0 ≤ specNorm A := norm_nonneg A
  have hnnAi : 0 ≤ specNorm A⁻¹ := norm_nonneg A⁻¹
  nlinarith

private lemma euclidean_sum_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (x : EuclideanSpace ℂ (α ⊕ β)) :
    ‖x‖ ^ 2 =
      ‖(WithLp.toLp 2 (fun a : α => x (Sum.inl a)) : EuclideanSpace ℂ α)‖ ^ 2 +
      ‖(WithLp.toLp 2 (fun b : β => x (Sum.inr b)) : EuclideanSpace ℂ β)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

private lemma specNorm_le_of_mulVec_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ n,
      ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ m)‖ ≤ C * ‖x‖) :
    specNorm A ≤ C := by
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma specNorm_fromBlocks_le {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ]
    (A : Matrix α γ ℂ) (B : Matrix α δ ℂ) (C : Matrix β γ ℂ) (D : Matrix β δ ℂ) :
    specNorm (Matrix.fromBlocks A B C D) ≤
      Real.sqrt (specNorm A ^ 2 + specNorm B ^ 2 + specNorm C ^ 2 + specNorm D ^ 2) := by
  refine specNorm_le_of_mulVec_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set x₁ : EuclideanSpace ℂ γ := WithLp.toLp 2 (fun i => x (Sum.inl i))
  set x₂ : EuclideanSpace ℂ δ := WithLp.toLp 2 (fun j => x (Sum.inr j))
  have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := euclidean_sum_norm_sq x
  set y₁ : EuclideanSpace ℂ α :=
    WithLp.toLp 2 (A *ᵥ WithLp.ofLp x₁) + WithLp.toLp 2 (B *ᵥ WithLp.ofLp x₂)
  set y₂ : EuclideanSpace ℂ β :=
    WithLp.toLp 2 (C *ᵥ WithLp.ofLp x₁) + WithLp.toLp 2 (D *ᵥ WithLp.ofLp x₂)
  set y : EuclideanSpace ℂ (α ⊕ β) := WithLp.toLp 2 (Matrix.fromBlocks A B C D *ᵥ WithLp.ofLp x)
  have hy_inl : ∀ i : α, y (Sum.inl i) = y₁ i := fun i => by
    simp [y, y₁, Matrix.fromBlocks_mulVec, x₁, x₂, Function.comp_def]
  have hy_inr : ∀ j : β, y (Sum.inr j) = y₂ j := fun j => by
    simp [y, y₂, Matrix.fromBlocks_mulVec, x₁, x₂, Function.comp_def]
  have hy_sq : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hy_inl, hy_inr]
  have hAx₁ : ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x₁) : EuclideanSpace ℂ α)‖ ≤ specNorm A * ‖x₁‖ :=
    A.l2_opNorm_mulVec x₁
  have hBx₂ : ‖(WithLp.toLp 2 (B *ᵥ WithLp.ofLp x₂) : EuclideanSpace ℂ α)‖ ≤ specNorm B * ‖x₂‖ :=
    B.l2_opNorm_mulVec x₂
  have hCx₁ : ‖(WithLp.toLp 2 (C *ᵥ WithLp.ofLp x₁) : EuclideanSpace ℂ β)‖ ≤ specNorm C * ‖x₁‖ :=
    C.l2_opNorm_mulVec x₁
  have hDx₂ : ‖(WithLp.toLp 2 (D *ᵥ WithLp.ofLp x₂) : EuclideanSpace ℂ β)‖ ≤ specNorm D * ‖x₂‖ :=
    D.l2_opNorm_mulVec x₂
  have hy₁ : ‖y₁‖ ≤ specNorm A * ‖x₁‖ + specNorm B * ‖x₂‖ :=
    (norm_add_le _ _).trans (add_le_add hAx₁ hBx₂)
  have hy₂ : ‖y₂‖ ≤ specNorm C * ‖x₁‖ + specNorm D * ‖x₂‖ :=
    (norm_add_le _ _).trans (add_le_add hCx₁ hDx₂)
  have hy₁_sq : ‖y₁‖ ^ 2 ≤ (specNorm A ^ 2 + specNorm B ^ 2) * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
    have h1 : ‖y₁‖ ^ 2 ≤ (specNorm A * ‖x₁‖ + specNorm B * ‖x₂‖) ^ 2 := by
      nlinarith [norm_nonneg y₁]
    nlinarith [sq_nonneg (specNorm A * ‖x₂‖ - specNorm B * ‖x₁‖)]
  have hy₂_sq : ‖y₂‖ ^ 2 ≤ (specNorm C ^ 2 + specNorm D ^ 2) * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
    have h2 : ‖y₂‖ ^ 2 ≤ (specNorm C * ‖x₁‖ + specNorm D * ‖x₂‖) ^ 2 := by
      nlinarith [norm_nonneg y₂]
    nlinarith [sq_nonneg (specNorm C * ‖x₂‖ - specNorm D * ‖x₁‖)]
  refine (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hy_sq, hx]
  linarith

private lemma star_dotProduct_self {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    star z ⬝ᵥ z = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

private lemma specNorm_enlF_conjTranspose_le_one {N d : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hF_psd : (1 - (enlF A ν)ᴴ * enlF A ν).PosSemidef) :
    specNorm (enlF A ν)ᴴ ≤ 1 := by
  have hF_le : specNorm (enlF A ν) ≤ 1 := by
    refine specNorm_le_of_mulVec_bound (enlF A ν) zero_le_one fun x => ?_
    have hnn := hF_psd.dotProduct_mulVec_nonneg (WithLp.ofLp x)
    have hvec_star : star (WithLp.ofLp x) ᵥ* (enlF A ν)ᴴ = star (enlF A ν *ᵥ WithLp.ofLp x) := by
      rw [Matrix.vecMul_conjTranspose, star_star]
    have hexpand : star (WithLp.ofLp x) ⬝ᵥ ((1 - (enlF A ν)ᴴ * enlF A ν) *ᵥ WithLp.ofLp x) =
        ((‖x‖ ^ 2 -
          ‖(WithLp.toLp 2 (enlF A ν *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ (Fin N × Fin N))‖ ^ 2 :
          ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hvec_star, star_dotProduct_self, star_dotProduct_self]
      push_cast [EuclideanSpace.norm_sq_eq]
      ring
    rw [hexpand, Complex.nonneg_iff, Complex.ofReal_re] at hnn
    have hsq : ‖(WithLp.toLp 2 (enlF A ν *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ (Fin N × Fin N))‖ ^ 2 ≤
        ‖x‖ ^ 2 := sub_nonneg.mp hnn.1
    simpa [one_mul] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  change ‖(enlF A ν)ᴴ‖ ≤ 1
  rw [Matrix.l2_opNorm_conjTranspose]
  exact hF_le

lemma specNorm_enlQ_mul_enlT_le {N d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hν : IsLocationFunction A ν) (h1 : specNorm A ≤ 1) :
    specNorm (enlQ d A * enlT ν) ≤ Real.sqrt 2 := by
  have hgram : (enlQ d A * enlT ν)ᴴ * (enlQ d A * enlT ν) =
      Matrix.diagonal fun j => ((1 + ∑ i ∈ rowSupport ν j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    ext j₁ j₂
    rw [Matrix.mul_apply]
    by_cases hjj : j₁ = j₂
    · subst hjj
      simp only [Matrix.diagonal_apply, if_true]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j₁]
      · have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsd_sq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
        have hterm : ∀ i : Fin N,
            (enlQ d A * enlT ν)ᴴ j₁ (i, j₁) * (enlQ d A * enlT ν) (i, j₁) j₁ =
              if i ∈ rowSupport ν j₁ then
                ((1 + (d : ℝ) * ‖A i j₁‖ ^ 2 : ℝ) : ℂ) * (d : ℂ)⁻¹
              else 0 := fun i => by
          rw [Matrix.conjTranspose_apply]
          unfold enlQ
          rw [Matrix.diagonal_mul]
          by_cases hi : i ∈ rowSupport ν j₁
          · simp only [enlT, Matrix.of_apply, true_and, hi, if_true]
            have hq_star : star (enlQweight d A (i, j₁) : ℂ) = (enlQweight d A (i, j₁) : ℂ) := by
              simp
            have hs_star : star ((Real.sqrt d : ℂ))⁻¹ = ((Real.sqrt d : ℂ))⁻¹ := by simp
            have hq_sq : (enlQweight d A (i, j₁) : ℂ) * (enlQweight d A (i, j₁) : ℂ) =
                ((1 + (d : ℝ) * ‖A i j₁‖ ^ 2 : ℝ) : ℂ) := by
              unfold enlQweight
              exact_mod_cast Real.mul_self_sqrt (by positivity)
            have hs_inv : ((Real.sqrt d : ℂ))⁻¹ * ((Real.sqrt d : ℂ))⁻¹ = (d : ℂ)⁻¹ := by
              rw [← mul_inv, hsd_sq]
            rw [star_mul, hq_star, hs_star]
            calc ((Real.sqrt d : ℂ))⁻¹ * (enlQweight d A (i, j₁) : ℂ) *
                  ((enlQweight d A (i, j₁) : ℂ) * ((Real.sqrt d : ℂ))⁻¹)
                = ((enlQweight d A (i, j₁) : ℂ) * (enlQweight d A (i, j₁) : ℂ)) *
                    (((Real.sqrt d : ℂ))⁻¹ * ((Real.sqrt d : ℂ))⁻¹) := by ring
              _ = ((1 + (d : ℝ) * ‖A i j₁‖ ^ 2 : ℝ) : ℂ) * (d : ℂ)⁻¹ := by rw [hq_sq, hs_inv]
          · simp [enlT, hi]
        have hsum_filter :
            ∑ i : Fin N, (enlQ d A * enlT ν)ᴴ j₁ (i, j₁) * (enlQ d A * enlT ν) (i, j₁) j₁ =
              ∑ i ∈ rowSupport ν j₁,
                ((1 + (d : ℝ) * ‖A i j₁‖ ^ 2 : ℝ) : ℂ) * (d : ℂ)⁻¹ := by
          calc ∑ i : Fin N, (enlQ d A * enlT ν)ᴴ j₁ (i, j₁) * (enlQ d A * enlT ν) (i, j₁) j₁
              = ∑ i : Fin N,
                  if i ∈ rowSupport ν j₁ then
                    ((1 + (d : ℝ) * ‖A i j₁‖ ^ 2 : ℝ) : ℂ) * (d : ℂ)⁻¹
                  else 0 := Finset.sum_congr rfl fun i _ => hterm i
            _ = ∑ i ∈ rowSupport ν j₁,
                  ((1 + (d : ℝ) * ‖A i j₁‖ ^ 2 : ℝ) : ℂ) * (d : ℂ)⁻¹ := by
                rw [← Finset.sum_filter]
                congr 1
                ext i
                simp
        rw [hsum_filter, ← Finset.sum_mul]
        simp_rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_pow]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, rowSupport_card hν.1 j₁,
          ← Finset.mul_sum, ← mul_add, mul_comm (d : ℂ), mul_assoc,
          mul_inv_cancel₀ hd_ne, mul_one]
        push_cast
        rfl
      · intro j _ hne
        refine Finset.sum_eq_zero fun i _ => ?_
        unfold enlQ
        simp [Matrix.conjTranspose_apply, Matrix.diagonal_mul, enlT, hne]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j₁))
    · simp only [Matrix.diagonal_apply, if_neg hjj]
      refine Finset.sum_eq_zero fun p _ => ?_
      unfold enlQ
      by_cases hp : p.2 = j₁
      · have hp2 : p.2 ≠ j₂ := by rw [hp]; exact hjj
        simp [Matrix.conjTranspose_apply, Matrix.diagonal_mul, enlT, hp2]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_mul, enlT, hp]
  have hdiag : specNorm ((enlQ d A * enlT ν)ᴴ * (enlQ d A * enlT ν)) ≤ 2 := by
    rw [hgram]
    change ‖Matrix.diagonal fun j => ((1 + ∑ i ∈ rowSupport ν j, ‖A i j‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    have hnn : 0 ≤ 1 + ∑ i ∈ rowSupport ν j, ‖A i j‖ ^ 2 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    have hcol : ∑ i ∈ rowSupport ν j, ‖A i j‖ ^ 2 ≤ 1 := by
      calc ∑ i ∈ rowSupport ν j, ‖A i j‖ ^ 2
          ≤ ∑ i : Fin N, ‖A i j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ specNorm A ^ 2 := col_sq_sum_le_specNorm_sq A j
        _ ≤ 1 ^ 2 := by nlinarith [show 0 ≤ specNorm A from norm_nonneg A]
        _ = 1 := one_pow 2
    linarith
  have hsq : specNorm (enlQ d A * enlT ν) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    have hmul_sq : specNorm (enlQ d A * enlT ν) * specNorm (enlQ d A * enlT ν) ≤ 2 := by
      change ‖enlQ d A * enlT ν‖ * ‖enlQ d A * enlT ν‖ ≤ 2
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
      exact hdiag
    rw [Real.sq_sqrt (by norm_num)]
    linarith [show specNorm (enlQ d A * enlT ν) ^ 2 =
      specNorm (enlQ d A * enlT ν) * specNorm (enlQ d A * enlT ν) from sq _]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq

private noncomputable def isomVL {N d : ℕ} (ν : Fin N → Fin d → Fin N) :
    Matrix (Fin 3 × Fin N × Fin N) (Fin N × Fin N ⊕ Fin N) ℂ :=
  Matrix.of fun r c =>
    match r.1, c with
    | 0, Sum.inl p => if r.2 = p then ((Real.sqrt 2 : ℂ))⁻¹ else 0
    | 1, Sum.inl p => if r.2 = p then -((Real.sqrt 2 : ℂ))⁻¹ else 0
    | 2, Sum.inr k => if r.2.1 = k ∧ r.2.2 ∈ rowSupport ν k then ((Real.sqrt d : ℂ))⁻¹ else 0
    | _, _ => 0

private noncomputable def isomVR {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (ν : Fin N → Fin d → Fin N) :
    Matrix (Fin 3 × Fin N × Fin N) (Fin N × Fin N ⊕ Fin N) ℂ :=
  Matrix.of fun r c =>
    match r.1, c with
    | 0, Sum.inl p => if r.2 = p then ((enlQweight d A p : ℂ))⁻¹ else 0
    | 2, Sum.inl p =>
        if r.2 = p then (Real.sqrt d : ℂ) * A p.1 p.2 * ((enlQweight d A p : ℂ))⁻¹ else 0
    | 1, Sum.inr j => enlT ν r.2 j
    | _, _ => 0

private lemma isomVL_conjTranspose_mul_self {N d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hν : IsLocationFunction A ν) :
    (isomVL ν)ᴴ * isomVL ν = 1 := by
  have hs2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hs2_inv : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, hs2_sq]
  have hsd_sq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hsd_inv : ((Real.sqrt d : ℂ))⁻¹ * ((Real.sqrt d : ℂ))⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, hsd_sq]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext c₁ c₂
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  cases c₁ with
  | inl p₁ =>
      cases c₂ with
      | inl p₂ =>
          have h0 : ∑ p : Fin N × Fin N, (isomVL ν)ᴴ (Sum.inl p₁) (0, p) * isomVL ν (0, p) (Sum.inl p₂) =
              if p₁ = p₂ then (2 : ℂ)⁻¹ else 0 := by
            rw [Finset.sum_eq_single p₁]
            · by_cases hp : p₁ = p₂
              · subst hp
                have hst : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by simp
                simp [isomVL, Matrix.conjTranspose_apply, hst, hs2_inv]
              · simp [isomVL, Matrix.conjTranspose_apply, hp]
            · intro p _ hne
              simp [isomVL, Matrix.conjTranspose_apply, hne]
            · intro hp
              exact False.elim (hp (Finset.mem_univ p₁))
          have h1 : ∑ p : Fin N × Fin N, (isomVL ν)ᴴ (Sum.inl p₁) (1, p) * isomVL ν (1, p) (Sum.inl p₂) =
              if p₁ = p₂ then (2 : ℂ)⁻¹ else 0 := by
            rw [Finset.sum_eq_single p₁]
            · by_cases hp : p₁ = p₂
              · subst hp
                have hst : star (-((Real.sqrt 2 : ℂ))⁻¹) = -((Real.sqrt 2 : ℂ))⁻¹ := by simp
                simp [isomVL, Matrix.conjTranspose_apply, hst, hs2_inv]
              · simp [isomVL, Matrix.conjTranspose_apply, hp]
            · intro p _ hne
              simp [isomVL, Matrix.conjTranspose_apply, hne]
            · intro hp
              exact False.elim (hp (Finset.mem_univ p₁))
          have h2 : ∑ p : Fin N × Fin N, (isomVL ν)ᴴ (Sum.inl p₁) (2, p) * isomVL ν (2, p) (Sum.inl p₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          rw [h0, h1, h2, add_zero]
          by_cases hp : p₁ = p₂
          · subst hp
            simp only [if_true]
            norm_num
          · simp [hp]
      | inr k₂ =>
          simp [isomVL, Matrix.conjTranspose_apply]
  | inr k₁ =>
      cases c₂ with
      | inl p₂ =>
          simp [isomVL, Matrix.conjTranspose_apply]
      | inr k₂ =>
          have h0 : ∑ p : Fin N × Fin N, (isomVL ν)ᴴ (Sum.inr k₁) (0, p) * isomVL ν (0, p) (Sum.inr k₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          have h1 : ∑ p : Fin N × Fin N, (isomVL ν)ᴴ (Sum.inr k₁) (1, p) * isomVL ν (1, p) (Sum.inr k₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          rw [h0, h1, zero_add, zero_add, Fintype.sum_prod_type]
          by_cases hk : k₁ = k₂
          · subst hk
            simp only [if_true]
            rw [Finset.sum_eq_single k₁]
            · have hsum : ∑ j : Fin N,
                  (isomVL ν)ᴴ (Sum.inr k₁) (2, (k₁, j)) * isomVL ν (2, (k₁, j)) (Sum.inr k₁) =
                  ∑ j : Fin N, if j ∈ rowSupport ν k₁ then (d : ℂ)⁻¹ else 0 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Matrix.conjTranspose_apply]
                by_cases hj : j ∈ rowSupport ν k₁
                · have hst : star ((Real.sqrt d : ℂ))⁻¹ = ((Real.sqrt d : ℂ))⁻¹ := by simp
                  simp [isomVL, hj, hst, hsd_inv]
                · simp [isomVL, hj]
              calc ∑ j : Fin N,
                    (isomVL ν)ᴴ (Sum.inr k₁) (2, (k₁, j)) * isomVL ν (2, (k₁, j)) (Sum.inr k₁)
                  = ∑ j : Fin N, if j ∈ rowSupport ν k₁ then (d : ℂ)⁻¹ else 0 := hsum
                _ = ∑ _j ∈ rowSupport ν k₁, (d : ℂ)⁻¹ := by
                    rw [← Finset.sum_filter]
                    congr 1
                    ext j
                    simp
                _ = ((rowSupport ν k₁).card : ℂ) * (d : ℂ)⁻¹ := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ = (d : ℂ) * (d : ℂ)⁻¹ := by rw [rowSupport_card hν.1 k₁]
                _ = 1 := mul_inv_cancel₀ hd_ne
            · intro i _ hne
              refine Finset.sum_eq_zero fun j _ => ?_
              simp [isomVL, Matrix.conjTranspose_apply, hne]
            · intro hk1
              exact False.elim (hk1 (Finset.mem_univ k₁))
          · simp only [Sum.inr.injEq, if_neg hk]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            by_cases hi : i = k₁
            · have hi2 : i ≠ k₂ := by rw [hi]; exact hk
              simp [isomVL, Matrix.conjTranspose_apply, hi2]
            · simp [isomVL, Matrix.conjTranspose_apply, hi]

private lemma isomVR_conjTranspose_mul_self {N d : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hTT : (enlT ν)ᴴ * enlT ν = 1) :
    (isomVR A ν)ᴴ * isomVR A ν = 1 := by
  ext c₁ c₂
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  cases c₁ with
  | inl p₁ =>
      cases c₂ with
      | inl p₂ =>
          have h0 : ∑ p : Fin N × Fin N,
              (isomVR A ν)ᴴ (Sum.inl p₁) (0, p) * isomVR A ν (0, p) (Sum.inl p₂) =
              if p₁ = p₂ then ((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹ else 0 := by
            rw [Finset.sum_eq_single p₁]
            · by_cases hp : p₁ = p₂
              · subst hp
                have hst : star ((enlQweight d A p₁ : ℂ))⁻¹ = ((enlQweight d A p₁ : ℂ))⁻¹ := by simp
                simp [isomVR, Matrix.conjTranspose_apply, hst]
              · simp [isomVR, Matrix.conjTranspose_apply, hp]
            · intro p _ hne
              simp [isomVR, Matrix.conjTranspose_apply, hne]
            · intro hp
              exact False.elim (hp (Finset.mem_univ p₁))
          have h1 : ∑ p : Fin N × Fin N,
              (isomVR A ν)ᴴ (Sum.inl p₁) (1, p) * isomVR A ν (1, p) (Sum.inl p₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVR, Matrix.conjTranspose_apply]
          have h2 : ∑ p : Fin N × Fin N,
              (isomVR A ν)ᴴ (Sum.inl p₁) (2, p) * isomVR A ν (2, p) (Sum.inl p₂) =
              if p₁ = p₂ then
                ((d : ℝ) * ‖A p₁.1 p₁.2‖ ^ 2 : ℝ) *
                  (((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹)
              else 0 := by
            rw [Finset.sum_eq_single p₁]
            · by_cases hp : p₁ = p₂
              · subst hp
                simp only [isomVR, Matrix.conjTranspose_apply, Matrix.of_apply, if_true]
                have hst_q : star ((enlQweight d A p₁ : ℂ))⁻¹ = ((enlQweight d A p₁ : ℂ))⁻¹ := by simp
                have hst_sd : star (Real.sqrt d : ℂ) = (Real.sqrt d : ℂ) := by simp
                have hsd_sq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
                have hA_sq : star (A p₁.1 p₁.2) * A p₁.1 p₁.2 = ((‖A p₁.1 p₁.2‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
                rw [star_mul, star_mul, hst_q, hst_sd]
                calc (((enlQweight d A p₁ : ℂ))⁻¹ *
                      (star (A p₁.1 p₁.2) * (Real.sqrt d : ℂ))) *
                      ((Real.sqrt d : ℂ) * A p₁.1 p₁.2 * ((enlQweight d A p₁ : ℂ))⁻¹)
                    = ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)) *
                        (star (A p₁.1 p₁.2) * A p₁.1 p₁.2) *
                        (((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹) := by ring
                  _ = ((d : ℝ) * ‖A p₁.1 p₁.2‖ ^ 2 : ℝ) *
                        (((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹) := by
                      rw [hsd_sq, hA_sq]
                      push_cast
                      ring
              · simp [isomVR, Matrix.conjTranspose_apply, hp]
            · intro p _ hne
              simp [isomVR, Matrix.conjTranspose_apply, hne]
            · intro hp
              exact False.elim (hp (Finset.mem_univ p₁))
          rw [h0, h1, h2, add_zero]
          by_cases hp : p₁ = p₂
          · subst hp
            simp only [if_true]
            have hq_pos : 0 < enlQweight d A p₁ := by
              unfold enlQweight
              exact Real.sqrt_pos.mpr (by positivity)
            have hq_ne : (enlQweight d A p₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos)
            have hq_sq : (enlQweight d A p₁ : ℂ) * (enlQweight d A p₁ : ℂ) =
                ((1 + (d : ℝ) * ‖A p₁.1 p₁.2‖ ^ 2 : ℝ) : ℂ) := by
              unfold enlQweight
              exact_mod_cast Real.mul_self_sqrt (by positivity)
            calc ((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹ +
                  ((d : ℝ) * ‖A p₁.1 p₁.2‖ ^ 2 : ℝ) *
                    (((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹)
                = ((1 + (d : ℝ) * ‖A p₁.1 p₁.2‖ ^ 2 : ℝ) : ℂ) *
                    (((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹) := by
                    push_cast; ring
              _ = ((enlQweight d A p₁ : ℂ) * (enlQweight d A p₁ : ℂ)) *
                    (((enlQweight d A p₁ : ℂ))⁻¹ * ((enlQweight d A p₁ : ℂ))⁻¹) := by rw [hq_sq]
              _ = 1 := by
                    rw [← mul_inv, mul_inv_cancel₀ (mul_ne_zero hq_ne hq_ne)]
          · simp [hp]
      | inr j₂ =>
          simp [isomVR, Matrix.conjTranspose_apply]
  | inr j₁ =>
      cases c₂ with
      | inl p₂ =>
          simp [isomVR, Matrix.conjTranspose_apply]
      | inr j₂ =>
          have h0 : ∑ p : Fin N × Fin N,
              (isomVR A ν)ᴴ (Sum.inr j₁) (0, p) * isomVR A ν (0, p) (Sum.inr j₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVR, Matrix.conjTranspose_apply]
          have h2 : ∑ p : Fin N × Fin N,
              (isomVR A ν)ᴴ (Sum.inr j₁) (2, p) * isomVR A ν (2, p) (Sum.inr j₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVR, Matrix.conjTranspose_apply]
          rw [h0, h2, zero_add, add_zero]
          have h1 : ∑ p : Fin N × Fin N,
              (isomVR A ν)ᴴ (Sum.inr j₁) (1, p) * isomVR A ν (1, p) (Sum.inr j₂) =
              ((enlT ν)ᴴ * enlT ν) j₁ j₂ := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [isomVR, Matrix.conjTranspose_apply]
          rw [h1, hTT, Matrix.one_apply]
          simp

private lemma isomVL_conjTranspose_mul_isomVR {N d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) :
    (isomVL ν)ᴴ * isomVR A ν = enlM A ν := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_ne : (Real.sqrt d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hd_pos))
  unfold enlM enlL
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]
  ext c₁ c₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  cases c₁ with
  | inl p₁ =>
      cases c₂ with
      | inl p₂ =>
          have h0 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inl p₁) (0, p) * isomVR A ν (0, p) (Sum.inl p₂) =
              if p₁ = p₂ then ((Real.sqrt 2 : ℂ))⁻¹ * ((enlQweight d A p₂ : ℂ))⁻¹ else 0 := by
            rw [Finset.sum_eq_single p₁]
            · by_cases hp : p₁ = p₂
              · subst hp
                have hst : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by simp
                simp [isomVL, isomVR, Matrix.conjTranspose_apply, hst]
              · simp [isomVL, isomVR, Matrix.conjTranspose_apply, hp]
            · intro p _ hne
              simp [isomVL, isomVR, Matrix.conjTranspose_apply, hne]
            · intro hp
              exact False.elim (hp (Finset.mem_univ p₁))
          have h1 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inl p₁) (1, p) * isomVR A ν (1, p) (Sum.inl p₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVR]
          have h2 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inl p₁) (2, p) * isomVR A ν (2, p) (Sum.inl p₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          rw [h0, h1, h2, add_zero, add_zero]
          by_cases hp : p₁ = p₂
          · subst hp
            simp
          · simp [hp]
      | inr j₂ =>
          have h0 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inl p₁) (0, p) * isomVR A ν (0, p) (Sum.inr j₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVR]
          have h1 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inl p₁) (1, p) * isomVR A ν (1, p) (Sum.inr j₂) =
              -((Real.sqrt 2 : ℂ))⁻¹ * enlT ν p₁ j₂ := by
            rw [Finset.sum_eq_single p₁]
            · have hst : star (-((Real.sqrt 2 : ℂ))⁻¹) = -((Real.sqrt 2 : ℂ))⁻¹ := by simp
              simp [isomVL, isomVR, Matrix.conjTranspose_apply, hst]
            · intro p _ hne
              simp [isomVL, Matrix.conjTranspose_apply, hne]
            · intro hp
              exact False.elim (hp (Finset.mem_univ p₁))
          have h2 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inl p₁) (2, p) * isomVR A ν (2, p) (Sum.inr j₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          rw [h0, h1, h2, zero_add, add_zero]
          simp [Matrix.fromBlocks_apply₁₂, neg_mul]
  | inr i₁ =>
      cases c₂ with
      | inl p₂ =>
          have h0 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inr i₁) (0, p) * isomVR A ν (0, p) (Sum.inl p₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          have h1 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inr i₁) (1, p) * isomVR A ν (1, p) (Sum.inl p₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          have h2 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inr i₁) (2, p) * isomVR A ν (2, p) (Sum.inl p₂) =
              if p₂.1 = i₁ ∧ p₂.2 ∈ rowSupport ν i₁ then
                A i₁ p₂.2 * ((enlQweight d A p₂ : ℂ))⁻¹
              else 0 := by
            rw [Finset.sum_eq_single p₂]
            · by_cases hi : p₂.1 = i₁ ∧ p₂.2 ∈ rowSupport ν i₁
              · have hst : star ((Real.sqrt d : ℂ))⁻¹ = ((Real.sqrt d : ℂ))⁻¹ := by simp
                simp only [isomVL, isomVR, Matrix.conjTranspose_apply, Matrix.of_apply,
                  hi.1, hi.2, and_self, if_true, hst]
                rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsd_ne, one_mul]
              · simp [isomVL, isomVR, Matrix.conjTranspose_apply, hi]
            · intro p _ hne
              simp [isomVR, hne]
            · intro hp
              exact False.elim (hp (Finset.mem_univ p₂))
          rw [h0, h1, h2, zero_add, zero_add]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_diagonal]
          by_cases hi : p₂.1 = i₁ ∧ p₂.2 ∈ rowSupport ν i₁
          · have hst : star (conj (A i₁ p₂.2)) = A i₁ p₂.2 := by
              rw [← Complex.star_def, star_star]
            simp [enlF, Matrix.conjTranspose_apply, hi.1, hi.2, hst]
          · simp [enlF, Matrix.conjTranspose_apply, hi]
      | inr j₂ =>
          have h0 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inr i₁) (0, p) * isomVR A ν (0, p) (Sum.inr j₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          have h1 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inr i₁) (1, p) * isomVR A ν (1, p) (Sum.inr j₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVL, Matrix.conjTranspose_apply]
          have h2 : ∑ p : Fin N × Fin N,
              (isomVL ν)ᴴ (Sum.inr i₁) (2, p) * isomVR A ν (2, p) (Sum.inr j₂) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [isomVR]
          rw [h0, h1, h2, add_zero, add_zero]
          simp

lemma specNorm_enlM_le_one {N d : ℕ} (hN : 0 < N) (hd : 1 ≤ d)
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hν : IsLocationFunction A ν) (hTT : (enlT ν)ᴴ * enlT ν = 1) :
    specNorm (enlM A ν) ≤ 1 := by
  have : Nonempty (Fin N × Fin N ⊕ Fin N) := ⟨Sum.inr ⟨0, hN⟩⟩
  have hVL_iso : (isomVL ν)ᴴ * isomVL ν = 1 := isomVL_conjTranspose_mul_self hd hν
  have hVR_iso : (isomVR A ν)ᴴ * isomVR A ν = 1 := isomVR_conjTranspose_mul_self hTT
  have hVL_norm : specNorm (isomVL ν) = 1 := by
    have hsq : specNorm (isomVL ν) * specNorm (isomVL ν) = 1 := by
      change ‖isomVL ν‖ * ‖isomVL ν‖ = 1
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hVL_iso]
      exact specNorm_one_eq_one
    have hnn : 0 ≤ specNorm (isomVL ν) := norm_nonneg _
    nlinarith
  have hVLh_norm : specNorm (isomVL ν)ᴴ = 1 := by
    change ‖(isomVL ν)ᴴ‖ = 1
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hVL_norm
  have hVR_norm : specNorm (isomVR A ν) = 1 := by
    have hsq : specNorm (isomVR A ν) * specNorm (isomVR A ν) = 1 := by
      change ‖isomVR A ν‖ * ‖isomVR A ν‖ = 1
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hVR_iso]
      exact specNorm_one_eq_one
    have hnn : 0 ≤ specNorm (isomVR A ν) := norm_nonneg _
    nlinarith
  rw [← isomVL_conjTranspose_mul_isomVR hd A ν]
  calc specNorm ((isomVL ν)ᴴ * isomVR A ν)
      ≤ specNorm (isomVL ν)ᴴ * specNorm (isomVR A ν) := Matrix.l2_opNorm_mul _ _
    _ = 1 * 1 := by rw [hVLh_norm, hVR_norm]
    _ = 1 := one_mul 1

private noncomputable def enlR {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (ν : Fin N → Fin d → Fin N) :
    Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks
    ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)))
    ((Real.sqrt d : ℂ) • (enlT ν * A⁻¹))
    (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ)))
    ((Real.sqrt d : ℂ) • A⁻¹)

private lemma enlM_mul_diagQ_enlR {N d : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N)
    (hLR : enlL A ν * enlR A ν = 1) :
    enlM A ν * (Matrix.fromBlocks (enlQ d A) 0 0 (1 : Matrix (Fin N) (Fin N) ℂ) * enlR A ν) = 1 := by
  have hQinv_mul_Q :
      (Matrix.diagonal fun p => ((enlQweight d A p : ℂ))⁻¹) * enlQ d A = 1 := by
    unfold enlQ
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext p
    have hq_pos : 0 < enlQweight d A p := by
      unfold enlQweight
      exact Real.sqrt_pos.mpr (by positivity)
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos))
  have hdiag_inv :
      Matrix.fromBlocks (Matrix.diagonal fun p => ((enlQweight d A p : ℂ))⁻¹) 0 0
          (1 : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.fromBlocks (enlQ d A) 0 0 (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp [hQinv_mul_Q]
  calc enlM A ν * (Matrix.fromBlocks (enlQ d A) 0 0 (1 : Matrix (Fin N) (Fin N) ℂ) * enlR A ν)
      = enlL A ν *
          (Matrix.fromBlocks (Matrix.diagonal fun p => ((enlQweight d A p : ℂ))⁻¹) 0 0 1 *
            Matrix.fromBlocks (enlQ d A) 0 0 1) *
          enlR A ν := by
        unfold enlM
        simp only [Matrix.mul_assoc]
    _ = enlL A ν * enlR A ν := by rw [hdiag_inv, Matrix.mul_one]
    _ = 1 := hLR

lemma enlM_isUnit_and_inv {N d : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N)
    (hLR : enlL A ν * enlR A ν = 1) :
    IsUnit (enlM A ν) ∧
    (enlM A ν)⁻¹ = Matrix.fromBlocks (enlQ d A) 0 0 (1 : Matrix (Fin N) (Fin N) ℂ) * enlR A ν := by
  have hright := enlM_mul_diagQ_enlR A ν hLR
  exact ⟨_root_.isUnit_iff_exists_inv.mpr ⟨_, hright⟩, Matrix.inv_eq_right_inv hright⟩

private lemma diagQ_mul_enlR_eq_factor {N d : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) :
    Matrix.fromBlocks (enlQ d A) 0 0 (1 : Matrix (Fin N) (Fin N) ℂ) * enlR A ν =
      Matrix.fromBlocks ((Real.sqrt 2 : ℂ) • enlQ d A) 0 0 (0 : Matrix (Fin N) (Fin N) ℂ) +
      Matrix.fromBlocks (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (enlQ d A * enlT ν)
          0 (1 : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.fromBlocks (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) 0 0
          ((Real.sqrt d : ℂ) • A⁻¹) *
        Matrix.fromBlocks (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) 0
          (-((Real.sqrt 2 : ℂ) • (enlF A ν)ᴴ)) (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hs2d : (Real.sqrt (2 * (d : ℝ)) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt d : ℂ) := by
    rw [Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
  unfold enlR
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  congr 1
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, smul_sub,
      sub_eq_add_neg]
    simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_assoc, smul_zero]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2d, smul_zero]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul,
      Matrix.mul_one]

lemma specNorm_enlM_inv_le {N d : ℕ} (hN : 0 < N) (hd : 1 ≤ d)
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N} {kappa : ℝ}
    (hA : IsUnit A) (h1 : specNorm A ≤ 1) (hk : specNorm A⁻¹ ≤ kappa)
    (hF_psd : (1 - (enlF A ν)ᴴ * enlF A ν).PosSemidef)
    (hQT : specNorm (enlQ d A * enlT ν) ≤ Real.sqrt 2)
    (hinv_eq : (enlM A ν)⁻¹ =
      Matrix.fromBlocks (enlQ d A) 0 0 (1 : Matrix (Fin N) (Fin N) ℂ) * enlR A ν) :
    specNorm (enlM A ν)⁻¹ ≤ 5 * kappa * Real.sqrt d := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hk1 : 1 ≤ kappa := one_le_kappa hN hA h1 hk
  have hFh : specNorm (enlF A ν)ᴴ ≤ 1 := specNorm_enlF_conjTranspose_le_one hF_psd
  have hQ_le : specNorm (enlQ d A) ≤ Real.sqrt (2 * d) := by
    unfold enlQ
    change ‖Matrix.diagonal fun p => (enlQweight d A p : ℂ)‖ ≤ Real.sqrt (2 * d)
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro p
    have hq_nn : 0 ≤ enlQweight d A p := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg hq_nn]
    unfold enlQweight
    refine Real.sqrt_le_sqrt ?_
    have hAij : ‖A p.1 p.2‖ ≤ 1 := entry_norm_le_one h1 p.1 p.2
    have hAij_sq : ‖A p.1 p.2‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (A p.1 p.2)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsd_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  set D := Matrix.fromBlocks ((Real.sqrt 2 : ℂ) • enlQ d A) 0 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  set C₁ := Matrix.fromBlocks (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (enlQ d A * enlT ν) 0 (1 : Matrix (Fin N) (Fin N) ℂ)
  set C₂ := Matrix.fromBlocks (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    0 0 ((Real.sqrt d : ℂ) • A⁻¹)
  set C₃ := Matrix.fromBlocks (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) 0
    (-((Real.sqrt 2 : ℂ) • (enlF A ν)ᴴ)) (1 : Matrix (Fin N) (Fin N) ℂ)
  have hD_le : specNorm D ≤ 2 * Real.sqrt d := by
    have hfb := specNorm_fromBlocks_le ((Real.sqrt 2 : ℂ) • enlQ d A)
      (0 : Matrix (Fin N × Fin N) (Fin N) ℂ)
      (0 : Matrix (Fin N) (Fin N × Fin N) ℂ)
      (0 : Matrix (Fin N) (Fin N) ℂ)
    have hzero1 : specNorm (0 : Matrix (Fin N × Fin N) (Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N × Fin N) (Fin N) ℂ)‖ = 0; exact norm_zero
    have hzero2 : specNorm (0 : Matrix (Fin N) (Fin N × Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N) (Fin N × Fin N) ℂ)‖ = 0; exact norm_zero
    have hzero3 : specNorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ = 0; exact norm_zero
    have h11 : specNorm ((Real.sqrt 2 : ℂ) • enlQ d A) = Real.sqrt 2 * specNorm (enlQ d A) := by
      change ‖(Real.sqrt 2 : ℂ) • enlQ d A‖ = Real.sqrt 2 * ‖enlQ d A‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs2_nn]
    have hD_sqrt : specNorm D ≤ Real.sqrt 2 * specNorm (enlQ d A) := by
      dsimp [D]
      refine hfb.trans ?_
      rw [hzero1, hzero2, hzero3]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq (show 0 ≤ specNorm _ from norm_nonneg _), h11]
    calc specNorm D ≤ Real.sqrt 2 * specNorm (enlQ d A) := hD_sqrt
      _ ≤ Real.sqrt 2 * Real.sqrt (2 * d) := mul_le_mul_of_nonneg_left hQ_le hs2_nn
      _ = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt d) := by
          rw [Real.sqrt_mul (by norm_num)]
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt d := by ring
      _ = 2 * Real.sqrt d := by rw [Real.mul_self_sqrt (by norm_num)]
  have hC₁_le : specNorm C₁ ≤ Real.sqrt 3 := by
    have hfb := specNorm_fromBlocks_le
      (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (enlQ d A * enlT ν)
      (0 : Matrix (Fin N) (Fin N × Fin N) ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
    have hzero1 : specNorm (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)‖ = 0; exact norm_zero
    have hzero2 : specNorm (0 : Matrix (Fin N) (Fin N × Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N) (Fin N × Fin N) ℂ)‖ = 0; exact norm_zero
    have h1_norm : specNorm (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := specNorm_one_eq_one
    have hQT_sq : specNorm (enlQ d A * enlT ν) ^ 2 ≤ 2 := by
      calc specNorm (enlQ d A * enlT ν) ^ 2 ≤ Real.sqrt 2 ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) hs2_nn).mpr hQT
        _ = 2 := Real.sq_sqrt (by norm_num)
    dsimp [C₁]
    refine hfb.trans ?_
    rw [hzero1, hzero2, h1_norm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have hC₂_le : specNorm C₂ ≤ kappa * Real.sqrt d := by
    have hfb := specNorm_fromBlocks_le
      (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
      (0 : Matrix (Fin N × Fin N) (Fin N) ℂ)
      (0 : Matrix (Fin N) (Fin N × Fin N) ℂ)
      ((Real.sqrt d : ℂ) • A⁻¹)
    have hzero1 : specNorm (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)‖ = 0; exact norm_zero
    have hzero2 : specNorm (0 : Matrix (Fin N × Fin N) (Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N × Fin N) (Fin N) ℂ)‖ = 0; exact norm_zero
    have hzero3 : specNorm (0 : Matrix (Fin N) (Fin N × Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N) (Fin N × Fin N) ℂ)‖ = 0; exact norm_zero
    have h22 : specNorm ((Real.sqrt d : ℂ) • A⁻¹) = Real.sqrt d * specNorm A⁻¹ := by
      change ‖(Real.sqrt d : ℂ) • A⁻¹‖ = Real.sqrt d * ‖A⁻¹‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsd_nn]
    dsimp [C₂]
    refine hfb.trans ?_
    rw [hzero1, hzero2, hzero3]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (show 0 ≤ specNorm _ from norm_nonneg _), h22]
    calc Real.sqrt d * specNorm A⁻¹ ≤ Real.sqrt d * kappa :=
          mul_le_mul_of_nonneg_left hk hsd_nn
      _ = kappa * Real.sqrt d := mul_comm _ _
  have hC₃_le : specNorm C₃ ≤ Real.sqrt 3 := by
    have hfb := specNorm_fromBlocks_le
      (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
      (0 : Matrix (Fin N × Fin N) (Fin N) ℂ)
      (-((Real.sqrt 2 : ℂ) • (enlF A ν)ᴴ))
      (1 : Matrix (Fin N) (Fin N) ℂ)
    have hzero1 : specNorm (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)‖ = 0; exact norm_zero
    have hzero2 : specNorm (0 : Matrix (Fin N × Fin N) (Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N × Fin N) (Fin N) ℂ)‖ = 0; exact norm_zero
    have h1_norm : specNorm (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := specNorm_one_eq_one
    have h21 : specNorm (-((Real.sqrt 2 : ℂ) • (enlF A ν)ᴴ)) ≤ Real.sqrt 2 := by
      change ‖-((Real.sqrt 2 : ℂ) • (enlF A ν)ᴴ)‖ ≤ Real.sqrt 2
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs2_nn]
      have hFh' : ‖(enlF A ν)ᴴ‖ ≤ 1 := hFh
      nlinarith
    have h21_sq : specNorm (-((Real.sqrt 2 : ℂ) • (enlF A ν)ᴴ)) ^ 2 ≤ 2 := by
      calc specNorm (-((Real.sqrt 2 : ℂ) • (enlF A ν)ᴴ)) ^ 2 ≤ Real.sqrt 2 ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) hs2_nn).mpr h21
        _ = 2 := Real.sq_sqrt (by norm_num)
    dsimp [C₃]
    refine hfb.trans ?_
    rw [hzero1, hzero2, h1_norm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have hprod_le : specNorm (C₁ * C₂ * C₃) ≤ 3 * kappa * Real.sqrt d := by
    calc specNorm (C₁ * C₂ * C₃)
        ≤ specNorm (C₁ * C₂) * specNorm C₃ := Matrix.l2_opNorm_mul _ _
      _ ≤ (specNorm C₁ * specNorm C₂) * specNorm C₃ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (Real.sqrt 3 * (kappa * Real.sqrt d)) * Real.sqrt 3 := by
          refine mul_le_mul ?_ hC₃_le (norm_nonneg _) (by positivity)
          exact mul_le_mul hC₁_le hC₂_le (norm_nonneg _) hs3_nn
      _ = (Real.sqrt 3 * Real.sqrt 3) * (kappa * Real.sqrt d) := by ring
      _ = 3 * (kappa * Real.sqrt d) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 3 * kappa * Real.sqrt d := by ring
  rw [hinv_eq, diagQ_mul_enlR_eq_factor]
  calc specNorm (D + C₁ * C₂ * C₃)
      ≤ specNorm D + specNorm (C₁ * C₂ * C₃) := norm_add_le D (C₁ * C₂ * C₃)
    _ ≤ 2 * Real.sqrt d + 3 * kappa * Real.sqrt d := add_le_add hD_le hprod_le
    _ ≤ 2 * kappa * Real.sqrt d + 3 * kappa * Real.sqrt d := by nlinarith
    _ = 5 * kappa * Real.sqrt d := by ring

lemma enlM_inv_blocks_and_recovery {N d : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hQT : specNorm (enlQ d A * enlT ν) ≤ Real.sqrt 2)
    (hinv_eq : (enlM A ν)⁻¹ =
      Matrix.fromBlocks (enlQ d A) 0 0 (1 : Matrix (Fin N) (Fin N) ℂ) * enlR A ν) :
    (enlM A ν)⁻¹.toBlocks₂₂ = (Real.sqrt d : ℂ) • A⁻¹ ∧
    ∀ b : Fin N → ℂ, b ≠ 0 →
      let v := (enlM A ν)⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) b
      (∀ i, v (Sum.inr i) = (Real.sqrt d : ℂ) * (A⁻¹ *ᵥ b) i) ∧
      (1 / 3 : ℝ) * ∑ p, ‖v p‖ ^ 2 ≤ ∑ i, ‖v (Sum.inr i)‖ ^ 2 := by
  have hblocks : (enlM A ν)⁻¹ =
      Matrix.fromBlocks
        (enlQ d A * ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ))))
        ((enlQ d A * enlT ν) * ((Real.sqrt d : ℂ) • A⁻¹))
        (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ)))
        ((Real.sqrt d : ℂ) • A⁻¹) := by
    rw [hinv_eq]
    unfold enlR
    rw [Matrix.fromBlocks_multiply]
    simp only [zero_add, add_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, smul_zero]
  refine ⟨?_, ?_⟩
  · rw [hblocks, Matrix.toBlocks_fromBlocks₂₂]
  · intro b _hb
    dsimp only
    set v := (enlM A ν)⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) b
    have hv_def : v =
        Sum.elim
          (((enlQ d A * enlT ν) * ((Real.sqrt d : ℂ) • A⁻¹)) *ᵥ b)
          (((Real.sqrt d : ℂ) • A⁻¹) *ᵥ b) := by
      dsimp [v]
      have h0inl : (Sum.elim (0 : Fin N × Fin N → ℂ) b) ∘ Sum.inl = 0 := rfl
      have h0inr : (Sum.elim (0 : Fin N × Fin N → ℂ) b) ∘ Sum.inr = b := rfl
      rw [hblocks, Matrix.fromBlocks_mulVec, h0inl, h0inr, Matrix.mulVec_zero, Matrix.mulVec_zero,
        zero_add, zero_add]
      rfl
    have hv_inr : ∀ i : Fin N, v (Sum.inr i) = (Real.sqrt d : ℂ) * (A⁻¹ *ᵥ b) i := fun i => by
      rw [hv_def, Sum.elim_inr, Matrix.smul_mulVec]
      rfl
    refine ⟨hv_inr, ?_⟩
    set u : Fin N → ℂ := fun i => v (Sum.inr i)
    have hu_eq : u = ((Real.sqrt d : ℂ) • A⁻¹) *ᵥ b := by
      ext i
      dsimp [u]
      rw [hv_def, Sum.elim_inr]
      rfl
    have hv_inl : (fun q => v (Sum.inl q)) = (enlQ d A * enlT ν) *ᵥ u := by
      ext q
      rw [hv_def, Sum.elim_inl, hu_eq, Matrix.mulVec_mulVec]
    let uLp : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 u
    have hnorm : ‖(WithLp.toLp 2 ((enlQ d A * enlT ν) *ᵥ WithLp.ofLp uLp) :
        EuclideanSpace ℂ (Fin N × Fin N))‖ ≤ Real.sqrt 2 * ‖uLp‖ := by
      calc ‖(WithLp.toLp 2 ((enlQ d A * enlT ν) *ᵥ WithLp.ofLp uLp) :
            EuclideanSpace ℂ (Fin N × Fin N))‖
          ≤ specNorm (enlQ d A * enlT ν) * ‖uLp‖ := (enlQ d A * enlT ν).l2_opNorm_mulVec uLp
        _ ≤ Real.sqrt 2 * ‖uLp‖ := mul_le_mul_of_nonneg_right hQT (norm_nonneg uLp)
    have hsq_norm :
        ‖(WithLp.toLp 2 ((enlQ d A * enlT ν) *ᵥ WithLp.ofLp uLp) :
          EuclideanSpace ℂ (Fin N × Fin N))‖ ^ 2 ≤ (Real.sqrt 2 * ‖uLp‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
    have hsum_inl : ∑ q : Fin N × Fin N, ‖v (Sum.inl q)‖ ^ 2 ≤ 2 * ∑ i : Fin N, ‖v (Sum.inr i)‖ ^ 2 := by
      have h1 : ∑ q : Fin N × Fin N, ‖v (Sum.inl q)‖ ^ 2 =
          ‖(WithLp.toLp 2 ((enlQ d A * enlT ν) *ᵥ WithLp.ofLp uLp) :
            EuclideanSpace ℂ (Fin N × Fin N))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hq : ((enlQ d A * enlT ν) *ᵥ WithLp.ofLp uLp) q = v (Sum.inl q) := by
          simpa using congr_fun hv_inl.symm q
        simp [hq]
      have h2 : (Real.sqrt 2 * ‖uLp‖) ^ 2 = 2 * ∑ i : Fin N, ‖v (Sum.inr i)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
      linarith
    have hsum_total : ∑ p : Fin N × Fin N ⊕ Fin N, ‖v p‖ ^ 2 ≤
        3 * ∑ i : Fin N, ‖v (Sum.inr i)‖ ^ 2 := by
      rw [Fintype.sum_sum_type]
      linarith
    linarith

end Lemma8Prop9Proof

open scoped Matrix ComplexConjugate in
open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution (N d : ℕ) (hN : 0 < N) (hd : 1 ≤ d)
    (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) (kappa : ℝ)
    (hH : A.IsHermitian) (hA : IsUnit A) (hν : IsLocationFunction A ν)
    (h1 : specNorm A ≤ 1) (hk : specNorm A⁻¹ ≤ kappa) :
    specNorm (enlQ d A * enlT ν) ≤ Real.sqrt 2 ∧
    specNorm (enlM A ν) ≤ 1 ∧
    IsUnit (enlM A ν) ∧
    specNorm (enlM A ν)⁻¹ ≤ 5 * kappa * Real.sqrt d ∧
    (enlM A ν)⁻¹.toBlocks₂₂ = (Real.sqrt d : ℂ) • A⁻¹ ∧
    ∀ b : Fin N → ℂ, b ≠ 0 →
      let v := (enlM A ν)⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) b
      (∀ i, v (Sum.inr i) = (Real.sqrt d : ℂ) * (A⁻¹ *ᵥ b) i) ∧
      (1 / 3 : ℝ) * ∑ p, ‖v p‖ ^ 2 ≤ ∑ i, ‖v (Sum.inr i)‖ ^ 2 := by
  obtain ⟨_, _, hprop7⟩ := QAlgorithms.OptimalQLSPPaper.proposition_7
  obtain ⟨hTT, hF_psd, _hFT, hLR, _⟩ := hprop7 N d hN hd A ν kappa hH hA hν h1 hk
  have hQT : specNorm (enlQ d A * enlT ν) ≤ Real.sqrt 2 :=
    Lemma8Prop9Proof.specNorm_enlQ_mul_enlT_le hd hν h1
  have hM : specNorm (enlM A ν) ≤ 1 :=
    Lemma8Prop9Proof.specNorm_enlM_le_one hN hd hν hTT
  obtain ⟨hM_unit, hM_inv_eq⟩ := Lemma8Prop9Proof.enlM_isUnit_and_inv A ν hLR
  have hM_inv_norm : specNorm (enlM A ν)⁻¹ ≤ 5 * kappa * Real.sqrt d :=
    Lemma8Prop9Proof.specNorm_enlM_inv_le hN hd hA h1 hk hF_psd hQT hM_inv_eq
  obtain ⟨h22, hrec⟩ := Lemma8Prop9Proof.enlM_inv_blocks_and_recovery hQT hM_inv_eq
  exact ⟨hQT, hM, hM_unit, hM_inv_norm, h22, hrec⟩
