-- Prove2me | solution 1 for ExactEmbezzlement.theorem_2_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:17:55.305198+00:00
-- url     : https://prove2.me/submissions/8b0ee6e0-c15b-4b9c-b389-80028e41076c

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_b2d55e21

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma blockOp_apply {d : ℕ} (R : BlockMat d H) (x : PiLp 2 (fun _ : Fin d => H)) (i : Fin d) :
    blockOp R x i = ∑ j, R i j (x j) := by
  simp [blockOp]

lemma blockOp_single {d : ℕ} (R : BlockMat d H) (j : Fin d) (x : H) (i : Fin d) :
    blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x) i = R i j x := by
  rw [blockOp_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma norm_blockOp_single_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d)
    (x : H) : ‖blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x)‖ ≤ ‖x‖ := by
  calc ‖blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x)‖
      ≤ ‖blockOp R‖ * ‖PiLp.single (β := fun _ : Fin d => H) 2 j x‖ :=
        ContinuousLinearMap.le_opNorm _ _
  _ ≤ 1 * ‖x‖ := by
        rw [PiLp.norm_single 2 (fun _ : Fin d => H) j x]
        exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  _ = ‖x‖ := one_mul _

lemma col_sum_sq_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (x : H) :
    ∑ i, ‖R i j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 := norm_blockOp_single_le R hR j x
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => H)
    (blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x))
  simp only [blockOp_single] at h2
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma col_inner_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (x y : H) :
    ‖∑ i, ⟪R i j x, R i j y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x))
    (blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j y))
  rw [PiLp.inner_apply] at h
  simp only [blockOp_single] at h
  refine h.trans ?_
  exact mul_le_mul (norm_blockOp_single_le R hR j x) (norm_blockOp_single_le R hR j y)
    (norm_nonneg _) (norm_nonneg _)

lemma norm_inner_self' (u : H) : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

lemma inner_self_cplx (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl

variable [CompleteSpace H]

lemma col_iso {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (x : H)
    (hx : ‖x‖ ^ 2 ≤ ∑ i, ‖R i j x‖ ^ 2) :
    ∑ i, (star (R i j)) (R i j x) = x := by
  set u := ∑ i, (star (R i j)) (R i j x) with hu
  have heq : ∑ i, ‖R i j x‖ ^ 2 = ‖x‖ ^ 2 := le_antisymm (col_sum_sq_le R hR j x) hx
  have hux : RCLike.re ⟪u, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [hu, sum_inner]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [map_sum]
    simp only [inner_self_eq_norm_sq]
    exact heq
  have huu' : ⟪u, u⟫_ℂ = ∑ i, ⟪R i j x, R i j u⟫_ℂ := by
    have : ⟪∑ i, (star (R i j)) (R i j x), u⟫_ℂ = ∑ i, ⟪R i j x, R i j u⟫_ℂ := by
      rw [sum_inner]
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [← this]
  have huu : ‖u‖ ≤ ‖x‖ := by
    have h2 := col_inner_le R hR j x u
    rw [← huu', norm_inner_self'] at h2
    nlinarith [norm_nonneg u, norm_nonneg x]
  have hsq : ‖u - x‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, hux]
    nlinarith [norm_nonneg u, norm_nonneg x]
  have h0 : ‖u - x‖ = 0 := by
    nlinarith [norm_nonneg (u - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma star_inner_left (T : H →L[ℂ] H) (x y : H) : ⟪star T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma star_inner_right (T : H →L[ℂ] H) (x y : H) : ⟪x, star T y⟫_ℂ = ⟪T x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- A contraction which preserves the norm of `x` satisfies `T^* T x = x`. -/
lemma iso_of_norm (T : H →L[ℂ] H) (hT : ∀ y, ‖T y‖ ≤ ‖y‖) (x : H) (hx : ‖x‖ ≤ ‖T x‖) :
    star T (T x) = x := by
  have hTn : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by rw [one_mul]; exact hT y)
  have hTs : ‖star T‖ ≤ 1 := by rw [norm_star]; exact hTn
  have hTx : ‖T x‖ = ‖x‖ := le_antisymm (hT x) hx
  set u := star T (T x) with hu
  have hux : RCLike.re ⟪u, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [hu, star_inner_left, inner_self_eq_norm_sq, hTx]
  have huu : ‖u‖ ≤ ‖x‖ := by
    calc ‖u‖ ≤ ‖star T‖ * ‖T x‖ := (star T).le_opNorm _
      _ ≤ 1 * ‖T x‖ := by gcongr
      _ = ‖x‖ := by rw [one_mul, hTx]
  have hsq : ‖u - x‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, hux]
    nlinarith [norm_nonneg u, norm_nonneg x]
  have h0 : ‖u - x‖ = 0 := by nlinarith [norm_nonneg (u - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma marg_sum {ι : Type*} (s : Finset ι) (ψ : H) (A : ι → H →L[ℂ] H) :
    marginal ψ (∑ i ∈ s, A i) = ∑ i ∈ s, marginal ψ (A i) := by
  unfold marginal
  rw [ContinuousLinearMap.sum_apply, inner_sum]

/-! ### The support projection -/

lemma proj_null (ψ : H) (X : H →L[ℂ] H) (hX : IsStarProjection X) (h0 : marginal ψ X = 0) :
    X ψ = 0 := by
  have e : ⟪X ψ, X ψ⟫_ℂ = marginal ψ X := by
    unfold marginal
    rw [← star_inner_right X ψ (X ψ), hX.isSelfAdjoint.star_eq, ← ContinuousLinearMap.mul_apply,
      hX.isIdempotentElem.eq]
  rw [h0] at e
  exact inner_self_eq_zero.mp e

lemma null_inv (M : VonNeumannAlgebra H) (ψ : H) (y : H →L[ℂ] H) (hy : y ∈ M.commutant) :
    ∀ u ∈ nullSubspace (M : Set (H →L[ℂ] H)) ψ, y u ∈ nullSubspace (M : Set (H →L[ℂ] H)) ψ := by
  intro u hu
  have hle : nullSubspace (M : Set (H →L[ℂ] H)) ψ ≤
      (nullSubspace (M : Set (H →L[ℂ] H)) ψ).comap (y : H →ₗ[ℂ] H) := by
    unfold nullSubspace
    refine iSup₂_le (fun X hX => ?_)
    rintro v ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    have hc : X * y = y * X := (VonNeumannAlgebra.mem_commutant_iff.mp hy) X hX.1
    have e : (y : H →ₗ[ℂ] H) ((X : H →ₗ[ℂ] H) z) = (X : H →ₗ[ℂ] H) (y z) := by
      show y (X z) = X (y z)
      rw [← ContinuousLinearMap.mul_apply, ← hc, ContinuousLinearMap.mul_apply]
    rw [e]
    exact (le_iSup₂ (f := fun (X' : H →L[ℂ] H)
      (_ : X' ∈ (M : Set (H →L[ℂ] H)) ∧ IsStarProjection X' ∧ marginal ψ X' = 0) =>
        LinearMap.range (X' : H →ₗ[ℂ] H)) X hX) (LinearMap.mem_range_self _ _)
  exact hle hu

lemma supp_inv (M : VonNeumannAlgebra H) (ψ : H) (y : H →L[ℂ] H) (hy : y ∈ M.commutant) :
    ∀ x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ,
      y x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ := by
  intro x hx
  unfold supportSubspace at hx ⊢
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← star_inner_left y u x]
  exact hx _ (null_inv M ψ (star y) (star_mem hy) u hu)

lemma P_mem (M : VonNeumannAlgebra H) (ψ : H) :
    supportProj (M : Set (H →L[ℂ] H)) ψ ∈ M := by
  unfold supportProj
  rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M]
  intro y hy
  rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  exact supp_inv M ψ y hy

lemma P_psi (M : VonNeumannAlgebra H) (ψ : H) :
    supportProj (M : Set (H →L[ℂ] H)) ψ ψ = ψ := by
  unfold supportProj
  rw [Submodule.starProjection_eq_self_iff]
  unfold supportSubspace
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hle : nullSubspace (M : Set (H →L[ℂ] H)) ψ ≤ (ℂ ∙ ψ)ᗮ := by
    unfold nullSubspace
    refine iSup₂_le (fun X hX => ?_)
    rintro w ⟨z, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hXψ : X ψ = 0 := proj_null ψ X hX.2.1 hX.2.2
    show ⟪X z, ψ⟫_ℂ = 0
    rw [← star_inner_right, hX.2.1.isSelfAdjoint.star_eq, hXψ, inner_zero_right]
  have := hle hu
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
  exact this

/-- Faithfulness of the marginal on `PMP`: `Z ∈ M`, `Zψ = 0` imply `Z P = 0`. -/
lemma faithful (M : VonNeumannAlgebra H) (ψ : H) (Z : H →L[ℂ] H) (hZ : Z ∈ M)
    (hZψ : Z ψ = 0) : Z * supportProj (M : Set (H →L[ℂ] H)) ψ = 0 := by
  set E := Z.ker.starProjection with hE
  have hEM : E ∈ M := by
    rw [hE, VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M]
    intro y hy
    rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro u hu
    have hc : Z * y = y * Z := (VonNeumannAlgebra.mem_commutant_iff.mp hy) Z hZ
    have hu' : Z u = 0 := hu
    show Z (y u) = 0
    rw [← ContinuousLinearMap.mul_apply, hc, ContinuousLinearMap.mul_apply, hu', map_zero]
  have hEproj : IsStarProjection E := isStarProjection_starProjection
  set F := 1 - E with hF
  have hFM : F ∈ M := sub_mem (one_mem _) hEM
  have hFproj : IsStarProjection F := hEproj.one_sub
  have hEψ : E ψ = ψ := Submodule.starProjection_eq_self_iff.mpr hZψ
  have hFψ : F ψ = 0 := by
    rw [hF, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hEψ, sub_self]
  have hFnull : marginal ψ F = 0 := by
    unfold marginal; rw [hFψ, inner_zero_right]
  have hle : LinearMap.range (F : H →ₗ[ℂ] H) ≤ nullSubspace (M : Set (H →L[ℂ] H)) ψ :=
    le_iSup₂ (f := fun (X : H →L[ℂ] H)
      (_ : X ∈ (M : Set (H →L[ℂ] H)) ∧ IsStarProjection X ∧ marginal ψ X = 0) =>
        LinearMap.range (X : H →ₗ[ℂ] H)) F ⟨hFM, hFproj, hFnull⟩
  ext x
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply]
  set Px := supportProj (M : Set (H →L[ℂ] H)) ψ x with hPx
  have hPxmem : Px ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ :=
    Submodule.starProjection_apply_mem _ _
  have h1 : ⟪F Px, Px⟫_ℂ = 0 := by
    have hmem : F Px ∈ nullSubspace (M : Set (H →L[ℂ] H)) ψ := hle ⟨Px, rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp hPxmem (F Px) hmem
  have h2 : F Px = 0 := by
    have e1 : ⟪F Px, F Px⟫_ℂ = ⟪star F (F Px), Px⟫_ℂ := (star_inner_left F (F Px) Px).symm
    rw [hFproj.isSelfAdjoint.star_eq, ← ContinuousLinearMap.mul_apply F F Px,
      hFproj.isIdempotentElem.eq, h1] at e1
    exact inner_self_eq_zero.mp e1
  have h3 : E Px = Px := by
    have e : F Px = Px - E Px := by
      rw [hF, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    rw [e, sub_eq_zero] at h2
    exact h2.symm
  have h4 : Px ∈ Z.ker := Submodule.starProjection_eq_self_iff.mp h3
  exact h4

/-! ### The core equivalence, for an abstract projection `P` -/

lemma core {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (r V : Fin d → H →L[ℂ] H)
    (P : H →L[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1)
    (hrM : ∀ i, r i ∈ M) (hcol : ∀ x, ∑ i, ‖r i x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hiso : ∀ x, ‖x‖ ^ 2 ≤ ∑ i, ‖r i x‖ ^ 2 → ∑ i, star (r i) (r i x) = x)
    (hPM : P ∈ M) (hPsa : star P = P) (hPP : P * P = P) (hPψ : P ψ = ψ)
    (hfaith : ∀ Z ∈ M, Z ψ = 0 → Z * P = 0)
    (hV : ∀ i, V i = P * star (r i) * P) :
    (∀ X ∈ M, ∀ i j, marginal ψ (star (r i) * X * r j) =
      if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0) ↔
    ((∀ i, ∃ X ∈ M, V i = P * X * P) ∧ (∀ i, star (V i) * V i = P) ∧
      (∑ i, V i * star (V i) = P) ∧
      ∀ X ∈ M, ∀ i j, marginal ψ (V i * X * star (V j)) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0) := by
  have hPx : ∀ x, P (P x) = P x := by
    intro x; rw [← ContinuousLinearMap.mul_apply, hPP]
  have inner_P : ∀ x y, ⟪x, P y⟫_ℂ = ⟪P x, y⟫_ℂ := by
    intro x y
    have := star_inner_right P x y
    rwa [hPsa] at this
  have hVstar : ∀ i, star (V i) = P * r i * P := by
    intro i; rw [hV i]; simp only [star_mul, star_star, hPsa, mul_assoc]
  have hVM : ∀ i, V i ∈ M := by
    intro i; rw [hV i]; exact mul_mem (mul_mem hPM (star_mem (hrM i))) hPM
  have hVsM : ∀ i, star (V i) ∈ M := fun i => star_mem (hVM i)
  have hVP : ∀ i, V i * P = V i := by
    intro i; rw [hV i, mul_assoc, hPP]
  have marg_one : marginal ψ 1 = 1 := by
    unfold marginal
    rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hψ]; simp
  have marg_P : marginal ψ P = 1 := by
    unfold marginal
    rw [hPψ, inner_self_eq_norm_sq_to_K, hψ]; simp
  have hαsum : ∑ i, φ.α i ^ 2 = 1 := φ.sum_sq
  have KI : ∀ X i j, marginal ψ (V i * X * star (V j)) = ⟪P (r i ψ), X (P (r j ψ))⟫_ℂ := by
    intro X i j
    rw [hVstar, hV]
    unfold marginal
    simp only [ContinuousLinearMap.mul_apply]
    rw [hPψ, inner_P, hPψ, star_inner_right, inner_P]
  have marg_rXr : ∀ X i j, marginal ψ (star (r i) * X * r j) = ⟪r i ψ, X (r j ψ)⟫_ℂ := by
    intro X i j
    unfold marginal
    simp only [ContinuousLinearMap.mul_apply]
    rw [star_inner_right]
  -- norm bounds
  have hPle : ∀ x, ‖P x‖ ≤ ‖x‖ := by
    intro x
    have e : ⟪P x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by
      rw [← inner_P, hPx]
    have h1 : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) x (P x)
      rw [← e, norm_inner_self'] at this
      exact this
    nlinarith [norm_nonneg (P x), norm_nonneg x]
  have hrle : ∀ i x, ‖r i x‖ ≤ ‖x‖ := by
    intro i x
    have h1 : ‖r i x‖ ^ 2 ≤ ∑ j, ‖r j x‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖r j x‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
    have h2 := hcol x
    nlinarith [norm_nonneg (r i x), norm_nonneg x]
  have hrsle : ∀ i y, ‖star (r i) y‖ ≤ ‖y‖ := by
    intro i y
    have hn : ‖r i‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul]; exact hrle i x)
    calc ‖star (r i) y‖ ≤ ‖star (r i)‖ * ‖y‖ := (star (r i)).le_opNorm y
      _ = ‖r i‖ * ‖y‖ := by rw [norm_star]
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _
  have hVle : ∀ i y, ‖V i y‖ ≤ ‖y‖ := by
    intro i y
    rw [hV, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    exact (hPle _).trans ((hrsle i _).trans (hPle y))
  constructor
  · -- (→)
    intro hE
    have h4 : ∀ X ∈ M, ∀ i j, marginal ψ (V i * X * star (V j)) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0 := by
      intro X hX i j
      have hPXP : P * X * P ∈ M := mul_mem (mul_mem hPM hX) hPM
      have e1 : marginal ψ (V i * X * star (V j)) =
          marginal ψ (star (r i) * (P * X * P) * r j) := by
        rw [KI, marg_rXr]
        simp only [ContinuousLinearMap.mul_apply]
        rw [inner_P]
      have e2 : marginal ψ (P * X * P) = marginal ψ X := by
        unfold marginal
        simp only [ContinuousLinearMap.mul_apply]
        rw [hPψ, inner_P, hPψ]
      rw [e1, hE _ hPXP, e2]
    -- Step 1: `r i` maps `PH` into `PH`
    have hQsa : star (1 - P) = 1 - P := by rw [star_sub, star_one, hPsa]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hPP]; abel
    have hstep1 : ∀ i, P * r i * P = r i * P := by
      intro i
      have hZM : (1 - P) * r i ∈ M := mul_mem (sub_mem (one_mem _) hPM) (hrM i)
      have hZψ : ((1 - P) * r i) ψ = 0 := by
        have e : ⟪((1 - P) * r i) ψ, ((1 - P) * r i) ψ⟫_ℂ =
            marginal ψ (star (r i) * (1 - P) * r i) := by
          rw [marg_rXr, ContinuousLinearMap.mul_apply,
            ← star_inner_right (1 - P) (r i ψ) ((1 - P) (r i ψ)), hQsa,
            ← ContinuousLinearMap.mul_apply (1 - P) (1 - P), hQQ]
        have hm : marginal ψ (1 - P) = 0 := by
          unfold marginal
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hPψ, sub_self,
            inner_zero_right]
        rw [hE _ (sub_mem (one_mem _) hPM) i i, if_pos rfl, hm, mul_zero] at e
        exact inner_self_eq_zero.mp e
      have h0 := hfaith _ hZM hZψ
      rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h0
      exact h0.symm
    -- Step 2: `∑ r_i^* r_i P = P`
    have hrψ : ∀ i, ‖r i ψ‖ ^ 2 = φ.α i ^ 2 := by
      intro i
      have e := hE 1 (one_mem _) i i
      rw [marg_rXr, if_pos rfl, marg_one, ContinuousLinearMap.one_apply, mul_one,
        inner_self_cplx] at e
      exact Complex.ofReal_injective e
    have hstep2 : ∑ i, star (r i) * r i * P = P := by
      have hψiso : ∑ i, star (r i) (r i ψ) = ψ := by
        apply hiso
        rw [hψ, Finset.sum_congr rfl (fun i _ => hrψ i), hαsum]; norm_num
      have hZM : (1 - ∑ i, star (r i) * r i) ∈ M :=
        sub_mem (one_mem _) (sum_mem (fun i _ => mul_mem (star_mem (hrM i)) (hrM i)))
      have hZψ : (1 - ∑ i, star (r i) * r i) ψ = 0 := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.sum_apply]
        simp only [ContinuousLinearMap.mul_apply]
        rw [hψiso, sub_self]
      have h0 := hfaith _ hZM hZψ
      rw [sub_mul, one_mul, sub_eq_zero, Finset.sum_mul] at h0
      exact h0.symm
    -- (3)
    have h3 : ∑ i, V i * star (V i) = P := by
      have e : ∀ i, V i * star (V i) = P * (star (r i) * r i * P) := by
        intro i
        rw [hVstar, hV]
        calc P * star (r i) * P * (P * r i * P) = P * star (r i) * (P * P) * r i * P := by
              simp only [mul_assoc]
          _ = P * star (r i) * (P * r i * P) := by rw [hPP] <;> simp only [mul_assoc]
          _ = P * star (r i) * (r i * P) := by rw [hstep1 i]
          _ = P * (star (r i) * r i * P) := by simp only [mul_assoc]
      rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, hstep2, hPP]
    -- (2)
    have hA : ∀ i j, marginal ψ (V i * star (V i) * (V j * star (V j))) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ (star (V i) * V i) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have := h4 _ (mul_mem (hVsM i) (hVM i)) i i
        rw [if_pos rfl] at this
        rw [← this]; simp only [mul_assoc]
      · rw [if_neg hij]
        have := h4 _ (mul_mem (hVsM i) (hVM j)) i j
        rw [if_neg hij] at this
        rw [← this]; simp only [mul_assoc]
    have hB : ∑ i, ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ (star (V i) * V i) = 1 := by
      have e1 : ∀ i, ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ (star (V i) * V i) =
          ∑ j, marginal ψ (V i * star (V i) * (V j * star (V j))) := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [hA, if_pos rfl]
        · intro j _ hji; rw [hA, if_neg (Ne.symm hji)]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [Finset.sum_congr rfl (fun i _ => e1 i)]
      have e2 : ∑ i, ∑ j, marginal ψ (V i * star (V i) * (V j * star (V j))) =
          marginal ψ ((∑ i, V i * star (V i)) * (∑ j, V j * star (V j))) := by
        rw [Finset.sum_mul, marg_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, marg_sum]
      rw [e2, h3, hPP, marg_P]
    have hnormV : ∀ i, marginal ψ (star (V i) * V i) = ((‖V i ψ‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      unfold marginal
      rw [ContinuousLinearMap.mul_apply, star_inner_right, inner_self_cplx]
    simp only [hnormV] at hB
    have hB' : ∑ i, φ.α i ^ 2 * ‖V i ψ‖ ^ 2 = 1 := by
      exact_mod_cast hB
    have hVψ1 : ∀ i, ‖V i ψ‖ ^ 2 = 1 := by
      have hterm : ∀ i ∈ Finset.univ, 0 ≤ φ.α i ^ 2 * (1 - ‖V i ψ‖ ^ 2) := by
        intro i _
        have h1 : ‖V i ψ‖ ≤ 1 := by rw [← hψ]; exact hVle i ψ
        have h2 : ‖V i ψ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (V i ψ)]
        exact mul_nonneg (sq_nonneg _) (by linarith)
      have hsum0 : ∑ i, φ.α i ^ 2 * (1 - ‖V i ψ‖ ^ 2) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hαsum, hB', sub_self]
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 i (Finset.mem_univ i)
      have hα : 0 < φ.α i ^ 2 := by have := φ.pos i; positivity
      have := (mul_eq_zero.mp h).resolve_left hα.ne'
      linarith
    have h2 : ∀ i, star (V i) * V i = P := by
      intro i
      have hiso1 : star (V i) (V i ψ) = ψ := iso_of_norm (V i) (hVle i) ψ (by
        have h := hVψ1 i
        rw [hψ]
        nlinarith [norm_nonneg (V i ψ)])
      have hTM : P - star (V i) * V i ∈ M := sub_mem hPM (mul_mem (hVsM i) (hVM i))
      have hTψ : (P - star (V i) * V i) ψ = 0 := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hiso1, hPψ, sub_self]
      have h0 := hfaith _ hTM hTψ
      rw [sub_mul, hPP, mul_assoc, hVP, sub_eq_zero] at h0
      exact h0.symm
    exact ⟨fun i => ⟨star (r i), star_mem (hrM i), hV i⟩, h2, h3, h4⟩
  · -- (←)
    rintro ⟨_, _, _, h4⟩
    have hPr : ∀ j, ‖P (r j ψ)‖ ^ 2 = φ.α j ^ 2 := by
      intro j
      have e := h4 1 (one_mem _) j j
      rw [KI, if_pos rfl, marg_one, ContinuousLinearMap.one_apply, mul_one,
        inner_self_cplx] at e
      exact Complex.ofReal_injective e
    have hpyth : ∀ y, ‖y - P y‖ ^ 2 = ‖y‖ ^ 2 - ‖P y‖ ^ 2 := by
      intro y
      have e : RCLike.re ⟪y, P y⟫_ℂ = ‖P y‖ ^ 2 := by
        have e0 : ⟪y, P y⟫_ℂ = ⟪P y, P y⟫_ℂ := by
          rw [← hPx y, inner_P, hPx]
        rw [e0]
        exact inner_self_eq_norm_sq _
      rw [@norm_sub_sq ℂ, e]; ring
    have hsum0 : ∑ j, ‖r j ψ - P (r j ψ)‖ ^ 2 = 0 := by
      apply le_antisymm
      · calc ∑ j, ‖r j ψ - P (r j ψ)‖ ^ 2 = ∑ j, ‖r j ψ‖ ^ 2 - ∑ j, ‖P (r j ψ)‖ ^ 2 := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => hpyth _)
          _ ≤ ‖ψ‖ ^ 2 - ∑ j, φ.α j ^ 2 := by
              rw [Finset.sum_congr rfl (fun j _ => hPr j)]; linarith [hcol ψ]
          _ = 0 := by rw [hψ, hαsum]; norm_num
      · exact Finset.sum_nonneg (fun j _ => by positivity)
    have hPrψ : ∀ j, P (r j ψ) = r j ψ := by
      intro j
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hsum0 j
        (Finset.mem_univ j)
      have h0 : ‖r j ψ - P (r j ψ)‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    intro X hX i j
    rw [marg_rXr, ← h4 X hX i j, KI, hPrψ, hPrψ]

end P2M_b2d55e21

theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hRc : IsContraction R) (hψ : ‖ψ‖ = 1) :
    let P := supportProj (M : Set (H →L[ℂ] H)) ψ
    let V : Fin d → H →L[ℂ] H := fun i => P * star (R i φ.zero) * P
    IsMonopartite M φ R ψ ↔
      (∀ i, ∃ X ∈ M, V i = P * X * P) ∧ (∀ i, star (V i) * V i = P) ∧
        (∑ i, V i * star (V i) = P) ∧
        ∀ X ∈ M, ∀ i j, marginal ψ (V i * X * star (V j)) =
          if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0 := by
  intro P V
  have hMono : IsMonopartite M φ R ψ ↔ ∀ X ∈ M, ∀ i j,
      marginal ψ (star (R i φ.zero) * X * R j φ.zero) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0 := by
    unfold IsMonopartite IsMonopartiteIn
    exact ⟨fun h => h.2.2.2, fun h => ⟨hR, hRc, hψ, h⟩⟩
  rw [hMono]
  exact P2M_b2d55e21.core φ M (fun i => R i φ.zero) V P ψ hψ (fun i => hR i φ.zero)
    (fun x => P2M_b2d55e21.col_sum_sq_le R hRc φ.zero x)
    (fun x hx => P2M_b2d55e21.col_iso R hRc φ.zero x hx)
    (P2M_b2d55e21.P_mem M ψ)
    (isSelfAdjoint_starProjection (supportSubspace (M : Set (H →L[ℂ] H)) ψ)).star_eq
    (Submodule.isIdempotentElem_starProjection (supportSubspace (M : Set (H →L[ℂ] H)) ψ)).eq
    (P2M_b2d55e21.P_psi M ψ)
    (fun Z hZ h => P2M_b2d55e21.faithful M ψ Z hZ h) (fun i => rfl)
