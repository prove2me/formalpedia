-- Prove2me | solution 1 for ExactEmbezzlement.proposition_2_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:28:25.354162+00:00
-- url     : https://prove2.me/submissions/a0f4a0a4-4f7e-48f3-bb4e-d6d4b7212f5f

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_7d17d496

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

lemma compress_coe (L : Submodule ℂ H) [L.HasOrthogonalProjection] (X : H →L[ℂ] H) (z : L) :
    ((compress L X z : L) : H) = L.starProjection (X z) := rfl

lemma toSub_coe (L : Submodule ℂ H) [L.HasOrthogonalProjection] (ψ : H) :
    ((toSub L ψ : L) : H) = L.starProjection ψ := rfl

/-- The compression of a contraction is a contraction. -/
lemma isContraction_compressMat {d : ℕ} (L : Submodule ℂ H) [L.HasOrthogonalProjection]
    (R : BlockMat d H) (hR : IsContraction R) : IsContraction (compressMat L R) := by
  unfold IsContraction
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul]
  set y : PiLp 2 (fun _ : Fin d => H) := WithLp.toLp 2 (fun j => ((x j : L) : H)) with hy
  have hyn : ‖y‖ = ‖x‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    rfl
  have h1 : ‖blockOp R y‖ ≤ ‖y‖ := by
    calc ‖blockOp R y‖ ≤ ‖blockOp R‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ = ‖y‖ := one_mul _
  have h2 : ‖blockOp (compressMat L R) x‖ ≤ ‖blockOp R y‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    have e : ((blockOp (compressMat L R) x i : L) : H) = L.starProjection (blockOp R y i) := by
      rw [blockOp_apply, blockOp_apply, map_sum, Submodule.coe_sum]
      rfl
    have : ‖blockOp (compressMat L R) x i‖ ≤ ‖blockOp R y i‖ := by
      rw [Submodule.coe_norm, e]
      exact L.norm_starProjection_apply_le _
    gcongr
  linarith

lemma sum_eq_of_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) (hfg : ∀ i, f i ≤ g i)
    (hs : ∑ i, g i ≤ ∑ i, f i) (i : ι) : g i = f i := by
  have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ g j - f j := fun j _ => sub_nonneg.mpr (hfg j)
  have h0 : ∑ j, (g j - f j) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]; linarith
    · exact Finset.sum_nonneg hnn
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
  linarith

lemma inner_proj_proj (L : Submodule ℂ H) [L.HasOrthogonalProjection] (a b : H) :
    ⟪L.starProjection a, L.starProjection b⟫_ℂ = ⟪L.starProjection a, b⟫_ℂ := by
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem L a)]

lemma inner_self_cplx (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl

variable [CompleteSpace H]

lemma star_inner_left (T : H →L[ℂ] H) (x y : H) : ⟪star T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma star_inner_right (T : H →L[ℂ] H) (x y : H) : ⟪x, star T y⟫_ℂ = ⟪T x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-! ### The support projection (as in the accepted sibling solution b2d55e21) -/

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

lemma psi_mem (M : VonNeumannAlgebra H) (ψ : H) :
    ψ ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ :=
  Submodule.starProjection_eq_self_iff.mp (P_psi M ψ)

/-! ### The general equivalence for a compression to a closed subspace containing `ψ` -/

lemma mono_equiv {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R : BlockMat d H)
    (ψ : H) (hR : ∀ i j, R i j ∈ M) (hRc : IsContraction R) (hψ : ‖ψ‖ = 1)
    (L : Submodule ℂ H) [CompleteSpace L] (hψL : ψ ∈ L)
    (hRL : IsMonopartite M φ R ψ → ∀ i, R i φ.zero ψ ∈ L) :
    IsMonopartite M φ R ψ ↔
      IsMonopartiteIn (compressSet L M) φ (compressMat L R) (toSub L ψ) := by
  have hPψ : L.starProjection ψ = ψ := Submodule.starProjection_eq_self_iff.mpr hψL
  have hψ' : ((toSub L ψ : L) : H) = ψ := hPψ
  have key : ∀ X : H →L[ℂ] H, ∀ i j,
      marginal (toSub L ψ) (star (compressMat L R i φ.zero) * compress L X *
        compressMat L R j φ.zero) =
        ⟪L.starProjection (R i φ.zero ψ), X (L.starProjection (R j φ.zero ψ))⟫_ℂ := by
    intro X i j
    unfold marginal
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, star_inner_right,
      Submodule.coe_inner]
    show ⟪L.starProjection (R i φ.zero ((toSub L ψ : L) : H)),
        L.starProjection (X (L.starProjection (R j φ.zero ((toSub L ψ : L) : H))))⟫_ℂ = _
    rw [hψ', inner_proj_proj]
  have keyX : ∀ X : H →L[ℂ] H, marginal (toSub L ψ) (compress L X) = marginal ψ X := by
    intro X
    unfold marginal
    rw [Submodule.coe_inner]
    show ⟪((toSub L ψ : L) : H), L.starProjection (X ((toSub L ψ : L) : H))⟫_ℂ = _
    rw [hψ', ← Submodule.inner_starProjection_left_eq_right, hPψ]
  have marg : ∀ X : H →L[ℂ] H, ∀ i j,
      marginal ψ (star (R i φ.zero) * X * R j φ.zero) = ⟪R i φ.zero ψ, X (R j φ.zero ψ)⟫_ℂ := by
    intro X i j
    unfold marginal
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, star_inner_right]
  constructor
  · intro h
    have hRL' := hRL h
    have hPR : ∀ i, L.starProjection (R i φ.zero ψ) = R i φ.zero ψ :=
      fun i => Submodule.starProjection_eq_self_iff.mpr (hRL' i)
    obtain ⟨_, _, _, hm⟩ := h
    refine ⟨fun i j => ⟨R i j, hR i j, rfl⟩, isContraction_compressMat L R hRc, ?_, ?_⟩
    · rw [Submodule.coe_norm, hψ', hψ]
    · rintro _ ⟨X, hX, rfl⟩ i j
      rw [key, keyX, hPR i, hPR j, ← marg]
      exact hm X hX i j
  · intro h
    obtain ⟨_, _, _, hm⟩ := h
    refine ⟨hR, hRc, hψ, ?_⟩
    have hnorm : ∀ i, ‖L.starProjection (R i φ.zero ψ)‖ ^ 2 = φ.α i ^ 2 := by
      intro i
      have e := hm (compress L 1) ⟨1, one_mem M, rfl⟩ i i
      rw [key, keyX, if_pos rfl, ContinuousLinearMap.one_apply, inner_self_cplx] at e
      have e1 : marginal ψ (1 : H →L[ℂ] H) = 1 := by
        unfold marginal
        rw [ContinuousLinearMap.one_apply, inner_self_cplx, hψ]
        simp
      rw [e1, mul_one] at e
      exact Complex.ofReal_injective e
    have hle : ∀ i, ‖L.starProjection (R i φ.zero ψ)‖ ^ 2 ≤ ‖R i φ.zero ψ‖ ^ 2 := by
      intro i
      exact pow_le_pow_left₀ (norm_nonneg _) (L.norm_starProjection_apply_le _) 2
    have hs : ∑ i, ‖R i φ.zero ψ‖ ^ 2 ≤ ∑ i, ‖L.starProjection (R i φ.zero ψ)‖ ^ 2 := by
      rw [Finset.sum_congr rfl (fun i _ => hnorm i), φ.sum_sq]
      have := col_sum_sq_le R hRc φ.zero ψ
      rw [hψ] at this
      simpa using this
    have hPR : ∀ i, L.starProjection (R i φ.zero ψ) = R i φ.zero ψ := by
      intro i
      have e := sum_eq_of_le _ _ hle hs i
      have e2 : ‖L.starProjection (R i φ.zero ψ)‖ = ‖R i φ.zero ψ‖ :=
        ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e).symm
      exact Submodule.starProjection_eq_self_iff.mpr
        ((Submodule.mem_iff_norm_starProjection L _).mpr e2)
    intro X hX i j
    have e := hm (compress L X) ⟨X, hX, rfl⟩ i j
    rw [key, keyX, hPR i, hPR j] at e
    rw [marg]
    exact e

/-- `R_{i0} ψ ∈ PH` for a monopartite protocol (`P` the support projection on `M`). -/
lemma R_mem_LP {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R : BlockMat d H)
    (ψ : H) (h : IsMonopartite M φ R ψ) (i : Fin d) :
    R i φ.zero ψ ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ := by
  obtain ⟨_, _, _, hm⟩ := h
  set L := supportSubspace (M : Set (H →L[ℂ] H)) ψ with hL
  have hPM : L.starProjection ∈ M := P_mem M ψ
  have hPψ : L.starProjection ψ = ψ := P_psi M ψ
  set v := R i φ.zero ψ with hv
  have e := hm (1 - L.starProjection) (sub_mem (one_mem M) hPM) i i
  rw [if_pos rfl] at e
  have e0 : marginal ψ (1 - L.starProjection) = 0 := by
    unfold marginal
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hPψ, sub_self,
      inner_zero_right]
  rw [e0, mul_zero] at e
  have e1 : marginal ψ (star (R i φ.zero) * (1 - L.starProjection) * R i φ.zero) =
      ⟪v, v⟫_ℂ - ⟪L.starProjection v, L.starProjection v⟫_ℂ := by
    unfold marginal
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, star_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      inner_proj_proj, ← Submodule.inner_starProjection_left_eq_right]
  rw [e1, sub_eq_zero, inner_self_cplx, inner_self_cplx] at e
  have e2 : ‖v‖ ^ 2 = ‖L.starProjection v‖ ^ 2 := Complex.ofReal_injective e
  have e3 : ‖L.starProjection v‖ = ‖v‖ :=
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2).symm
  exact (Submodule.mem_iff_norm_starProjection L v).mpr e3

/-- `R_{i0} ψ ∈ P'H`, since `P'H` is invariant under `M = M''`. -/
lemma R_mem_LP' {d : ℕ} (M : VonNeumannAlgebra H) (R : BlockMat d H) (ψ : H)
    (hR : ∀ i j, R i j ∈ M) (i j : Fin d) :
    R i j ψ ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ := by
  have h : R i j ∈ M.commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]; exact hR i j
  exact supp_inv M.commutant ψ (R i j) h ψ (psi_mem M.commutant ψ)

end P2M_7d17d496

open P2M_7d17d496 in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hRc : IsContraction R) (hψ : ‖ψ‖ = 1) :
    let LP := supportSubspace (M : Set (H →L[ℂ] H)) ψ
    let LP' := supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ
    (IsMonopartite M φ R ψ ↔
      IsMonopartiteIn (compressSet LP M) φ (compressMat LP R) (toSub LP ψ)) ∧
    (IsMonopartite M φ R ψ ↔
      IsMonopartiteIn (compressSet LP' M) φ (compressMat LP' R) (toSub LP' ψ)) ∧
    (IsMonopartite M φ R ψ ↔
      IsMonopartiteIn (compressSet (qSubspace M ψ) M) φ (compressMat (qSubspace M ψ) R)
        (toSub (qSubspace M ψ) ψ)) := by
  intro LP LP'
  refine ⟨?_, ?_, ?_⟩
  · exact mono_equiv φ M R ψ hR hRc hψ LP (psi_mem M ψ) (fun h i => R_mem_LP φ M R ψ h i)
  · exact mono_equiv φ M R ψ hR hRc hψ LP' (psi_mem M.commutant ψ)
      (fun _ i => R_mem_LP' M R ψ hR i φ.zero)
  · exact mono_equiv φ M R ψ hR hRc hψ (qSubspace M ψ)
      (Submodule.mem_inf.mpr ⟨psi_mem M ψ, psi_mem M.commutant ψ⟩)
      (fun h i => Submodule.mem_inf.mpr ⟨R_mem_LP φ M R ψ h i, R_mem_LP' M R ψ hR i φ.zero⟩)
