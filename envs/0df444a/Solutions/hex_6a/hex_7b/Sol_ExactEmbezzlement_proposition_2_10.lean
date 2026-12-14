-- Prove2me | solution 1 for ExactEmbezzlement.proposition_2_10
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:38:27.679474+00:00
-- url     : https://prove2.me/submissions/10919517-80d1-42c5-80b8-9fdb8ea70055

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_6a7bcfa0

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

lemma amp_eq {d : ℕ} (φ : SchmidtState d) (R T : BlockMat d H) (ψ : H) (a c : Fin d) :
    ampLeft R (ampRight T (e0ψe0 φ ψ)) a c = R a φ.zero (T c φ.zero ψ) := by
  simp only [ampLeft, ampRight, e0ψe0, tensorCHC]
  rw [Finset.sum_eq_single φ.zero]
  · rw [Finset.sum_eq_single φ.zero]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma sum_sq_delta {d : ℕ} (φ : SchmidtState d) (ψ : H) (hψ : ‖ψ‖ = 1) :
    ∑ c, ∑ a, ‖(if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)‖ ^ 2 = 1 := by
  have e : ∀ a c, ‖(if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)‖ ^ 2
      = if a = c then φ.α a ^ 2 else 0 := by
    intro a c
    by_cases hac : a = c
    · subst hac
      simp only [if_true]
      rw [norm_smul, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hac]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [φ.sum_sq]

lemma proj_idem (L : Submodule ℂ H) [L.HasOrthogonalProjection] (y : H) :
    L.starProjection (L.starProjection y) = L.starProjection y :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem L y)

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

lemma bip_equiv {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R T : BlockMat d H)
    (ψ : H) (hR : ∀ i j, R i j ∈ M) (hT : ∀ i j, T i j ∈ M.commutant)
    (hRc : IsContraction R) (hTc : IsContraction T) (hψ : ‖ψ‖ = 1)
    (L : Submodule ℂ H) [CompleteSpace L] (hψL : ψ ∈ L)
    (hkey : ∀ a c, L.starProjection (R a φ.zero (L.starProjection (T c φ.zero ψ))) =
        L.starProjection (R a φ.zero (T c φ.zero ψ))) :
    IsBipartite M φ R T ψ ↔
      IsBipartiteIn (compressSet L M) (compressSet L M.commutant) φ
        (compressMat L R) (compressMat L T) (toSub L ψ) := by
  have hPψ : L.starProjection ψ = ψ := Submodule.starProjection_eq_self_iff.mpr hψL
  have hψ' : ((toSub L ψ : L) : H) = ψ := hPψ
  have hcomp : ∀ a c, ((ampLeft (compressMat L R) (ampRight (compressMat L T)
      (e0ψe0 φ (toSub L ψ))) a c : L) : H) = L.starProjection (R a φ.zero (T c φ.zero ψ)) := by
    intro a c
    rw [amp_eq]
    show L.starProjection (R a φ.zero (L.starProjection (T c φ.zero ((toSub L ψ : L) : H)))) = _
    rw [hψ', hkey]
  have hflip : ∀ a c, ((ExactEmbezzlement.flip (phiTensor φ (toSub L ψ)) a c : L) : H) =
      if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
    intro a c
    simp only [ExactEmbezzlement.flip, phiTensor]
    split_ifs
    · rw [Submodule.coe_smul, hψ']
    · rfl
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, heq⟩ := h
    have h3 : ∀ a c, R a φ.zero (T c φ.zero ψ) =
        if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
      intro a c
      have := congrFun (congrFun heq a) c
      rw [amp_eq] at this
      rw [this]
      rfl
    refine ⟨fun i j => ⟨R i j, hR i j, rfl⟩, fun i j => ⟨T i j, hT i j, rfl⟩,
      isContraction_compressMat L R hRc, isContraction_compressMat L T hTc, ?_, ?_⟩
    · rw [Submodule.coe_norm, hψ', hψ]
    · funext a c
      apply Subtype.ext
      rw [hcomp, hflip, h3]
      split_ifs
      · rw [map_smul, hPψ]
      · rw [map_zero]
  · intro h
    obtain ⟨_, _, _, _, _, heq⟩ := h
    have hP3 : ∀ a c, L.starProjection (R a φ.zero (T c φ.zero ψ)) =
        if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
      intro a c
      have e := congrArg (fun z : L => (z : H)) (congrFun (congrFun heq a) c)
      rw [hcomp, hflip] at e
      exact e
    have hle : ∀ c a, ‖L.starProjection (R a φ.zero (T c φ.zero ψ))‖ ^ 2 ≤
        ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2 := fun c a =>
      pow_le_pow_left₀ (norm_nonneg _) (L.norm_starProjection_apply_le _) 2
    have hsum1 : ∑ c, ∑ a, ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2 ≤ 1 := by
      calc ∑ c, ∑ a, ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2 ≤ ∑ c, ‖T c φ.zero ψ‖ ^ 2 :=
            Finset.sum_le_sum (fun c _ => col_sum_sq_le R hRc φ.zero _)
      _ ≤ ‖ψ‖ ^ 2 := col_sum_sq_le T hTc φ.zero ψ
      _ = 1 := by rw [hψ]; norm_num
    have hsum2 : ∑ c, ∑ a, ‖L.starProjection (R a φ.zero (T c φ.zero ψ))‖ ^ 2 = 1 := by
      simp only [hP3]
      exact sum_sq_delta φ ψ hψ
    have hout : ∀ c, ∑ a, ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2 =
        ∑ a, ‖L.starProjection (R a φ.zero (T c φ.zero ψ))‖ ^ 2 :=
      sum_eq_of_le (fun c => ∑ a, ‖L.starProjection (R a φ.zero (T c φ.zero ψ))‖ ^ 2)
        (fun c => ∑ a, ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2)
        (fun c => Finset.sum_le_sum (fun a _ => hle c a)) (le_of_le_of_eq hsum1 hsum2.symm)
    have hin : ∀ a c, ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2 =
        ‖L.starProjection (R a φ.zero (T c φ.zero ψ))‖ ^ 2 := by
      intro a c
      exact sum_eq_of_le (fun a => ‖L.starProjection (R a φ.zero (T c φ.zero ψ))‖ ^ 2)
        (fun a => ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2) (fun a => hle c a) (hout c).le a
    have h3 : ∀ a c, R a φ.zero (T c φ.zero ψ) =
        if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
      intro a c
      have e2 : ‖L.starProjection (R a φ.zero (T c φ.zero ψ))‖ = ‖R a φ.zero (T c φ.zero ψ)‖ :=
        ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hin a c)).symm
      rw [← hP3 a c]
      exact (Submodule.starProjection_eq_self_iff.mpr
        ((Submodule.mem_iff_norm_starProjection L _).mpr e2)).symm
    refine ⟨hR, hT, hRc, hTc, hψ, ?_⟩
    funext a c
    rw [amp_eq, h3 a c]
    rfl

/-- The key commutation for `QH = PH ∩ P'H`. -/
lemma Q_key (M : VonNeumannAlgebra H) (ψ : H) (A B : H →L[ℂ] H) (hA : A ∈ M)
    (hB : B ∈ M.commutant) :
    (qSubspace M ψ).starProjection (A ((qSubspace M ψ).starProjection (B ψ))) =
      (qSubspace M ψ).starProjection (A (B ψ)) := by
  have hP'M : (supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection ∈
      M.commutant := P_mem M.commutant ψ
  have hBψ : B ψ ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ := supp_inv M ψ B hB ψ (psi_mem M ψ)
  have hQle' : qSubspace M ψ ≤ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ := inf_le_right
  have hperp : (supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ)ᗮ ≤ (qSubspace M ψ)ᗮ :=
    Submodule.orthogonal_le hQle'
  have e1 : (qSubspace M ψ).starProjection (B ψ) =
      (supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection (B ψ) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact Submodule.mem_inf.mpr ⟨supp_inv M ψ _ hP'M _ hBψ,
        Submodule.starProjection_apply_mem _ _⟩
    · exact hperp (Submodule.sub_starProjection_mem_orthogonal _)
  have e2 : A ((supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection (B ψ)) =
      (supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection (A (B ψ)) := by
    have hc : A * (supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection =
        (supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection * A :=
      (VonNeumannAlgebra.mem_commutant_iff.mp hP'M) A hA
    rw [← ContinuousLinearMap.mul_apply A, hc, ContinuousLinearMap.mul_apply]
  have e3 : ∀ y, (qSubspace M ψ).starProjection
      ((supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection y) =
        (qSubspace M ψ).starProjection y := by
    intro y
    have h0 : (qSubspace M ψ).starProjection
        (y - (supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ).starProjection y) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact hperp (Submodule.sub_starProjection_mem_orthogonal _)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  rw [e1, e2, e3]

end P2M_6a7bcfa0

open P2M_6a7bcfa0 in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hT : ∀ i j, T i j ∈ M.commutant)
    (hRc : IsContraction R) (hTc : IsContraction T) (hψ : ‖ψ‖ = 1) :
    let LP := supportSubspace (M : Set (H →L[ℂ] H)) ψ
    let LP' := supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ
    (IsBipartite M φ R T ψ ↔
      IsBipartiteIn (compressSet LP M) (compressSet LP M.commutant) φ
        (compressMat LP R) (compressMat LP T) (toSub LP ψ)) ∧
    (IsBipartite M φ R T ψ ↔
      IsBipartiteIn (compressSet LP' M) (compressSet LP' M.commutant) φ
        (compressMat LP' R) (compressMat LP' T) (toSub LP' ψ)) ∧
    (IsBipartite M φ R T ψ ↔
      IsBipartiteIn (compressSet (qSubspace M ψ) M) (compressSet (qSubspace M ψ) M.commutant) φ
        (compressMat (qSubspace M ψ) R) (compressMat (qSubspace M ψ) T)
        (toSub (qSubspace M ψ) ψ)) := by
  intro LP LP'
  refine ⟨?_, ?_, ?_⟩
  · refine bip_equiv φ M R T ψ hR hT hRc hTc hψ LP (psi_mem M ψ) (fun a c => ?_)
    rw [Submodule.starProjection_eq_self_iff.mpr (supp_inv M ψ _ (hT c φ.zero) ψ (psi_mem M ψ))]
  · refine bip_equiv φ M R T ψ hR hT hRc hTc hψ LP' (psi_mem M.commutant ψ) (fun a c => ?_)
    have hP'M : LP'.starProjection ∈ M.commutant := P_mem M.commutant ψ
    have hc : R a φ.zero * LP'.starProjection = LP'.starProjection * R a φ.zero :=
      (VonNeumannAlgebra.mem_commutant_iff.mp hP'M) (R a φ.zero) (hR a φ.zero)
    rw [← ContinuousLinearMap.mul_apply (R a φ.zero) LP'.starProjection, hc,
      ContinuousLinearMap.mul_apply, proj_idem]
  · exact bip_equiv φ M R T ψ hR hT hRc hTc hψ (qSubspace M ψ)
      (Submodule.mem_inf.mpr ⟨psi_mem M ψ, psi_mem M.commutant ψ⟩)
      (fun a c => Q_key M ψ (R a φ.zero) (T c φ.zero) (hR a φ.zero) (hT c φ.zero))
