-- Prove2me | solution 1 for OneBitRenyi.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:14:31.258699+00:00
-- url     : https://prove2.me/submissions/47abd4b6-839c-4a7c-9c8e-ddbf7e112a25

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius

open Matrix
open scoped ENNReal ComplexOrder

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L41

section mat

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec_eq (ρ : Matrix n n ℂ) (hH : ρ.IsHermitian) :
    spec ρ = Finset.univ.val.map hH.eigenvalues := by
  unfold spec
  rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  congr 1

lemma eig_sum (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) : ∑ i, hρ.1.1.eigenvalues i = 1 := by
  have h := hρ.1.1.trace_eq_sum_eigenvalues
  have h3 : (∑ i, ((hρ.1.1.eigenvalues i : ℝ) : ℂ)) = 1 := h.symm.trans hρ.2
  have h2 : ((∑ i, hρ.1.1.eigenvalues i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    exact h3
  exact Complex.ofReal_injective h2

lemma sum_filter_pos (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < hρ.1.1.eigenvalues i), g (hρ.1.1.eigenvalues i) =
      ∑ i, g (hρ.1.1.eigenvalues i) := by
  rw [Finset.sum_filter_of_ne]
  intro i _ hi
  rcases (hρ.1.eigenvalues_nonneg i).eq_or_lt with h | h
  · exfalso; apply hi; rw [← h, hg]
  · exact h

lemma opNorm_ge (ρ : Matrix n n ℂ) (hH : ρ.IsHermitian) (i : n) :
    hH.eigenvalues i ≤ opNorm ρ := by
  unfold opNorm
  set v := hH.eigenvectorBasis i with hv
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have happ : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ρ v = (hH.eigenvalues i : ℂ) • v := by
    have h1 : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ρ v =
        WithLp.toLp 2 (ρ *ᵥ v.ofLp) := by
      rw [← Matrix.toEuclideanCLM_toLp]
    rw [h1]
    have h2 := hH.mulVec_eigenvectorBasis i
    rw [← hv] at h2
    ext j
    have := congrFun h2 j
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    rw [this]
    simp [Pi.smul_apply, RCLike.real_smul_eq_coe_mul]
  have hle := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ρ).le_opNorm v
  rw [happ, norm_smul, hv1, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  exact le_trans (le_abs_self _) hle

lemma trace_sq (ρ : Matrix n n ℂ) (hH : ρ.IsHermitian) :
    (ρ * ρ).trace = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) ^ 2 := by
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hD
  have e : ρ * ρ = U * (D * D) * star U := by
    rw [hspec]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hD,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [sq]

end mat

section norms

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma opNorm_nonneg' (M : Matrix n n ℂ) : 0 ≤ opNorm M := norm_nonneg _

lemma opNorm_add (A B : Matrix n n ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  rw [map_add]
  exact norm_add_le _ _

lemma opNorm_smul (c : ℂ) (A : Matrix n n ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm
  rw [map_smul]
  exact norm_smul _ _

lemma opNorm_sub (A B : Matrix n n ℂ) : opNorm A ≤ opNorm (A - B) + opNorm B := by
  have := opNorm_add (A - B) B
  rw [sub_add_cancel] at this
  exact this

lemma opNorm_one_le : opNorm (1 : Matrix n n ℂ) ≤ 1 := by
  unfold opNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

lemma hsNorm_nonneg' {m' : Type*} [Fintype m'] (M : Matrix m' n ℂ) : 0 ≤ hsNorm M :=
  Real.sqrt_nonneg _

lemma hsNorm_sq {m' : Type*} [Fintype m'] (M : Matrix m' n ℂ) :
    hsNorm M ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  unfold hsNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))]

lemma opNorm_le_hs (M : Matrix n n ℂ) : opNorm M ≤ hsNorm M := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg' M) (fun x => ?_)
  have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M x‖ ^ 2 ≤ (hsNorm M * ‖x‖) ^ 2 := by
    rw [mul_pow, hsNorm_sq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M x).ofLp i = ∑ j, M i j * x.ofLp j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hv]
    calc ‖∑ j, M i j * x.ofLp j‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
          simp [norm_mul]
      _ ≤ (∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖x.ofLp j‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖x.ofLp j‖)
  have h2 : 0 ≤ hsNorm M * ‖x‖ := mul_nonneg (hsNorm_nonneg' M) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h2 two_ne_zero).mp h1

/-- `Re Tr(Q X) ≤ ‖Q‖` for a density matrix `X`. -/
lemma re_trace_le (Q X : Matrix n n ℂ) (hX : IsDensity X) : (Q * X).trace.re ≤ opNorm Q := by
  set hH := hX.1.1 with hHdef
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hD
  have htr : (Q * X).trace = (star U * Q * U * D).trace := by
    rw [hspec]
    rw [show Q * (U * D * star U) = (Q * U * D) * star U by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  have hdiag : (star U * Q * U * D).trace = ∑ k, (star U * Q * U) k k * (hH.eigenvalues k : ℂ) := by
    rw [hD, Matrix.trace]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [Matrix.mul_diagonal]
  rw [hdiag, Complex.re_sum]
  have hk : ∀ k, ((star U * Q * U) k k * (hH.eigenvalues k : ℂ)).re ≤ hH.eigenvalues k * opNorm Q := by
    intro k
    have he : (star U * Q * U) k k =
        inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Q (hH.eigenvectorBasis k)) := by
      rw [show Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Q (hH.eigenvectorBasis k) =
        WithLp.toLp 2 (Q *ᵥ (hH.eigenvectorBasis k).ofLp) by rw [← Matrix.toEuclideanCLM_toLp]]
      simp only [PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, hU, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.star_apply,
        RCLike.star_def, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    rw [he]
    have hv1 : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
    have h1 : ‖inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Q (hH.eigenvectorBasis k))‖
        ≤ opNorm Q := by
      refine le_trans (norm_inner_le_norm _ _) ?_
      rw [hv1, one_mul]
      have := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Q).le_opNorm (hH.eigenvectorBasis k)
      rw [hv1, mul_one] at this
      exact this
    have h2 : 0 ≤ hH.eigenvalues k := hX.1.eigenvalues_nonneg k
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h3 := Complex.re_le_norm (inner ℂ (hH.eigenvectorBasis k)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Q (hH.eigenvectorBasis k)))
    nlinarith
  calc ∑ k, ((star U * Q * U) k k * (hH.eigenvalues k : ℂ)).re
      ≤ ∑ k, hH.eigenvalues k * opNorm Q := Finset.sum_le_sum (fun k _ => hk k)
    _ = opNorm Q := by rw [← Finset.sum_mul, eig_sum X hX, one_mul]

end norms

section chan

variable {m K : ℕ} (W : Fin K → Matrix (Fin m) (Fin m) ℂ)

/-- `M(X) = [Tr(W_s X W_t^*)]`, so that `Φ(X) = M(X)/K`. -/
noncomputable def Mm (X : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun s t => (W s * X * (W t)ᴴ).trace

lemma phi_eq (X : Matrix (Fin m) (Fin m) ℂ) : phiW W X = ((K : ℂ)⁻¹) • Mm W X := by
  unfold phiW Mm
  rw [Fintype.card_fin]

lemma tr_unit (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) (X : Matrix (Fin m) (Fin m) ℂ)
    (s : Fin K) : (W s * X * (W s)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h := (Matrix.mem_unitaryGroup_iff'.mp (hW s))
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, Matrix.one_mul]

lemma Mm_herm (X : Matrix (Fin m) (Fin m) ℂ) (hX : X.IsHermitian) : (Mm W X).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, Mm, Matrix.of_apply]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

lemma phi_density (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) (hK : 0 < K)
    (X : Matrix (Fin m) (Fin m) ℂ) (hX : IsDensity X) : IsDensity (phiW W X) := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [phi_eq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · have hH := Mm_herm W X hX.1.1
      show ((K : ℂ)⁻¹ • Mm W X)ᴴ = (K : ℂ)⁻¹ • Mm W X
      rw [Matrix.conjTranspose_smul, hH.eq]
      congr 1
      simp
    · set Y : Matrix (Fin m) (Fin m) ℂ := ∑ s, star (x s) • W s with hY
      have hpsd := hX.1.mul_mul_conjTranspose_same Y
      have htr := hpsd.trace_nonneg
      have e : star x ⬝ᵥ (Mm W X *ᵥ x) = (Y * X * Yᴴ).trace := by
        simp only [hY, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_star,
          Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Mm, Matrix.of_apply,
          Finset.mul_sum, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
        ring
      rw [Matrix.smul_mulVec, dotProduct_smul, e, smul_eq_mul]
      have hKpos : (0 : ℂ) ≤ (K : ℂ)⁻¹ := by
        have e : ((K : ℂ))⁻¹ = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [e]
        exact Complex.zero_le_real.mpr (by positivity)
      exact mul_nonneg hKpos htr
  · rw [Matrix.trace_smul]
    have hMt : (Mm W X).trace = (K : ℂ) := by
      rw [Matrix.trace]
      have : ∀ s, (Mm W X).diag s = 1 := fun s => by
        simp only [Matrix.diag, Mm, Matrix.of_apply]
        rw [tr_unit W hW X s, hX.2]
      simp_rw [this]
      simp
    rw [hMt, smul_eq_mul, inv_mul_cancel₀ hK0]

lemma unitary_prod (hm : 0 < m) (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) (i j : Fin K) :
    opNorm ((W i)ᴴ * W j) ≤ 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hu : (W i)ᴴ * W j ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    have h1 : (W i)ᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem (hW i)
    exact Submonoid.mul_mem _ h1 (hW j)
  have hT : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) ((W i)ᴴ * W j) ∈
      unitary (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) := by
    rw [Unitary.mem_iff]
    rw [← map_star, ← map_mul, ← map_mul, (Matrix.mem_unitaryGroup_iff'.mp hu),
      (Matrix.mem_unitaryGroup_iff.mp hu), map_one]
    exact ⟨rfl, rfl⟩
  unfold opNorm
  rw [CStarRing.norm_of_mem_unitary hT]

lemma opNorm_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) ℂ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
  unfold opNorm
  rw [map_sum]
  exact norm_sum_le _ _

lemma QW_bound (hm : 0 < m) (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin K) (Fin K) ℂ) (hA : Admissible A) : opNorm (QW W A) ≤ (K : ℝ) ^ 2 := by
  unfold QW
  have hAij : ∀ i j, ‖A i j‖ ≤ 1 := by
    intro i j
    have h1 : ‖A i j‖ ^ 2 ≤ hsNorm A ^ 2 := by
      rw [hsNorm_sq]
      have := Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖ ^ 2)
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Finset.mem_univ i)
      have h2 := Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      linarith
    rw [hA.2.2, one_pow] at h1
    nlinarith [norm_nonneg (A i j)]
  calc opNorm (∑ i, ∑ j, A i j • ((W i)ᴴ * W j))
      ≤ ∑ i, opNorm (∑ j, A i j • ((W i)ᴴ * W j)) := opNorm_sum _ _
    _ ≤ ∑ i, ∑ j, opNorm (A i j • ((W i)ᴴ * W j)) :=
        Finset.sum_le_sum (fun i _ => opNorm_sum _ _)
    _ ≤ ∑ i : Fin K, ∑ j : Fin K, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [opNorm_smul]
        have := unitary_prod W hm hW i j
        have := hAij i j
        nlinarith [norm_nonneg (A i j), opNorm_nonneg' ((W i)ᴴ * W j)]
    _ = (K : ℝ) ^ 2 := by simp [sq]

lemma Gamma_nonneg : 0 ≤ GammaK W := by
  apply Real.sSup_nonneg
  rintro _ ⟨A, _, rfl⟩
  exact opNorm_nonneg' _

lemma le_Gamma (hm : 0 < m) (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin K) (Fin K) ℂ) (hA : Admissible A) : opNorm (QW W A) ≤ GammaK W := by
  apply le_csSup
  · refine ⟨(K : ℝ) ^ 2, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    exact QW_bound W hm hW B hB
  · exact ⟨A, hA, rfl⟩

lemma hsNorm_smul (c : ℂ) (B : Matrix (Fin K) (Fin K) ℂ) : hsNorm (c • B) = ‖c‖ * hsNorm B := by
  unfold hsNorm
  have : ∑ i, ∑ j, ‖(c • B) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma QW_smul (c : ℂ) (A : Matrix (Fin K) (Fin K) ℂ) : QW W (c • A) = c • QW W A := by
  unfold QW
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, smul_smul]

lemma Mm_trace (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) (X : Matrix (Fin m) (Fin m) ℂ)
    (hX : IsDensity X) : (Mm W X).trace = (K : ℂ) := by
  rw [Matrix.trace]
  have : ∀ s, (Mm W X).diag s = 1 := fun s => by
    simp only [Matrix.diag, Mm, Matrix.of_apply]
    rw [tr_unit W hW X s, hX.2]
  simp_rw [this]
  simp

lemma key_bound (hm : 0 < m) (hK : 0 < K) (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) (hX : IsDensity X) :
    (K : ℝ) * hsNorm (phiW W X - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) ≤ GammaK W := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set B := Mm W X - 1 with hBdef
  have h1 : (K : ℝ) * hsNorm (phiW W X - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) = hsNorm B := by
    rw [phi_eq, ← smul_sub, hsNorm_smul, norm_inv, Complex.norm_natCast, ← mul_assoc,
      mul_inv_cancel₀ hKr.ne', one_mul]
  rw [h1]
  have hBh : B.IsHermitian := by
    rw [hBdef]
    exact (Mm_herm W X hX.1.1).sub Matrix.isHermitian_one
  have hBt : B.trace = 0 := by
    rw [hBdef, Matrix.trace_sub, Mm_trace W hW X hX, Matrix.trace_one, Fintype.card_fin, sub_self]
  have hQB : (QW W B * X).trace.re = hsNorm B ^ 2 := by
    have e1 : (QW W B * X).trace = ∑ i, ∑ j, B i j * (Mm W X) j i := by
      unfold QW
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Mm, Matrix.of_apply]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have e2 : ∀ i j, (Mm W X) j i = B j i + (1 : Matrix (Fin K) (Fin K) ℂ) j i := by
      intro i j
      rw [hBdef, Matrix.sub_apply]
      ring
    have e3 : ∀ i j, B j i = star (B i j) := by
      intro i j
      have := congrFun (congrFun hBh j) i
      simp only [Matrix.conjTranspose_apply] at this
      exact this.symm
    rw [e1]
    simp_rw [e2, mul_add, Finset.sum_add_distrib]
    have e4 : ∑ i, ∑ j, B i j * (1 : Matrix (Fin K) (Fin K) ℂ) j i = B.trace := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Matrix.one_apply_ne hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e4, hBt, add_zero, hsNorm_sq, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [e3 i j, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  by_cases h0 : hsNorm B = 0
  · rw [h0]; exact Gamma_nonneg W
  have hpos : 0 < hsNorm B := lt_of_le_of_ne (hsNorm_nonneg' B) (Ne.symm h0)
  set A : Matrix (Fin K) (Fin K) ℂ := (((hsNorm B)⁻¹ : ℝ) : ℂ) • B with hAdef
  have hA : Admissible A := by
    refine ⟨?_, ?_, ?_⟩
    · show ((((hsNorm B)⁻¹ : ℝ) : ℂ) • B)ᴴ = (((hsNorm B)⁻¹ : ℝ) : ℂ) • B
      rw [Matrix.conjTranspose_smul, hBh.eq, Complex.star_def, Complex.conj_ofReal]
    · rw [hAdef, Matrix.trace_smul, hBt, smul_zero]
    · rw [hAdef, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
  have hBA : B = ((hsNorm B : ℝ) : ℂ) • A := by
    rw [hAdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
  have h2 : hsNorm B ^ 2 ≤ hsNorm B * GammaK W := by
    rw [← hQB]
    conv_lhs => rw [hBA]
    rw [QW_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ hpos.le
    exact le_trans (re_trace_le _ X hX) (le_Gamma W hm hW A hA)
  nlinarith

end chan

section fin2

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_sq_hs (M : Matrix n n ℂ) (hM : M.IsHermitian) : (M * M).trace.re = hsNorm M ^ 2 := by
  have e3 : ∀ i j, M j i = star (M i j) := by
    intro i j
    have := congrFun (congrFun hM j) i
    simp only [Matrix.conjTranspose_apply] at this
    exact this.symm
  rw [hsNorm_sq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [e3 i j, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast


end fin2

section attain

variable {m K : ℕ} (W : Fin K → Matrix (Fin m) (Fin m) ℂ)

lemma purity_eq (hK : 0 < K) (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) (hX : IsDensity X) :
    (phiW W X * phiW W X).trace.re =
      hsNorm (phiW W X - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) ^ 2 + 1 / K := by
  have hσ := phi_density W hW hK X hX
  set σ := phiW W X with hσdef
  set c : ℂ := ((K : ℂ)⁻¹) with hc
  set τ := σ - c • (1 : Matrix (Fin K) (Fin K) ℂ) with hτ
  have hτh : τ.IsHermitian := by
    rw [hτ]
    refine hσ.1.1.sub ?_
    show (c • (1 : Matrix (Fin K) (Fin K) ℂ))ᴴ = c • 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hc]
    congr 1
    simp
  have hτt : τ.trace = 0 := by
    rw [hτ, Matrix.trace_sub, hσ.2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, hc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), sub_self]
  have hσeq : σ = τ + c • (1 : Matrix (Fin K) (Fin K) ℂ) := by rw [hτ, sub_add_cancel]
  have e : σ * σ = τ * τ + (2 * c) • τ + (c * c) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    rw [hσeq, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, two_mul, add_smul]
    abel
  rw [e, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hτt,
    Matrix.trace_one, Fintype.card_fin, smul_zero, add_zero, smul_eq_mul, Complex.add_re,
    trace_sq_hs τ hτh]
  congr 1
  rw [hc]
  have : ((K : ℂ)⁻¹ * (K : ℂ)⁻¹ * (K : ℂ)) = (((1 / (K : ℝ)) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [this, Complex.ofReal_re]

lemma unit_density (x : Fin m → ℂ) (hx : star x ⬝ᵥ x = 1) :
    IsDensity (Matrix.vecMulVec x (star x)) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star x, ?_⟩
  rw [← hx]
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma phi_pure (x : Fin m → ℂ) :
    phiW W (Matrix.vecMulVec x (star x)) = ((K : ℂ)⁻¹) • gram W x := by
  rw [phi_eq]
  congr 1
  ext s t
  simp only [Mm, OneBitRenyi.gram, Matrix.of_apply]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

lemma gram_sub (hK : 0 < K) (x : Fin m → ℂ) :
    gram W x - 1 = (K : ℂ) • (phiW W (Matrix.vecMulVec x (star x)) -
      ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) := by
  rw [phi_pure, ← smul_sub, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_smul]

lemma ub1 (hm : 0 < m) (hK : 0 < K) (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (x : Fin m → ℂ) (hx : star x ⬝ᵥ x = 1) : hsNorm (gram W x - 1) ≤ GammaK W := by
  rw [gram_sub W hK x, hsNorm_smul, Complex.norm_natCast]
  exact key_bound W hm hK hW _ (unit_density x hx)

lemma opNorm_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

lemma opNorm_unitary (hm : 0 < m) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) : opNorm U ≤ 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hT : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) U ∈
      unitary (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) := by
    rw [Unitary.mem_iff]
    rw [← map_star, ← map_mul, ← map_mul, (Matrix.mem_unitaryGroup_iff'.mp hU),
      (Matrix.mem_unitaryGroup_iff.mp hU), map_one]
    exact ⟨rfl, rfl⟩
  unfold opNorm
  rw [CStarRing.norm_of_mem_unitary hT]

lemma opNorm_diag (d : Fin m → ℝ) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ i, |d i| ≤ L) :
    opNorm (Matrix.diagonal (RCLike.ofReal ∘ d) : Matrix (Fin m) (Fin m) ℂ) ≤ L := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hL0 (fun x => ?_)
  have h1 : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
      (Matrix.diagonal (RCLike.ofReal ∘ d) : Matrix (Fin m) (Fin m) ℂ) x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, Function.comp_apply, norm_mul]
    have : ‖(RCLike.ofReal (d i) : ℂ)‖ = |d i| := by simp
    rw [this, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) (hL i) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)) two_ne_zero).mp h1

lemma herm_opNorm (hm : 0 < m) (Q : Matrix (Fin m) (Fin m) ℂ) (hQ : Q.IsHermitian) :
    ∃ e : Fin m → ℂ, star e ⬝ᵥ e = 1 ∧ opNorm Q ≤ ‖star e ⬝ᵥ (Q *ᵥ e)‖ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |hQ.eigenvalues i|)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set v := hQ.eigenvectorBasis k with hv
  have hv1 : ‖v‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 k
  have hee : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [hv1] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [one_pow, RCLike.ofReal_one] at h
    rw [dotProduct_comm] at h
    exact h
  refine ⟨v.ofLp, hee, ?_⟩
  have hQv : Q *ᵥ v.ofLp = (hQ.eigenvalues k : ℂ) • v.ofLp := by
    have h2 := hQ.mulVec_eigenvectorBasis k
    rw [← hv] at h2
    rw [h2]
    ext j
    simp [RCLike.real_smul_eq_coe_mul]
  rw [hQv, dotProduct_smul, hee, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- `‖Q‖ ≤ max |λ|`
  have hspec := hQ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hQeq := congrArg opNorm hspec
  rw [hQeq]
  have hU := (hQ.eigenvectorUnitary).2
  have hUs : star (hQ.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) ∈
      Matrix.unitaryGroup (Fin m) ℂ := Unitary.star_mem hU
  calc opNorm ((hQ.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues) * star (hQ.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ))
      ≤ opNorm ((hQ.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues)) *
        opNorm (star (hQ.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) := opNorm_mul _ _
    _ ≤ (opNorm (hQ.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
          opNorm (Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues) : Matrix (Fin m) (Fin m) ℂ)) * 1 := by
        apply mul_le_mul (opNorm_mul _ _) (opNorm_unitary hm _ hUs) (opNorm_nonneg' _)
        exact mul_nonneg (opNorm_nonneg' _) (opNorm_nonneg' _)
    _ ≤ (1 * |hQ.eigenvalues k|) * 1 := by
        apply mul_le_mul_of_nonneg_right _ zero_le_one
        apply mul_le_mul (opNorm_unitary hm _ hU)
          (opNorm_diag _ _ (abs_nonneg _) (fun i => hk i (Finset.mem_univ _))) (opNorm_nonneg' _)
          zero_le_one
    _ = |hQ.eigenvalues k| := by ring

lemma inner_Q (A : Matrix (Fin K) (Fin K) ℂ) (x : Fin m → ℂ) :
    star x ⬝ᵥ (QW W A *ᵥ x) = ∑ i, ∑ j, A i j * gram W x j i := by
  unfold QW
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [OneBitRenyi.gram, Matrix.of_apply]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma cs_bound (A B : Matrix (Fin K) (Fin K) ℂ) :
    ‖∑ i, ∑ j, A i j * B j i‖ ≤ hsNorm A * hsNorm B := by
  have h1 : ‖∑ i, ∑ j, A i j * B j i‖ ≤ ∑ p : Fin K × Fin K, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    simp [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin K × Fin K => ‖A p.1 p.2‖)
    (fun p => ‖B p.2 p.1‖)
  have hA : ∑ p : Fin K × Fin K, ‖A p.1 p.2‖ ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq, Fintype.sum_prod_type]
  have hB : ∑ p : Fin K × Fin K, ‖B p.2 p.1‖ ^ 2 = hsNorm B ^ 2 := by
    rw [hsNorm_sq, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hA, hB] at h2
  have h3 : ∑ p : Fin K × Fin K, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ ≤ hsNorm A * hsNorm B := by
    have hnn : 0 ≤ ∑ p : Fin K × Fin K, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ :=
      Finset.sum_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hm' : 0 ≤ hsNorm A * hsNorm B := mul_nonneg (hsNorm_nonneg' _) (hsNorm_nonneg' _)
    nlinarith [sq_nonneg (∑ p : Fin K × Fin K, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ - hsNorm A * hsNorm B)]
  linarith

lemma QW_herm (A : Matrix (Fin K) (Fin K) ℂ) (hA : A.IsHermitian) : (QW W A).IsHermitian := by
  unfold QW
  show (∑ i, ∑ j, A i j • ((W i)ᴴ * W j))ᴴ = ∑ i, ∑ j, A i j • ((W i)ᴴ * W j)
  rw [Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  congr 1
  have := congrFun (congrFun hA i) j
  simp only [Matrix.conjTranspose_apply] at this
  exact this

lemma Q_le_f (hm : 0 < m) (A : Matrix (Fin K) (Fin K) ℂ) (hA : Admissible A) :
    ∃ e : Fin m → ℂ, star e ⬝ᵥ e = 1 ∧ opNorm (QW W A) ≤ hsNorm (gram W e - 1) := by
  obtain ⟨e, he, hle⟩ := herm_opNorm hm _ (QW_herm W A hA.1)
  refine ⟨e, he, le_trans hle ?_⟩
  rw [inner_Q]
  have e1 : ∑ i, ∑ j, A i j * gram W e j i = ∑ i, ∑ j, A i j * (gram W e - 1) j i := by
    have h : ∑ i, ∑ j, A i j * (1 : Matrix (Fin K) (Fin K) ℂ) j i = A.trace := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Matrix.one_apply_ne hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [h, hA.2.1, sub_zero]
  rw [e1]
  have := cs_bound A (gram W e - 1)
  rw [hA.2.2, one_mul] at this
  exact this

lemma cont_f : Continuous (fun x : Fin m → ℂ => hsNorm (gram W x - 1)) := by
  unfold hsNorm OneBitRenyi.gram
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.pow
  apply Continuous.norm
  simp only [Matrix.sub_apply, Matrix.of_apply]
  apply Continuous.sub _ continuous_const
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul
  · apply Continuous.star
    apply continuous_finsetSum
    intro l _
    exact continuous_const.mul (continuous_apply l)
  · apply continuous_finsetSum
    intro l _
    exact continuous_const.mul (continuous_apply l)

lemma attain (hm : 0 < m) (hK : 0 < K) (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    ∃ x : Fin m → ℂ, star x ⬝ᵥ x = 1 ∧ hsNorm (gram W x - 1) = GammaK W := by
  set S : Set (Fin m → ℂ) := {x | star x ⬝ᵥ x = 1} with hS
  have hcont : Continuous (fun x : Fin m → ℂ => star x ⬝ᵥ x) := by
    simp only [dotProduct, Pi.star_apply]
    exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).star).mul (continuous_apply i))
  have hclosed : IsClosed S := isClosed_eq hcont continuous_const
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hx' : star x ⬝ᵥ x = 1 := hx
    have h1 : ∑ j, ‖x j‖ ^ 2 = 1 := by
      have : ((∑ j, ‖x j‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := by
        simp only [dotProduct, Pi.star_apply]
        push_cast
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      rw [hx'] at this
      exact_mod_cast this
    have h2 : ‖x i‖ ^ 2 ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (x i)]
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hm⟩ 1, ?_⟩
    show star (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ)) ⬝ᵥ Pi.single ⟨0, hm⟩ 1 = 1
    simp [dotProduct, Pi.single_apply]
  obtain ⟨x, hxS, hmax⟩ := hcomp.exists_isMaxOn hne (cont_f W).continuousOn
  refine ⟨x, hxS, le_antisymm (ub1 W hm hK hW x hxS) ?_⟩
  apply Real.sSup_le
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨e, he, hle⟩ := Q_le_f W hm A hA
    exact le_trans hle (hmax he)
  · exact hsNorm_nonneg' _

end attain

end L41

open L41 in
/-- **Lemma 4.1** (exact Gram radius and maximum purity), arXiv:2609.18747v1, p. 10. For every
finite unitary tuple `W = (W_1, …, W_K)` in `U(m)` and the channel `Φ(X) = (1/K)[Tr(W_i X W_j*)]`,
`Γ_K(W) = max_{‖x‖=1} ‖G_x − I_K‖_HS = K max_{X ∈ D(C^m)} ‖Φ(X) − I_K/K‖_HS` (20) and
`max_{X ∈ D(C^m)} Tr(Φ(X)²) = 1/K + Γ_K(W)²/K²` (21). Each maximum is stated as `IsGreatest`
(value and attainment). -/
theorem solution {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (W : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    IsGreatest {c : ℝ | ∃ x : Fin m → ℂ, star x ⬝ᵥ x = 1 ∧ c = hsNorm (gram W x - 1)}
      (GammaK W) ∧
    IsGreatest {c : ℝ | ∃ X : Matrix (Fin m) (Fin m) ℂ, IsDensity X ∧
      c = (K : ℝ) * hsNorm (phiW W X - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ))} (GammaK W) ∧
    IsGreatest {c : ℝ | ∃ X : Matrix (Fin m) (Fin m) ℂ, IsDensity X ∧
      c = (phiW W X * phiW W X).trace.re} (1 / (K : ℝ) + GammaK W ^ 2 / (K : ℝ) ^ 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨x, hx, hxΓ⟩ := attain W hm hK hW
  have hXd := unit_density x hx
  set X := Matrix.vecMulVec x (star x) with hXdef
  have hKX : (K : ℝ) * hsNorm (phiW W X - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
      GammaK W := by
    rw [← hxΓ, gram_sub W hK x, hsNorm_smul, Complex.norm_natCast]
  refine ⟨⟨⟨x, hx, hxΓ.symm⟩, ?_⟩, ⟨⟨X, hXd, hKX.symm⟩, ?_⟩, ⟨⟨X, hXd, ?_⟩, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ub1 W hm hK hW y hy
  · rintro _ ⟨Y, hY, rfl⟩
    exact key_bound W hm hK hW Y hY
  · rw [purity_eq W hK hW X hXd]
    have : hsNorm (phiW W X - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) = GammaK W / K := by
      rw [eq_div_iff hKr.ne', mul_comm]
      exact hKX
    rw [this]
    ring
  · rintro _ ⟨Y, hY, rfl⟩
    rw [purity_eq W hK hW Y hY]
    have h1 := key_bound W hm hK hW Y hY
    have h0 := hsNorm_nonneg' (phiW W Y - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ))
    have h2 : hsNorm (phiW W Y - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) ≤ GammaK W / K := by
      rw [le_div_iff₀ hKr]
      linarith
    have h3 : hsNorm (phiW W Y - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ)) ^ 2 ≤
        (GammaK W / K) ^ 2 := pow_le_pow_left₀ h0 h2 2
    have e : 1 / (K : ℝ) + GammaK W ^ 2 / (K : ℝ) ^ 2 = (GammaK W / K) ^ 2 + 1 / K := by ring
    rw [e]
    linarith
