-- Prove2me | solution 1 for OneBitRenyi.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:09:43.668979+00:00
-- url     : https://prove2.me/submissions/bae9bde5-aa78-4017-a4e3-4a97fa2422c3

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Theorems.hex_7d.hex_c1.Thm_OneBitRenyi_lemma_3_1

open Matrix
open scoped ENNReal ComplexOrder

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace C42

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

section final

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

/-- Higher-order bound: `Σ λ^p ≤ β^{p-2} Tr σ²`. -/
lemma renyi_ge_p (σ : Matrix n n ℂ) (hσ : IsDensity σ) (p : ℝ) (hp : 2 < p) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (h2 : (σ * σ).trace.re ≤ α) (hop : opNorm σ ≤ β) :
    (1 - p)⁻¹ * ((p - 2) * Real.log β + Real.log α) ≤ renyi (ENNReal.ofReal p) σ := by
  set hH := hσ.1.1 with hHdef
  set μ := hH.eigenvalues with hμdef
  set T := Finset.univ.filter (fun i => 0 < μ i) with hTdef
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => hσ.1.eigenvalues_nonneg i
  have hμ1 : ∑ i, μ i = 1 := eig_sum σ hσ
  have hTpos : ∀ i ∈ T, 0 < μ i := fun i hi => (Finset.mem_filter.mp hi).2
  have hTsum : ∑ i ∈ T, μ i = 1 := by
    have h := sum_filter_pos σ hσ (fun x => x) rfl
    rw [hTdef]
    exact h.trans hμ1
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hTsum
    exact zero_ne_one hTsum
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  have hp1 : ENNReal.ofReal p ≠ 1 := by
    intro h
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at this
    linarith
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hfilter : (((spec σ).filter (fun y => 0 < y)).map (fun y => y ^ p)).sum =
      ∑ i ∈ T, μ i ^ p := by
    rw [spec_eq σ hH, Multiset.filter_map, Multiset.map_map]
    rw [Finset.sum_eq_multiset_sum, hTdef, Finset.filter_val]
    rfl
  unfold renyi
  rw [if_neg hp0, if_neg hp1, if_neg hpt, hpr, hfilter]
  have hsum_pos : 0 < ∑ i ∈ T, μ i ^ p :=
    Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (hTpos i hi) p) hTne
  have hle : ∑ i ∈ T, μ i ^ p ≤ β ^ (p - 2) * α := by
    have hsq : ∑ i ∈ T, μ i ^ (2 : ℝ) = (σ * σ).trace.re := by
      rw [trace_sq σ hH]
      have : ∀ i, μ i ^ (2 : ℝ) = μ i ^ 2 := fun i => by norm_cast
      simp_rw [this]
      rw [hTdef, sum_filter_pos σ hσ (fun x => x ^ 2) (by norm_num), Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      norm_cast
    calc ∑ i ∈ T, μ i ^ p = ∑ i ∈ T, μ i ^ (p - 2) * μ i ^ (2 : ℝ) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [← Real.rpow_add (hTpos i hi)]
          ring_nf
      _ ≤ ∑ i ∈ T, β ^ (p - 2) * μ i ^ (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hμ0 i) _)
          exact Real.rpow_le_rpow (hμ0 i) (le_trans (opNorm_ge σ hH i) hop) (by linarith)
      _ = β ^ (p - 2) * (σ * σ).trace.re := by rw [← Finset.mul_sum, hsq]
      _ ≤ β ^ (p - 2) * α := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hβ.le _)
  have hlog : Real.log (∑ i ∈ T, μ i ^ p) ≤ (p - 2) * Real.log β + Real.log α := by
    calc Real.log (∑ i ∈ T, μ i ^ p) ≤ Real.log (β ^ (p - 2) * α) := Real.log_le_log hsum_pos hle
      _ = (p - 2) * Real.log β + Real.log α := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hβ _).ne' hα.ne', Real.log_rpow hβ]
  have hneg : (1 - p)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
  exact mul_le_mul_of_nonpos_left hlog hneg

end final

end C42

open C42 in
/-- **Corollary 4.2** (one-copy bounds at all orders), arXiv:2609.18747v1, p. 11. For a unitary
tuple `W = (W_1, …, W_K)` in `U(m)` with `Γ_K(W) ≤ C`, put `a = 1 + C²/K`, `b = 1 + C` (22). Every
output `σ = Φ(X)` of a state satisfies `Tr σ² ≤ a/K` and `‖σ‖ ≤ b/K` (23); consequently
`H_{min,p}(Φ) ≥ log K − log a` for `0 ≤ p ≤ 2` (24),
`H_{min,p}(Φ) ≥ log K − (log a + (p − 2) log b)/(p − 1)` for `2 ≤ p < ∞` (25), and
`H_{min,∞}(Φ) ≥ log K − log b` (26). -/
theorem solution {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (W : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) (C : ℝ) (hC : GammaK W ≤ C) :
    (∀ X : Matrix (Fin m) (Fin m) ℂ, IsDensity X →
      (phiW W X * phiW W X).trace.re ≤ aC K C / K ∧ opNorm (phiW W X) ≤ bC C / K) ∧
    (∀ p : ℝ≥0∞, p ≤ 2 → Real.log K - Real.log (aC K C) ≤ Hmin p (phiW W)) ∧
    (∀ p : ℝ, 2 ≤ p → Real.log K - (Real.log (aC K C) + (p - 2) * Real.log (bC C)) / (p - 1) ≤
      Hmin (ENNReal.ofReal p) (phiW W)) ∧
    Real.log K - Real.log (bC C) ≤ Hmin ⊤ (phiW W) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hΓ0 := Gamma_nonneg W
  have hC0 : 0 ≤ C := le_trans hΓ0 hC
  have ha : 0 < aC K C := by unfold aC; positivity
  have hb : 0 < bC C := by unfold bC; linarith
  -- the one-copy bounds
  have hone : ∀ X : Matrix (Fin m) (Fin m) ℂ, IsDensity X →
      (phiW W X * phiW W X).trace.re ≤ aC K C / K ∧ opNorm (phiW W X) ≤ bC C / K ∧
      1 / (K : ℝ) ≤ (phiW W X * phiW W X).trace.re := by
    intro X hX
    have hσ := phi_density W hW hK X hX
    set σ := phiW W X with hσdef
    set c : ℂ := ((K : ℂ)⁻¹) with hc
    set τ := σ - c • (1 : Matrix (Fin K) (Fin K) ℂ) with hτ
    have hkey := key_bound W hm hK hW X hX
    rw [← hσdef, ← hc, ← hτ] at hkey
    have hs0 : 0 ≤ hsNorm τ := hsNorm_nonneg' τ
    have hsC : hsNorm τ ≤ C / K := by
      rw [le_div_iff₀ hKr]
      linarith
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
    have htr : (σ * σ).trace.re = hsNorm τ ^ 2 + 1 / K := by
      rw [e, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hτt,
        Matrix.trace_one, Fintype.card_fin, smul_zero, add_zero, smul_eq_mul, Complex.add_re,
        trace_sq_hs τ hτh]
      congr 1
      rw [hc]
      have : ((K : ℂ)⁻¹ * (K : ℂ)⁻¹ * (K : ℂ)) = (((1 / (K : ℝ)) : ℝ) : ℂ) := by
        push_cast
        field_simp
      rw [this, Complex.ofReal_re]
    refine ⟨?_, ?_, ?_⟩
    · rw [htr]
      unfold aC
      have : hsNorm τ ^ 2 ≤ (C / K) ^ 2 := pow_le_pow_left₀ hs0 hsC 2
      have e : (1 + C ^ 2 / (K : ℝ)) / K = (C / K) ^ 2 + 1 / K := by ring
      rw [e]
      linarith
    · have h1 := opNorm_sub σ (c • (1 : Matrix (Fin K) (Fin K) ℂ))
      rw [← hτ] at h1
      have h2 : opNorm (c • (1 : Matrix (Fin K) (Fin K) ℂ)) ≤ 1 / K := by
        rw [opNorm_smul, hc, norm_inv, Complex.norm_natCast]
        have := opNorm_one_le (n := Fin K)
        have hk : 0 ≤ (K : ℝ)⁻¹ := by positivity
        calc (K : ℝ)⁻¹ * opNorm (1 : Matrix (Fin K) (Fin K) ℂ) ≤ (K : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left this hk
          _ = 1 / K := by ring
      have h3 := opNorm_le_hs τ
      unfold bC
      have e : (1 + C) / (K : ℝ) = C / K + 1 / K := by ring
      rw [e]
      linarith
    · rw [htr]
      have := sq_nonneg (hsNorm τ)
      linarith
  have hne : Nonempty {ρ : Matrix (Fin m) (Fin m) ℂ // IsDensity ρ} := by
    refine ⟨⟨((m : ℂ)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℂ), ?_, ?_⟩⟩
    · have hpos : (0 : ℂ) ≤ (m : ℂ)⁻¹ := by
        have e : ((m : ℂ))⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [e]
        exact Complex.zero_le_real.mpr (by positivity)
      exact Matrix.PosSemidef.one.smul hpos
    · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')]
  have hlow2 : ∀ ρ : {ρ : Matrix (Fin m) (Fin m) ℂ // IsDensity ρ},
      Real.log K - Real.log (aC K C) ≤ renyi 2 (phiW W ρ.1) := by
    intro ρ
    have hσ := phi_density W hW hK ρ.1 ρ.2
    obtain ⟨h1, -, h3⟩ := hone ρ.1 ρ.2
    obtain ⟨-, -, -, h4⟩ := OneBitRenyi.lemma_3_1 (phiW W ρ.1) hσ
    rw [h4]
    have hpos : 0 < (phiW W ρ.1 * phiW W ρ.1).trace.re := lt_of_lt_of_le (by positivity) h3
    have := Real.log_le_log hpos h1
    rw [Real.log_div ha.ne' hKr.ne'] at this
    linarith
  refine ⟨fun X hX => ⟨(hone X hX).1, (hone X hX).2.1⟩, ?_, ?_, ?_⟩
  · intro p hp
    apply le_ciInf
    intro ρ
    have hσ := phi_density W hW hK ρ.1 ρ.2
    obtain ⟨-, -, h3, -⟩ := OneBitRenyi.lemma_3_1 (phiW W ρ.1) hσ
    exact le_trans (hlow2 ρ) (h3 p hp)
  · intro p hp
    apply le_ciInf
    intro ρ
    rcases hp.eq_or_lt with h2 | h2
    · subst h2
      have : ENNReal.ofReal 2 = 2 := by norm_num
      rw [this]
      have := hlow2 ρ
      norm_num
      linarith
    · have hσ := phi_density W hW hK ρ.1 ρ.2
      obtain ⟨h1, h2', -⟩ := hone ρ.1 ρ.2
      have key := renyi_ge_p (phiW W ρ.1) hσ p h2 (aC K C / K) (bC C / K) (by positivity)
        (by positivity) h1 h2'
      refine le_trans (le_of_eq ?_) key
      rw [Real.log_div ha.ne' hKr.ne', Real.log_div hb.ne' hKr.ne']
      have hp1 : p - 1 ≠ 0 := by linarith
      have hp1' : 1 - p ≠ 0 := by linarith
      field_simp
      ring
  · apply le_ciInf
    intro ρ
    have hσ := phi_density W hW hK ρ.1 ρ.2
    obtain ⟨-, h2, -⟩ := hone ρ.1 ρ.2
    have htop : renyi ⊤ (phiW W ρ.1) = -Real.log (opNorm (phiW W ρ.1)) := by
      unfold renyi
      rw [if_neg ENNReal.top_ne_zero, if_neg ENNReal.top_ne_one, if_pos rfl]
    rw [htop]
    -- `‖σ‖ > 0` since `‖σ‖ ≥ λ_max > 0`
    have hpos : 0 < opNorm (phiW W ρ.1) := by
      set hH := hσ.1.1
      have hμ1 := eig_sum (phiW W ρ.1) hσ
      obtain ⟨i, hi⟩ : ∃ i, 0 < hH.eigenvalues i := by
        by_contra h
        push Not at h
        have : ∑ i, hH.eigenvalues i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
        linarith
      exact lt_of_lt_of_le hi (opNorm_ge _ hH i)
    have := Real.log_le_log hpos h2
    rw [Real.log_div hb.ne' hKr.ne'] at this
    linarith
