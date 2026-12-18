-- Prove2me | solution 1 for OneBitRenyi.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:21:48.924072+00:00
-- url     : https://prove2.me/submissions/aa746527-21d0-4726-8ae5-2dbbf01c927a

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

open Matrix
open scoped ENNReal ComplexOrder ComplexConjugate

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L37

section alg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma realify_mul (U V : Matrix ι ι ℂ) : realify (U * V) = realify U * realify V := by
  unfold realify
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Complex.re_sum, Complex.im_sum] <;> ring

lemma realify_one : realify (1 : Matrix ι ι ℂ) = 1 := by
  unfold realify
  rw [← Matrix.fromBlocks_one]
  congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma realify_conjTranspose (U : Matrix ι ι ℂ) : realify Uᴴ = (realify U)ᵀ := by
  unfold realify
  rw [Matrix.fromBlocks_transpose]
  congr 1 <;> ext i j <;> simp [Matrix.conjTranspose_apply]

lemma realify_orth (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    realify U ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← realify_conjTranspose, ← realify_mul]
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, realify_one]

end alg

section norms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma opNorm_nonneg' (M : Matrix ι ι ℂ) : 0 ≤ opNorm M := norm_nonneg _

lemma opNorm_mul (A B : Matrix ι ι ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

lemma opNorm_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) : opNorm U ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · unfold opNorm
    have : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U = 0 := by
      ext v i
      exact h.elim i
    rw [this, norm_zero]
    exact zero_le_one
  · have hT : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U ∈
        unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
      rw [Unitary.mem_iff]
      rw [← map_star, ← map_mul, ← map_mul, (Matrix.mem_unitaryGroup_iff'.mp hU),
        (Matrix.mem_unitaryGroup_iff.mp hU), map_one]
      exact ⟨rfl, rfl⟩
    unfold opNorm
    rw [CStarRing.norm_of_mem_unitary hT]

/-- Euclidean norm of a plain vector. -/
lemma enorm_sq (v : ι → ℂ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma mulVec_le (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤ opNorm M * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  unfold opNorm
  have := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp] at this
  exact this

lemma opNorm_le_of (M : Matrix ι ι ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : ι → ℂ, ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤ c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖) :
    opNorm M ≤ c := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have := h x.ofLp
  rw [← Matrix.toEuclideanCLM_toLp] at this
  simpa using this

lemma opNorm_map_conj_le (X : Matrix ι ι ℂ) : opNorm (X.map (starRingEnd ℂ)) ≤ opNorm X := by
  apply opNorm_le_of _ _ (opNorm_nonneg' X)
  intro v
  have e1 : X.map (starRingEnd ℂ) *ᵥ v = fun i => starRingEnd ℂ ((X *ᵥ (fun j => starRingEnd ℂ (v j))) i) := by
    ext i
    simp [Matrix.mulVec, dotProduct, map_sum]
  have hn : ∀ w : ι → ℂ, ‖(WithLp.toLp 2 (fun i => starRingEnd ℂ (w i)) : EuclideanSpace ℂ ι)‖ =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ := by
    intro w
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  rw [e1, hn, ← hn v]
  exact mulVec_le X _

lemma opNorm_map_conj (X : Matrix ι ι ℂ) : opNorm (X.map (starRingEnd ℂ)) = opNorm X := by
  apply le_antisymm (opNorm_map_conj_le X)
  have := opNorm_map_conj_le (X.map (starRingEnd ℂ))
  rw [Matrix.map_map] at this
  have e : (starRingEnd ℂ ∘ starRingEnd ℂ) = id := by funext z; simp
  rw [e, Matrix.map_id] at this
  exact this

lemma opNorm_block_le (Y Y₂ : Matrix ι ι ℂ) :
    opNorm (Matrix.fromBlocks Y 0 0 Y₂) ≤ max (opNorm Y) (opNorm Y₂) := by
  apply opNorm_le_of _ _ (le_trans (opNorm_nonneg' Y) (le_max_left _ _))
  intro v
  have hD : Matrix.fromBlocks Y 0 0 Y₂ *ᵥ v = Sum.elim (Y *ᵥ (v ∘ Sum.inl)) (Y₂ *ᵥ (v ∘ Sum.inr)) := by
    rw [Matrix.fromBlocks_mulVec]
    simp
  set L := max (opNorm Y) (opNorm Y₂)
  have hL0 : 0 ≤ L := le_trans (opNorm_nonneg' Y) (le_max_left _ _)
  have h1 := mulVec_le Y (v ∘ Sum.inl)
  have h2 := mulVec_le Y₂ (v ∘ Sum.inr)
  have hsq : ‖(WithLp.toLp 2 (Matrix.fromBlocks Y 0 0 Y₂ *ᵥ v) : EuclideanSpace ℂ (ι ⊕ ι))‖ ^ 2 ≤
      (L * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (ι ⊕ ι))‖) ^ 2 := by
    rw [hD, mul_pow, enorm_sq, enorm_sq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 : ∑ a, ‖(Y *ᵥ (v ∘ Sum.inl)) a‖ ^ 2 =
        ‖(WithLp.toLp 2 (Y *ᵥ (v ∘ Sum.inl)) : EuclideanSpace ℂ ι)‖ ^ 2 := (enorm_sq _).symm
    have e2 : ∑ a, ‖(Y₂ *ᵥ (v ∘ Sum.inr)) a‖ ^ 2 =
        ‖(WithLp.toLp 2 (Y₂ *ᵥ (v ∘ Sum.inr)) : EuclideanSpace ℂ ι)‖ ^ 2 := (enorm_sq _).symm
    have e3 : ∑ a, ‖v (Sum.inl a)‖ ^ 2 = ‖(WithLp.toLp 2 (v ∘ Sum.inl) : EuclideanSpace ℂ ι)‖ ^ 2 :=
      (enorm_sq _).symm
    have e4 : ∑ a, ‖v (Sum.inr a)‖ ^ 2 = ‖(WithLp.toLp 2 (v ∘ Sum.inr) : EuclideanSpace ℂ ι)‖ ^ 2 :=
      (enorm_sq _).symm
    rw [e1, e2, e3, e4]
    have hY : opNorm Y ≤ L := le_max_left _ _
    have hY₂ : opNorm Y₂ ≤ L := le_max_right _ _
    have n1 := norm_nonneg (WithLp.toLp 2 (Y *ᵥ (v ∘ Sum.inl)) : EuclideanSpace ℂ ι)
    have n2 := norm_nonneg (WithLp.toLp 2 (Y₂ *ᵥ (v ∘ Sum.inr)) : EuclideanSpace ℂ ι)
    have n3 := norm_nonneg (WithLp.toLp 2 (v ∘ Sum.inl) : EuclideanSpace ℂ ι)
    have n4 := norm_nonneg (WithLp.toLp 2 (v ∘ Sum.inr) : EuclideanSpace ℂ ι)
    have o1 := opNorm_nonneg' Y
    have o2 := opNorm_nonneg' Y₂
    have b1 : ‖(WithLp.toLp 2 (Y *ᵥ (v ∘ Sum.inl)) : EuclideanSpace ℂ ι)‖ ≤
        L * ‖(WithLp.toLp 2 (v ∘ Sum.inl) : EuclideanSpace ℂ ι)‖ :=
      le_trans h1 (mul_le_mul_of_nonneg_right hY n3)
    have b2 : ‖(WithLp.toLp 2 (Y₂ *ᵥ (v ∘ Sum.inr)) : EuclideanSpace ℂ ι)‖ ≤
        L * ‖(WithLp.toLp 2 (v ∘ Sum.inr) : EuclideanSpace ℂ ι)‖ :=
      le_trans h2 (mul_le_mul_of_nonneg_right hY₂ n4)
    have c1 := pow_le_pow_left₀ n1 b1 2
    have c2 := pow_le_pow_left₀ n2 b2 2
    nlinarith [c1, c2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)) two_ne_zero).mp hsq

lemma opNorm_block_ge_left (Y Y₂ : Matrix ι ι ℂ) :
    opNorm Y ≤ opNorm (Matrix.fromBlocks Y 0 0 Y₂) := by
  apply opNorm_le_of _ _ (opNorm_nonneg' _)
  intro w
  have h := mulVec_le (Matrix.fromBlocks Y 0 0 Y₂) (Sum.elim w 0)
  have hD : Matrix.fromBlocks Y 0 0 Y₂ *ᵥ Sum.elim w 0 = Sum.elim (Y *ᵥ w) 0 := by
    rw [Matrix.fromBlocks_mulVec]
    simp
  rw [hD] at h
  have e1 : ‖(WithLp.toLp 2 (Sum.elim (Y *ᵥ w) 0) : EuclideanSpace ℂ (ι ⊕ ι))‖ =
      ‖(WithLp.toLp 2 (Y *ᵥ w) : EuclideanSpace ℂ ι)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
    simp
  have e2 : ‖(WithLp.toLp 2 (Sum.elim w 0) : EuclideanSpace ℂ (ι ⊕ ι))‖ =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
    simp
  rw [e1, e2] at h
  exact h

/-- The block unitary `T₀ = [[1, 1], [-i, i]]` (up to the factor `1/√2`). -/
noncomputable def T0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 1 1 (-(Complex.I) • 1) (Complex.I • 1)

lemma cr_T (U : Matrix ι ι ℂ) :
    cplx (realify U) * T0 = T0 * Matrix.fromBlocks U 0 0 (U.map (starRingEnd ℂ)) := by
  unfold cplx realify T0
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Complex.ext_iff] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> ring

lemma T0_mul : T0 * (T0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ᴴ = (2 : ℂ) • 1 := by
  unfold T0
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul]
  congr 1 <;> ext i j <;> by_cases h : i = j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, h, Complex.ext_iff] <;> norm_num

noncomputable def Tu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • T0

lemma Tu_mul : (Tu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * Tuᴴ = 1 := by
  unfold Tu
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, T0_mul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h]
  have : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; norm_num
  rw [this, one_smul]

lemma Tu_unitary : (Tu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact Tu_mul

lemma TuH_unitary : (Tu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ᴴ ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem Tu_unitary

lemma opNorm_conj_eq (M D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (h : M * T0 = T0 * D) :
    opNorm M = opNorm D := by
  have h1 : M * Tu = Tu * D := by
    unfold Tu
    rw [Matrix.mul_smul, Matrix.smul_mul, h]
  have hTT : (Tu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * Tuᴴ = 1 := Tu_mul
  have hTT' : (Tu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ᴴ * Tu = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp (Tu_unitary (ι := ι))
    rw [Matrix.star_eq_conjTranspose] at this
    exact this
  have hM : M = Tu * D * Tuᴴ := by
    calc M = M * (Tu * Tuᴴ) := by rw [hTT, Matrix.mul_one]
      _ = Tu * D * Tuᴴ := by rw [← Matrix.mul_assoc, h1]
  have hD : D = Tuᴴ * M * Tu := by
    rw [hM]
    calc D = (Tuᴴ * Tu) * D * (Tuᴴ * Tu) := by rw [hTT', Matrix.one_mul, Matrix.mul_one]
      _ = Tuᴴ * (Tu * D * Tuᴴ) * Tu := by simp only [Matrix.mul_assoc]
  apply le_antisymm
  · rw [hM]
    calc opNorm (Tu * D * Tuᴴ) ≤ opNorm (Tu * D) * opNorm Tuᴴ := opNorm_mul _ _
      _ ≤ (opNorm Tu * opNorm D) * 1 := by
          apply mul_le_mul (opNorm_mul _ _) (opNorm_unitary _ TuH_unitary) (opNorm_nonneg' _)
          exact mul_nonneg (opNorm_nonneg' _) (opNorm_nonneg' _)
      _ ≤ (1 * opNorm D) * 1 := by
          apply mul_le_mul_of_nonneg_right _ zero_le_one
          exact mul_le_mul_of_nonneg_right (opNorm_unitary _ Tu_unitary) (opNorm_nonneg' _)
      _ = opNorm D := by ring
  · conv_lhs => rw [hD]
    calc opNorm (Tuᴴ * M * Tu) ≤ opNorm (Tuᴴ * M) * opNorm Tu := opNorm_mul _ _
      _ ≤ (opNorm Tuᴴ * opNorm M) * 1 := by
          apply mul_le_mul (opNorm_mul _ _) (opNorm_unitary _ Tu_unitary) (opNorm_nonneg' _)
          exact mul_nonneg (opNorm_nonneg' _) (opNorm_nonneg' _)
      _ ≤ (1 * opNorm M) * 1 := by
          apply mul_le_mul_of_nonneg_right _ zero_le_one
          exact mul_le_mul_of_nonneg_right (opNorm_unitary _ TuH_unitary) (opNorm_nonneg' _)
      _ = opNorm M := by ring

end norms

section rep

variable {Γ : Type*} [Group Γ] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficientwise complex conjugate of a group-algebra element. -/
noncomputable def zbar (z : Γ →₀ ℂ) : Γ →₀ ℂ := Finsupp.mapRange (starRingEnd ℂ) (map_zero _) z

lemma zbar_support (z : Γ →₀ ℂ) : (zbar z).support = z.support :=
  Finsupp.support_mapRange_of_injective (map_zero _) z (starRingEnd ℂ).injective

lemma zbar_apply (z : Γ →₀ ℂ) (g : Γ) : zbar z g = starRingEnd ℂ (z g) := rfl

lemma zbar_zbar (z : Γ →₀ ℂ) : zbar (zbar z) = z := by
  ext g
  simp [zbar_apply]

lemma repOp_block (ρ : Γ → Matrix ι ι ℂ) (z : Γ →₀ ℂ) :
    repOp (fun g => cplx (realify (ρ g))) z * T0 =
      T0 * Matrix.fromBlocks (repOp ρ z) 0 0 ((repOp ρ (zbar z)).map (starRingEnd ℂ)) := by
  unfold repOp Finsupp.sum
  rw [Finset.sum_mul]
  simp_rw [Matrix.smul_mul, cr_T, ← Matrix.mul_smul]
  rw [← Finset.mul_sum]
  congr 1
  rw [zbar_support]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.sum_apply, Matrix.fromBlocks_apply₁₁, zbar_apply, map_sum]

lemma opNorm_realify_rep (ρ : Γ → Matrix ι ι ℂ) (z : Γ →₀ ℂ) :
    opNorm (repOp ρ z) ≤ opNorm (repOp (fun g => cplx (realify (ρ g))) z) ∧
    opNorm (repOp (fun g => cplx (realify (ρ g))) z) ≤
      max (opNorm (repOp ρ z)) (opNorm (repOp ρ (zbar z))) := by
  rw [opNorm_conj_eq _ _ (repOp_block ρ z)]
  refine ⟨opNorm_block_ge_left _ _, ?_⟩
  have := opNorm_block_le (repOp ρ z) ((repOp ρ (zbar z)).map (starRingEnd ℂ))
  rw [opNorm_map_conj] at this
  exact this

end rep

section l2

variable {Γ : Type*} [Group Γ]

/-- Complex conjugation on `ℓ²(Γ)`. -/
noncomputable def Jc (f : L2 Γ) : L2 Γ :=
  ⟨fun h => starRingEnd ℂ (f h), by
    have hf := lp.memℓp f
    show Memℓp (fun h => starRingEnd ℂ (f h)) 2
    rw [← memℓp_norm_iff] at hf ⊢
    have e : (fun h => ‖starRingEnd ℂ (f h)‖) = (fun h => ‖f h‖) := by
      funext h
      exact RCLike.norm_conj _
    rw [e]
    exact hf⟩

lemma Jc_apply (f : L2 Γ) (h : Γ) : Jc f h = starRingEnd ℂ (f h) := rfl

lemma Jc_Jc (f : L2 Γ) : Jc (Jc f) = f := by
  ext h
  simp [Jc_apply]

lemma norm_Jc (f : L2 Γ) : ‖Jc f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  congr 1
  funext h
  rw [Jc_apply, RCLike.norm_conj]

lemma regOp_apply (z : Γ →₀ ℂ) (f : L2 Γ) (h : Γ) :
    (regOp z f) h = ∑ g ∈ z.support, z g * f (g⁻¹ * h) := by
  unfold regOp Finsupp.sum
  rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rfl

lemma regOp_zbar (z : Γ →₀ ℂ) (f : L2 Γ) : regOp (zbar z) (Jc f) = Jc (regOp z f) := by
  ext h
  rw [regOp_apply, Jc_apply, regOp_apply, zbar_support, map_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [zbar_apply, Jc_apply, map_mul]

lemma norm_regOp_zbar_le (z : Γ →₀ ℂ) : ‖regOp (zbar z)‖ ≤ ‖regOp z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun f => ?_)
  have e : regOp (zbar z) f = Jc (regOp z (Jc f)) := by
    rw [← regOp_zbar, Jc_Jc]
  rw [e, norm_Jc]
  calc ‖regOp z (Jc f)‖ ≤ ‖regOp z‖ * ‖Jc f‖ := (regOp z).le_opNorm _
    _ = ‖regOp z‖ * ‖f‖ := by rw [norm_Jc]

lemma norm_regOp_zbar (z : Γ →₀ ℂ) : ‖regOp (zbar z)‖ = ‖regOp z‖ := by
  apply le_antisymm (norm_regOp_zbar_le z)
  have := norm_regOp_zbar_le (zbar z)
  rw [zbar_zbar] at this
  exact this

end l2

end L37

open Filter Topology in
open L37 in
/-- **Lemma 3.7** (realification preserves strong convergence), arXiv:2609.18747v1, p. 9. Let `G`
be a discrete group and `ρ_n : G → U(m_n)` unitary representations strongly converging to `λ_G`.
Then the realifications `ρ_n^R(g) = [[Re ρ_n(g), −Im ρ_n(g)], [Im ρ_n(g), Re ρ_n(g)]]` are
representations of `G` by real orthogonal `2m_n × 2m_n` matrices, and they strongly converge to
`λ_G` (viewed as complex matrices). -/
theorem solution {Γ : Type*} [Group Γ] (m : ℕ → ℕ)
    (ρ : ∀ n, Γ →* Matrix.unitaryGroup (Fin (m n)) ℂ)
    (hρ : StronglyConverges (fun n g => (ρ n g).1)) :
    (∀ n g, realify (ρ n g).1 ∈ Matrix.orthogonalGroup (Fin (m n) ⊕ Fin (m n)) ℝ) ∧
    (∀ n, realify (ρ n 1).1 = 1 ∧
      ∀ g g' : Γ, realify (ρ n (g * g')).1 = realify (ρ n g).1 * realify (ρ n g').1) ∧
    StronglyConverges (fun n g => cplx (realify (ρ n g).1)) := by
  refine ⟨fun n g => realify_orth _ (ρ n g).2, fun n => ⟨?_, fun g g' => ?_⟩, ?_⟩
  · rw [map_one]
    exact realify_one
  · rw [map_mul]
    exact realify_mul _ _
  · intro z
    have h1 := hρ z
    have h2 := hρ (zbar z)
    rw [norm_regOp_zbar] at h2
    have h3 := h1.max h2
    rw [max_self] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h3
      (fun n => (opNorm_realify_rep (fun g => (ρ n g).1) z).1)
      (fun n => (opNorm_realify_rep (fun g => (ρ n g).1) z).2)
