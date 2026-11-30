-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.algorithm_hybrid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:20:51.935772+00:00
-- url     : https://prove2.me/submissions/09756656-3d74-4cdc-8b43-340d379e9387

import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6
import Theorems.hex_b2.hex_5e.Thm_WildeQIT_DiamondDist_property_9_1_4
import Theorems.hex_c3.hex_0d.Thm_WildeQIT_Gentle_lemma_9_4_2
import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 10000
noncomputable section

namespace INFRA_TN
open Matrix WildeQIT

section sq
variable {n : Type} [Fintype n] [DecidableEq n]

lemma tn_le_of_unitary (M U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) :
    ‖(M * U).trace‖ ≤ traceNorm M :=
  (WildeQIT.DiamondDist.property_9_1_6 M).2 ⟨U, hU, rfl⟩

lemma tn_eq_attained (M : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, traceNorm M = ‖(M * U).trace‖ :=
  (WildeQIT.DiamondDist.property_9_1_6 M).1

lemma tn_nonneg (M : Matrix n n ℂ) : 0 ≤ traceNorm M :=
  le_trans (norm_nonneg _) (tn_le_of_unitary M 1 (one_mem _))

lemma tn_add (M N : Matrix n n ℂ) : traceNorm (M + N) ≤ traceNorm M + traceNorm N := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (M + N)
  rw [h, Matrix.add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add (tn_le_of_unitary M U hU) (tn_le_of_unitary N U hU))

lemma tn_smul (c : ℂ) (M : Matrix n n ℂ) : traceNorm (c • M) = ‖c‖ * traceNorm M := by
  apply le_antisymm
  · obtain ⟨U, hU, h⟩ := tn_eq_attained (c • M)
    rw [h, Matrix.smul_mul, trace_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (tn_le_of_unitary M U hU) (norm_nonneg _)
  · obtain ⟨U, hU, h⟩ := tn_eq_attained M
    rw [h, ← norm_smul, ← trace_smul, ← Matrix.smul_mul]
    exact tn_le_of_unitary _ U hU

lemma tn_density (ρ : Matrix n n ℂ) (h : IsDensityOperator ρ) : traceNorm ρ = 1 := by
  unfold traceNorm
  have h0 : (0 : Matrix n n ℂ) ≤ ρ := h.1.nonneg
  rw [h.1.isHermitian.eq, CFC.sqrt_mul_self ρ h0, h.2]
  simp

lemma proj_trace_nonneg (Q ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    0 ≤ (Q * ρ).trace.re := by
  have e : (Q * ρ).trace = (Q * ρ * Qᴴ).trace := by
    rw [hQ, trace_mul_comm (Q * ρ) Q, ← Matrix.mul_assoc, hQQ]
  rw [e]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same Q).trace_nonneg).1

lemma tn_gentle (ρ P : Matrix n n ℂ) (hρ : IsDensityOperator ρ) (hP : Pᴴ = P) (hPP : P * P = P) :
    traceNorm (ρ - P * ρ * P) ≤ 2 * Real.sqrt (1 - (P * ρ).trace.re) := by
  have hPpsd : P.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self P
    rwa [hP, hPP] at this
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have hQ : (1 - P).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (1 - P)
    rwa [hQh, hQQ] at this
  have hsq : CFC.sqrt P = P := by
    have h0 : (0 : Matrix n n ℂ) ≤ P := hPpsd.nonneg
    conv_lhs => rw [← hPP]
    exact CFC.sqrt_mul_self P h0
  have h1 : 0 ≤ (P * ρ).trace.re := proj_trace_nonneg P ρ hρ.1 hP hPP
  have h2 : 0 ≤ ((1 - P) * ρ).trace.re := proj_trace_nonneg (1 - P) ρ hρ.1 hQh hQQ
  have h3 : ((1 - P) * ρ).trace.re = 1 - (P * ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hρ.2, Complex.sub_re, Complex.one_re]
  have := WildeQIT.Gentle.lemma_9_4_2 ρ P hρ hPpsd hQ (1 - (P * ρ).trace.re)
    (by linarith) (by linarith) (by linarith)
  rwa [hsq] at this

end sq

section ptr
variable {a r : Type} [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]

lemma kron_one_unitary (U : Matrix a a ℂ) (hU : U ∈ unitaryGroup a ℂ) :
    U ⊗ₖ (1 : Matrix r r ℂ) ∈ unitaryGroup (a × r) ℂ := by
  rw [mem_unitaryGroup_iff'] at *
  rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, hU, Matrix.one_mul, one_kronecker_one]

lemma one_kron_unitary (U : Matrix r r ℂ) (hU : U ∈ unitaryGroup r ℂ) :
    (1 : Matrix a a ℂ) ⊗ₖ U ∈ unitaryGroup (a × r) ℂ := by
  rw [mem_unitaryGroup_iff'] at *
  rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, hU, Matrix.one_mul, one_kronecker_one]

lemma trace_ptrR_mul (X : Matrix (a × r) (a × r) ℂ) (U : Matrix a a ℂ) :
    (partialTraceRight X * U).trace = (X * (U ⊗ₖ (1 : Matrix r r ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Finset.sum_comm

lemma trace_ptrL_mul (X : Matrix (a × r) (a × r) ℂ) (U : Matrix r r ℂ) :
    (partialTraceLeft X * U).trace = (X * ((1 : Matrix a a ℂ) ⊗ₖ U)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeft, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Finset.sum_comm]

lemma tn_ptrR (X : Matrix (a × r) (a × r) ℂ) : traceNorm (partialTraceRight X) ≤ traceNorm X := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (partialTraceRight X)
  rw [h, trace_ptrR_mul]
  exact tn_le_of_unitary X _ (kron_one_unitary U hU)

lemma tn_ptrL (X : Matrix (a × r) (a × r) ℂ) : traceNorm (partialTraceLeft X) ≤ traceNorm X := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (partialTraceLeft X)
  rw [h, trace_ptrL_mul]
  exact tn_le_of_unitary X _ (one_kron_unitary U hU)

end ptr

section chan
lemma star_ite_c (p : Prop) [Decidable p] (x y : ℂ) :
    star (if p then x else y) = if p then star x else star y := by
  split_ifs <;> rfl

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Stinespring isometry of a Kraus channel. -/
def stine (N : QChannel a b) : Matrix (b × N.ι) a ℂ := Matrix.of fun p x => N.K p.2 p.1 x

lemma stine_isom (N : QChannel a b) : (stine N)ᴴ * stine N = 1 := by
  rw [← N.complete]
  ext x x'
  simp only [stine, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

lemma apply_eq_ptr (N : QChannel a b) (M : Matrix a a ℂ) :
    N.apply M = partialTraceRight (stine N * M * (stine N)ᴴ) := by
  ext y y'
  simp only [QChannel.apply, partialTraceRight, stine, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.of_apply, Matrix.conjTranspose_apply]

lemma tn_channel (N : QChannel a b) (M : Matrix a a ℂ) : traceNorm (N.apply M) ≤ traceNorm M := by
  classical
  rw [apply_eq_ptr]
  calc _ ≤ traceNorm (stine N * M * (stine N)ᴴ) := tn_ptrR _
    _ = traceNorm M :=
      WildeQIT.DiamondDist.property_9_1_4 M (stine N) (stine N) (stine_isom N) (stine_isom N)

lemma channel_density (N : QChannel a b) (ρ : Matrix a a ℂ) (h : IsDensityOperator ρ) :
    IsDensityOperator (N.apply ρ) := by
  refine ⟨?_, ?_⟩
  · unfold QChannel.apply
    exact posSemidef_sum _ (fun i _ => h.1.mul_mul_conjTranspose_same (N.K i))
  · unfold QChannel.apply
    rw [trace_sum]
    simp_rw [trace_mul_comm (N.K _ * ρ), ← Matrix.mul_assoc]
    rw [← trace_sum, ← Finset.sum_mul, N.complete, Matrix.one_mul, h.2]

variable (r : Type) [Fintype r] [DecidableEq r]

/-- The channel `id_r ⊗ N`. -/
def extCh (N : QChannel a b) : QChannel (r × a) (r × b) where
  ι := N.ι
  K i := (1 : Matrix r r ℂ) ⊗ₖ N.K i
  complete := by
    ext ⟨u1, u2⟩ ⟨v1, v2⟩
    have := congrFun (congrFun N.complete u2) v2
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at this
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, star_ite_c, star_one,
      star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.mk.injEq]
    by_cases h : u1 = v1
    · subst h
      simp only [true_and]
      simp (config := {contextual := true}) only [ite_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ]
      rw [this, Matrix.one_apply]
    · have h' : ¬ v1 = u1 := fun e => h e.symm
      simp [h, h']

lemma extend_apply (N : QChannel a b) (M : Matrix (r × a) (r × a) ℂ) :
    ScalablePassiveQRAM.Device.extend N.apply M = (extCh r N).apply M := by
  ext u v
  simp only [ScalablePassiveQRAM.Device.extend, QChannel.apply, extCh, Matrix.mul_apply,
    Matrix.sum_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, star_ite_c, star_one, star_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rfl

end chan

section pure
variable {a : Type} [Fintype a] [DecidableEq a]

lemma sum_sq_norm (w : a → ℂ) : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [RCLike.star_def, Complex.conj_mul']

lemma unitary_sum_sq (U : Matrix a a ℂ) (hU : U ∈ unitaryGroup a ℂ) (u : a → ℂ) :
    ∑ i, ‖(U *ᵥ u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  have h : star (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = star u ⬝ᵥ u := by
    rw [mem_unitaryGroup_iff'] at hU
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hU, vecMul_one]
  exact_mod_cast (sum_sq_norm (U *ᵥ u)).trans (h.trans (sum_sq_norm u).symm)

lemma tn_rank_one (u v : a → ℂ) :
    traceNorm (vecMulVec u (star v)) ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (vecMulVec u (star v))
  rw [h]
  have htr : (vecMulVec u (star v) * U).trace = ∑ i, star (v i) * (U *ᵥ u) i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
      Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [htr]
  calc ‖∑ i, star (v i) * (U *ᵥ u) i‖ ≤ ∑ i, ‖v i‖ * ‖(U *ᵥ u) i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(U *ᵥ u) i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [unitary_sum_sq U hU u, mul_comm]

lemma tn_pure (ψ φ : a → ℂ) :
    traceNorm (vecMulVec ψ (star ψ) - vecMulVec φ (star φ)) ≤
      (Real.sqrt (∑ i, ‖ψ i‖ ^ 2) + Real.sqrt (∑ i, ‖φ i‖ ^ 2)) *
        Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2) := by
  have e : vecMulVec ψ (star ψ) - vecMulVec φ (star φ) =
      vecMulVec ψ (star (ψ - φ)) + vecMulVec (ψ - φ) (star φ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Pi.sub_apply,
      star_sub]
    ring
  rw [e]
  refine (tn_add _ _).trans ?_
  have h1 := tn_rank_one ψ (ψ - φ)
  have h2 := tn_rank_one (ψ - φ) φ
  simp only [Pi.sub_apply] at h1 h2
  rw [add_mul]
  linarith [mul_comm (Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2)) (Real.sqrt (∑ i, ‖φ i‖ ^ 2))]

end pure

section extra
variable {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]

lemma tn_extend (N : QChannel a b) (M : Matrix (r × a) (r × a) ℂ) :
    traceNorm (ScalablePassiveQRAM.Device.extend N.apply M) ≤ traceNorm M := by
  rw [extend_apply r N M]
  exact tn_channel _ _

lemma dens_extend (N : QChannel a b) (M : Matrix (r × a) (r × a) ℂ) (h : IsDensityOperator M) :
    IsDensityOperator (ScalablePassiveQRAM.Device.extend N.apply M) := by
  classical
  rw [extend_apply r N M]
  exact channel_density _ _ h

end extra

end INFRA_TN

namespace INFRA_HY
open Matrix WildeQIT ScalablePassiveQRAM.Device

local instance infraHYDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance infraHYDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

lemma tn_inst {α : Type} [Fintype α] (i1 i2 : DecidableEq α) (M : Matrix α α ℂ) :
    @traceNorm α α _ _ i1 M = @traceNorm α α _ _ i2 M := by
  rw [Subsingleton.elim i1 i2]

section gen
variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

lemma trace_reindex' (e : β ≃ α) (M : Op α) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun a => M a a)

lemma tn_reindex (e : β ≃ α) (M : Op α) : traceNorm (M.submatrix e e) = traceNorm M := by
  have hP : ((1 : Matrix α α ℂ).submatrix e id)ᴴ * (1 : Matrix α α ℂ).submatrix e id = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, Matrix.submatrix_mul_equiv, Matrix.one_mul,
      Matrix.submatrix_id_id]
  have hPM : (1 : Matrix α α ℂ).submatrix e id * M * ((1 : Matrix α α ℂ).submatrix e id)ᴴ =
      M.submatrix e e := by
    ext b b'
    simp [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      INFRA_TN.star_ite_c]
  rw [← hPM]
  exact WildeQIT.DiamondDist.property_9_1_4 M _ _ hP hP

lemma dens_reindex (e : β ≃ α) (M : Op α) (h : IsDensityOperator M) :
    IsDensityOperator (M.submatrix e e) :=
  ⟨h.1.submatrix e, by rw [trace_reindex']; exact h.2⟩

lemma tn_sub_le (X Y : Op α) : traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  have : X - Y = X + (-1 : ℂ) • Y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this]
  refine (INFRA_TN.tn_add _ _).trans (le_of_eq ?_)
  rw [INFRA_TN.tn_smul]
  simp

lemma tn_zero' : traceNorm (0 : Op α) = 0 := by
  have := INFRA_TN.tn_smul (0 : ℂ) (0 : Op α)
  rw [zero_smul] at this
  simpa using this

lemma exists_density [Nonempty α] : ∃ ρ : Op α, IsDensityOperator ρ := by
  obtain ⟨x⟩ := ‹Nonempty α›
  refine ⟨Matrix.diagonal (Pi.single x 1), ?_, ?_⟩
  · rw [posSemidef_diagonal_iff]
    intro i
    by_cases h : i = x
    · subst h; simp
    · simp [h]
  · simp [Matrix.trace_diagonal]

structure Good (Φ : Op α → Op β) : Prop where
  sub : ∀ X Y, Φ (X - Y) = Φ X - Φ Y
  tn : ∀ X, traceNorm (Φ X) ≤ traceNorm X
  dens : ∀ X, IsDensityOperator X → IsDensityOperator (Φ X)

lemma Good.comp {Φ : Op β → Op γ} {Ψ : Op α → Op β} (h1 : Good Φ) (h2 : Good Ψ) :
    Good (fun X => Φ (Ψ X)) :=
  ⟨fun X Y => by simp only [h2.sub, h1.sub], fun X => (h1.tn _).trans (h2.tn _),
    fun X h => h1.dens _ (h2.dens _ h)⟩

lemma Good.reindex (e : β ≃ α) : Good (fun X : Op α => X.submatrix e e) :=
  ⟨fun _ _ => rfl, fun X => (tn_reindex e X).le, fun X h => dens_reindex e X h⟩

lemma apply_sub' (N : QChannel α β) (X Y : Op α) : N.apply (X - Y) = N.apply X - N.apply Y := by
  simp only [QChannel.apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma apply_mul_const (N : QChannel α β) (X : Op α) (c : ℂ) :
    N.apply (fun i j => X i j * c) = fun i j => N.apply X i j * c := by
  have : (fun i j => X i j * c : Op α) = c • X := by
    ext i j; simp [mul_comm]
  rw [this]
  ext i j
  simp only [QChannel.apply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
    Matrix.smul_apply, smul_eq_mul]
  ring

lemma Good.extChan (R : Type) [Fintype R] [DecidableEq R] (N : QChannel α β) :
    Good (extend (r := R) N.apply) := by
  refine ⟨?_, fun X => ?_, fun X hX => INFRA_TN.dens_extend N X hX⟩
  · intro X Y
    ext u v
    show N.apply ((Matrix.of fun i j => X (u.1,i) (v.1,j)) - (Matrix.of fun i j => Y (u.1,i) (v.1,j)))
      u.2 v.2 = _
    rw [apply_sub']
    rfl
  · exact (tn_inst _ _ _).trans_le ((INFRA_TN.tn_extend N X).trans_eq (tn_inst _ _ _))

end gen

/-- product state `τ ⊗ ξ` with the ancilla appended on the right of the system -/
def tens {F S R : Type} (τ : Op (F × S)) (ξ : Op R) : Op (F × (S × R)) :=
  Matrix.of fun u v => τ (u.1, u.2.1) (v.1, v.2.1) * ξ u.2.2 v.2.2

lemma tens_dens {F S R : Type} [Fintype F] [Fintype S] [Fintype R] (τ : Op (F × S)) (ξ : Op R)
    (hτ : IsDensityOperator τ) (hξ : IsDensityOperator ξ) : IsDensityOperator (tens τ ξ) := by
  have e : tens τ ξ = (τ ⊗ₖ ξ).submatrix (Equiv.prodAssoc F S R).symm
      (Equiv.prodAssoc F S R).symm := by
    ext u v; rfl
  rw [e]
  refine dens_reindex _ _ ⟨hτ.1.kronecker hξ.1, ?_⟩
  rw [trace_kronecker, hτ.2, hξ.2, one_mul]

lemma extend_tensor_eq {a S R F : Type} (Φ : Op a → Op S) (ξ : Op R) (ρ : Op (F × a)) :
    extend (fun X => tensor (Φ X) ξ) ρ = tens (extend Φ ρ) ξ := rfl

lemma extend_ptr_eq {a S R F : Type} [Fintype R] (Φ : Op a → Op (S × R)) (ρ : Op (F × a)) :
    extend (fun X => partialTraceRight (Φ X)) ρ =
      partialTraceRight ((extend Φ ρ).submatrix (Equiv.prodAssoc F S R) (Equiv.prodAssoc F S R)) :=
  rfl

lemma ptr_tens {F S R : Type} [Fintype R] (τ : Op (F × S)) (ξ : Op R) (h : ξ.trace = 1) :
    partialTraceRight ((tens τ ξ).submatrix (Equiv.prodAssoc F S R) (Equiv.prodAssoc F S R)) = τ := by
  ext u v
  simp only [partialTraceRight, tens, Matrix.of_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, ← Finset.mul_sum]
  have : ∑ k, ξ k k = 1 := h
  rw [this, mul_one]

lemma ptr_sub {S R : Type} [Fintype R] (X Y : Op (S × R)) :
    partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
  ext u v
  simp [partialTraceRight, Finset.sum_sub_distrib]

lemma submatrix_sub' {α β : Type} (X Y : Matrix α α ℂ) (e : β → α) :
    X.submatrix e e - Y.submatrix e e = (X - Y).submatrix e e := rfl

lemma tn_ptr_reindex {F S R : Type} [Fintype F] [Fintype S] [Fintype R] (Y : Op (F × (S × R))) :
    traceNorm (partialTraceRight (Y.submatrix (Equiv.prodAssoc F S R) (Equiv.prodAssoc F S R))) ≤
      traceNorm Y :=
  (tn_inst _ _ _).trans_le ((INFRA_TN.tn_ptrR _).trans_eq ((tn_inst _ _ _).trans (tn_reindex _ Y)))

lemma extend_foldl {a b R ι : Type} (f : Op b → ι → Op b) (g : Op a → Op b) (l : List ι)
    (ρ : Op (R × a)) :
    extend (fun X => l.foldl f (g X)) ρ =
      l.foldl (fun σ k => extend (fun Y => f Y k) σ) (extend g ρ) := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih => exact ih (fun X => f (g X) k)

lemma foldl_take_succ {α ι : Type} (f : α → ι → α) (a : α) (l : List ι) (k : ℕ)
    (hk : k < l.length) :
    (l.take (k+1)).foldl f a = f ((l.take k).foldl f a) l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

section alg
variable {n w m : ℕ} {r : Type} [Fintype r] [DecidableEq r] {F : Type} [Fintype F] [DecidableEq F]

def eLA (n w : ℕ) (r F : Type) : F × ((Logical n × Fin w) × r) ≃ (F × r) × (Logical n × Fin w) where
  toFun u := ((u.1, u.2.2), u.2.1)
  invFun p := (p.1.1, (p.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def eQL (n w : ℕ) (r F : Type) : F × ((Logical n × Fin w) × r) ≃ (F × Fin w) × (Logical n × r) where
  toFun u := ((u.1, u.2.1.2), (u.2.1.1, u.2.2))
  invFun p := (p.1.1, ((p.2.1, p.1.2), p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def eID (n w : ℕ) (F : Type) (D : Database n) : F × (Logical n × Fin w) ≃ F × (Logical n × Fin w) where
  toFun u := (u.1, ((u.2.1.1, xor u.2.1.2 (D u.2.1.1)), u.2.2))
  invFun u := (u.1, ((u.2.1.1, xor u.2.1.2 (D u.2.1.1)), u.2.2))
  left_inv u := by
    obtain ⟨f, ⟨⟨a, b⟩, x⟩⟩ := u
    dsimp only
    simp [Bool.xor_assoc]
  right_inv u := by
    obtain ⟨f, ⟨⟨a, b⟩, x⟩⟩ := u
    dsimp only
    simp [Bool.xor_assoc]

def eG (n w : ℕ) (F : Type) : (F × Fin w) × Logical n ≃ F × (Logical n × Fin w) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun u := ((u.1, u.2.2), u.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma Good.LA (A : Algorithm n w m) (k : Fin (m+1)) :
    Good (extend (r := F) (localAlgorithm (r := r) A k)) := by
  have h := (Good.reindex (eLA n w r F)).comp
    ((Good.extChan (F × r) (A.between k)).comp (Good.reindex (eLA n w r F).symm))
  exact h

lemma Good.QL (N : QChannel (Logical n × r) (Logical n × r)) :
    Good (extend (r := F) (queryLift n w N.apply)) := by
  have h := (Good.reindex (eQL n w r F)).comp
    ((Good.extChan (F × Fin w) N).comp (Good.reindex (eQL n w r F).symm))
  exact h

lemma Good.ID (A : Algorithm n w m) (D : Database n) (k : Fin (m+1)) :
    Good (extend (r := F) (fun σ : Op (Logical n × Fin w) => (A.between k).apply
      (fun i j => idealQuery n D (fun l h => σ (l, i.2) (h, j.2)) i.1 j.1))) := by
  have h := (Good.extChan F (A.between k)).comp (Good.reindex (eID n w F D))
  exact h

lemma extend_LA_tens (A : Algorithm n w m) (k : Fin (m+1)) (τ : Op (F × (Logical n × Fin w)))
    (ξ : Op r) :
    extend (localAlgorithm A k) (tens τ ξ) = tens (extend (A.between k).apply τ) ξ := by
  ext u v
  exact congrFun (congrFun (apply_mul_const (A.between k) (fun i j => τ (u.1, i) (v.1, j))
    (ξ u.2.2 v.2.2)) u.2.1) v.2.1

def physSeq (A : Algorithm n w m) (N : QChannel (Logical n × r) (Logical n × r)) (ξ0 : Op r)
    (ρ : Op (F × (Logical n × Fin w))) (k : ℕ) : Op (F × ((Logical n × Fin w) × r)) :=
  ((List.finRange m).take k).foldl
    (fun σ (j : Fin m) => extend (fun Y => localAlgorithm A ⟨j.val+1, by omega⟩
      (queryLift n w N.apply Y)) σ)
    (extend (fun X => localAlgorithm A ⟨0, by omega⟩ (tensor X ξ0)) ρ)

def idealSeq (A : Algorithm n w m) (D : Database n) (ρ : Op (F × (Logical n × Fin w))) (k : ℕ) :
    Op (F × (Logical n × Fin w)) :=
  ((List.finRange m).take k).foldl
    (fun τ (j : Fin m) => extend (fun σ => (A.between ⟨j.val+1, by omega⟩).apply
      (fun i j' => idealQuery n D (fun l h => σ (l, i.2) (h, j'.2)) i.1 j'.1)) τ)
    (extend (fun X => (A.between ⟨0, by omega⟩).apply X) ρ)

lemma physSeq_m (A : Algorithm n w m) (N : QChannel (Logical n × r) (Logical n × r)) (ξ0 : Op r)
    (ρ : Op (F × (Logical n × Fin w))) :
    physSeq A N ξ0 ρ m = extend (runAlgorithm A (queryLift n w N.apply) ξ0) ρ := by
  unfold physSeq runAlgorithm
  rw [List.take_of_length_le (by simp)]
  exact (extend_foldl _ _ _ _).symm

lemma idealSeq_m (A : Algorithm n w m) (D : Database n) (ρ : Op (F × (Logical n × Fin w))) :
    idealSeq A D ρ m = extend (idealAlgorithm A D) ρ := by
  unfold idealSeq idealAlgorithm
  rw [List.take_of_length_le (by simp)]
  exact (extend_foldl _ _ _ _).symm

lemma physSeq_succ (A : Algorithm n w m) (N : QChannel (Logical n × r) (Logical n × r))
    (ξ0 : Op r) (ρ : Op (F × (Logical n × Fin w))) (k : ℕ) (hk : k < m) :
    physSeq A N ξ0 ρ (k+1) = extend (localAlgorithm A ⟨k+1, by omega⟩)
      (extend (queryLift n w N.apply) (physSeq A N ξ0 ρ k)) := by
  unfold physSeq
  rw [foldl_take_succ _ _ _ _ (by simpa using hk)]
  simp only [List.getElem_finRange]
  rfl

lemma idealSeq_succ (A : Algorithm n w m) (D : Database n) (ρ : Op (F × (Logical n × Fin w)))
    (k : ℕ) (hk : k < m) :
    idealSeq A D ρ (k+1) = extend (fun σ : Op (Logical n × Fin w) =>
      (A.between ⟨k+1, by omega⟩).apply
        (fun i j => idealQuery n D (fun l h => σ (l, i.2) (h, j.2)) i.1 j.1)) (idealSeq A D ρ k) := by
  unfold idealSeq
  rw [foldl_take_succ _ _ _ _ (by simpa using hk)]
  simp only [List.getElem_finRange]
  rfl

theorem hybrid_core (A : Algorithm n w m) (D : Database n)
    (N : QChannel (Logical n × r) (Logical n × r))
    (ξ : ℕ → Op r) (hξ : ∀ k ≤ m, IsDensityOperator (ξ k)) (ε : ℕ → ℝ)
    (hε : ∀ k < m, ∀ (R : Type) [Fintype R] [DecidableEq R] (η : Op (R × Logical n)),
      IsDensityOperator η →
      traceNorm (extend N.apply (Matrix.of fun (i j : R × (Logical n × r)) =>
          η (i.1, i.2.1) (j.1, j.2.1) * ξ k i.2.2 j.2.2) -
        Matrix.of fun (i j : R × (Logical n × r)) =>
          extend (idealQuery n D) η (i.1, i.2.1) (j.1, j.2.1) * ξ (k+1) i.2.2 j.2.2) ≤ ε k)
    (ρ : Op (F × (Logical n × Fin w))) (hρ : IsDensityOperator ρ) :
    IsDensityOperator (extend (runAlgorithm A (queryLift n w N.apply) (ξ 0)) ρ) ∧
    IsDensityOperator (extend (idealAlgorithm A D) ρ) ∧
    traceNorm (extend (runAlgorithm A (queryLift n w N.apply) (ξ 0)) ρ -
      tens (extend (idealAlgorithm A D) ρ) (ξ m)) ≤ ∑ k ∈ Finset.range m, ε k := by
  have key : ∀ k ≤ m, IsDensityOperator (physSeq A N (ξ 0) ρ k) ∧
      IsDensityOperator (idealSeq A D ρ k) ∧
      traceNorm (physSeq A N (ξ 0) ρ k - tens (idealSeq A D ρ k) (ξ k)) ≤
        ∑ j ∈ Finset.range k, ε j := by
    intro k hk
    induction k with
    | zero =>
      have e0 : physSeq A N (ξ 0) ρ 0 = extend (localAlgorithm A ⟨0, by omega⟩) (tens ρ (ξ 0)) := rfl
      have i0 : idealSeq A D ρ 0 = extend (A.between ⟨0, by omega⟩).apply ρ := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [e0]
        exact (Good.LA A _).dens _ (tens_dens ρ (ξ 0) hρ (hξ 0 (by omega)))
      · rw [i0]
        exact (Good.extChan F _).dens _ hρ
      · rw [e0, i0, extend_LA_tens, sub_self, tn_zero']
        simp
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hk' : k < m := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [physSeq_succ A N (ξ 0) ρ k hk']
        exact (Good.LA A _).dens _ ((Good.QL N).dens _ h1)
      · rw [idealSeq_succ A D ρ k hk']
        exact (Good.ID A D _).dens _ h2
      · rw [physSeq_succ A N (ξ 0) ρ k hk', idealSeq_succ A D ρ k hk', Finset.sum_range_succ]
        set σk := physSeq A N (ξ 0) ρ k
        set τk := idealSeq A D ρ k
        have hI : extend (fun σ : Op (Logical n × Fin w) => (A.between ⟨k+1, by omega⟩).apply
            (fun i j => idealQuery n D (fun l h => σ (l, i.2) (h, j.2)) i.1 j.1)) τk =
            extend (A.between ⟨k+1, by omega⟩).apply (τk.submatrix (eID n w F D) (eID n w F D)) :=
          rfl
        rw [hI, ← extend_LA_tens, ← (Good.LA A _).sub]
        refine ((Good.LA A _).tn _).trans ?_
        have hsplit : extend (queryLift n w N.apply) σk -
            tens (τk.submatrix (eID n w F D) (eID n w F D)) (ξ (k+1)) =
            extend (queryLift n w N.apply) (σk - tens τk (ξ k)) +
            (extend (queryLift n w N.apply) (tens τk (ξ k)) -
              tens (τk.submatrix (eID n w F D) (eID n w F D)) (ξ (k+1))) := by
          rw [(Good.QL N).sub]
          abel
        rw [hsplit]
        refine (INFRA_TN.tn_add _ _).trans (add_le_add (((Good.QL N).tn _).trans h3) ?_)
        rw [← tn_reindex (eQL n w r F).symm]
        have hη := dens_reindex (eG n w F) τk h2
        have := hε k hk' (F × Fin w) (τk.submatrix (eG n w F) (eG n w F)) hη
        refine le_of_eq_of_le ?_ this
        congr 1
  obtain ⟨d1, d2, d3⟩ := key m le_rfl
  rw [physSeq_m] at d1
  rw [idealSeq_m] at d2
  rw [physSeq_m, idealSeq_m] at d3
  exact ⟨d1, d2, d3⟩

end alg

end INFRA_HY

section
local instance infraHYsolDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance infraHYsolDecidableEq (a : Type) : DecidableEq a := Classical.decEq a
open ScalablePassiveQRAM.Device

theorem solution {n w m : ℕ} {r : Type} [Fintype r] [DecidableEq r]
    (A : Algorithm n w m) (D : Database n) (Q : Map (Logical n × r) (Logical n × r))
    (hQ : ∃ N : WildeQIT.QChannel (Logical n × r) (Logical n × r), ∀ X, Q X = N.apply X)
    (ξ : ℕ → Op r) (hξ : ∀ k ≤ m, WildeQIT.IsDensityOperator (ξ k)) (ε : ℕ → ℝ)
    (hε : ∀ k < m, ∀ (R : Type) [Fintype R] [DecidableEq R] (η : Op (R × Logical n)),
      WildeQIT.IsDensityOperator η →
      WildeQIT.traceNorm (extend Q (Matrix.of fun (i j : R × (Logical n × r)) =>
          η (i.1, i.2.1) (j.1, j.2.1) * ξ k i.2.2 j.2.2) -
        Matrix.of fun (i j : R × (Logical n × r)) =>
          extend (idealQuery n D) η (i.1, i.2.1) (j.1, j.2.1) * ξ (k+1) i.2.2 j.2.2) ≤
          ε k) :
    diamondDist (runAlgorithm A (queryLift n w Q) (ξ 0))
        (fun X => tensor (idealAlgorithm A D X) (ξ m)) ≤ min 2 (∑ k ∈ Finset.range m, ε k) ∧
    diamondDist (fun X => WildeQIT.partialTraceRight (runAlgorithm A (queryLift n w Q) (ξ 0) X))
        (idealAlgorithm A D) ≤ min 2 (∑ k ∈ Finset.range m, ε k) := by
  obtain ⟨N, hN⟩ := hQ
  have hQN : Q = N.apply := funext hN
  subst hQN
  have hεnn : ∀ k < m, 0 ≤ ε k := by
    intro k hk
    obtain ⟨η, hη⟩ := INFRA_HY.exists_density (α := Unit × Logical n)
    exact le_trans (INFRA_TN.tn_nonneg _) (hε k hk Unit η hη)
  have hS : 0 ≤ ∑ k ∈ Finset.range m, ε k :=
    Finset.sum_nonneg (fun k hk => hεnn k (Finset.mem_range.mp hk))
  have hmin : 0 ≤ min 2 (∑ k ∈ Finset.range m, ε k) := le_min (by norm_num) hS
  refine ⟨?_, ?_⟩
  · unfold diamondDist
    refine Real.sSup_le ?_ hmin
    rintro x ⟨r', ρ, hρ, rfl⟩
    obtain ⟨d1, d2, d3⟩ := INFRA_HY.hybrid_core A D N ξ hξ ε hε ρ hρ
    unfold WildeQIT.traceDist
    rw [INFRA_HY.extend_tensor_eq]
    refine le_min ?_ d3
    refine (INFRA_HY.tn_sub_le _ _).trans (le_of_eq ?_)
    rw [INFRA_TN.tn_density _ d1,
      INFRA_TN.tn_density _ (INFRA_HY.tens_dens _ _ d2 (hξ m le_rfl))]
    norm_num
  · unfold diamondDist
    refine Real.sSup_le ?_ hmin
    rintro x ⟨r', ρ, hρ, rfl⟩
    obtain ⟨d1, d2, d3⟩ := INFRA_HY.hybrid_core A D N ξ hξ ε hε ρ hρ
    unfold WildeQIT.traceDist
    rw [INFRA_HY.extend_ptr_eq]
    refine le_min ?_ ?_
    · have h1 := (INFRA_HY.tn_ptr_reindex
        (extend (runAlgorithm A (queryLift n w N.apply) (ξ 0)) ρ)).trans_eq
        ((INFRA_HY.tn_inst _ _ _).trans (INFRA_TN.tn_density _ d1))
      exact (INFRA_HY.tn_sub_le _ _).trans ((add_le_add h1
        ((INFRA_HY.tn_inst _ _ _).trans (INFRA_TN.tn_density _ d2)).le).trans (by norm_num))
    · conv_lhs => rw [← INFRA_HY.ptr_tens (extend (idealAlgorithm A D) ρ) (ξ m) (hξ m le_rfl).2]
      rw [← INFRA_HY.ptr_sub, INFRA_HY.submatrix_sub']
      exact (INFRA_HY.tn_ptr_reindex _).trans d3

end
