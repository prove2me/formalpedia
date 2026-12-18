-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:30:34.072665+00:00
-- url     : https://prove2.me/submissions/fa80a3e4-e72d-4cdc-bb8a-cb7fea8d0afa

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_bb.hex_13.Thm_QuantumCycleColoring_FourColor_lemma_5_8

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Kronecker ComplexOrder
open QuantumCycleColoring.FourColor Matrix

namespace QuantumCycleColoring.FourColor.L56

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A functional calculus for Hermitian matrices through the spectral decomposition. -/
noncomputable def fc {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
    star (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma fc_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ) :
    fc hH φ * fc hH ψ = fc hH (fun t => φ t * ψ t) := by
  have hU : star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold fc
  calc (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) *
      ((hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((ψ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ))
      = (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)) *
        diagonal (fun i => ((ψ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        ring

lemma fc_id {H : Matrix n n ℂ} (hH : H.IsHermitian) : fc hH (fun t => t) = H := by
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  unfold fc
  exact this.symm

lemma fc_one {H : Matrix n n ℂ} (hH : H.IsHermitian) : fc hH (fun _ => 1) = 1 := by
  have hU : (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  unfold fc
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  exact hU


lemma fc_herm {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) : (fc hH φ)ᴴ = fc hH φ := by
  have hd : (diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)))ᴴ =
      diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  unfold fc
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

lemma fc_psd {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ)
    (hφ : ∀ i, 0 ≤ φ (hH.eigenvalues i)) : (fc hH φ).PosSemidef := by
  unfold fc
  have hD : (diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (by intro i; simp only [Pi.zero_apply]; exact_mod_cast hφ i)
  have := hD.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix n n ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this

lemma fc_sub {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ) :
    fc hH φ - fc hH ψ = fc hH (fun t => φ t - ψ t) := by
  unfold fc
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 3
  funext i
  push_cast
  ring

lemma fc_congr {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ)
    (h : ∀ i, φ (hH.eigenvalues i) = ψ (hH.eigenvalues i)) : fc hH φ = fc hH ψ := by
  unfold fc
  congr 3
  funext i
  rw [h i]

lemma fc_trace {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) :
    (fc hH φ).trace = ∑ i, ((φ (hH.eigenvalues i) : ℝ) : ℂ) := by
  have hU : star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold fc
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma fc_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ)
    (hφ : ∀ i, φ (hH.eigenvalues i) ≤ 1) : (1 - fc hH φ).PosSemidef := by
  rw [← fc_one hH, fc_sub]
  exact fc_psd hH _ (fun i => by have := hφ i; linarith)

lemma trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1

/-- `Re Tr(K W) ≤ Re Tr K` for `K ⪰ 0` and `W ⪯ I`. -/
lemma trace_mul_le {n : Type} [Fintype n] [DecidableEq n] (K W : Matrix n n ℂ)
    (hK : K.PosSemidef) (hW1 : (1 - W).PosSemidef) : (K * W).trace.re ≤ K.trace.re := by
  have h := trace_mul_psd (1 - W) K hW1 hK
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm W K] at h
  linarith

lemma lin_norm_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (hS : (1 - T).IsPositive) (v : E) :
    ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hsymm := hT.isSymmetric
  have ha := hT.re_inner_nonneg_left (v - T v)
  have hb := hS.re_inner_nonneg_left (T v)
  have hc := hS.re_inner_nonneg_left v
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, inner_sub_left,
    inner_sub_right] at ha hb hc
  have e1 : inner ℂ (T (T v)) v = inner ℂ (T v) (T v) := hsymm _ _
  have e2 : inner ℂ (T v) v = inner ℂ v (T v) := hsymm _ _
  rw [e1, e2] at ha
  rw [e2] at hc
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith

lemma op_bound {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (hT : T.PosSemidef)
    (hT1 : (1 - T).PosSemidef) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin T v‖ ≤ ‖v‖ := by
  have hL : (Matrix.toEuclideanLin T).IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hT
  have hS : (Matrix.toEuclideanLin (1 - T)).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hT1
  have h1 : Matrix.toEuclideanLin (1 - T) = 1 - Matrix.toEuclideanLin T := by
    rw [map_sub]
    congr 1
    ext w i
    simp
  rw [h1] at hS
  have := lin_norm_sq_le _ hL hS v
  nlinarith [norm_nonneg (Matrix.toEuclideanLin T v), norm_nonneg v]


/-! ### Contractions and the trace norm -/

/-- `W` is a contraction: `Wᴴ W ⪯ I`. -/
def IsContr (W : Matrix n n ℂ) : Prop := (1 - Wᴴ * W).PosSemidef

/-- The Euclidean norm of a vector. -/
noncomputable def nv (v : n → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖

lemma nv_sq (v : n → ℂ) : nv v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold nv
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma nv_nonneg (v : n → ℂ) : 0 ≤ nv v := norm_nonneg _

lemma cauchy (u w : n → ℂ) : ‖star u ⬝ᵥ w‖ ≤ nv u * nv w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ n)
    (WithLp.toLp 2 w : EuclideanSpace ℂ n)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma quad_mul (W : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Wᴴ * W) *ᵥ v) = star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

lemma IsContr.nv_le {W : Matrix n n ℂ} (hW : IsContr W) (v : n → ℂ) : nv (W *ᵥ v) ≤ nv v := by
  have h := (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, quad_mul] at h
  have h1 := nv_sq (W *ᵥ v)
  have h2 := nv_sq v
  have := nv_nonneg (W *ᵥ v)
  have := nv_nonneg v
  nlinarith

lemma isContr_of_nv {W : Matrix n n ℂ} (h : ∀ v, nv (W *ᵥ v) ≤ nv v) : IsContr W := by
  unfold IsContr
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, quad_mul]
    have hv := h v
    have h1 := nv_sq (W *ᵥ v)
    have h2 := nv_sq v
    have := nv_nonneg (W *ᵥ v)
    have hre : (star v ⬝ᵥ v - star (W *ᵥ v) ⬝ᵥ (W *ᵥ v)).im = 0 := by
      have a : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
      have b : (star (W *ᵥ v) ⬝ᵥ (W *ᵥ v)).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
      rw [Complex.sub_im, a, b, sub_zero]
    rw [Complex.nonneg_iff]
    refine ⟨?_, hre.symm⟩
    rw [Complex.sub_re]
    nlinarith

lemma isContr_one : IsContr (1 : Matrix n n ℂ) := by
  unfold IsContr
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, sub_self]
  exact Matrix.PosSemidef.zero

lemma IsContr.mul {A B : Matrix n n ℂ} (hA : IsContr A) (hB : IsContr B) : IsContr (A * B) := by
  unfold IsContr at *
  have : (1 : Matrix n n ℂ) - (A * B)ᴴ * (A * B) = (1 - Bᴴ * B) + Bᴴ * (1 - Aᴴ * A) * B := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  rw [this]
  exact hB.add (hA.conjTranspose_mul_mul_same B)

lemma IsContr.conjTranspose {W : Matrix n n ℂ} (hW : IsContr W) : IsContr Wᴴ := by
  apply isContr_of_nv
  intro v
  have h1 : nv (Wᴴ *ᵥ v) ^ 2 ≤ nv v * nv (Wᴴ *ᵥ v) := by
    rw [nv_sq]
    have e : star (Wᴴ *ᵥ v) ⬝ᵥ (Wᴴ *ᵥ v) = star v ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ v)) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    rw [e]
    calc (star v ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ v))).re ≤ ‖star v ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ v))‖ :=
          Complex.re_le_norm _
      _ ≤ nv v * nv (W *ᵥ (Wᴴ *ᵥ v)) := cauchy _ _
      _ ≤ nv v * nv (Wᴴ *ᵥ v) := mul_le_mul_of_nonneg_left (hW.nv_le _) (nv_nonneg v)
  have := nv_nonneg (Wᴴ *ᵥ v)
  have := nv_nonneg v
  nlinarith

lemma isContr_of_psd {W : Matrix n n ℂ} (hW : W.PosSemidef) (hW1 : (1 - W).PosSemidef) :
    IsContr W := by
  apply isContr_of_nv
  intro v
  have := op_bound W hW hW1 (WithLp.toLp 2 v)
  simpa [nv] using this

/-- Trace-norm duality: `|Tr(X W)| ≤ ‖X‖₁` for a contraction `W`. -/
lemma trace_dual_c (X W : Matrix n n ℂ) (hW : IsContr W) : ‖(X * W).trace‖ ≤ traceNorm X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  set v : n → (n → ℂ) := fun i => (hH.eigenvectorBasis i).ofLp with hv
  have hUv : ∀ j i, U j i = v i j := fun j i => hH.eigenvectorUnitary_apply j i
  have htr : (X * W).trace = ∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i)) := by
    have h1 : (X * W).trace = (star U * (W * X) * U).trace := by
      rw [trace_mul_cycle, hU, Matrix.one_mul, trace_mul_comm]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, hUv,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hterm : ∀ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ ≤ Real.sqrt (hH.eigenvalues i) := by
    intro i
    set y : n → ℂ := X *ᵥ v i with hy
    have hnv : nv (v i) = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      simpa [nv, hv] using this
    have hny : nv y ^ 2 = hH.eigenvalues i := by
      rw [hH.eigenvalues_eq i, nv_sq, hy, ← quad_mul]
      rfl
    calc ‖star (v i) ⬝ᵥ (W *ᵥ y)‖ ≤ nv (v i) * nv (W *ᵥ y) := cauchy _ _
      _ ≤ 1 * nv y := by rw [hnv]; exact mul_le_mul_of_nonneg_left (hW.nv_le y) zero_le_one
      _ = Real.sqrt (hH.eigenvalues i) := by
          rw [one_mul, ← hny, Real.sqrt_sq (nv_nonneg _)]
  rw [htr]
  calc ‖∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖
      ≤ ∑ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, Real.sqrt (hH.eigenvalues i) := Finset.sum_le_sum fun i _ => hterm i
    _ = traceNorm X := rfl

lemma traceNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ traceNorm X :=
  Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

/-- The pseudo-inverse square root profile. -/
noncomputable def pinvSqrt (t : ℝ) : ℝ := if 0 < t then 1 / Real.sqrt t else 0

lemma pinvSqrt_sq_mul (t : ℝ) : pinvSqrt t * t * pinvSqrt t ≤ 1 := by
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h
    have : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt h.le
    field_simp
    nlinarith
  · simp

lemma mul_pinvSqrt (t : ℝ) (ht : 0 ≤ t) : t * pinvSqrt t = Real.sqrt t := by
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h
    have : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt h.le
    field_simp
    linarith
  · have : t = 0 := le_antisymm (not_lt.mp h) ht
    simp [this]

/-- The trace norm is attained by a contraction. -/
lemma traceNorm_attain (X : Matrix n n ℂ) :
    ∃ W : Matrix n n ℂ, IsContr W ∧ (X * W).trace = (traceNorm X : ℂ) := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set G := fc hH pinvSqrt with hG
  have hGh : Gᴴ = G := fc_herm hH _
  refine ⟨G * Xᴴ, ?_, ?_⟩
  · have hXG : IsContr (X * G) := by
      unfold IsContr
      rw [Matrix.conjTranspose_mul, hGh]
      have : G * Xᴴ * (X * G) = fc hH (fun t => pinvSqrt t * t * pinvSqrt t) := by
        rw [show G * Xᴴ * (X * G) = G * (Xᴴ * X) * G by simp only [Matrix.mul_assoc]]
        conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
        rw [hG, fc_mul, fc_mul]
      rw [this]
      exact fc_le_one hH _ (fun i => pinvSqrt_sq_mul _)
    have := hXG.conjTranspose
    rwa [Matrix.conjTranspose_mul, hGh] at this
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
    rw [hG, fc_mul, fc_trace]
    unfold traceNorm
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : 0 ≤ hH.eigenvalues i := (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i
    rw [← Complex.ofReal_mul, mul_pinvSqrt _ h0]

lemma traceNorm_add_le (X Y : Matrix n n ℂ) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨W, hW, hT⟩ := traceNorm_attain (X + Y)
  have h1 := trace_dual_c X W hW
  have h2 := trace_dual_c Y W hW
  have : traceNorm (X + Y) = ((X * W).trace + (Y * W).trace).re := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, hT, Complex.ofReal_re]
  rw [this, Complex.add_re]
  linarith [Complex.re_le_norm ((X * W).trace), Complex.re_le_norm ((Y * W).trace)]

lemma trace_le_traceNorm (X : Matrix n n ℂ) : ‖X.trace‖ ≤ traceNorm X := by
  have := trace_dual_c X 1 isContr_one
  rwa [Matrix.mul_one] at this

lemma trace_psd_contr_le (X W : Matrix n n ℂ) (hX : X.PosSemidef) (hW : IsContr W) :
    ‖(X * W).trace‖ ≤ X.trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hterm : ∀ k, (vecMulVec (v k) (star (v k)) * W).trace = star (v k) ⬝ᵥ (W *ᵥ v k) := by
    intro k
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have htr : ∀ k, (vecMulVec (v k) (star (v k))).trace.re = nv (v k) ^ 2 := by
    intro k
    rw [nv_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hv, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum]
  calc ‖∑ k, (vecMulVec (v k) (star (v k)) * W).trace‖
      ≤ ∑ k, ‖(vecMulVec (v k) (star (v k)) * W).trace‖ := norm_sum_le _ _
    _ ≤ ∑ k, (vecMulVec (v k) (star (v k))).trace.re := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hterm, htr, sq]
        calc ‖star (v k) ⬝ᵥ (W *ᵥ v k)‖ ≤ nv (v k) * nv (W *ᵥ v k) := cauchy _ _
          _ ≤ nv (v k) * nv (v k) := mul_le_mul_of_nonneg_left (hW.nv_le _) (nv_nonneg _)

/-- The trace norm of a PSD matrix is its trace. -/
lemma traceNorm_psd (X : Matrix n n ℂ) (hX : X.PosSemidef) : traceNorm X = X.trace.re := by
  apply le_antisymm
  · obtain ⟨W, hW, hT⟩ := traceNorm_attain X
    have := trace_psd_contr_le X W hX hW
    rw [hT, Complex.norm_real, Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) this
  · exact le_trans (Complex.re_le_norm _) (trace_le_traceNorm X)

lemma traceNorm_neg_le (X : Matrix n n ℂ) : traceNorm (-X) ≤ traceNorm X := by
  obtain ⟨W, hW, hT⟩ := traceNorm_attain (-X)
  have hW' : IsContr (-W) := by
    unfold IsContr at *
    simpa [Matrix.conjTranspose_neg] using hW
  have := trace_dual_c X (-W) hW'
  rw [Matrix.mul_neg, ← Matrix.neg_mul, hT, Complex.norm_real, Real.norm_eq_abs] at this
  exact le_trans (le_abs_self _) this

lemma traceNorm_neg (X : Matrix n n ℂ) : traceNorm (-X) = traceNorm X := by
  apply le_antisymm (traceNorm_neg_le X)
  have := traceNorm_neg_le (-X)
  rwa [neg_neg] at this

lemma traceNorm_sub_comm (X Y : Matrix n n ℂ) : traceNorm (X - Y) = traceNorm (Y - X) := by
  rw [← traceNorm_neg, neg_sub]

/-! ### Frobenius norm -/

lemma frob_sq_c {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    ((frobNorm X ^ 2 : ℝ) : ℂ) = Matrix.trace (X * Xᴴ) := by
  unfold frobNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma frob_sq_re {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    frobNorm X ^ 2 = (Matrix.trace (X * Xᴴ)).re := by
  rw [← frob_sq_c, Complex.ofReal_re]

lemma frob_nonneg {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

lemma frob_eq_nv (X : Matrix n n ℂ) : frobNorm X = nv (fun p : n × n => X p.1 p.2) := by
  unfold frobNorm nv
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [PiLp.toLp_apply, Fintype.sum_prod_type]

/-- Cauchy–Schwarz for the Frobenius inner product. -/
lemma frob_cs (A C : Matrix n n ℂ) : ‖(Aᴴ * C).trace‖ ≤ frobNorm A * frobNorm C := by
  have h : (Aᴴ * C).trace = star (fun p : n × n => A p.1 p.2) ⬝ᵥ (fun p : n × n => C p.1 p.2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [h, frob_eq_nv, frob_eq_nv]
  exact cauchy _ _

lemma frob_mul_contr (B W : Matrix n n ℂ) (hW : IsContr Wᴴ) : frobNorm (B * W) ≤ frobNorm B := by
  have h1 : frobNorm (B * W) ^ 2 ≤ frobNorm B ^ 2 := by
    rw [frob_sq_re, frob_sq_re, Matrix.conjTranspose_mul]
    have e : B * W * (Wᴴ * Bᴴ) = B * (W * Wᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_cycle]
    have hK : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
    have h1W : (1 - W * Wᴴ).PosSemidef := by
      have := hW; unfold IsContr at this; rwa [Matrix.conjTranspose_conjTranspose] at this
    have := trace_mul_le (Bᴴ * B) (W * Wᴴ) hK h1W
    rw [Matrix.trace_mul_comm Bᴴ B] at this
    exact this
  have := frob_nonneg (B * W)
  have := frob_nonneg B
  nlinarith

/-- Hölder's inequality `‖A†B‖₁ ≤ ‖A‖_F ‖B‖_F`. -/
lemma holder (A B : Matrix n n ℂ) : traceNorm (Aᴴ * B) ≤ frobNorm A * frobNorm B := by
  obtain ⟨W, hW, hT⟩ := traceNorm_attain (Aᴴ * B)
  have h1 : traceNorm (Aᴴ * B) ≤ ‖(Aᴴ * (B * W)).trace‖ := by
    rw [← Matrix.mul_assoc, hT, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have h2 := frob_cs A (B * W)
  have h3 := frob_mul_contr B W hW.conjTranspose
  have := frob_nonneg A
  calc traceNorm (Aᴴ * B) ≤ frobNorm A * frobNorm (B * W) := le_trans h1 h2
    _ ≤ frobNorm A * frobNorm B := mul_le_mul_of_nonneg_left h3 (frob_nonneg A)

/-- Trace against a function of a Hermitian matrix, in its eigenbasis. -/
lemma trace_mul_fc {H : Matrix n n ℂ} (hH : H.IsHermitian) (M : Matrix n n ℂ) (φ : ℝ → ℝ) :
    (M * fc hH φ).trace = ∑ k, ((φ (hH.eigenvalues k) : ℝ) : ℂ) *
      (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (M *ᵥ (hH.eigenvectorBasis k).ofLp)) := by
  unfold fc
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUv : ∀ j i, U j i = (hH.eigenvectorBasis i).ofLp j := fun j i => hH.eigenvectorUnitary_apply j i
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply,
    hUv, dotProduct, Matrix.mulVec, Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun j _ => by ring

/-- The sign profile. -/
noncomputable def sgnR (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

lemma sgnR_mul_self (t : ℝ) : sgnR t * t = |t| := by
  unfold sgnR; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

lemma sgnR_sq (t : ℝ) : sgnR t * sgnR t = 1 := by unfold sgnR; split_ifs <;> norm_num

/-- The Powers–Størmer inequality `‖A − B‖_F² ≤ ‖A² − B²‖₁` for PSD `A, B`. -/
lemma powers_stormer (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    frobNorm (A - B) ^ 2 ≤ traceNorm (A * A - B * B) := by
  have hC : (A - B).IsHermitian := hA.1.sub hB.1
  set J := fc hC sgnR with hJ
  set Ab := fc hC (fun t => |t|) with hAb
  have hid : A - B = fc hC (fun t => t) := (fc_id hC).symm
  have hJC : J * (A - B) = Ab := by
    rw [hid, hJ, fc_mul, hAb]; exact fc_congr hC _ _ (fun i => sgnR_mul_self _)
  have hCJ : (A - B) * J = Ab := by
    rw [hid, hJ, fc_mul, hAb]; exact fc_congr hC _ _ (fun i => by rw [mul_comm]; exact sgnR_mul_self _)
  have hJc : IsContr J := by
    unfold IsContr
    rw [hJ, fc_herm, fc_mul, fc_congr hC _ (fun _ => 1) (fun i => sgnR_sq _), fc_one, sub_self]
    exact Matrix.PosSemidef.zero
  -- `Tr((A² − B²) J) = Tr((A + B)|A − B|)`
  have key : ((A * A - B * B) * J).trace = ((A + B) * Ab).trace := by
    have e2 : (A - B) * (A + B) + (A + B) * (A - B) = (A * A - B * B) + (A * A - B * B) := by
      noncomm_ring
    have t1 : ((A - B) * (A + B) * J).trace = ((A + B) * Ab).trace := by
      rw [Matrix.trace_mul_cycle, hJC, Matrix.trace_mul_comm]
    have t2 : ((A + B) * (A - B) * J).trace = ((A + B) * Ab).trace := by
      rw [Matrix.mul_assoc, hCJ]
    have t3 : (((A - B) * (A + B) + (A + B) * (A - B)) * J).trace =
        ((A * A - B * B + (A * A - B * B)) * J).trace := by rw [e2]
    rw [Matrix.add_mul ((A - B) * (A + B)), Matrix.trace_add, t1, t2,
      Matrix.add_mul (A * A - B * B), Matrix.trace_add] at t3
    have : (2 : ℂ) * ((A * A - B * B) * J).trace = 2 * ((A + B) * Ab).trace := by
      rw [two_mul, two_mul, t3]
    exact mul_left_cancel₀ two_ne_zero this
  -- `Re Tr((A + B)|A − B|) ≥ ‖A − B‖_F²`
  have hlow : frobNorm (A - B) ^ 2 ≤ ((A + B) * Ab).trace.re := by
    set u : n → (n → ℂ) := fun k => (hC.eigenvectorBasis k).ofLp with hu
    have hF : frobNorm (A - B) ^ 2 = ∑ k, hC.eigenvalues k * hC.eigenvalues k := by
      rw [frob_sq_re, hC.eq]
      conv_lhs => rw [show (A - B) * (A - B) = (A - B) * fc hC (fun t => t) by rw [← hid]]
      rw [trace_mul_fc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.re_ofReal_mul]
      congr 1
      rw [hC.eigenvalues_eq k]
      rfl
    rw [hF, hAb, trace_mul_fc, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.re_ofReal_mul]
    have ha := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (u k))).1
    have hb := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (u k))).1
    have hl : hC.eigenvalues k = (star (u k) ⬝ᵥ (A *ᵥ u k)).re - (star (u k) ⬝ᵥ (B *ᵥ u k)).re := by
      rw [hC.eigenvalues_eq k, Matrix.sub_mulVec, dotProduct_sub]
      rfl
    have hs : (star (u k) ⬝ᵥ ((A + B) *ᵥ u k)).re =
        (star (u k) ⬝ᵥ (A *ᵥ u k)).re + (star (u k) ⬝ᵥ (B *ᵥ u k)).re := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    show hC.eigenvalues k * hC.eigenvalues k ≤
      |hC.eigenvalues k| * (star (u k) ⬝ᵥ ((A + B) *ᵥ u k)).re
    rw [hs]
    have habs : |hC.eigenvalues k| ≤ (star (u k) ⬝ᵥ (A *ᵥ u k)).re + (star (u k) ⬝ᵥ (B *ᵥ u k)).re := by
      rw [hl, abs_le]; constructor <;> linarith
    calc hC.eigenvalues k * hC.eigenvalues k = |hC.eigenvalues k| * |hC.eigenvalues k| := by
          rw [← abs_mul, abs_mul_self]
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  calc frobNorm (A - B) ^ 2 ≤ ((A + B) * Ab).trace.re := hlow
    _ = ((A * A - B * B) * J).trace.re := by rw [key]
    _ ≤ ‖((A * A - B * B) * J).trace‖ := Complex.re_le_norm _
    _ ≤ traceNorm (A * A - B * B) := trace_dual_c _ _ hJc

/-! ### Polar parts and the Uhlmann-type bound (Lemma A.1) -/

lemma ctm_tr_eq_zero (X : Matrix n n ℂ) (h : (Xᴴ * X).trace.re = 0) : X = 0 := by
  have h1 : (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1] at h
  ext a b
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j i‖ ^ 2))).mp h b (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j b‖ ^ 2))).mp h2 a (Finset.mem_univ _)
  simpa using h3

/-- `|X| = (X†X)^{1/2}`. -/
noncomputable def absM (X : Matrix n n ℂ) : Matrix n n ℂ :=
  fc (Matrix.isHermitian_conjTranspose_mul_self X) Real.sqrt

/-- `|X|^{+}`, the pseudo-inverse of `|X|`. -/
noncomputable def pinvAbs (X : Matrix n n ℂ) : Matrix n n ℂ :=
  fc (Matrix.isHermitian_conjTranspose_mul_self X) pinvSqrt

lemma absM_psd (X : Matrix n n ℂ) : (absM X).PosSemidef :=
  fc_psd _ _ (fun i => Real.sqrt_nonneg _)

lemma absM_herm (X : Matrix n n ℂ) : (absM X)ᴴ = absM X := fc_herm _ _

lemma pinvAbs_herm (X : Matrix n n ℂ) : (pinvAbs X)ᴴ = pinvAbs X := fc_herm _ _

lemma absM_sq (X : Matrix n n ℂ) : absM X * absM X = Xᴴ * X := by
  unfold absM
  rw [fc_mul]
  conv_rhs => rw [← fc_id (Matrix.isHermitian_conjTranspose_mul_self X)]
  apply fc_congr
  intro i
  exact Real.mul_self_sqrt ((Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i)

lemma polar_contr (X : Matrix n n ℂ) : IsContr (X * pinvAbs X) := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  unfold IsContr
  rw [Matrix.conjTranspose_mul, pinvAbs_herm]
  have : pinvAbs X * Xᴴ * (X * pinvAbs X) = fc hH (fun t => pinvSqrt t * t * pinvSqrt t) := by
    rw [show pinvAbs X * Xᴴ * (X * pinvAbs X) = pinvAbs X * (Xᴴ * X) * pinvAbs X by
      simp only [Matrix.mul_assoc]]
    conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
    unfold pinvAbs
    rw [fc_mul, fc_mul]
  rw [this]
  exact fc_le_one hH _ (fun i => pinvSqrt_sq_mul _)

lemma polar_adj (X : Matrix n n ℂ) : (X * pinvAbs X)ᴴ * X = absM X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  rw [Matrix.conjTranspose_mul, pinvAbs_herm, Matrix.mul_assoc]
  conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
  unfold pinvAbs absM
  rw [fc_mul]
  apply fc_congr
  intro i
  rw [mul_comm]
  exact mul_pinvSqrt _ ((Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i)

lemma polar_abs (X : Matrix n n ℂ) : X * pinvAbs X * absM X = X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set E := fc hH (fun t => 1 - pinvSqrt t * Real.sqrt t) with hE
  have hPi : pinvAbs X * absM X = 1 - E := by
    unfold pinvAbs absM
    rw [fc_mul, hE, ← fc_one hH, fc_sub]
    apply fc_congr; intro i; ring
  have hXE : X * E = 0 := by
    apply ctm_tr_eq_zero
    have hEh : Eᴴ = E := fc_herm _ _
    rw [Matrix.conjTranspose_mul, hEh]
    have : E * Xᴴ * (X * E) = fc hH (fun t => (1 - pinvSqrt t * Real.sqrt t) * t *
        (1 - pinvSqrt t * Real.sqrt t)) := by
      rw [show E * Xᴴ * (X * E) = E * (Xᴴ * X) * E by simp only [Matrix.mul_assoc]]
      conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
      rw [hE, fc_mul, fc_mul]
    rw [this, fc_trace, Complex.re_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : 0 ≤ hH.eigenvalues i :=
      (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i
    unfold pinvSqrt
    split_ifs with h
    · have hs : 0 < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr h
      have : 1 / Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = 1 := by
        field_simp
      rw [this]; simp
    · have : hH.eigenvalues i = 0 := le_antisymm (not_lt.mp h) h0
      rw [this]; simp
  rw [Matrix.mul_assoc, hPi, Matrix.mul_sub, Matrix.mul_one, hXE, sub_zero]

lemma frob_conjTranspose (M : Matrix n n ℂ) : frobNorm Mᴴ = frobNorm M := by
  have h : frobNorm Mᴴ ^ 2 = frobNorm M ^ 2 := by
    rw [frob_sq_re, frob_sq_re, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have := frob_nonneg Mᴴ
  have := frob_nonneg M
  nlinarith [sq_nonneg (frobNorm Mᴴ - frobNorm M), sq_nonneg (frobNorm Mᴴ + frobNorm M)]

lemma frob_contr_mul (V M : Matrix n n ℂ) (hV : IsContr V) : frobNorm (V * M) ≤ frobNorm M := by
  rw [← frob_conjTranspose (V * M), Matrix.conjTranspose_mul, ← frob_conjTranspose M]
  apply frob_mul_contr
  rwa [Matrix.conjTranspose_conjTranspose]

/-- Lemma A.1 (with a contraction): `‖X − U Y‖_F² ≤ ‖X†X − Y†Y‖₁` for some contraction `U`. -/
lemma uhlmann (X Y : Matrix n n ℂ) :
    ∃ U : Matrix n n ℂ, IsContr U ∧ frobNorm (X - U * Y) ^ 2 ≤ traceNorm (Xᴴ * X - Yᴴ * Y) := by
  set V := X * pinvAbs X with hV
  set VY := Y * pinvAbs Y with hVY
  refine ⟨V * VYᴴ, (polar_contr X).mul (polar_contr Y).conjTranspose, ?_⟩
  have hUY : V * VYᴴ * Y = V * absM Y := by rw [Matrix.mul_assoc, hVY, polar_adj Y]
  have hdiff : X - V * VYᴴ * Y = V * (absM X - absM Y) := by
    rw [hUY, Matrix.mul_sub, hV, polar_abs X]
  have h1 : frobNorm (X - V * VYᴴ * Y) ≤ frobNorm (absM X - absM Y) := by
    rw [hdiff]; exact frob_contr_mul _ _ (polar_contr X)
  have h2 := powers_stormer (absM X) (absM Y) (absM_psd X) (absM_psd Y)
  rw [absM_sq, absM_sq] at h2
  have := frob_nonneg (X - V * VYᴴ * Y)
  calc frobNorm (X - V * VYᴴ * Y) ^ 2 ≤ frobNorm (absM X - absM Y) ^ 2 := by gcongr
    _ ≤ traceNorm (Xᴴ * X - Yᴴ * Y) := h2

/-! ### Square roots of a PSD matrix -/

lemma psd_mul_eq_zero {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : (A * B).trace.re = 0) : A * B = 0 := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  have hterm : ∀ i, (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    intro i
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h
  have hnn : ∀ i, 0 ≤ (A * vecMulVec (v i) (star (v i))).trace.re := fun i => by
    rw [hterm]; exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h
  rw [hv, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : star (v i) ⬝ᵥ (A *ᵥ v i) = 0 := by
    have h1 := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))
    have h2 := hz i (Finset.mem_univ _)
    rw [hterm] at h2
    apply Complex.ext
    · simpa using h2
    · simpa using h1.2.symm
  have h3 : A *ᵥ v i = 0 := (hA.dotProduct_mulVec_zero_iff (v i)).mp h0
  rw [Matrix.mul_vecMulVec, h3]
  ext p q
  simp


section Roots
variable {R : Matrix n n ℂ} (hR : R.PosSemidef)

/-- `R^{1/2}`. -/
noncomputable def rt : Matrix n n ℂ := fc hR.1 Real.sqrt
/-- `R^{+1/2}`. -/
noncomputable def prt : Matrix n n ℂ := fc hR.1 pinvSqrt
/-- the support projector of `R`. -/
noncomputable def spr : Matrix n n ℂ := fc hR.1 (fun t => pinvSqrt t * Real.sqrt t)

lemma rt_herm : (rt hR)ᴴ = rt hR := fc_herm _ _
lemma prt_herm : (prt hR)ᴴ = prt hR := fc_herm _ _
lemma spr_herm : (spr hR)ᴴ = spr hR := fc_herm _ _
lemma rt_psd : (rt hR).PosSemidef := fc_psd _ _ (fun i => Real.sqrt_nonneg _)

lemma rt_sq : rt hR * rt hR = R := by
  unfold rt
  rw [fc_mul]
  conv_rhs => rw [← fc_id hR.1]
  exact fc_congr _ _ _ (fun i => Real.mul_self_sqrt (hR.eigenvalues_nonneg i))

lemma rt_prt : rt hR * prt hR = spr hR := by
  unfold rt prt spr; rw [fc_mul]; exact fc_congr _ _ _ (fun i => by ring)

lemma prt_rt : prt hR * rt hR = spr hR := by
  unfold rt prt spr; rw [fc_mul]

lemma prt_R_prt : prt hR * R * prt hR = spr hR := by
  rw [congrArg (fun M => prt hR * M * prt hR) (fc_id hR.1).symm]
  unfold prt spr
  rw [fc_mul, fc_mul]
  apply fc_congr
  intro i
  have h0 := hR.eigenvalues_nonneg i
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt (hR.1.eigenvalues i) := Real.sqrt_pos.mpr h
    have : Real.sqrt (hR.1.eigenvalues i) * Real.sqrt (hR.1.eigenvalues i) = hR.1.eigenvalues i :=
      Real.mul_self_sqrt h0
    field_simp
    linarith
  · simp

lemma one_sub_spr : 1 - spr hR = fc hR.1 (fun t => 1 - pinvSqrt t * Real.sqrt t) := by
  unfold spr; rw [← fc_one hR.1, fc_sub]

lemma one_sub_spr_psd : (1 - spr hR).PosSemidef := by
  rw [one_sub_spr]
  apply fc_psd
  intro i
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt (hR.1.eigenvalues i) := Real.sqrt_pos.mpr h
    have : 1 / Real.sqrt (hR.1.eigenvalues i) * Real.sqrt (hR.1.eigenvalues i) = 1 := by
      field_simp
    rw [this]; norm_num
  · norm_num

lemma vanish_profile (t : ℝ) (ht : 0 ≤ t) : t * (1 - pinvSqrt t * Real.sqrt t) = 0 := by
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h
    have : 1 / Real.sqrt t * Real.sqrt t = 1 := by field_simp
    rw [this]; ring
  · have : t = 0 := le_antisymm (not_lt.mp h) ht
    simp [this]

lemma rt_one_sub_spr : rt hR * (1 - spr hR) = 0 := by
  rw [one_sub_spr]
  unfold rt
  rw [fc_mul]
  have : fc hR.1 (fun t => Real.sqrt t * (1 - pinvSqrt t * Real.sqrt t)) = fc hR.1 (fun _ => 0) := by
    apply fc_congr
    intro i
    have h0 := hR.eigenvalues_nonneg i
    have := vanish_profile _ h0
    rcases lt_or_eq_of_le h0 with h | h
    · have hs : Real.sqrt (hR.1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      have h2 : (1 - pinvSqrt (hR.1.eigenvalues i) * Real.sqrt (hR.1.eigenvalues i)) = 0 := by
        rcases mul_eq_zero.mp this with h3 | h3
        · exact absurd h3 h.ne'
        · exact h3
      rw [h2, mul_zero]
    · rw [← h]; simp
  rw [this]
  unfold fc
  simp

lemma R_one_sub_spr : R * (1 - spr hR) = 0 := by
  calc R * (1 - spr hR) = rt hR * rt hR * (1 - spr hR) := by rw [rt_sq hR]
    _ = 0 := by rw [Matrix.mul_assoc, rt_one_sub_spr, Matrix.mul_zero]

/-- An operator below `R` is supported on the support of `R`. -/
lemma below_support (Pi : Matrix n n ℂ) (hPi : Pi.PosSemidef) (hle : (R - Pi).PosSemidef) :
    Pi * (1 - spr hR) = 0 := by
  apply psd_mul_eq_zero Pi (1 - spr hR) hPi (one_sub_spr_psd hR)
  have h1 := trace_mul_psd (R - Pi) (1 - spr hR) hle (one_sub_spr_psd hR)
  have h2 := trace_mul_psd Pi (1 - spr hR) hPi (one_sub_spr_psd hR)
  rw [Matrix.sub_mul, R_one_sub_spr, zero_sub, Matrix.trace_neg, Complex.neg_re] at h1
  linarith

lemma spr_sandwich (Pi : Matrix n n ℂ) (hPi : Pi.PosSemidef) (hle : (R - Pi).PosSemidef) :
    spr hR * Pi * spr hR = Pi := by
  have h1 := below_support hR Pi hPi hle
  have h2 : Pi * spr hR = Pi := by
    rw [Matrix.mul_sub, Matrix.mul_one] at h1; exact (sub_eq_zero.mp h1).symm
  have h3 : spr hR * Pi = Pi := by
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, spr_herm, hPi.1.eq] at this
  rw [h3, h2]

end Roots

/-! ### Estimates for the rounding -/

lemma frob_add_le' (A B : Matrix n n ℂ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frob_eq_nv, frob_eq_nv, frob_eq_nv]
  unfold nv
  have : (WithLp.toLp 2 (fun p : n × n => (A + B) p.1 p.2) : EuclideanSpace ℂ (n × n)) =
      WithLp.toLp 2 (fun p : n × n => A p.1 p.2) + WithLp.toLp 2 (fun p : n × n => B p.1 p.2) := by
    rw [← WithLp.toLp_add]; rfl
  rw [this]
  exact norm_add_le _ _

lemma frob_sub_ge (A B : Matrix n n ℂ) : frobNorm A - frobNorm B ≤ frobNorm (A - B) := by
  have := frob_add_le' (A - B) B
  rw [sub_add_cancel] at this
  linarith

lemma traceNorm_sub_le (A B : Matrix n n ℂ) : traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  rw [sub_eq_add_neg]
  have := traceNorm_add_le A (-B)
  rwa [traceNorm_neg] at this

/-- `‖X†MX − Y†MY‖₁ ≤ ‖X − Y‖_F (‖X‖_F + ‖Y‖_F)` for a Hermitian contraction `M`. -/
lemma quad_diff (X Y M : Matrix n n ℂ) (hMh : Mᴴ = M) (hM : IsContr M) :
    traceNorm (Xᴴ * M * X - Yᴴ * M * Y) ≤ frobNorm (X - Y) * (frobNorm X + frobNorm Y) := by
  have e : Xᴴ * M * X - Yᴴ * M * Y = (X - Y)ᴴ * (M * X) + (M * Y)ᴴ * (X - Y) := by
    rw [Matrix.conjTranspose_mul, hMh, Matrix.conjTranspose_sub]
    noncomm_ring
  rw [e]
  have h1 := holder (X - Y) (M * X)
  have h2 := holder (M * Y) (X - Y)
  have h3 := frob_contr_mul M X hM
  have h4 := frob_contr_mul M Y hM
  have h5 := frob_nonneg (X - Y)
  calc traceNorm ((X - Y)ᴴ * (M * X) + (M * Y)ᴴ * (X - Y))
      ≤ traceNorm ((X - Y)ᴴ * (M * X)) + traceNorm ((M * Y)ᴴ * (X - Y)) := traceNorm_add_le _ _
    _ ≤ frobNorm (X - Y) * frobNorm (M * X) + frobNorm (M * Y) * frobNorm (X - Y) := add_le_add h1 h2
    _ ≤ frobNorm (X - Y) * frobNorm X + frobNorm Y * frobNorm (X - Y) := by
        gcongr
    _ = frobNorm (X - Y) * (frobNorm X + frobNorm Y) := by ring

lemma trace_sandwich_le (D M : Matrix n n ℂ) (hD : D.PosSemidef) (hMI : (1 - M).PosSemidef) :
    (D * M * D).trace.re ≤ (D * D).trace.re := by
  rw [Matrix.trace_mul_cycle]
  have hK : (D * D).PosSemidef := by
    have : D * D = Dᴴ * D := by rw [hD.1.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self D
  exact trace_mul_le (D * D) M hK hMI

lemma frob_sq_sandwich (A D : Matrix n n ℂ) (hAh : Aᴴ = A) (hDh : Dᴴ = D) :
    frobNorm (A * D) ^ 2 = (D * (A * A) * D).trace.re := by
  rw [frob_sq_re, Matrix.trace_mul_comm, Matrix.conjTranspose_mul, hAh, hDh]
  simp only [Matrix.mul_assoc]

lemma tn_aux (Y U : Matrix n n ℂ) :
    (Yᴴ * (1 - Uᴴ * U) * Y).trace.re = frobNorm Y ^ 2 - frobNorm (U * Y) ^ 2 := by
  rw [frob_sq_re, frob_sq_re, Matrix.trace_mul_comm Y Yᴴ, Matrix.trace_mul_comm (U * Y),
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
    Matrix.mul_assoc]

/-! ### Lemma 3.7 -/

section Rounding
variable {d : Type} [Fintype d] [DecidableEq d]

lemma povm_le_one' {q : ℕ} (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P)
    (i : Fin q) : (1 - P i).PosSemidef := by
  have h : 1 - P i = ∑ k ∈ Finset.univ.erase i, P k := by
    rw [← hP.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hP.1 k)

lemma conjM_psd' (A : Matrix d d ℂ) (hA : A.PosSemidef) : (conjM A).PosSemidef := by
  have h : conjM A = Aᵀ := by
    ext i j
    simp only [conjM, Matrix.map_apply, Matrix.transpose_apply]
    exact hA.1.apply j i
  rw [h]
  exact hA.transpose

lemma trace_sq_one' (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (Λ * Λ).trace = 1 := by
  have := frob_sq_c Λ
  rw [hΛF, hΛ.1.eq] at this
  simpa using this.symm

lemma D_sq_trace (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    ((Λ ⊗ₖ conjM Λ) * (Λ ⊗ₖ conjM Λ)).trace.re = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_sq_one' Λ hΛ hΛF]
  have hc : (conjM Λ * conjM Λ).trace = star (Λ * Λ).trace := by
    simp [conjM, Matrix.trace, Matrix.mul_apply, map_sum]
  rw [hc, trace_sq_one' Λ hΛ hΛF]
  simp

end Rounding

/-! ### The spectral subspace of §5.2.1 as a function of `B` -/

section Spec
variable {d : Type} [Fintype d] [DecidableEq d]

/-- the indicator profile `1_{ρ ≥ t}` -/
noncomputable def indGe (t : ℝ) (ρ : ℝ) : ℝ := if t ≤ ρ then 1 else 0

lemma toEuclideanLin_eigen (B : Matrix d d ℂ) (hB : B.IsHermitian) (k : d) :
    Matrix.toEuclideanLin B (hB.eigenvectorBasis k) =
      ((hB.eigenvalues k : ℝ) : ℂ) • hB.eigenvectorBasis k := by
  ext i
  simp only [Matrix.toEuclideanLin_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  have := congrFun (hB.mulVec_eigenvectorBasis k) i
  rw [this]
  simp [RCLike.real_smul_eq_coe_mul]

lemma specSubspaceGe_eq (B : Matrix d d ℂ) (hB : B.IsHermitian) (t : ℝ) :
    specSubspaceGe B t = Submodule.span ℂ
      {w | ∃ k, t ≤ hB.eigenvalues k ∧ w = hB.eigenvectorBasis k} := by
  apply le_antisymm
  · apply iSup₂_le
    intro μ hμ v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [← hB.eigenvectorBasis.sum_repr' v]
    apply Submodule.sum_mem
    intro k _
    by_cases hk : hB.eigenvalues k = μ
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨k, hk ▸ hμ, rfl⟩
    · have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB)
      have h1 : inner ℂ (hB.eigenvectorBasis k) (Matrix.toEuclideanLin B v) =
          (μ : ℂ) * inner ℂ (hB.eigenvectorBasis k) v := by
        rw [hv, inner_smul_right]
      have h2 : inner ℂ (hB.eigenvectorBasis k) (Matrix.toEuclideanLin B v) =
          ((hB.eigenvalues k : ℝ) : ℂ) * inner ℂ (hB.eigenvectorBasis k) v := by
        rw [← hsym, toEuclideanLin_eigen, inner_smul_left]
        simp
      have h3 : (((hB.eigenvalues k : ℝ) : ℂ) - (μ : ℂ)) * inner ℂ (hB.eigenvectorBasis k) v = 0 := by
        rw [sub_mul, ← h1, ← h2, sub_self]
      have h4 : ((hB.eigenvalues k : ℝ) : ℂ) - (μ : ℂ) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hk
      have h5 := (mul_eq_zero.mp h3).resolve_left h4
      rw [h5, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hmem : hB.eigenvectorBasis k ∈
        Module.End.eigenspace (Matrix.toEuclideanLin B) ((hB.eigenvalues k : ℝ) : ℂ) := by
      rw [Module.End.mem_eigenspace_iff]
      exact toEuclideanLin_eigen B hB k
    exact (le_iSup₂_of_le (f := fun (μ : ℝ) (_ : t ≤ μ) =>
      Module.End.eigenspace (Matrix.toEuclideanLin B) (μ : ℂ)) (hB.eigenvalues k) hk le_rfl) hmem


lemma projMat_spec (B : Matrix d d ℂ) (hB : B.IsHermitian) (t : ℝ) :
    projMat (specSubspaceGe B t) = fc hB (indGe t) := by
  rw [specSubspaceGe_eq B hB t]
  set W := Submodule.span ℂ {w | ∃ k, t ≤ hB.eigenvalues k ∧ w = hB.eigenvectorBasis k} with hW
  have key : ∀ x : EuclideanSpace ℂ d, W.starProjection x =
      ∑ k, ((indGe t (hB.eigenvalues k) : ℝ) : ℂ) •
        (inner ℂ (hB.eigenvectorBasis k) x • hB.eigenvectorBasis k) := by
    intro x
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · apply Submodule.sum_mem
      intro k _
      unfold indGe
      split_ifs with h
      · apply Submodule.smul_mem; apply Submodule.smul_mem
        exact Submodule.subset_span ⟨k, h, rfl⟩
      · simp
    · intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, hj, rfl⟩ := hw
        rw [inner_sub_left, sum_inner]
        have : ∀ k, inner ℂ (((indGe t (hB.eigenvalues k) : ℝ) : ℂ) •
            (inner ℂ (hB.eigenvectorBasis k) x • hB.eigenvectorBasis k)) (hB.eigenvectorBasis j) =
            if k = j then inner ℂ x (hB.eigenvectorBasis j) else 0 := by
          intro k
          rw [inner_smul_left, inner_smul_left, hB.eigenvectorBasis.inner_eq_ite k j]
          split_ifs with hkj
          · subst hkj
            have : indGe t (hB.eigenvalues k) = 1 := by unfold indGe; rw [if_pos hj]
            rw [this]
            simp [inner_conj_symm]
          · simp
        rw [Finset.sum_congr rfl (fun k _ => this k)]
        simp
      | zero => exact inner_zero_right _
      | add w1 w2 _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
      | smul c w _ h => rw [inner_smul_right, h, mul_zero]
  ext i j
  unfold projMat
  rw [key]
  unfold fc
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.star_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, one_mul, Complex.star_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Spec


section Energy
variable {d : Type} [Fintype d] [DecidableEq d]

/-! ### Index identities for the energy -/

lemma ptraceA_apply' (M : Matrix (d × d) (d × d) ℂ) (j j' : d) :
    ptraceA M j j' = ∑ i, M (i, j) (i, j') := rfl

lemma ptraceB_apply' (M : Matrix (d × d) (d × d) ℂ) (i i' : d) :
    ptraceB M i i' = ∑ j, M (i, j) (i', j) := rfl

lemma sum_ite_cc {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℂ) :
    ∑ i, (if c then f i else 0) = if c then ∑ i, f i else 0 := by
  split_ifs <;> simp

lemma energyA_apply (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) (b c : d) :
    energyA Λ X b c = ∑ i, ∑ k, ∑ j, Λ i j * Λ j k * X (k, c) (i, b) := by
  simp only [energyA, Matrix.transpose_apply, ptraceA_apply', Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul]

lemma energyB_apply (Λ : Matrix d d ℂ) (Y : Matrix (d × d) (d × d) ℂ) (e e' : d) :
    energyB Λ Y e e' = ∑ j, ∑ q, ∑ s, conjM Λ j s * conjM Λ s q * Y (e, q) (e', j) := by
  simp only [energyB, ptraceB_apply', Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, one_mul, sum_ite_cc, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]

lemma trace_ptraceA_mul (M : Matrix (d × d) (d × d) ℂ) (W : Matrix d d ℂ) :
    (ptraceA M * W).trace = (M * ((1 : Matrix d d ℂ) ⊗ₖ W)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceA_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_mul]
  have h : ∀ x x₁ : d, (∑ x₂ : d, ∑ x₃ : d,
      if x₂ = x then M (x, x₁) (x₂, x₃) * W x₃ x₁ else 0) = ∑ x₃, M (x, x₁) (x, x₃) * W x₃ x₁ := by
    intro x x₁
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x₁ _ => h x x₁))]
  calc ∑ i, ∑ j, ∑ a, M (a, i) (a, j) * W j i = ∑ i, ∑ a, ∑ j, M (a, i) (a, j) * W j i :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ a, ∑ i, ∑ j, M (a, i) (a, j) * W j i := Finset.sum_comm

lemma trace_ptraceB_mul (M : Matrix (d × d) (d × d) ℂ) (W : Matrix d d ℂ) :
    (ptraceB M * W).trace = (M * (W ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceB_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

lemma sum5 {α : Type} [Fintype α] (f : α → α → α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g) =
      ∑ t : α × α × α × α × α, f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- index permutation for `lam_energyB` -/
def permB (α : Type) : (α × α × α × α × α) ≃ (α × α × α × α × α) where
  toFun t := (t.2.2.2.2, t.1, t.2.2.1, t.2.1, t.2.2.2.1)
  invFun s := (s.2.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- index permutation for `lam_energyA` -/
def permA (α : Type) : (α × α × α × α × α) ≃ (α × α × α × α × α) where
  toFun t := (t.2.2.2.2, t.2.2.1, t.2.1, t.2.2.2.1, t.1)
  invFun s := (s.2.2.2.2, s.2.2.1, s.2.1, s.2.2.2.1, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma conjM_herm_apply (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (i j : d) : conjM Λ i j = Λ j i := by
  have := congrFun (congrFun hΛ j) i
  rw [Matrix.conjTranspose_apply] at this
  simpa [conjM] using this

/-- `Λ B Λ = Tr_ℬ((Λ ⊗ Λ̄) Y (Λ ⊗ Λ̄))`. -/
lemma lam_energyB (Λ : Matrix d d ℂ) (Y : Matrix (d × d) (d × d) ℂ) :
    Λ * energyB Λ Y * Λ = ptraceB ((Λ ⊗ₖ conjM Λ) * Y * (Λ ⊗ₖ conjM Λ)) := by
  ext a a'
  simp only [Matrix.mul_apply, energyB_apply, ptraceB_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum5, sum5]
  refine Fintype.sum_equiv (permB d) _ _ (fun t => ?_)
  simp only [permB, Equiv.coe_fn_mk]
  ring

/-- `Λ A Λ = Tr_𝒜((Λ ⊗ Λ̄) X (Λ ⊗ Λ̄))ᵀ` for Hermitian `Λ`. -/
lemma lam_energyA (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (X : Matrix (d × d) (d × d) ℂ) :
    Λ * energyA Λ X * Λ = (ptraceA ((Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)))ᵀ := by
  ext b c
  simp only [Matrix.mul_apply, energyA_apply, ptraceA_apply', Matrix.transpose_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum,
    conjM_herm_apply Λ hΛ]
  rw [sum5, sum5]
  refine Fintype.sum_equiv (permA d) _ _ (fun t => ?_)
  simp only [permA, Equiv.coe_fn_mk]
  ring

/-- The weighted operator `X̃ = (Λ ⊗ Λ̄) X (Λ ⊗ Λ̄)`. -/
noncomputable abbrev tl (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    Matrix (d × d) (d × d) ℂ := (Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)

/-- The bilinear energy form `Tr(Λ A_X Λ B_Y)`. -/
noncomputable abbrev bil (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) : ℂ :=
  (Λ * energyA Λ X * Λ * energyB Λ Y).trace

lemma bil_eq_B (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (X Y : Matrix (d × d) (d × d) ℂ) :
    bil Λ X Y = (tl Λ X * ((1 : Matrix d d ℂ) ⊗ₖ (energyB Λ Y)ᵀ)).trace := by
  rw [← trace_ptraceA_mul, bil, lam_energyA Λ hΛ X, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

lemma bil_eq_A (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    bil Λ X Y = (tl Λ Y * (energyA Λ X ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  rw [← trace_ptraceB_mul, ← lam_energyB, bil]
  rw [show Λ * energyA Λ X * Λ * energyB Λ Y = Λ * (energyA Λ X * Λ * energyB Λ Y) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]


/-! ### Linearity and positivity of `A`, `B` -/

lemma energyA_add (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (X + Y) = energyA Λ X + energyA Λ Y := by
  ext b c
  simp only [energyA_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma energyB_add (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (X + Y) = energyB Λ X + energyB Λ Y := by
  ext b c
  simp only [energyB_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma energyA_sub (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (X - Y) = energyA Λ X - energyA Λ Y := by
  ext b c
  simp only [energyA_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma energyB_sub (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (X - Y) = energyB Λ X - energyB Λ Y := by
  ext b c
  simp only [energyB_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma energyA_smul (Λ : Matrix d d ℂ) (a : ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (a • X) = a • energyA Λ X := by
  ext b c
  simp only [energyA_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma energyB_smul (Λ : Matrix d d ℂ) (a : ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (a • X) = a • energyB Λ X := by
  ext b c
  simp only [energyB_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma conjM_psd {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (conjM A).PosSemidef := by
  have h : conjM A = Aᵀ := by
    ext i j
    simp only [conjM, Matrix.map_apply, Matrix.transpose_apply]
    exact hA.1.apply j i
  rw [h]
  exact hA.transpose

lemma sq_psd {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (A * A).PosSemidef := by
  have : A * A = Aᴴ * A := by rw [hA.1.eq]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self A

lemma energyA_rank (Λ : Matrix d d ℂ) (v : d × d → ℂ) :
    energyA Λ (vecMulVec v (star v)) =
      (Matrix.of fun i j => v (i, j))ᴴ * (Λ * Λ) * (Matrix.of fun i j => v (i, j)) := by
  ext b c
  simp only [energyA_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

lemma energyB_rank (Λ : Matrix d d ℂ) (v : d × d → ℂ) :
    energyB Λ (vecMulVec v (star v)) =
      (Matrix.of fun i j => v (i, j)) * (conjM Λ * conjM Λ)ᵀ * (Matrix.of fun i j => v (i, j))ᴴ := by
  ext b c
  simp only [energyB_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Pi.star_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

lemma energyA_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (energyA Λ X).PosSemidef := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hsum : ∀ (s : Finset (Fin r)), energyA Λ (∑ k ∈ s, vecMulVec (v k) (star (v k))) =
      ∑ k ∈ s, energyA Λ (vecMulVec (v k) (star (v k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext b c; simp [energyA_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, energyA_add, ih]
  rw [hv, hsum]
  refine Matrix.posSemidef_sum _ (fun k _ => ?_)
  rw [energyA_rank]
  exact (sq_psd Λ hΛ).conjTranspose_mul_mul_same _

lemma energyB_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (energyB Λ X).PosSemidef := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hsum : ∀ (s : Finset (Fin r)), energyB Λ (∑ k ∈ s, vecMulVec (v k) (star (v k))) =
      ∑ k ∈ s, energyB Λ (vecMulVec (v k) (star (v k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext b c; simp [energyB_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, energyB_add, ih]
  rw [hv, hsum]
  refine Matrix.posSemidef_sum _ (fun k _ => ?_)
  rw [energyB_rank]
  exact ((sq_psd _ (conjM_psd Λ hΛ)).transpose).mul_mul_conjTranspose_same _

lemma trace_self_mul (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) :
    (Λ * Λ).trace = ((frobNorm Λ ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0]
  conv_lhs => rw [show Λ * Λ = Λ * Λᴴ by rw [hΛh]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma trace_sq_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (Λ * Λ).trace = 1 := by
  rw [trace_self_mul Λ hΛ.1.eq, hΛF]; simp

lemma trace_csq_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (conjM Λ * conjM Λ).trace = 1 := by
  have hc : (conjM Λ * conjM Λ).trace = star (Λ * Λ).trace := by
    simp [conjM, Matrix.trace, Matrix.mul_apply, map_sum]
  rw [hc, trace_sq_one Λ hΛ hΛF, star_one]

lemma energyA_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    energyA Λ 1 = 1 := by
  have ht := trace_sq_one Λ hΛ hΛF
  ext b c
  simp only [energyA_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hbc : c = b
  · subst hbc
    simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      if_pos rfl]
    rw [← ht]
    simp [Matrix.trace, Matrix.mul_apply]
  · simp [hbc, Ne.symm hbc]

lemma energyB_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    energyB Λ 1 = 1 := by
  have ht := trace_csq_one Λ hΛ hΛF
  ext b c
  simp only [energyB_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hbc : b = c
  · subst hbc
    simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      if_pos rfl]
    rw [← ht]
    simp [Matrix.trace, Matrix.mul_apply]
  · simp [hbc]


lemma energyA_le_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - energyA Λ P).PosSemidef := by
  rw [← energyA_one Λ hΛ hΛF, ← energyA_sub]
  exact energyA_psd Λ hΛ _ hPI

lemma energyB_le_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - energyB Λ P).PosSemidef := by
  rw [← energyB_one Λ hΛ hΛF, ← energyB_sub]
  exact energyB_psd Λ hΛ _ hPI

lemma WB_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (P : Matrix (d × d) (d × d) ℂ)
    (hP : P.PosSemidef) : ((1 : Matrix d d ℂ) ⊗ₖ (energyB Λ P)ᵀ).PosSemidef :=
  Matrix.PosSemidef.one.kronecker (energyB_psd Λ hΛ P hP).transpose

lemma WB_le (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - (1 : Matrix d d ℂ) ⊗ₖ (energyB Λ P)ᵀ).PosSemidef := by
  have h : (1 : Matrix (d × d) (d × d) ℂ) - (1 : Matrix d d ℂ) ⊗ₖ (energyB Λ P)ᵀ =
      (1 : Matrix d d ℂ) ⊗ₖ (1 - energyB Λ P)ᵀ := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
      Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h]
  exact Matrix.PosSemidef.one.kronecker (energyB_le_one Λ hΛ hΛF P hPI).transpose

lemma WA_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (P : Matrix (d × d) (d × d) ℂ)
    (hP : P.PosSemidef) : (energyA Λ P ⊗ₖ (1 : Matrix d d ℂ)).PosSemidef :=
  (energyA_psd Λ hΛ P hP).kronecker Matrix.PosSemidef.one

lemma WA_le (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - energyA Λ P ⊗ₖ (1 : Matrix d d ℂ)).PosSemidef := by
  have h : (1 : Matrix (d × d) (d × d) ℂ) - energyA Λ P ⊗ₖ (1 : Matrix d d ℂ) =
      (1 - energyA Λ P) ⊗ₖ (1 : Matrix d d ℂ) := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h]
  exact (energyA_le_one Λ hΛ hΛF P hPI).kronecker Matrix.PosSemidef.one

lemma kr_herm (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) :
    (Λ ⊗ₖ conjM Λ)ᴴ = Λ ⊗ₖ conjM Λ := by
  rw [Matrix.conjTranspose_kronecker, hΛ.1.eq, (conjM_psd Λ hΛ).1.eq]

lemma tl_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (tl Λ X).PosSemidef := by
  have h := hX.conjTranspose_mul_mul_same (Λ ⊗ₖ conjM Λ)
  rwa [kr_herm Λ hΛ] at h

lemma tl_trace (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    (tl Λ X).trace.re = mass Λ X := by
  rw [tl, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, ← Matrix.mul_kronecker_mul]
  rfl


end Energy


section L58
variable {d : Type} [Fintype d] [DecidableEq d]

lemma projMat_orth (U : Submodule ℂ (EuclideanSpace ℂ d)) : projMat Uᗮ = 1 - projMat U := by
  ext i j
  simp only [projMat, Submodule.starProjection_orthogonal_val, Matrix.sub_apply, Matrix.one_apply,
    WithLp.ofLp_sub, Pi.sub_apply]
  simp [EuclideanSpace.single_apply, eq_comm]



/-- `A_K(X) = Tr_𝒜((K ⊗ I) X)ᵀ`; `energyA Λ X = A_{Λ²}(X)`. -/
noncomputable def AK (K : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) : Matrix d d ℂ :=
  (ptraceA ((K ⊗ₖ (1 : Matrix d d ℂ)) * X))ᵀ

lemma AK_apply (K : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) (b c : d) :
    AK K X b c = ∑ i, ∑ k, K i k * X (k, c) (i, b) := by
  simp only [AK, Matrix.transpose_apply, ptraceA_apply', Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul]

lemma AK_add (K : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    AK K (X + Y) = AK K X + AK K Y := by
  ext b c; simp only [AK_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma AK_sub (K : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    AK K (X - Y) = AK K X - AK K Y := by
  ext b c; simp only [AK_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma AK_one (K : Matrix d d ℂ) : AK K 1 = K.trace • (1 : Matrix d d ℂ) := by
  ext b c
  simp only [AK_apply, Matrix.one_apply, Prod.mk.injEq, Matrix.smul_apply, smul_eq_mul]
  by_cases hbc : c = b
  · subst hbc
    simp [Matrix.trace]
  · simp [hbc, Ne.symm hbc]

lemma AK_psd (K : Matrix d d ℂ) (hK : K.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (AK K X).PosSemidef := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hsum : ∀ (s : Finset (Fin r)), AK K (∑ k ∈ s, vecMulVec (v k) (star (v k))) =
      ∑ k ∈ s, AK K (vecMulVec (v k) (star (v k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext b c; simp [AK_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AK_add, ih]
  rw [hv, hsum]
  refine Matrix.posSemidef_sum _ (fun k _ => ?_)
  have : AK K (vecMulVec (v k) (star (v k))) =
      (Matrix.of fun i j => v k (i, j))ᴴ * K * (Matrix.of fun i j => v k (i, j)) := by
    ext b c
    simp only [AK_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this]
  exact hK.conjTranspose_mul_mul_same _

lemma trace_AK_mul (K : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) (Y : Matrix d d ℂ) :
    (AK K X * Y).trace = (X * (K ⊗ₖ Yᵀ)).trace := by
  unfold AK
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.trace_mul_comm, trace_ptraceA_mul, Matrix.trace_mul_cycle,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_mul_comm]

lemma trace_B_mul (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) (Y : Matrix d d ℂ) :
    (energyB Λ X * Y).trace = (X * (Y ⊗ₖ (conjM Λ * conjM Λ))).trace := by
  unfold energyB
  rw [trace_ptraceB_mul, Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_mul_comm]

lemma tr_kron_mono (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (X Y W : Matrix d d ℂ)
    (hXY : (Y - X).PosSemidef) (hW : W.PosSemidef) :
    (P * (X ⊗ₖ W)).trace.re ≤ (P * (Y ⊗ₖ W)).trace.re := by
  have h := trace_mul_psd P ((Y - X) ⊗ₖ W) hP (hXY.kronecker hW)
  have e : (Y - X) ⊗ₖ W = Y ⊗ₖ W - X ⊗ₖ W := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
  rw [e, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma fc_le {H : Matrix d d ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ)
    (h : ∀ i, φ (hH.eigenvalues i) ≤ ψ (hH.eigenvalues i)) : (fc hH ψ - fc hH φ).PosSemidef := by
  rw [fc_sub]
  exact fc_psd hH _ (fun i => by have := h i; linarith)

lemma eigenvalues_le_one {H : Matrix d d ℂ} (hH : H.IsHermitian) (h1 : (1 - H).PosSemidef)
    (i : d) : hH.eigenvalues i ≤ 1 := by
  have h := (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg (hH.eigenvectorBasis i).ofLp)).1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at h
  have hn : (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis i).ofLp).re = 1 := by
    have := nv_sq (hH.eigenvectorBasis i).ofLp
    have h2 : nv (hH.eigenvectorBasis i).ofLp = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      simpa [nv] using this
    rw [h2] at this
    linarith
  have he := hH.eigenvalues_eq i
  have : hH.eigenvalues i = (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ
      (H *ᵥ (hH.eigenvectorBasis i).ofLp)).re := he
  linarith

end L58





section Helpers58
variable {d : Type} [Fintype d] [DecidableEq d]

lemma fc_smul {H : Matrix d d ℂ} (hH : H.IsHermitian) (c : ℝ) (φ : ℝ → ℝ) :
    (c : ℂ) • fc hH φ = fc hH (fun x => c * φ x) := by
  unfold fc
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3
  funext i
  simp

lemma fc_add {H : Matrix d d ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ) :
    fc hH φ + fc hH ψ = fc hH (fun t => φ t + ψ t) := by
  unfold fc
  rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 3
  funext i
  push_cast
  ring

lemma trace_ptraceB (M : Matrix (d × d) (d × d) ℂ) : (ptraceB M).trace = M.trace := by
  have := trace_ptraceB_mul M 1
  rwa [Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one] at this

lemma tr_kron_mono2 (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (X W W' : Matrix d d ℂ)
    (hX : X.PosSemidef) (hWW : (W' - W).PosSemidef) :
    (P * (X ⊗ₖ W)).trace.re ≤ (P * (X ⊗ₖ W')).trace.re := by
  have h := trace_mul_psd P (X ⊗ₖ (W' - W)) hP (hX.kronecker hWW)
  have e : X ⊗ₖ (W' - W) = X ⊗ₖ W' - X ⊗ₖ W := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [e, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma conjM_sq_herm (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) :
    conjM Λ * conjM Λ = (Λ * Λ)ᵀ := by
  have : conjM Λ = Λᵀ := by
    ext i j; rw [conjM_herm_apply Λ hΛh]; rfl
  rw [this, Matrix.transpose_mul]

lemma re_trace_mono (X Y K : Matrix d d ℂ) (hXY : (Y - X).PosSemidef) (hK : K.PosSemidef) :
    (X * K).trace.re ≤ (Y * K).trace.re := by
  have h := trace_mul_psd (Y - X) K hXY hK
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  linarith

end Helpers58





namespace PM
variable {m : Type} [Fintype m] [DecidableEq m]

lemma projMat_mulVec (U : Submodule ℂ (EuclideanSpace ℂ m)) (x : m → ℂ) :
    projMat U *ᵥ x = (U.starProjection (WithLp.toLp 2 x)).ofLp := by
  have hx : (WithLp.toLp 2 x : EuclideanSpace ℂ m) = ∑ j, x j • EuclideanSpace.single j 1 := by
    ext i
    simp [Pi.single_apply]
  rw [hx, map_sum]
  funext i
  simp only [projMat, Matrix.mulVec, dotProduct, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma projMat_col (U : Submodule ℂ (EuclideanSpace ℂ m)) (j : m) :
    (fun i => projMat U i j) = (U.starProjection (EuclideanSpace.single j 1)).ofLp := by
  funext i
  rfl

lemma projMat_herm (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U)ᴴ = projMat U := by
  ext i j
  simp only [Matrix.conjTranspose_apply, projMat]
  have h := U.inner_starProjection_left_eq_right (EuclideanSpace.single i (1 : ℂ))
    (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul] at h
  rw [← h]
  simp

lemma projMat_idem (U : Submodule ℂ (EuclideanSpace ℂ m)) : projMat U * projMat U = projMat U := by
  ext i j
  have h := congrFun (projMat_mulVec U (fun i => projMat U i j)) i
  simp only [Matrix.mulVec, dotProduct] at h
  rw [Matrix.mul_apply, h]
  have : (WithLp.toLp 2 (fun i => projMat U i j) : EuclideanSpace ℂ m) =
      U.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]
  rfl

lemma projMat_mul_of_orth (V W : Submodule ℂ (EuclideanSpace ℂ m)) (h : V ⟂ W) :
    projMat V * projMat W = 0 := by
  ext i j
  have h1 := congrFun (projMat_mulVec V (fun i => projMat W i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1]
  have : (WithLp.toLp 2 (fun i => projMat W i j) : EuclideanSpace ℂ m) =
      W.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, (Submodule.starProjection_apply_eq_zero_iff V).mpr]
  · rfl
  · exact h.symm (W.starProjection_apply_mem _)

lemma projMat_mul_self_of_mem (U : Submodule ℂ (EuclideanSpace ℂ m)) (N : Matrix m m ℂ)
    (hN : ∀ j, (WithLp.toLp 2 (fun i => N i j) : EuclideanSpace ℂ m) ∈ U) :
    projMat U * N = N := by
  ext i j
  have h1 := congrFun (projMat_mulVec U (fun i => N i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1, Submodule.starProjection_eq_self_iff.mpr (hN j)]

lemma projMat_psd (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U).PosSemidef := by
  have h : projMat U = (projMat U)ᴴ * projMat U := by
    rw [projMat_herm, projMat_idem]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _


lemma conjM_mul {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    conjM (A * B) = conjM A * conjM B := by
  ext i j
  simp [conjM, Matrix.mul_apply, map_sum]

lemma conjM_one {n : Type} [Fintype n] [DecidableEq n] : conjM (1 : Matrix n n ℂ) = 1 := by
  ext i j
  simp [conjM, Matrix.one_apply]

lemma conjM_herm {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : Aᴴ = A) :
    (conjM A)ᴴ = conjM A := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.conjTranspose_apply] at this
  simp only [conjM, Matrix.conjTranspose_apply, Matrix.map_apply, this]

lemma trace_conjM {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    (conjM A).trace = star A.trace := by
  simp [conjM, Matrix.trace, map_sum]

variable {d : Type} [Fintype d] [DecidableEq d]

variable {d : Type} [Fintype d] [DecidableEq d]

lemma kron_mulVec_vec (A B X : Matrix d d ℂ) :
    (A ⊗ₖ conjM B) *ᵥ vecM X = vecM (A * X * Bᴴ) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, vecM,
    conjM, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma projMat_mulVec_mem (U : Submodule ℂ (EuclideanSpace ℂ m)) (x : EuclideanSpace ℂ m)
    (hx : x ∈ U) : projMat U *ᵥ x.ofLp = x.ofLp := by
  rw [projMat_mulVec, WithLp.toLp_ofLp, Submodule.starProjection_eq_self_iff.mpr hx]

lemma inner_zero_of_fixed {n : Type} [Fintype n] (E : Matrix n n ℂ) (hEh : Eᴴ = E)
    (a : EuclideanSpace ℂ n) (ha : E *ᵥ a.ofLp = 0) (g : n → ℂ) (hg : E *ᵥ g = g) :
    inner ℂ a (WithLp.toLp 2 g : EuclideanSpace ℂ n) = 0 := by
  have h1 : inner ℂ a (WithLp.toLp 2 g : EuclideanSpace ℂ n) = star a.ofLp ⬝ᵥ g := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1, ← hg, Matrix.dotProduct_mulVec, ← hEh, ← Matrix.star_mulVec, ha, star_zero,
    zero_dotProduct]

lemma projMat_cut (V : Submodule ℂ (EuclideanSpace ℂ d)) :
    projMat (cutSpace V) = projMat V ⊗ₖ conjM (projMat Vᗮ) := by
  set E : Matrix (d × d) (d × d) ℂ := projMat V ⊗ₖ conjM (projMat Vᗮ) with hEdef
  have hEh : Eᴴ = E := by
    rw [hEdef, Matrix.conjTranspose_kronecker, projMat_herm, conjM_herm _ (projMat_herm _)]
  have hEE : E * E = E := by
    rw [hEdef, ← Matrix.mul_kronecker_mul, projMat_idem, ← conjM_mul, projMat_idem]
  -- the generators are fixed
  have hgen : ∀ x ∈ V, ∀ y ∈ Vᗮ,
      E *ᵥ (fun p : d × d => x p.1 * star (y p.2)) = (fun p => x p.1 * star (y p.2)) := by
    intro x hx y hy
    have h1 := kron_mulVec_vec (projMat V) (projMat Vᗮ) (vecMulVec x.ofLp (star y.ofLp))
    have h2 : projMat V * vecMulVec x.ofLp (star y.ofLp) * (projMat Vᗮ)ᴴ =
        vecMulVec x.ofLp (star y.ofLp) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
        projMat_mulVec_mem V x hx, projMat_mulVec_mem Vᗮ y hy]
    rw [h2] at h1
    exact h1
  -- the columns of `E` are in the cut space
  have hmem : ∀ u : d × d → ℂ, (WithLp.toLp 2 (E *ᵥ u) : EuclideanSpace ℂ (d × d)) ∈ cutSpace V := by
    intro u
    have hu : u = ∑ k, u k • Pi.single k 1 := by
      ext p
      simp [Pi.single_apply]
    rw [hu, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, WithLp.toLp_sum, WithLp.toLp_smul]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨V.starProjection (EuclideanSpace.single k.1 1),
      V.starProjection_apply_mem _, Vᗮ.starProjection (EuclideanSpace.single k.2 1),
      Vᗮ.starProjection_apply_mem _, ?_⟩
    congr 1
    funext p
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hEdef, Matrix.kroneckerMap_apply, conjM,
      Matrix.map_apply]
    rfl
  ext p q
  have key : (cutSpace V).starProjection (EuclideanSpace.single q 1) =
      WithLp.toLp 2 (E *ᵥ (EuclideanSpace.single q (1 : ℂ)).ofLp) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem _)
    intro w hw
    have hfix : E *ᵥ (EuclideanSpace.single q (1 : ℂ) -
        WithLp.toLp 2 (E *ᵥ (EuclideanSpace.single q (1 : ℂ)).ofLp)).ofLp = 0 := by
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hEE, sub_self]
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      exact inner_zero_of_fixed E hEh _ hfix _ (hgen x hx y hy)
    | zero => exact inner_zero_right _
    | add w1 w2 _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul c w _ h => rw [inner_smul_right, h, mul_zero]
  have := congrArg (fun v : EuclideanSpace ℂ (d × d) => v p) key
  simp only at this
  rw [projMat, this]
  simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [EuclideanSpace.single_apply, hb]
  · simp


end PM


section T56
variable {d : Type} [Fintype d] [DecidableEq d]

lemma conjM_sub (A B : Matrix d d ℂ) : conjM (A - B) = conjM A - conjM B := by
  ext i j; simp [conjM]

lemma conj_comm (A B : Matrix d d ℂ) :
    conjM A * conjM B - conjM B * conjM A = conjM (A * B - B * A) := by
  rw [conjM_sub, PM.conjM_mul, PM.conjM_mul]

lemma frob_neg (A : Matrix d d ℂ) : frobNorm (-A) = frobNorm A := by
  unfold frobNorm; simp

lemma kron_sub_right (A B C : Matrix d d ℂ) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

lemma kron_sub_left (A B C : Matrix d d ℂ) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, sub_mul]

lemma ptraceB_kron (X Y : Matrix d d ℂ) : ptraceB (X ⊗ₖ Y) = Y.trace • X := by
  ext i i'
  simp only [ptraceB, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma trace_kron_mul (A B C D : Matrix d d ℂ) :
    ((A ⊗ₖ B) * (C ⊗ₖ D)).trace = (A * C).trace * (B * D).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

lemma trace_lamA_mul (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (X : Matrix (d × d) (d × d) ℂ)
    (W : Matrix d d ℂ) :
    (Λ * energyA Λ X * Λ * W).trace = (tl Λ X * ((1 : Matrix d d ℂ) ⊗ₖ Wᵀ)).trace := by
  rw [← trace_ptraceA_mul, lam_energyA Λ hΛ X, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

lemma trace_lamB_mul (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) (W : Matrix d d ℂ) :
    (Λ * energyB Λ X * Λ * W).trace = (tl Λ X * (W ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  rw [lam_energyB, trace_ptraceB_mul]

lemma transpose_herm (Q : Matrix d d ℂ) (hQ : Qᴴ = Q) : Qᵀ = conjM Q := by
  ext i j
  rw [conjM_herm_apply Q hQ, Matrix.transpose_apply]

lemma trace_sq_herm (X : Matrix d d ℂ) (hX : Xᴴ = X) :
    (X * X).trace = ((frobNorm X ^ 2 : ℝ) : ℂ) := by
  rw [frob_sq_c, hX]

/-- Fact 5.7: the candidate pair built from a subspace `U` and a PSD `L`. -/
theorem fact57 (U : Submodule ℂ (EuclideanSpace ℂ d)) (L : Matrix d d ℂ) (hL : L.PosSemidef)
    (x y : ℝ) (hx : x = (projMat U * L * projMat U * L).trace.re)
    (hy : y = (projMat Uᗮ * L * projMat Uᗮ * L).trace.re) (hx0 : 0 < x) (hy0 : 0 < y) :
    let Λ' := ((1 / Real.sqrt (2 * x) : ℝ) : ℂ) • (projMat U * L * projMat U) +
      ((1 / Real.sqrt (2 * y) : ℝ) : ℂ) • (projMat Uᗮ * L * projMat Uᗮ)
    let P' := projMat (cutSpace U)
    P'.PosSemidef ∧ (1 - P').PosSemidef ∧ Λ'.PosSemidef ∧ frobNorm Λ' = 1 ∧
      energy Λ' P' = 0 ∧ mass Λ' P' = 1 / 4 ∧
      (L * Λ').trace.re = Real.sqrt (2 * x) / 2 + Real.sqrt (2 * y) / 2 := by
  intro Λ' P'
  have hLh : Lᴴ = L := hL.1.eq
  set Q := projMat U with hQdef
  set R := projMat Uᗮ with hRdef
  have hQh : Qᴴ = Q := PM.projMat_herm U
  have hRh : Rᴴ = R := PM.projMat_herm Uᗮ
  have hQQ : Q * Q = Q := PM.projMat_idem U
  have hRR : R * R = R := PM.projMat_idem Uᗮ
  have hR1 : R = 1 - Q := projMat_orth U
  have hQR : Q * R = 0 := by rw [hR1, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self]
  have hRQ : R * Q = 0 := by rw [hR1, Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self]
  set X := Q * L * Q with hXdef
  set Y := R * L * R with hYdef
  have hX : X.PosSemidef := by have := hL.conjTranspose_mul_mul_same Q; rwa [hQh] at this
  have hY : Y.PosSemidef := by have := hL.conjTranspose_mul_mul_same R; rwa [hRh] at this
  have hXh : Xᴴ = X := hX.1.eq
  have hYh : Yᴴ = Y := hY.1.eq
  have hXY : X * Y = 0 := by
    rw [hXdef, hYdef, show Q * L * Q * (R * L * R) = Q * L * (Q * R) * L * R by
      simp only [Matrix.mul_assoc], hQR]; simp
  have hYX : Y * X = 0 := by
    rw [hXdef, hYdef, show R * L * R * (Q * L * Q) = R * L * (R * Q) * L * Q by
      simp only [Matrix.mul_assoc], hRQ]; simp
  have hQX : Q * X = X := by rw [hXdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
  have hQY : Q * Y = 0 := by rw [hYdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQR]; simp
  have hRX : R * X = 0 := by rw [hXdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRQ]; simp
  have hRY : R * Y = Y := by rw [hYdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR]
  have hXQ : X * Q = X := by rw [hXdef, Matrix.mul_assoc, hQQ]
  set a : ℝ := 1 / Real.sqrt (2 * x) with hadef
  set b : ℝ := 1 / Real.sqrt (2 * y) with hbdef
  have ha : 0 < a := by rw [hadef]; positivity
  have hb : 0 < b := by rw [hbdef]; positivity
  have ha2 : a ^ 2 * x = 1 / 2 := by
    rw [hadef, div_pow, Real.sq_sqrt (by linarith)]; field_simp
  have hb2 : b ^ 2 * y = 1 / 2 := by
    rw [hbdef, div_pow, Real.sq_sqrt (by linarith)]; field_simp
  have hΛ'def : Λ' = (a : ℂ) • X + (b : ℂ) • Y := rfl
  have hXX : (X * X).trace = (x : ℂ) := by
    have e1 : X * X = Q * L * Q * L * Q := by
      rw [hXdef]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Q, hQQ]
    have e : (X * X).trace = (X * L).trace := by
      rw [e1, show Q * L * Q * L * Q = (Q * L * Q * L) * Q by rfl, Matrix.trace_mul_comm,
        show Q * (Q * L * Q * L) = (Q * Q) * L * Q * L by simp only [Matrix.mul_assoc],
        hQQ]
    apply Complex.ext
    · rw [e, hx]; simp
    · simp only [trace_sq_herm X hXh, Complex.ofReal_im]
  have hYY : (Y * Y).trace = (y : ℂ) := by
    have e1 : Y * Y = R * L * R * L * R := by
      rw [hYdef]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc R R, hRR]
    have e : (Y * Y).trace = (Y * L).trace := by
      rw [e1, show R * L * R * L * R = (R * L * R * L) * R by rfl, Matrix.trace_mul_comm,
        show R * (R * L * R * L) = (R * R) * L * R * L by simp only [Matrix.mul_assoc],
        hRR]
    apply Complex.ext
    · rw [e, hy]; simp
    · simp only [trace_sq_herm Y hYh, Complex.ofReal_im]
  have hsq : Λ' * Λ' = ((a ^ 2 : ℝ) : ℂ) • (X * X) + ((b ^ 2 : ℝ) : ℂ) • (Y * Y) := by
    rw [hΛ'def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hXY, hYX,
      smul_zero, add_zero, zero_add, smul_smul]
    push_cast; ring_nf
  have hΛ'h : Λ'ᴴ = Λ' := by
    rw [hΛ'def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hXh, hYh]
    simp [Complex.conj_ofReal]
  have hΛ'psd : Λ'.PosSemidef := by
    rw [hΛ'def]
    exact (hX.smul (by exact_mod_cast ha.le)).add (hY.smul (by exact_mod_cast hb.le))
  refine ⟨PM.projMat_psd _, ?_, hΛ'psd, ?_, ?_, ?_, ?_⟩
  · rw [← projMat_orth]; exact PM.projMat_psd _
  · -- the Frobenius norm
    have h := frob_sq_re Λ'
    rw [hΛ'h, hsq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hXX, hYY] at h
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h
    have h1 : frobNorm Λ' ^ 2 = 1 := by rw [h]; linarith
    have h2 := frob_nonneg Λ'
    nlinarith
  · -- the energy vanishes
    have hP' : P' = Q ⊗ₖ conjM R := PM.projMat_cut U
    have hB' : energyB Λ' P' = (conjM Λ' * conjM Λ' * conjM R).trace • Q := by
      unfold energyB
      rw [hP', ← Matrix.mul_kronecker_mul, Matrix.one_mul, ptraceB_kron]
    have hYQ : Y * Q = 0 := by rw [hYdef, Matrix.mul_assoc, hRQ, Matrix.mul_zero]
    have hΛQ : Λ' * Q = (a : ℂ) • X := by
      rw [hΛ'def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hXQ, hYQ, smul_zero, add_zero]
    have h0 : Λ' * R * Λ' * Q = 0 := by
      rw [Matrix.mul_assoc, hΛQ, Matrix.mul_assoc, Matrix.mul_smul, hRX, smul_zero,
        Matrix.mul_zero]
    unfold energy
    rw [hB', Matrix.mul_smul, Matrix.trace_smul, trace_lamA_mul Λ' hΛ'h, tl, hP',
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, transpose_herm Q hQh]
    have e : conjM Λ' * conjM R * conjM Λ' * conjM Q = conjM (Λ' * R * Λ' * Q) := by
      simp only [PM.conjM_mul]
    have : conjM (0 : Matrix d d ℂ) = 0 := by ext i j; simp [conjM]
    rw [e, h0, this]
    simp
  · -- the mass is 1/4
    have hP' : P' = Q ⊗ₖ conjM R := PM.projMat_cut U
    have hYQ : Y * Q = 0 := by rw [hYdef, Matrix.mul_assoc, hRQ, Matrix.mul_zero]
    have h1 : (Q * (Λ' * Λ')).trace = ((a ^ 2 * x : ℝ) : ℂ) := by
      rw [hsq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc Q X,
        ← Matrix.mul_assoc Q Y, hQX, hQY, Matrix.zero_mul, smul_zero, add_zero, Matrix.trace_smul,
        hXX]
      simp
    have h2 : (R * (Λ' * Λ')).trace = ((b ^ 2 * y : ℝ) : ℂ) := by
      rw [hsq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc R X,
        ← Matrix.mul_assoc R Y, hRX, hRY, Matrix.zero_mul, smul_zero, zero_add, Matrix.trace_smul,
        hYY]
      simp
    unfold mass
    rw [hP', trace_kron_mul, ← PM.conjM_mul, ← PM.conjM_mul, PM.trace_conjM, h1, h2, ha2, hb2]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    norm_num
  · -- the overlap `Tr(L Λ')`
    have e1 : (L * X).trace.re = x := by
      rw [hx, hXdef, show L * (Q * L * Q) = L * (Q * L * Q) by rfl, Matrix.trace_mul_comm]
    have e2 : (L * Y).trace.re = y := by
      rw [hy, hYdef, Matrix.trace_mul_comm]
    rw [hΛ'def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, e1, e2]
    have hsx := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * x by linarith)
    have hsy := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * y by linarith)
    have hpx : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by linarith)
    have hpy : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.mpr (by linarith)
    rw [hadef, hbdef]
    field_simp
    nlinarith

end T56


section Blocks
variable {n : Type} [Fintype n] [DecidableEq n]

lemma traceNorm_mul_le (A B : Matrix n n ℂ) : traceNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have := holder Aᴴ B
  rwa [Matrix.conjTranspose_conjTranspose, frob_conjTranspose] at this

/-- Lemma 5.18 (core): `‖Π D² Π − D Π D‖₁ ≤ 2 ‖DΠ‖_F ‖DΠ − ΠD‖_F`. -/
lemma comm_bound (D E : Matrix n n ℂ) (hD : Dᴴ = D) (hEh : Eᴴ = E) (hEE : E * E = E) :
    traceNorm (E * D * D * E - D * E * D) ≤
      2 * (frobNorm (D * E) * frobNorm (D * E - E * D)) := by
  set Z := D * E with hZ
  set C := D * E - E * D with hC
  have e : E * D * D * E - D * E * D = Z * C - C * Z := by
    rw [hZ, hC]
    have : D * E * D = D * E * (E * D) := by
      rw [show D * E * (E * D) = D * (E * E) * D by simp only [Matrix.mul_assoc], hEE]
    rw [this]
    noncomm_ring
  rw [e]
  have h1 := traceNorm_sub_le (Z * C) (C * Z)
  have h2 := traceNorm_mul_le Z C
  have h3 := traceNorm_mul_le C Z
  nlinarith

/-- Lemma 5.17 (core): block decomposition of `P̃ − T` with respect to a projector `Π`. -/
lemma block_bound (F E T : Matrix n n ℂ) (hEh : Eᴴ = E) (hEE : E * E = E)
    (hT : (T - E * (Fᴴ * F) * E).PosSemidef) :
    traceNorm (Fᴴ * F - T) ≤ (T - E * (Fᴴ * F) * E).trace.re +
      ((1 - E) * (Fᴴ * F) * (1 - E)).trace.re +
      2 * (frobNorm (F * E) * frobNorm (F * (1 - E))) := by
  set G := Fᴴ * F with hG
  set E2 := 1 - E with hE2
  have e : G - T = -(T - E * G * E) + (E * G * E2 + E2 * G * E) + E2 * G * E2 := by
    rw [hE2]; noncomm_ring
  have hE2h : E2ᴴ = E2 := by rw [hE2, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEh]
  have p22 : (E2 * G * E2).PosSemidef := by
    have := (Matrix.posSemidef_conjTranspose_mul_self F).conjTranspose_mul_mul_same E2
    rwa [hE2h] at this
  have o1 : E * G * E2 = (F * E)ᴴ * (F * E2) := by
    rw [hG, Matrix.conjTranspose_mul, hEh]; simp only [Matrix.mul_assoc]
  have o2 : E2 * G * E = (F * E2)ᴴ * (F * E) := by
    rw [hG, Matrix.conjTranspose_mul, hE2h]; simp only [Matrix.mul_assoc]
  rw [e]
  have h1 := traceNorm_add_le (-(T - E * G * E) + (E * G * E2 + E2 * G * E)) (E2 * G * E2)
  have h2 := traceNorm_add_le (-(T - E * G * E)) (E * G * E2 + E2 * G * E)
  have h3 := traceNorm_add_le (E * G * E2) (E2 * G * E)
  rw [traceNorm_neg, traceNorm_psd _ hT] at h2
  rw [traceNorm_psd _ p22] at h1
  have h4 := holder (F * E) (F * E2)
  have h5 := holder (F * E2) (F * E)
  rw [← o1] at h4
  rw [← o2] at h5
  nlinarith

end Blocks

section KronF
variable {d : Type} [Fintype d] [DecidableEq d]

lemma frob_kron (A B : Matrix d d ℂ) : frobNorm (A ⊗ₖ B) = frobNorm A * frobNorm B := by
  unfold frobNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  congr 1
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, norm_mul, mul_pow]

lemma frob_conjM (A : Matrix d d ℂ) : frobNorm (conjM A) = frobNorm A := by
  unfold frobNorm conjM
  congr 1
  simp [Matrix.map_apply]

end KronF


section Main56
variable {d : Type} [Fintype d] [DecidableEq d]

lemma indGe_cases (t ρ : ℝ) : indGe t ρ = 1 ∧ t ≤ ρ ∨ indGe t ρ = 0 ∧ ρ < t := by
  unfold indGe; split_ifs with h
  · left; exact ⟨rfl, h⟩
  · right; exact ⟨rfl, not_le.mp h⟩

lemma one_sub_sqrt_le (u : ℝ) (hu : 0 ≤ u) : 1 - Real.sqrt u ≤ |1 - u| := by
  rcases le_or_gt u 1 with h | h
  · have h1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr h
    have h2 : u ≤ Real.sqrt u := by
      have := Real.mul_self_sqrt hu
      nlinarith [Real.sqrt_nonneg u]
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr h.le
    have := abs_nonneg (1 - u)
    linarith

set_option maxHeartbeats 4000000 in
theorem main56 (K8 : ℝ) (hK8 : 0 < K8)
    (h58 : ∀ (P : Matrix (d × d) (d × d) ℂ), P.PosSemidef → (1 - P).PosSemidef →
      ∀ (Λ : Matrix d d ℂ), Λ.PosSemidef → frobNorm Λ = 1 → mass Λ P = 1 / 4 → 0 < energy Λ P →
      frobNorm (projMat (specSubspaceGe (energyB Λ P) (Real.sqrt (energy Λ P))) * Λ *
        projMat (specSubspaceGe (energyB Λ P) (Real.sqrt (energy Λ P)))ᗮ) ^ 2 ≤
        K8 * Real.sqrt (energy Λ P))
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) (hm : mass Λ P = 1 / 4)
    (hE : 0 < energy Λ P) (hsmall : (2 + K8) * Real.sqrt (energy Λ P) ≤ 1 / 16) :
    ∃ (P' : Matrix (d × d) (d × d) ℂ) (Λ' : Matrix d d ℂ),
        P'.PosSemidef ∧ (1 - P').PosSemidef ∧ Λ'.PosSemidef ∧ frobNorm Λ' = 1 ∧
        energy Λ' P' = 0 ∧ mass Λ' P' = 1 / 4 ∧
        frobNorm (Λ - Λ') ^ 2 ≤ 4 * Real.sqrt ((2 + K8) * Real.sqrt (energy Λ P)) +
          4 * (K8 * Real.sqrt (energy Λ P)) ∧
        lamNorm Λ (P - P') ≤ 2 * ((2 + K8) * Real.sqrt (energy Λ P)) +
          Real.sqrt ((2 + K8) * Real.sqrt (energy Λ P)) +
          8 * Real.sqrt (K8 * Real.sqrt (energy Λ P)) := by
  have hΛh : Λᴴ = Λ := hΛ.1.eq
  have hBpsd : (energyB Λ P).PosSemidef := energyB_psd Λ hΛ P hP
  have hB1 : (1 - energyB Λ P).PosSemidef := energyB_le_one Λ hΛ hΛF P hPI
  have hBh : (energyB Λ P).IsHermitian := hBpsd.1
  have hQfc := projMat_spec (energyB Λ P) hBh (Real.sqrt (energy Λ P))
  have hδ58 := h58 P hP hPI Λ hΛ hΛF hm hE
  rw [projMat_orth, hQfc] at hδ58
  set ε := energy Λ P with hεdef
  set t := Real.sqrt ε with htdef
  set B := energyB Λ P with hBdef
  set A := energyA Λ P with hAdef
  have hρ0 : ∀ i, 0 ≤ hBh.eigenvalues i := fun i => hBpsd.eigenvalues_nonneg i
  have hρ1 : ∀ i, hBh.eigenvalues i ≤ 1 := fun i => eigenvalues_le_one hBh hB1 i
  set Q := fc hBh (indGe t) with hQ
  set R := 1 - Q with hRdef
  have hRfc : R = fc hBh (fun x => 1 - indGe t x) := by rw [hRdef, hQ, ← fc_one hBh, fc_sub]
  have hBfc : B = fc hBh (fun x => x) := (fc_id hBh).symm
  have hQh : Qᴴ = Q := fc_herm _ _
  have hRh : Rᴴ = R := by rw [hRfc]; exact fc_herm _ _
  have hQQ : Q * Q = Q := by
    rw [hQ, fc_mul]; apply fc_congr; intro i
    rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hRR : R * R = R := by
    rw [hRfc, fc_mul]; apply fc_congr; intro i
    rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hQpsd : Q.PosSemidef := fc_psd _ _ (fun i => by
    rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])
  have hRpsd : R.PosSemidef := by
    rw [hRfc]; exact fc_psd _ _ (fun i => by
      rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])
  have hBsplit' : fc hBh (fun x => x) = Q * fc hBh (fun x => x) * Q +
      R * fc hBh (fun x => x) * R := by
    rw [hQ, hRfc, fc_mul, fc_mul, fc_mul, fc_mul, fc_add]
    apply fc_congr; intro i
    rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hBsplit : B = Q * B * Q + R * B * R := by
    have := hBsplit'; rwa [fc_id hBh] at this
  have hQB : Q * B = B * Q := by
    rw [hBfc, hQ, fc_mul, fc_mul]; apply fc_congr; intro i; ring
  have hRB : R * B = B * R := by
    rw [hBfc, hRfc, fc_mul, fc_mul]; apply fc_congr; intro i; ring
  have htQ : (Q * B * Q - (t : ℂ) • Q).PosSemidef := by
    rw [hBfc, hQ, fc_mul, fc_mul, fc_smul]
    apply fc_le; intro i
    rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, h'⟩ | ⟨h, _⟩ <;> simp [h]
    linarith
  have hRBR : ((t : ℂ) • R - R * B * R).PosSemidef := by
    rw [hBfc, hRfc, fc_mul, fc_mul, fc_smul]
    apply fc_le; intro i
    rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, _⟩ | ⟨h, h'⟩ <;> simp [h]
    linarith
  have hQBQ : (Q - Q * B * Q).PosSemidef := by
    rw [hBfc, hQ, fc_mul, fc_mul]
    apply fc_le; intro i
    rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    exact hρ1 i
  have hQBQpsd : (Q * B * Q).PosSemidef := by
    have := hBpsd.conjTranspose_mul_mul_same Q; rwa [hQh] at this
  have hRBRpsd : (R * B * R).PosSemidef := by
    have := hBpsd.conjTranspose_mul_mul_same R; rwa [hRh] at this
  have hQR : Q + R = 1 := by rw [hRdef]; abel
  have hδdef : frobNorm (Q * Λ * R) ^ 2 = (R * Λ * Q * Λ).trace.re := by
    rw [frob_sq_re, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh, hΛh, hQh]
    rw [show Q * Λ * R * (R * (Λ * Q)) = Q * (Λ * (R * R) * Λ * Q) by
      simp only [Matrix.mul_assoc], hRR, Matrix.trace_mul_comm, Matrix.mul_assoc, hQQ]
    rw [show Λ * R * Λ * Q = Λ * (R * Λ * Q) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  set δ := (R * Λ * Q * Λ).trace.re with hδ
  have hδK : δ ≤ K8 * t := by rw [← hδdef]; exact hδ58
  have hδ0 : 0 ≤ δ := by rw [← hδdef]; positivity
  have ht0 : 0 < t := Real.sqrt_pos.mpr hE
  have htt : t * t = ε := Real.mul_self_sqrt hE.le
  have hLL : (Λ * Λ).trace.re = 1 := by rw [trace_sq_one Λ hΛ hΛF]; simp
  have hLLpsd : (Λ * Λ).PosSemidef := sq_psd Λ hΛ
  have hQRz : Q * R = 0 := by rw [hRdef, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self]
  have hRQz : R * Q = 0 := by rw [hRdef, Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self]
  set x := (Q * Λ * Q * Λ).trace.re with hxdef
  set y := (R * Λ * R * Λ).trace.re with hydef
  set η := (Q * (Λ * Λ)).trace.re with hηdef
  have hc1 : (Q * Λ * R * Λ).trace.re = δ := by
    rw [hδ, show Q * Λ * R * Λ = Q * (Λ * R * Λ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show Λ * R * Λ * Q = Λ * (R * Λ * Q) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have hηx : η = x + δ := by
    have e : Q * (Λ * Λ) = Q * Λ * Q * Λ + Q * Λ * R * Λ := by
      rw [hRdef]; noncomm_ring
    rw [hηdef, e, Matrix.trace_add, Complex.add_re, hc1]
  have hRLL : (R * (Λ * Λ)).trace.re = 1 - η := by
    rw [hRdef, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hLL]
  have hηy : 1 - η = y + δ := by
    have e2 : R * (Λ * Λ) = R * Λ * Q * Λ + R * Λ * R * Λ := by rw [hRdef]; noncomm_ring
    rw [← hRLL, e2, Matrix.trace_add, Complex.add_re]; ring
  have hΛRΛ : (Λ * R * Λ).PosSemidef := by
    have := hRpsd.conjTranspose_mul_mul_same Λ; rwa [hΛh] at this
  have hΛQΛ : (Λ * Q * Λ).PosSemidef := by
    have := hQpsd.conjTranspose_mul_mul_same Λ; rwa [hΛh] at this
  have hη0 : 0 ≤ η := trace_mul_psd Q _ hQpsd hLLpsd
  have hy0' : 0 ≤ y := by
    rw [hydef, show R * Λ * R * Λ = R * (Λ * R * Λ) by simp only [Matrix.mul_assoc]]
    exact trace_mul_psd R _ hRpsd hΛRΛ
  -- Lemma 5.14
  have hcR : conjM R = 1 - conjM Q := by
    rw [hRdef]; ext i j; simp [conjM, Matrix.one_apply]
  set P' := Q ⊗ₖ conjM R with hP'def
  have hP'c : 1 - P' = R ⊗ₖ (1 : Matrix d d ℂ) + Q ⊗ₖ conjM Q := by
    have e1 : R ⊗ₖ (1 : Matrix d d ℂ) = 1 - Q ⊗ₖ (1 : Matrix d d ℂ) := by
      rw [hRdef, kron_sub_left, Matrix.one_kronecker_one]
    rw [hP'def, hcR, kron_sub_right, e1]
    abel
  set Pt := tl Λ P with hPt
  have hPt_psd : Pt.PosSemidef := tl_psd Λ hΛ P hP
  set sv := (Pt * (1 - P')).trace.re with hsv
  have hΛAΛ : (Λ * A * Λ).PosSemidef := by
    have := (energyA_psd Λ hΛ P hP).conjTranspose_mul_mul_same Λ; rwa [hΛh] at this
  have h514 : sv ≤ 2 * t + δ := by
    have e : sv = (Pt * (R ⊗ₖ (1 : Matrix d d ℂ))).trace.re + (Pt * (Q ⊗ₖ conjM Q)).trace.re := by
      rw [hsv, hP'c, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have t1 : (Pt * (R ⊗ₖ (1 : Matrix d d ℂ))).trace.re ≤ δ + t := by
      rw [hPt, ← trace_lamB_mul Λ P R,
        show Λ * B * Λ * R = Λ * (B * Λ * R) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      have hle : (Q + (t : ℂ) • R - B).PosSemidef := by
        rw [hBfc, hQ, hRfc, fc_smul, fc_add]
        apply fc_le; intro i
        rcases indGe_cases t (hBh.eigenvalues i) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h]
        · exact hρ1 i
        · linarith
      have h := re_trace_mono B (Q + (t : ℂ) • R) (Λ * R * Λ) hle hΛRΛ
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
        smul_eq_mul, Complex.re_ofReal_mul,
        show Q * (Λ * R * Λ) = Q * Λ * R * Λ by simp only [Matrix.mul_assoc], hc1,
        show R * (Λ * R * Λ) = R * Λ * R * Λ by simp only [Matrix.mul_assoc]] at h
      have e3 : (B * Λ * R * Λ).trace.re = (B * (Λ * R * Λ)).trace.re := by
        simp only [Matrix.mul_assoc]
      rw [e3]
      have hy1 : y ≤ 1 := by linarith
      have : t * y ≤ t := mul_le_of_le_one_right ht0.le hy1
      linarith
    have t2 : (Pt * (Q ⊗ₖ conjM Q)).trace.re ≤ t := by
      have hmono := tr_kron_mono Pt hPt_psd Q 1 (conjM Q) (by rw [← hRdef]; exact hRpsd)
        (conjM_psd Q hQpsd)
      have e1 : (Pt * ((1 : Matrix d d ℂ) ⊗ₖ conjM Q)).trace = (Λ * A * Λ * Q).trace := by
        rw [hPt, trace_lamA_mul Λ hΛh P Q, transpose_herm Q hQh]
      rw [e1] at hmono
      have h1 : 0 ≤ (Λ * A * Λ * (Q * B * Q - (t : ℂ) • Q)).trace.re :=
        trace_mul_psd _ _ hΛAΛ htQ
      have h2 : 0 ≤ (Λ * A * Λ * (R * B * R)).trace.re := trace_mul_psd _ _ hΛAΛ hRBRpsd
      have hEn : (Λ * A * Λ * B).trace.re = ε := rfl
      have h3 : (Λ * A * Λ * B).trace.re =
          (Λ * A * Λ * (Q * B * Q)).trace.re + (Λ * A * Λ * (R * B * R)).trace.re := by
        rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← hBsplit]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul] at h1
      have h5 : t * (Λ * A * Λ * Q).trace.re ≤ t * t := by linarith
      have h4 : (Λ * A * Λ * Q).trace.re ≤ t := le_of_mul_le_mul_left h5 ht0
      linarith
    linarith
  -- Lemma 5.15
  set D := Λ ⊗ₖ conjM Λ with hDdef
  have hDh : Dᴴ = D := kr_herm Λ hΛ
  have hP'psd : P'.PosSemidef := hQpsd.kronecker (conjM_psd R hRpsd)
  have hP'1 : (1 - P').PosSemidef := by
    rw [hP'c]
    exact (hRpsd.kronecker Matrix.PosSemidef.one).add (hQpsd.kronecker (conjM_psd Q hQpsd))
  have hP'h : P'ᴴ = P' := hP'psd.1.eq
  have hP'P' : P' * P' = P' := by
    rw [hP'def, ← Matrix.mul_kronecker_mul, hQQ, ← PM.conjM_mul, hRR]
  have hQLLr : (Q * (Λ * Λ)).trace = (η : ℂ) := by
    have e : (Q * (Λ * Λ)).trace = (Q * (Λ * Λ) * Q).trace := by
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hQQ, Matrix.mul_assoc]
    have hp : (Q * (Λ * Λ) * Q).PosSemidef := by
      have := hLLpsd.conjTranspose_mul_mul_same Q; rwa [hQh] at this
    have h2 := Complex.nonneg_iff.mp hp.trace_nonneg
    apply Complex.ext
    · simp [hηdef]
    · rw [e, ← h2.2]; simp
  have hRLLr : (R * (Λ * Λ)).trace = ((1 - η : ℝ) : ℂ) := by
    have e : (R * (Λ * Λ)).trace = (R * (Λ * Λ) * R).trace := by
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hRR, Matrix.mul_assoc]
    have hp : (R * (Λ * Λ) * R).PosSemidef := by
      have := hLLpsd.conjTranspose_mul_mul_same R; rwa [hRh] at this
    have h2 := Complex.nonneg_iff.mp hp.trace_nonneg
    apply Complex.ext
    · rw [hRLL]; simp
    · rw [e, ← h2.2]; simp
  have hTr : (D * P' * D).trace.re = η * (1 - η) := by
    rw [Matrix.trace_mul_cycle, hDdef, ← Matrix.mul_kronecker_mul, hP'def, trace_kron_mul,
      Matrix.trace_mul_comm (Λ * Λ) Q, hQLLr, ← PM.conjM_mul, ← PM.conjM_mul, PM.trace_conjM,
      Matrix.trace_mul_comm (Λ * Λ) R, hRLLr]
    simp [Complex.conj_ofReal]
  have hDP'D : (D * P' * D).PosSemidef := by
    have := hP'psd.conjTranspose_mul_mul_same D; rwa [hDh] at this
  have hPtP' : (Pt * P').trace.re ≤ η * (1 - η) := by
    have h := trace_mul_le (D * P' * D) P hDP'D hPI
    have e : (Pt * P').trace = (D * P' * D * P).trace := by
      rw [hPt, tl, ← hDdef, show D * P * D * P' = D * (P * D * P') by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show P * D * P' * D = P * (D * P' * D) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    rw [e]; linarith
  have hPtr : Pt.trace.re = 1 / 4 := by rw [hPt, tl_trace, hm]
  have hPtP'2 : (Pt * P').trace.re = 1 / 4 - sv := by
    rw [hsv, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, hPtr]; ring
  have h515 : (η - 1 / 2) ^ 2 ≤ sv := by
    have e : (η - 1 / 2) ^ 2 = 1 / 4 - η * (1 - η) := by ring
    linarith
  have hs16 : sv ≤ 1 / 16 := by linarith
  have hδ16 : δ ≤ 1 / 16 := by linarith
  have hsv0 : 0 ≤ sv := by rw [hsv]; exact trace_mul_psd _ _ hPt_psd hP'1
  have hηa : |η - 1 / 2| ≤ Real.sqrt sv := Real.abs_le_sqrt h515
  have hsq16 : Real.sqrt sv ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hs16
  have hx0 : 0 < x := by have := (abs_le.mp (hηa.trans hsq16)).1; linarith
  have hy0 : 0 < y := by have := (abs_le.mp (hηa.trans hsq16)).2; linarith
  -- Fact 5.7 for `U` and `Λ`
  have hP'eq : projMat (cutSpace (specSubspaceGe B t)) = P' := by
    rw [PM.projMat_cut, projMat_orth, hQfc]
  have hxU : x = (projMat (specSubspaceGe B t) * Λ * projMat (specSubspaceGe B t) * Λ).trace.re := by
    rw [hQfc]
  have hyU : y = (projMat (specSubspaceGe B t)ᗮ * Λ * projMat (specSubspaceGe B t)ᗮ * Λ).trace.re := by
    rw [projMat_orth, hQfc]
  have h57 := fact57 (specSubspaceGe B t) Λ hΛ x y hxU hyU hx0 hy0
  dsimp only at h57
  rw [hP'eq, projMat_orth, hQfc, ← hRdef] at h57
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h57
  set Λ'' := ((1 / Real.sqrt (2 * x) : ℝ) : ℂ) • (Q * Λ * Q) +
    ((1 / Real.sqrt (2 * y) : ℝ) : ℂ) • (R * Λ * R) with hΛ''def
  refine ⟨P', Λ'', f1, f2, f3, f4, f5, f6, ?_, ?_⟩
  · -- Lemma 5.16
    have hΛ''h : Λ''ᴴ = Λ'' := f3.1.eq
    have hf2 : (Λ'' * Λ'').trace.re = 1 := by
      have := frob_sq_re Λ''; rw [hΛ''h, f4] at this; linarith
    have hcross : (Λ'' * Λ).trace.re = (Λ * Λ'').trace.re := by rw [Matrix.trace_mul_comm]
    have e : frobNorm (Λ - Λ'') ^ 2 = 2 - Real.sqrt (2 * x) - Real.sqrt (2 * y) := by
      rw [frob_sq_re, Matrix.conjTranspose_sub, hΛh, hΛ''h, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
        Complex.sub_re, Complex.sub_re, hLL, hf2, hcross, f7]
      ring
    rw [e]
    have k1 := one_sub_sqrt_le (2 * x) (by linarith)
    have k2 := one_sub_sqrt_le (2 * y) (by linarith)
    have a1 : |1 - 2 * x| ≤ 2 * |η - 1 / 2| + 2 * δ := by
      apply abs_le.mpr; constructor
      · linarith [le_abs_self (η - 1 / 2), neg_abs_le (η - 1 / 2)]
      · linarith [le_abs_self (η - 1 / 2), neg_abs_le (η - 1 / 2)]
    have a2 : |1 - 2 * y| ≤ 2 * |η - 1 / 2| + 2 * δ := by
      apply abs_le.mpr; constructor
      · linarith [le_abs_self (η - 1 / 2), neg_abs_le (η - 1 / 2)]
      · linarith [le_abs_self (η - 1 / 2), neg_abs_le (η - 1 / 2)]
    have hsvt : Real.sqrt sv ≤ Real.sqrt ((2 + K8) * t) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · -- Lemmas 5.17 and 5.18
    set f := frobNorm (Q * Λ * R) with hfdef
    have hf0 : 0 ≤ f := frob_nonneg _
    have hff : f ^ 2 = δ := hδdef
    have hfK : f ≤ Real.sqrt (K8 * t) := by
      have := Real.abs_le_sqrt (show f ^ 2 ≤ K8 * t by rw [hff]; exact hδK)
      rwa [abs_of_nonneg hf0] at this
    set T := P' * D * D * P' with hTdef
    have hsplitT : D * (P - P') * D = (Pt - T) + (T - D * P' * D) := by
      rw [hPt, Matrix.mul_sub, Matrix.sub_mul]; abel
    unfold lamNorm
    rw [← hDdef, hsplitT]
    have htri := traceNorm_add_le (Pt - T) (T - D * P' * D)
    -- Lemma 5.18
    have hB18 : traceNorm (T - D * P' * D) ≤ 8 * f := by
      have cb := comm_bound D P' hDh hP'h hP'P'
      have hD1 : frobNorm D = 1 := by rw [hDdef, frob_kron, frob_conjM, hΛF, one_mul]
      have hDP' : frobNorm (D * P') ≤ 1 := by
        have := frob_mul_contr D P' (by rw [hP'h]; exact isContr_of_psd hP'psd hP'1)
        linarith
      have hc1 : frobNorm (Λ * Q - Q * Λ) ≤ 2 * f := by
        have e : Λ * Q - Q * Λ = R * Λ * Q - Q * Λ * R := by rw [hRdef]; noncomm_ring
        have e2 : frobNorm (R * Λ * Q) = f := by
          rw [hfdef, ← frob_conjTranspose (Q * Λ * R), Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, hRh, hΛh, hQh, Matrix.mul_assoc]
        rw [e]
        have := frob_add_le' (R * Λ * Q) (-(Q * Λ * R))
        rw [← sub_eq_add_neg, frob_neg] at this
        linarith
      have hc2 : frobNorm (conjM Λ * conjM R - conjM R * conjM Λ) ≤ 2 * f := by
        have e : conjM Λ * conjM R - conjM R * conjM Λ = conjM (Q * Λ * R - R * Λ * Q) := by
          rw [conj_comm Λ R]
          have : Λ * R - R * Λ = Q * Λ * R - R * Λ * Q := by rw [hRdef]; noncomm_ring
          rw [this]
        have e2 : frobNorm (R * Λ * Q) = f := by
          rw [hfdef, ← frob_conjTranspose (Q * Λ * R), Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, hRh, hΛh, hQh, Matrix.mul_assoc]
        rw [e, frob_conjM]
        have := frob_add_le' (Q * Λ * R) (-(R * Λ * Q))
        rw [← sub_eq_add_neg, frob_neg] at this
        linarith
      have hRc : IsContr R := isContr_of_psd hRpsd (by rw [hRdef, sub_sub_cancel]; exact hQpsd)
      have hc3 : frobNorm (conjM Λ * conjM R) ≤ 1 := by
        rw [← PM.conjM_mul, frob_conjM]
        have := frob_mul_contr Λ R (by rw [hRh]; exact hRc)
        linarith
      have hc4 : frobNorm (Q * Λ) ≤ 1 := by
        have := frob_contr_mul Q Λ (isContr_of_psd hQpsd (by rw [← hRdef]; exact hRpsd))
        linarith
      have hcomm : frobNorm (D * P' - P' * D) ≤ 4 * f := by
        have e : D * P' - P' * D = (Λ * Q - Q * Λ) ⊗ₖ (conjM Λ * conjM R) +
            (Q * Λ) ⊗ₖ (conjM Λ * conjM R - conjM R * conjM Λ) := by
          rw [hDdef, hP'def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            kron_sub_left, kron_sub_right]
          abel
        rw [e]
        have h1 := frob_add_le' ((Λ * Q - Q * Λ) ⊗ₖ (conjM Λ * conjM R))
          ((Q * Λ) ⊗ₖ (conjM Λ * conjM R - conjM R * conjM Λ))
        rw [frob_kron, frob_kron] at h1
        have p1 := mul_le_mul hc1 hc3 (frob_nonneg _) (by linarith)
        have p2 := mul_le_mul hc4 hc2 (frob_nonneg _) zero_le_one
        linarith
      have p3 := mul_le_mul hDP' hcomm (frob_nonneg _) zero_le_one
      linarith
    -- Lemma 5.17
    have hB17 : traceNorm (Pt - T) ≤ 2 * sv + Real.sqrt sv := by
      set F := rt hP * D with hFdef
      have hFF : Fᴴ * F = Pt := by
        rw [hFdef, Matrix.conjTranspose_mul, hDh, rt_herm hP,
          show D * rt hP * (rt hP * D) = D * (rt hP * rt hP) * D by simp only [Matrix.mul_assoc],
          rt_sq hP, hPt]
      have hT : (T - P' * (Fᴴ * F) * P').PosSemidef := by
        have hq := hPI.conjTranspose_mul_mul_same (D * P')
        have e : (D * P')ᴴ * (1 - P) * (D * P') = T - P' * (Fᴴ * F) * P' := by
          rw [hFF, hPt, hTdef, Matrix.conjTranspose_mul, hDh, hP'h]; noncomm_ring
        rwa [e] at hq
      have bb := block_bound F P' T hP'h hP'P' hT
      rw [hFF] at bb
      have hTt : T.trace.re = η * (1 - η) := by
        rw [hTdef, show P' * D * D * P' = P' * (D * D * P') by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hP'P', ← hTr,
          ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.trace_mul_comm (P' * D) D,
          ← Matrix.mul_assoc]
      have hPPP : (P' * Pt * P').trace.re = 1 / 4 - sv := by
        have e : (P' * Pt * P').trace = (Pt * P').trace := by
          rw [Matrix.trace_mul_cycle, hP'P', Matrix.trace_mul_comm P' Pt]
        rw [e]; exact hPtP'2
      have hQQ' : (1 - P') * (1 - P') = 1 - P' := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hP'P']; abel
      have hQPQ : ((1 - P') * Pt * (1 - P')).trace.re = sv := by
        have e : ((1 - P') * Pt * (1 - P')).trace = (Pt * (1 - P')).trace := by
          rw [Matrix.trace_mul_cycle, hQQ', Matrix.trace_mul_comm (1 - P') Pt]
        rw [e]
      have hF1 : frobNorm (F * P') ^ 2 = 1 / 4 - sv := by
        rw [frob_sq_re, Matrix.conjTranspose_mul, hP'h,
          show F * P' * (P' * Fᴴ) = F * (P' * P') * Fᴴ by simp only [Matrix.mul_assoc], hP'P',
          Matrix.trace_mul_cycle, hFF, ← hPtP'2, Matrix.trace_mul_comm]
      have hF2 : frobNorm (F * (1 - P')) ^ 2 = sv := by
        have h1h : (1 - P')ᴴ = 1 - P' := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP'h]
        rw [frob_sq_re, Matrix.conjTranspose_mul, h1h,
          show F * (1 - P') * ((1 - P') * Fᴴ) = F * ((1 - P') * (1 - P')) * Fᴴ by
            simp only [Matrix.mul_assoc], hQQ', Matrix.trace_mul_cycle, hFF, hsv,
          Matrix.trace_mul_comm]
      have hT0 := Matrix.trace_sub T (P' * Pt * P')
      have hTre : (T - P' * Pt * P').trace.re = η * (1 - η) - (1 / 4 - sv) := by
        rw [hT0, Complex.sub_re, hTt, hPPP]
      rw [hTre, hQPQ] at bb
      have ha : frobNorm (F * P') ≤ 1 / 2 := by
        have h := Real.abs_le_sqrt (show frobNorm (F * P') ^ 2 ≤ 1 / 4 by linarith)
        rw [abs_of_nonneg (frob_nonneg _), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)] at h
        exact h
      have hb : frobNorm (F * (1 - P')) ≤ Real.sqrt sv := by
        have := Real.abs_le_sqrt (show frobNorm (F * (1 - P')) ^ 2 ≤ sv by rw [hF2])
        rwa [abs_of_nonneg (frob_nonneg _)] at this
      have hab := mul_le_mul ha hb (frob_nonneg _) (by norm_num)
      have hq : η * (1 - η) ≤ 1 / 4 := by
        have e : η * (1 - η) = 1 / 4 - (η - 1 / 2) ^ 2 := by ring
        have := sq_nonneg (η - 1 / 2)
        linarith
      linarith
    have hsvt2 : sv ≤ (2 + K8) * t := by linarith
    have hsvt : Real.sqrt sv ≤ Real.sqrt ((2 + K8) * t) := Real.sqrt_le_sqrt hsvt2
    linarith

end Main56


section Final56
variable {d : Type} [Fintype d] [DecidableEq d]

lemma energy_nonneg' (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (P : Matrix (d × d) (d × d) ℂ)
    (hP : P.PosSemidef) : 0 ≤ energy Λ P := by
  have hΛAΛ : (Λ * energyA Λ P * Λ).PosSemidef := by
    have := (energyA_psd Λ hΛ P hP).conjTranspose_mul_mul_same Λ; rwa [hΛ.1.eq] at this
  exact trace_mul_psd _ _ hΛAΛ (energyB_psd Λ hΛ P hP)

lemma lam_le_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (X : Matrix (d × d) (d × d) ℂ) (hX : X.PosSemidef) (hXI : (1 - X).PosSemidef) :
    traceNorm ((Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)) ≤ 1 := by
  have hDh := kr_herm Λ hΛ
  have hp : ((Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)).PosSemidef := by
    have := hX.conjTranspose_mul_mul_same (Λ ⊗ₖ conjM Λ); rwa [hDh] at this
  rw [traceNorm_psd _ hp, Matrix.trace_mul_cycle]
  have hDD : ((Λ ⊗ₖ conjM Λ) * (Λ ⊗ₖ conjM Λ)).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self (Λ ⊗ₖ conjM Λ); rwa [hDh] at this
  have := trace_mul_le _ X hDD hXI
  rw [D_sq_trace Λ hΛ hΛF] at this
  exact this

lemma trivial_pair (hcard : 2 ≤ Fintype.card d) :
    ∃ (P' : Matrix (d × d) (d × d) ℂ) (Λ' : Matrix d d ℂ),
      P'.PosSemidef ∧ (1 - P').PosSemidef ∧ Λ'.PosSemidef ∧ frobNorm Λ' = 1 ∧
      energy Λ' P' = 0 ∧ mass Λ' P' = 1 / 4 := by
  obtain ⟨i0, i1, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  set U : Submodule ℂ (EuclideanSpace ℂ d) := ℂ ∙ EuclideanSpace.single i0 (1 : ℂ) with hU
  have hdiag : ∀ (W : Submodule ℂ (EuclideanSpace ℂ d)) (j : d),
      EuclideanSpace.single j (1 : ℂ) ∈ W → projMat W j j = 1 := by
    intro W j hj
    unfold projMat
    rw [Submodule.starProjection_eq_self_iff.mpr hj]
    simp
  have htr : ∀ (W : Submodule ℂ (EuclideanSpace ℂ d)) (j : d),
      EuclideanSpace.single j (1 : ℂ) ∈ W → 1 ≤ (projMat W * 1 * projMat W * 1).trace.re := by
    intro W j hj
    rw [Matrix.mul_one, Matrix.mul_one, PM.projMat_idem W]
    have hpsd := PM.projMat_psd W
    rw [Matrix.trace, Complex.re_sum]
    have h0 : ∀ k, 0 ≤ ((projMat W).diag k).re := fun k =>
      (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := k))).1
    calc (1 : ℝ) = ((projMat W).diag j).re := by simp [Matrix.diag, hdiag W j hj]
      _ ≤ ∑ k, ((projMat W).diag k).re :=
        Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)
  have h0mem : EuclideanSpace.single i0 (1 : ℂ) ∈ U := Submodule.mem_span_singleton_self _
  have h1mem : EuclideanSpace.single i1 (1 : ℂ) ∈ Uᗮ := by
    rw [hU, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left, hne]
  have hx := htr U i0 h0mem
  have hy := htr Uᗮ i1 h1mem
  have h57 := fact57 U 1 Matrix.PosSemidef.one _ _ rfl rfl (by linarith) (by linarith)
  dsimp only at h57
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := h57
  exact ⟨_, _, f1, f2, f3, f4, f5, f6⟩

end Final56

end QuantumCycleColoring.FourColor.L56

open QuantumCycleColoring.FourColor.L56 in
set_option maxHeartbeats 1000000 in
/-- Theorem 5.6 (stability of the `Λ`-energy). -/
theorem solution : ∃ K : ℝ, 0 < K ∧
    ∀ (d : Type) [Fintype d] [DecidableEq d], 2 ≤ Fintype.card d →
      ∀ (P : Matrix (d × d) (d × d) ℂ), P.PosSemidef → (1 - P).PosSemidef →
      ∀ (Λ : Matrix d d ℂ), Λ.PosSemidef → frobNorm Λ = 1 → mass Λ P = 1 / 4 →
      ∃ (P' : Matrix (d × d) (d × d) ℂ) (Λ' : Matrix d d ℂ),
        P'.PosSemidef ∧ (1 - P').PosSemidef ∧ Λ'.PosSemidef ∧ frobNorm Λ' = 1 ∧
        energy Λ' P' = 0 ∧ mass Λ' P' = 1 / 4 ∧
        frobNorm (Λ - Λ') ^ 2 ≤ K * energy Λ P ^ ((1 : ℝ) / 4) ∧
        lamNorm Λ (P - P') ≤ K * energy Λ P ^ ((1 : ℝ) / 4) := by
  obtain ⟨K8, hK8, h58⟩ := QuantumCycleColoring.FourColor.lemma_5_8
  set c := Real.sqrt (2 + K8) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c * c = 2 + K8 := Real.mul_self_sqrt (by linarith)
  have hk0 : 0 ≤ Real.sqrt K8 := Real.sqrt_nonneg _
  set K := (4 * c + 4 * K8) + (2 * (2 + K8) + c + 8 * Real.sqrt K8) + 16 * c with hKdef
  have hK1 : 4 * c + 4 * K8 ≤ K := by rw [hKdef]; nlinarith
  have hK2 : 2 * (2 + K8) + c + 8 * Real.sqrt K8 ≤ K := by rw [hKdef]; nlinarith
  have hK3 : 16 * c ≤ K := by rw [hKdef]; nlinarith
  refine ⟨K, by linarith, ?_⟩
  intro d _ _ hcard P hP hPI Λ hΛ hΛF hm
  have hε0 : 0 ≤ energy Λ P := energy_nonneg' Λ hΛ P hP
  set ε := energy Λ P with hεdef
  set u := ε ^ ((1 : ℝ) / 4) with hudef
  have hu0 : 0 ≤ u := Real.rpow_nonneg hε0 _
  have hu2 : u ^ 2 = Real.sqrt ε := by
    rw [hudef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε0]; norm_num
  have hKu : 0 ≤ K * u := mul_nonneg (by linarith) hu0
  rcases eq_or_lt_of_le hε0 with h0 | hpos
  · -- zero energy: keep the pair
    refine ⟨P, Λ, hP, hPI, hΛ, hΛF, h0.symm, hm, ?_, ?_⟩
    · rw [sub_self]
      have : frobNorm (0 : Matrix d d ℂ) = 0 := by simp [frobNorm]
      rw [this]; simpa using hKu
    · unfold lamNorm
      rw [sub_self, Matrix.mul_zero, Matrix.zero_mul, traceNorm_psd _ Matrix.PosSemidef.zero]
      simpa using hKu
  · by_cases hsm : (2 + K8) * Real.sqrt ε ≤ 1 / 16
    · -- small energy: the construction of §5.2
      obtain ⟨P', Λ', g1, g2, g3, g4, g5, g6, g7, g8⟩ := main56 K8 hK8
        (fun P hP hPI Λ hΛ hΛF hm hE => h58 d hcard P hP hPI Λ hΛ hΛF hm hE)
        P hP hPI Λ hΛ hΛF hm hpos hsm
      refine ⟨P', Λ', g1, g2, g3, g4, g5, g6, ?_, ?_⟩
      · have e1 : Real.sqrt ((2 + K8) * Real.sqrt ε) = c * u := by
          rw [← hu2, Real.sqrt_mul (by linarith), Real.sqrt_sq hu0]
        have hu1 : u ≤ 1 := by
          have : u ^ 2 ≤ 1 := by
            rw [hu2]; nlinarith [Real.sqrt_nonneg ε]
          nlinarith
        rw [e1, ← hu2] at g7
        have : K8 * u ^ 2 ≤ K8 * u := by
          apply mul_le_mul_of_nonneg_left _ hK8.le; nlinarith
        have h2 : (4 * c + 4 * K8) * u ≤ K * u := mul_le_mul_of_nonneg_right hK1 hu0
        nlinarith
      · have e1 : Real.sqrt ((2 + K8) * Real.sqrt ε) = c * u := by
          rw [← hu2, Real.sqrt_mul (by linarith), Real.sqrt_sq hu0]
        have e2 : Real.sqrt (K8 * Real.sqrt ε) = Real.sqrt K8 * u := by
          rw [← hu2, Real.sqrt_mul hK8.le, Real.sqrt_sq hu0]
        have hu1 : u ≤ 1 := by
          have : u ^ 2 ≤ 1 := by
            rw [hu2]; nlinarith [Real.sqrt_nonneg ε]
          nlinarith
        rw [e1, e2, ← hu2] at g8
        have : (2 + K8) * u ^ 2 ≤ (2 + K8) * u := by
          apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
        have h2 : (2 * (2 + K8) + c + 8 * Real.sqrt K8) * u ≤ K * u :=
          mul_le_mul_of_nonneg_right hK2 hu0
        nlinarith
    · -- large energy: any admissible pair
      push_neg at hsm
      obtain ⟨P', Λ', g1, g2, g3, g4, g5, g6⟩ := trivial_pair hcard
      have h4c : 1 < 4 * c * u := by
        have h1 : 1 < (4 * c * u) ^ 2 := by
          have : (4 * c * u) ^ 2 = 16 * ((c * c) * u ^ 2) := by ring
          rw [this, hcc, hu2]; linarith
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hc0) hu0]
      have hKu4 : 4 < K * u := by
        have : 16 * c * u ≤ K * u := mul_le_mul_of_nonneg_right hK3 hu0
        linarith
      refine ⟨P', Λ', g1, g2, g3, g4, g5, g6, ?_, ?_⟩
      · have h1 := frob_add_le' Λ (-Λ')
        rw [← sub_eq_add_neg, frob_neg, hΛF, g4] at h1
        have h2 := frob_nonneg (Λ - Λ')
        nlinarith
      · unfold lamNorm
        rw [Matrix.mul_sub, Matrix.sub_mul]
        have h1 := traceNorm_sub_le ((Λ ⊗ₖ conjM Λ) * P * (Λ ⊗ₖ conjM Λ))
          ((Λ ⊗ₖ conjM Λ) * P' * (Λ ⊗ₖ conjM Λ))
        have h2 := lam_le_one Λ hΛ hΛF P hP hPI
        have h3 := lam_le_one Λ hΛ hΛF P' g1 g2
        linarith
