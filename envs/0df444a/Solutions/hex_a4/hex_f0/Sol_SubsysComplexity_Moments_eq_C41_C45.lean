-- Prove2me | solution 1 for SubsysComplexity.Moments.eq_C41_C45
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:38:31.089378+00:00
-- url     : https://prove2.me/submissions/e8e8602e-6cb4-4d9a-892e-124e41d64181

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
import Definitions.hex_24.hex_77.Def_SubsysComplexity_Moments_Designs

noncomputable section

open SubsysComplexity.Moments
open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped Matrix ComplexOrder Kronecker

namespace A8SC

/-! ### Tensor powers -/

section TensorPow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tensorPow_mul (k : ℕ) (X Y : Matrix ι ι ℂ) :
    tensorPow k (X * Y) = tensorPow k X * tensorPow k Y := by
  ext i j
  simp only [tensorPow, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma trace_tensorPow (k : ℕ) (X : Matrix ι ι ℂ) : (tensorPow k X).trace = X.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag, tensorPow]
  rw [show (∑ a, X a a) ^ k = ∏ _t : Fin k, ∑ a, X a a by simp [Finset.prod_const],
    Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tensorPow_conjTranspose (k : ℕ) (X : Matrix ι ι ℂ) :
    tensorPow k Xᴴ = (tensorPow k X)ᴴ := by
  ext i j
  simp only [tensorPow, conjTranspose_apply, Complex.star_def, map_prod]

lemma tensorPow_posSemidef (k : ℕ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (tensorPow k X).PosSemidef := by
  have key : ∀ s : Finset (Fin k),
      (Matrix.of fun i j : Fin k → ι => ∏ t ∈ s, X (i t) (j t)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (Matrix.of fun i j : Fin k → ι => ∏ t ∈ (∅ : Finset (Fin k)), X (i t) (j t)) =
          (Matrix.of fun (_ : Fin k → ι) (_ : Unit) => (1 : ℂ)) *
            (Matrix.of fun (_ : Fin k → ι) (_ : Unit) => (1 : ℂ))ᴴ := by
        ext i j
        simp [Matrix.mul_apply]
      rw [e]
      exact posSemidef_self_mul_conjTranspose _
    | insert t s ht ih =>
      have e : (Matrix.of fun i j : Fin k → ι => ∏ t' ∈ insert t s, X (i t') (j t')) =
          (X.submatrix (fun i : Fin k → ι => i t) (fun i => i t)) ⊙
            (Matrix.of fun i j : Fin k → ι => ∏ t' ∈ s, X (i t') (j t')) := by
        ext i j
        simp [Finset.prod_insert ht, hadamard]
      rw [e]
      exact (hX.submatrix _).hadamard ih
  have h := key Finset.univ
  convert h using 1
  ext i j
  rfl

end TensorPow

/-! ### Positivity facts -/

lemma trace_mul_re_nonneg {α : Type} [Fintype α] [DecidableEq α] {Y M : Matrix α α ℂ}
    (hY : Y.PosSemidef) (hM : M.PosSemidef) : 0 ≤ (Y * M).trace.re := by
  have hH := hY.hadamard hM.transpose
  have h := hH.dotProduct_mulVec_nonneg (fun _ => 1)
  have e : star (fun _ : α => (1 : ℂ)) ⬝ᵥ ((Y ⊙ Mᵀ) *ᵥ (fun _ => 1)) = (Y * M).trace := by
    simp [dotProduct, mulVec, hadamard, Matrix.trace, Matrix.mul_apply, transpose_apply]
  rw [e] at h
  exact (Complex.nonneg_iff.mp h).1

lemma cp_apply {α : Type} [Fintype α] {Φ : Matrix α α ℂ → Matrix α α ℂ}
    (hΦ : IsCompletelyPositive Φ) {X : Matrix α α ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have h := hΦ 1 (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)
  have e : ampliate 1 Φ (X.submatrix Prod.snd Prod.snd) = (Φ X).submatrix Prod.snd Prod.snd := by
    ext p q
    rfl
  rw [e] at h
  have h2 := h.submatrix (fun a : α => ((0 : Fin 1), a))
  simpa [submatrix_submatrix] using h2

lemma pureProj_posSemidef {ι : Type} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureProj ψ).PosSemidef := by
  have e : pureProj ψ = (Matrix.of fun (i : ι) (_ : Unit) => ψ i) *
      (Matrix.of fun (i : ι) (_ : Unit) => ψ i)ᴴ := by
    ext i j
    simp [pureProj, Matrix.mul_apply]
  rw [e]
  exact posSemidef_self_mul_conjTranspose _

lemma pureProj_conjTranspose {ι : Type} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureProj ψ)ᴴ = pureProj ψ := by
  ext i j
  simp [pureProj, conjTranspose_apply, mul_comm]

/-! ### The overlap as a trace against `M` -/

section Overlap

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

lemma overlap_eq (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (ψ : EuclideanSpace ℂ (ιA × ιB))
    (σ : Matrix ιA ιA ℂ) :
    overlap (reducedState U ψ) σ =
      ((U * pureProj ψ * Uᴴ) * (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace.re := by
  unfold overlap reducedState
  congr 1
  generalize U * pureProj ψ * Uᴴ = X
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceB, kroneckerMap_apply, one_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a' _
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro h
    exact absurd (Finset.mem_univ b) h

lemma trace_im_zero (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (ψ : EuclideanSpace ℂ (ιA × ιB))
    (σ : Matrix ιA ιA ℂ) (hσ : σ.IsHermitian) :
    ((U * pureProj ψ * Uᴴ) * (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace.im = 0 := by
  have hX : (U * pureProj ψ * Uᴴ)ᴴ = U * pureProj ψ * Uᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, pureProj_conjTranspose,
      Matrix.mul_assoc]
  have hS : (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ = σ ⊗ₖ (1 : Matrix ιB ιB ℂ) := by
    rw [conjTranspose_kronecker, hσ.eq, conjTranspose_one]
  have h : star (((U * pureProj ψ * Uᴴ) * (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace) =
      ((U * pureProj ψ * Uᴴ) * (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hX, hS, trace_mul_comm]
  have h2 := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at h2
  linarith

lemma overlap_pow (k : ℕ) (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (ψ : EuclideanSpace ℂ (ιA × ιB))
    (σ : Matrix ιA ιA ℂ) (hσ : σ.IsHermitian) :
    overlap (reducedState U ψ) σ ^ k =
      (tensorPow k U * tensorPow k (pureProj ψ) * tensorPow k Uᴴ *
        tensorPow k (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace.re := by
  rw [overlap_eq]
  have hz := trace_im_zero U ψ σ hσ
  set z := ((U * pureProj ψ * Uᴴ) * (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace with hzdef
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
  have e1 : z.re ^ k = (z ^ k).re := by
    conv_rhs => rw [hzr]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [e1, hzdef, ← trace_tensorPow, tensorPow_mul, tensorPow_mul, tensorPow_mul]

end Overlap

/-! ### Exchanging the integral with the trace -/

section Integral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma trace_mul_eq {α : Type} [Fintype α] (A M : Matrix α α ℂ) :
    (A * M).trace = ∑ x, ∑ y, A x y * M y x := by
  simp [Matrix.trace, Matrix.mul_apply]

lemma cont_tensorPow (k : ℕ) :
    Continuous fun U : Matrix.unitaryGroup ι ℂ => tensorPow k (U : Matrix ι ι ℂ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_finsetProd
  intro t _
  exact (continuous_apply (j t)).comp ((continuous_apply (i t)).comp continuous_subtype_val)

lemma cont_tensorPow_adj (k : ℕ) :
    Continuous fun U : Matrix.unitaryGroup ι ℂ => tensorPow k ((U : Matrix ι ι ℂ)ᴴ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_finsetProd
  intro t _
  exact continuous_star.comp
    ((continuous_apply (i t)).comp ((continuous_apply (j t)).comp continuous_subtype_val))

lemma cont_entry (k : ℕ) (P : Matrix (Fin k → ι) (Fin k → ι) ℂ) (x y : Fin k → ι) :
    Continuous fun U : Matrix.unitaryGroup ι ℂ =>
      (tensorPow k (U : Matrix ι ι ℂ) * P * tensorPow k ((U : Matrix ι ι ℂ)ᴴ)) x y := by
  have h : Continuous fun U : Matrix.unitaryGroup ι ℂ =>
      tensorPow k (U : Matrix ι ι ℂ) * P * tensorPow k ((U : Matrix ι ι ℂ)ᴴ) :=
    ((cont_tensorPow k).matrix_mul continuous_const).matrix_mul (cont_tensorPow_adj k)
  exact (continuous_apply y).comp ((continuous_apply x).comp h)

lemma integrable_of_cont {E : Type} [NormedAddCommGroup E] (μ : Measure (Matrix.unitaryGroup ι ℂ))
    [IsFiniteMeasure μ] {f : Matrix.unitaryGroup ι ℂ → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

lemma integral_eq (k : ℕ) (μ : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure μ]
    (P M : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    ∫ U, (tensorPow k (U : Matrix ι ι ℂ) * P * tensorPow k ((U : Matrix ι ι ℂ)ᴴ) * M).trace.re ∂μ =
      (kfoldChannel k μ P * M).trace.re := by
  simp_rw [trace_mul_eq, Complex.re_sum]
  rw [integral_finsetSum _ (fun x _ => ?_)]
  · apply Finset.sum_congr rfl
    intro x _
    rw [integral_finsetSum _ (fun y _ => ?_)]
    · apply Finset.sum_congr rfl
      intro y _
      have hi : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
          (tensorPow k (U : Matrix ι ι ℂ) * P * tensorPow k ((U : Matrix ι ι ℂ)ᴴ)) x y * M y x) μ :=
        integrable_of_cont μ ((cont_entry k P x y).mul continuous_const)
      have h1 := integral_re hi
      simp only [RCLike.re_to_complex] at h1
      rw [h1, integral_mul_const]
      rfl
    · exact integrable_of_cont μ
        (Complex.continuous_re.comp ((cont_entry k P x y).mul continuous_const))
  · exact integrable_of_cont μ (continuous_finsetSum _ fun y _ =>
      Complex.continuous_re.comp ((cont_entry k P x y).mul continuous_const))

end Integral

end A8SC

open A8SC in
/-- **Eqs. (C.41)–(C.45)** (arXiv:2510.18832v2, p. 44): design versus Haar moments. Let `ν` be a
relative-error `ε`-approximate unitary `k`-design on `U(D)`, `D = D_A D_B`, `|ψ⟩` a fixed unit
vector on `A ⊗ B`, `σ` a fixed state on `A`, `ρ = tr_B(U|ψ⟩⟨ψ|U†)` and
`M = (σ ⊗ I_B)^{⊗k}`. Then
`E_ν[(tr ρσ)^k] − E_{µ_H}[(tr ρσ)^k] = tr((Φ^{(k)}_ν − Φ^{(k)}_{µ_H})(|ψ⟩⟨ψ|^{⊗k}) M)` (C.41) and
`E_ν[(tr ρσ)^k] − E_{µ_H}[(tr ρσ)^k] ≤ ε E_{µ_H}[(tr ρσ)^k]` (C.45). -/
theorem solution {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ε : ℝ) (ν : Measure (Matrix.unitaryGroup (ιA × ιB) ℂ)) [IsProbabilityMeasure ν]
    (hν : IsRelErrDesign k ε ν)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    let Eν := ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂ν
    let EH := ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k
      ∂(haarU (ιA × ιB))
    let M := tensorPow k (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))
    let P := tensorPow k (pureProj ψ)
    Eν - EH = ((kfoldChannel k ν P - kfoldChannel k (haarU (ιA × ιB)) P) * M).trace.re ∧
      Eν - EH ≤ ε * EH := by
  intro Eν EH M P
  have hσH : σ.IsHermitian := hσ.1.1
  have hpt : ∀ U : Matrix.unitaryGroup (ιA × ιB) ℂ,
      overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k =
        (tensorPow k (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) * P *
          tensorPow k ((U : Matrix (ιA × ιB) (ιA × ιB) ℂ)ᴴ) * M).trace.re :=
    fun U => overlap_pow k _ ψ σ hσH
  have hEν : Eν = (kfoldChannel k ν P * M).trace.re := by
    show ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂ν = _
    simp_rw [hpt]
    exact integral_eq k ν P M
  have hEH : EH = (kfoldChannel k (haarU (ιA × ιB)) P * M).trace.re := by
    show ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k
      ∂(haarU (ιA × ιB)) = _
    simp_rw [hpt]
    exact integral_eq k (haarU (ιA × ιB)) P M
  refine ⟨?_, ?_⟩
  · rw [hEν, hEH, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  · rw [hEν, hEH]
    have hP : P.PosSemidef := tensorPow_posSemidef k (pureProj_posSemidef ψ)
    have hM : M.PosSemidef := tensorPow_posSemidef k (hσ.1.kronecker PosSemidef.one)
    have hY : (((1 + ε : ℝ) : ℂ) • kfoldChannel k (haarU (ιA × ιB)) P -
        kfoldChannel k ν P).PosSemidef := cp_apply hν.2 hP
    have h := trace_mul_re_nonneg hY hM
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul] at h
    linarith
