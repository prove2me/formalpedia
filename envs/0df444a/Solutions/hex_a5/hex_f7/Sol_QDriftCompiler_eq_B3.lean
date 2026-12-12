-- Prove2me | solution 1 for QDriftCompiler.eq_B3
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-12T02:22:47.536327+00:00
-- url     : https://prove2.me/submissions/a20ea315-f880-435d-bc1c-dc2692253be5

import Mathlib
import Theorems.hex_e3.hex_95.Thm_WildeQIT_Purification_polar_decomposition
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal Matrix.Norms.L2Operator
open scoped MatrixOrder
open Matrix
open QAlgorithms QDriftCompiler

noncomputable section

namespace Trnorm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Quadratic-form bound: `|Σ_i conj(x i) * (Z x) i| ≤ ‖Z‖ * ‖x‖²`. -/
lemma quad_bound (Z : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖∑ i, star (x i) * (Z *ᵥ x) i‖ ≤ ‖Z‖ * ∑ i, ‖x i‖ ^ 2 := by
  set xe : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm x with hxe
  have hsum : ∑ i, star (x i) * (Z *ᵥ x) i = inner ℂ xe ((EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ x)) := by
    simp [hxe, PiLp.inner_apply, mul_comm]
  have hZ := Matrix.l2_opNorm_mulVec Z xe
  have hxn : ‖xe‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    rw [hxe, EuclideanSpace.norm_sq_eq]
    simp
  rw [hsum]
  calc ‖inner ℂ xe ((EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ x))‖
      ≤ ‖xe‖ * ‖(EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖xe‖ * (‖Z‖ * ‖xe‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa [hxe] using hZ
    _ = ‖Z‖ * ‖xe‖ ^ 2 := by ring
    _ = ‖Z‖ * ∑ i, ‖x i‖ ^ 2 := by rw [hxn]

lemma herm_entry (S : Matrix ι ι ℂ) (hS : Sᴴ = S) (i k : ι) : S k i = star (S i k) := by
  have h := congrFun (congrFun hS i) k
  rw [Matrix.conjTranspose_apply] at h
  rw [← h, star_star]

/-- Trace bound for a Hermitian factor: `|Tr(Z (S S))| ≤ ‖Z‖ Σ_{k,i} |S_{ik}|²`. -/
lemma trace_bound_herm (Z S : Matrix ι ι ℂ) (hS : Sᴴ = S) :
    ‖(Z * (S * S)).trace‖ ≤ ‖Z‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 := by
  have htr : (Z * (S * S)).trace = ∑ k, ∑ i, star (S i k) * (Z *ᵥ fun r => S r k) i := by
    rw [← mul_assoc, Matrix.trace_mul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (S * (Z * S)) k k = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [herm_entry S hS i k]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [htr]
  calc ‖∑ k, ∑ i, star (S i k) * (Z *ᵥ fun r => S r k) i‖
      ≤ ∑ k, ‖∑ i, star (S i k) * (Z *ᵥ fun r => S r k) i‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖Z‖ * ∑ i, ‖S i k‖ ^ 2 := Finset.sum_le_sum fun k _ => quad_bound Z (fun r => S r k)
    _ = ‖Z‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 := by rw [Finset.mul_sum]

/-- `Re Tr(Mᴴ M) = Σ_{k,i} |M_{ik}|²`. -/
lemma trace_conjTranspose_mul_re (M : Matrix ι ι ℂ) :
    ((Mᴴ * M).trace).re = ∑ k, ∑ i, ‖M i k‖ ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma norm_unitary_le_one (W : Matrix ι ι ℂ) (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖W‖ ≤ 1 := by
  rw [Matrix.mem_unitaryGroup_iff'] at hW
  rw [Matrix.star_eq_conjTranspose] at hW
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim W 0, norm_zero]; norm_num
  have h1 : ‖W‖ * ‖W‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hW]
    exact norm_one
  nlinarith [norm_nonneg W]

/-- Dual bound: `|Tr(V X)| ≤ ‖V‖ · Tr √(Xᴴ X)`, the platform trace norm. -/
lemma dual_bound (V X : Matrix ι ι ℂ) :
    ‖(V * X).trace‖ ≤ ‖V‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re := by
  have hpos : (0 : Matrix ι ι ℂ) ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hcfc : cfc Real.sqrt (Xᴴ * X) = CFC.sqrt (Xᴴ * X) := by
    rw [CFC.sqrt_eq_real_sqrt _ hpos, cfcₙ_eq_cfc (hf0 := by simp)]
  rw [hcfc]
  obtain ⟨⟨W, hW, hX⟩, _⟩ := WildeQIT.Purification.polar_decomposition X
  obtain ⟨R, hRdef⟩ : ∃ R, R = CFC.sqrt (Xᴴ * X) := ⟨_, rfl⟩
  rw [← hRdef] at hX ⊢
  have hR : 0 ≤ R := hRdef ▸ CFC.sqrt_nonneg _
  obtain ⟨S, hSdef⟩ : ∃ S, S = CFC.sqrt R := ⟨_, rfl⟩
  have hSS : S * S = R := by rw [hSdef]; exact CFC.sqrt_mul_sqrt_self _ hR
  have hSnn : 0 ≤ S := hSdef ▸ CFC.sqrt_nonneg _
  have hS : Sᴴ = S := by
    have h := (IsSelfAdjoint.of_nonneg hSnn).star_eq
    rwa [Matrix.star_eq_conjTranspose] at h
  have hVX : V * X = (V * W) * (S * S) := by
    rw [hSS, hX, mul_assoc]
  have h1 := trace_bound_herm (V * W) S hS
  have h2 : ‖V * W‖ ≤ ‖V‖ :=
    (Matrix.l2_opNorm_mul V W).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_le_one W hW))
  have h3 : ∑ k, ∑ i, ‖S i k‖ ^ 2 = R.trace.re := by
    rw [← trace_conjTranspose_mul_re S, hS, hSS]
  calc ‖(V * X).trace‖ = ‖((V * W) * (S * S)).trace‖ := by rw [hVX]
    _ ≤ ‖V * W‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 := h1
    _ ≤ ‖V‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => by positivity)
    _ = ‖V‖ * R.trace.re := by rw [h3]


lemma vec_bound {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    ∑ i, ‖(H *ᵥ u) i‖ ^ 2 ≤ ‖H‖ ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec H ((EuclideanSpace.equiv (Fin d) ℂ).symm u)
  have hn1 : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (H *ᵥ ((EuclideanSpace.equiv (Fin d) ℂ).symm u))‖ ^ 2
      = ∑ i, ‖(H *ᵥ u) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hn2 : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm u‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← hn1, ← hn2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The matrix `H ⊗ 1` on `ℂ^d ⊗ ℂ^d`, with index `(system, ancilla)`. -/
def kronH {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => H p.1 q.1 * (if p.2 = q.2 then 1 else 0)

lemma kronH_mulVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (v : Fin d × Fin d → ℂ) (i k : Fin d) :
    (kronH H *ᵥ v) (i, k) = (H *ᵥ fun j => v (j, k)) i := by
  simp [kronH, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, mul_assoc,
    Finset.sum_ite_eq', Finset.mem_univ]

lemma kronH_norm_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : ‖kronH H‖ ≤ ‖H‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hsq : ‖(EuclideanSpace.equiv (Fin d × Fin d) ℂ).symm (kronH H *ᵥ x)‖ ^ 2
      = ∑ p, ‖(kronH H *ᵥ x) p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hx : ‖x‖ ^ 2 = ∑ p, ‖x p‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have key : ∑ p, ‖(kronH H *ᵥ x) p‖ ^ 2 ≤ ‖H‖ ^ 2 * ∑ p, ‖x p‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    simp only [kronH_mulVec]
    exact Finset.sum_le_sum fun k _ => vec_bound H (fun j => x (j, k))
  have hle : ‖(EuclideanSpace.equiv (Fin d × Fin d) ℂ).symm (kronH H *ᵥ x)‖ ^ 2
      ≤ (‖H‖ * ‖x‖) ^ 2 := by
    rw [hsq, mul_pow, hx]; exact key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).mp hle


lemma tensorId_liouvillian {d : ℕ} (H : Op d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    tensorId (liouvillian H) X = Complex.I • (kronH H * X - X * kronH H) := by
  ext p q
  simp [tensorId, liouvillian, kronH, Matrix.mul_apply, Fintype.sum_prod_type, mul_assoc,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum, Finset.sum_mul,
    mul_comm, mul_left_comm, sub_eq_add_neg]
  simp only [Finset.mul_sum, mul_add, mul_neg]


lemma polar_trace (Y : Matrix ι ι ℂ) :
    ∃ W ∈ Matrix.unitaryGroup ι ℂ, (cfc Real.sqrt (Yᴴ * Y)).trace.re = ((Wᴴ * Y).trace).re := by
  have hpos : (0 : Matrix ι ι ℂ) ≤ Yᴴ * Y := (Matrix.posSemidef_conjTranspose_mul_self Y).nonneg
  have hcfc : cfc Real.sqrt (Yᴴ * Y) = CFC.sqrt (Yᴴ * Y) := by
    rw [CFC.sqrt_eq_real_sqrt _ hpos, cfcₙ_eq_cfc (hf0 := by simp)]
  obtain ⟨⟨W, hW, hY⟩, _⟩ := WildeQIT.Purification.polar_decomposition Y
  refine ⟨W, hW, ?_⟩
  have hWW : Wᴴ * W = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hW
    exact hW
  have hWY : Wᴴ * Y = CFC.sqrt (Yᴴ * Y) := by
    conv_lhs => rw [hY]
    rw [← mul_assoc, hWW, one_mul]
  rw [hcfc, hWY]

lemma opNorm_eq' {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : opNorm H = ‖H‖ := rfl

lemma trace_nonneg_real (X : Matrix ι ι ℂ) : 0 ≤ (cfc Real.sqrt (Xᴴ * X)).trace.re := by
  have hpos : (0 : Matrix ι ι ℂ) ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hcfc : cfc Real.sqrt (Xᴴ * X) = CFC.sqrt (Xᴴ * X) := by
    rw [CFC.sqrt_eq_real_sqrt _ hpos, cfcₙ_eq_cfc (hf0 := by simp)]
  rw [hcfc]
  obtain ⟨R, hRdef⟩ : ∃ R, R = CFC.sqrt (Xᴴ * X) := ⟨_, rfl⟩
  rw [← hRdef]
  have hR : 0 ≤ R := hRdef ▸ CFC.sqrt_nonneg _
  obtain ⟨S, hSdef⟩ : ∃ S, S = CFC.sqrt R := ⟨_, rfl⟩
  have hSS : S * S = R := by rw [hSdef]; exact CFC.sqrt_mul_sqrt_self _ hR
  have hSnn : 0 ≤ S := hSdef ▸ CFC.sqrt_nonneg _
  have hS : Sᴴ = S := by
    have h := (IsSelfAdjoint.of_nonneg hSnn).star_eq
    rwa [Matrix.star_eq_conjTranspose] at h
  have key : R.trace.re = ∑ k, ∑ i, ‖S i k‖ ^ 2 := by
    rw [← hSS, show S * S = Sᴴ * S by rw [hS], trace_conjTranspose_mul_re]
  rw [key]
  positivity

lemma tn_tensor_le {d : ℕ} (H : Op d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (cfc Real.sqrt ((tensorId (liouvillian H) X)ᴴ * tensorId (liouvillian H) X)).trace.re
      ≤ 2 * ‖H‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re := by
  rw [tensorId_liouvillian]
  obtain ⟨W, hW, hEq⟩ := polar_trace (Complex.I • (kronH H * X - X * kronH H))
  rw [hEq]
  have hWc : ‖Wᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le_one W hW
  have hA : ‖kronH H‖ ≤ ‖H‖ := kronH_norm_le H
  have hV : ‖Wᴴ * kronH H - kronH H * Wᴴ‖ ≤ 2 * ‖H‖ := by
    have h1 : ‖Wᴴ‖ * ‖kronH H‖ ≤ 1 * ‖H‖ := mul_le_mul hWc hA (norm_nonneg _) zero_le_one
    have h2 : ‖kronH H‖ * ‖Wᴴ‖ ≤ ‖H‖ * 1 := mul_le_mul hA hWc (norm_nonneg _) (norm_nonneg _)
    calc ‖Wᴴ * kronH H - kronH H * Wᴴ‖ ≤ ‖Wᴴ * kronH H‖ + ‖kronH H * Wᴴ‖ := norm_sub_le _ _
      _ ≤ ‖Wᴴ‖ * ‖kronH H‖ + ‖kronH H‖ * ‖Wᴴ‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 * ‖H‖ + ‖H‖ * 1 := add_le_add h1 h2
      _ = 2 * ‖H‖ := by ring
  have hcyc : (kronH H * (Wᴴ * X)).trace = (Wᴴ * (X * kronH H)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hT : (Wᴴ * (Complex.I • (kronH H * X - X * kronH H))).trace
      = Complex.I * ((Wᴴ * kronH H - kronH H * Wᴴ) * X).trace := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [hcyc]
  have hdual := dual_bound (Wᴴ * kronH H - kronH H * Wᴴ) X
  have hnn := trace_nonneg_real X
  calc ((Wᴴ * (Complex.I • (kronH H * X - X * kronH H))).trace).re
      ≤ ‖(Wᴴ * (Complex.I • (kronH H * X - X * kronH H))).trace‖ := Complex.re_le_norm _
    _ = ‖((Wᴴ * kronH H - kronH H * Wᴴ) * X).trace‖ := by
        rw [hT, norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖Wᴴ * kronH H - kronH H * Wᴴ‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re := hdual
    _ ≤ 2 * ‖H‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re :=
        mul_le_mul_of_nonneg_right hV hnn

end Trnorm

open Trnorm in
theorem solution {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) :
    diamondNorm (liouvillian (hamiltonian h Hs)) ≤
        ENNReal.ofReal (2 * opNorm (hamiltonian h Hs)) ∧
      2 * opNorm (hamiltonian h Hs) ≤ 2 * lam h := by
  refine ⟨?_, ?_⟩
  · unfold diamondNorm
    apply iSup₂_le
    intro X hX
    apply ENNReal.ofReal_le_ofReal
    have key := tn_tensor_le (hamiltonian h Hs) X
    unfold traceNorm at hX ⊢
    rw [hX, mul_one, opNorm_eq'] at *
    exact key
  · have key : opNorm (hamiltonian h Hs) ≤ lam h := by
      letI : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedAddCommGroup
      letI : NormedSpace ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedSpace
      unfold opNorm hamiltonian lam at *
      calc ‖∑ j, (h j : ℂ) • Hs j‖
          ≤ ∑ j, ‖(h j : ℂ) • Hs j‖ := norm_sum_le _ _
        _ = ∑ j, h j * ‖Hs j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh j).le]
        _ ≤ ∑ j, h j * 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hnorm j) (hh j).le
        _ = ∑ j, h j := by simp
    linarith

end
