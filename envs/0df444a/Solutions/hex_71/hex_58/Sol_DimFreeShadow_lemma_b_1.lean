-- Prove2me | solution 1 for DimFreeShadow.lemma_b_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:59:50.867385+00:00
-- url     : https://prove2.me/submissions/12e46c14-f502-40a2-8921-8d58db923719

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_50.hex_fd.Def_WildeQIT_Recover_spectralFun
import Definitions.hex_b9.hex_63.Def_DimFreeShadow_traceDistance
import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts
import Theorems.hex_6a.hex_32.Thm_WildeQIT_Compression_Supplement_theorem_9_3_1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open DimFreeShadow Matrix
open scoped MatrixOrder ComplexOrder

namespace DS53

variable {n : Type} [Fintype n] [DecidableEq n]

theorem traceNorm_eq (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| :=
  (CliffordCert.Optimal.Tools.hermitian_norm_facts X hX).1

theorem spectral (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl

theorem unitary_star_mul (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self _

theorem unitary_mul_star (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix n n ℂ) * star (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_mul_star_self _

/-- Helstrom bound: for a traceless Hermitian `X` and an effect `E`,
`|Tr(E X)| ≤ ½ ‖X‖₁`. -/
theorem effect_bound (X E : Matrix n n ℂ) (hX : X.IsHermitian) (hX0 : X.trace = 0)
    (hE : QAlgorithms.IsEffect E) :
    |(E * X).trace.re| ≤ (1 / 2) * WildeQIT.traceNorm X := by
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hX.eigenvalues with hlam
  set G : Matrix n n ℂ := star U * E * U with hG
  have hGpsd : G.PosSemidef := by
    have := hE.1.conjTranspose_mul_mul_same U
    simpa [hG, Matrix.star_eq_conjTranspose] using this
  have h1Gpsd : (1 - G).PosSemidef := by
    have := hE.2.conjTranspose_mul_mul_same U
    have e : Uᴴ * (1 - E) * U = 1 - G := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hG, ← Matrix.star_eq_conjTranspose,
        unitary_star_mul X hX]
    rw [e] at this
    exact this
  have htr : (E * X).trace = ∑ j, G j j * ((lam j : ℝ) : ℂ) := by
    rw [spectral X hX]
    rw [show E * (U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U) =
      (E * U * diagonal (fun i => ((lam i : ℝ) : ℂ))) * star U by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [show star U * E * U = G from rfl]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hg : ∀ j, 0 ≤ (G j j).re ∧ (G j j).re ≤ 1 ∧ (G j j).im = 0 := by
    intro j
    have h0 : 0 ≤ G j j := hGpsd.diag_nonneg
    have h1 : 0 ≤ (1 - G) j j := h1Gpsd.diag_nonneg
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h1
    have h0' := Complex.nonneg_iff.mp h0
    have h1' := Complex.nonneg_iff.mp h1
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h1'
    exact ⟨h0'.1, by linarith [h1'.1], h0'.2.symm⟩
  have hre : (E * X).trace.re = ∑ j, (G j j).re * lam j := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.mul_re, (hg j).2.2]
    simp
  have hsum0 : ∑ j, lam j = 0 := by
    have := hX.trace_eq_sum_eigenvalues
    rw [hX0] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at h2
    exact h2.symm
  rw [traceNorm_eq X hX, hre, abs_le]
  constructor
  · -- lower bound
    have : ∀ j, (lam j - |lam j|) / 2 ≤ (G j j).re * lam j := by
      intro j
      obtain ⟨g0, g1, _⟩ := hg j
      rcases le_or_gt 0 (lam j) with hl | hl
      · rw [abs_of_nonneg hl]; nlinarith
      · rw [abs_of_neg hl]; nlinarith
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => this j)
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum0] at hs
    linarith
  · have : ∀ j, (G j j).re * lam j ≤ (lam j + |lam j|) / 2 := by
      intro j
      obtain ⟨g0, g1, _⟩ := hg j
      rcases le_or_gt 0 (lam j) with hl | hl
      · rw [abs_of_nonneg hl]; nlinarith
      · rw [abs_of_neg hl]; nlinarith
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => this j)
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum0] at hs
    linarith


/-- Helstrom attainment: the positive spectral projector of a traceless Hermitian `X` is an
effect with `Tr(P X) = ½ ‖X‖₁`. -/
theorem effect_attains (X : Matrix n n ℂ) (hX : X.IsHermitian) (hX0 : X.trace = 0) :
    ∃ P : Matrix n n ℂ, QAlgorithms.IsEffect P ∧
      (P * X).trace.re = (1 / 2) * WildeQIT.traceNorm X := by
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hX.eigenvalues with hlam
  set c : n → ℂ := fun j => if 0 < lam j then 1 else 0 with hc
  refine ⟨U * diagonal c * star U, ⟨?_, ?_⟩, ?_⟩
  · have hd : (diagonal c).PosSemidef := PosSemidef.diagonal (fun j => by
      simp only [hc, Pi.zero_apply]; split_ifs <;> simp)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have hd : (diagonal (fun j => 1 - c j)).PosSemidef := PosSemidef.diagonal (fun j => by
      simp only [hc, Pi.zero_apply]; split_ifs <;> simp)
    have e : 1 - U * diagonal c * star U = U * diagonal (fun j => 1 - c j) * star U := by
      have : diagonal (fun j => 1 - c j) = 1 - diagonal c := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Matrix.one_apply_ne h]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_mul_star X hX]
    rw [e]
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have htr : (U * diagonal c * star U * X).trace = ∑ j, c j * ((lam j : ℝ) : ℂ) := by
      conv_lhs => rw [spectral X hX]
      rw [show U * diagonal c * star U * (U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U) =
        U * (diagonal c * (star U * U) * diagonal (fun i => ((lam i : ℝ) : ℂ))) * star U by
          simp only [Matrix.mul_assoc]]
      rw [unitary_star_mul X hX, Matrix.mul_one, diagonal_mul_diagonal, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, unitary_star_mul X hX, Matrix.one_mul, trace_diagonal]
    rw [htr, Complex.re_sum, traceNorm_eq X hX]
    have hsum0 : ∑ j, lam j = 0 := by
      have := hX.trace_eq_sum_eigenvalues
      rw [hX0] at this
      have h2 := congrArg Complex.re this
      simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at h2
      exact h2.symm
    have hterm : ∀ j, (c j * ((lam j : ℝ) : ℂ)).re = (lam j + |lam j|) / 2 := by
      intro j
      simp only [hc]
      split_ifs with h
      · simp [abs_of_pos h]
      · push_neg at h
        simp [abs_of_nonpos h]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum0]
    ring



/-! ### Supports of marginals -/

theorem psd_mul_eq_zero {m : Type} [Fintype m] [DecidableEq m] (Q W : Matrix m m ℂ)
    (hQ : Q.PosSemidef) (hW : W.PosSemidef) (h : (Q * W).trace = 0) : Q * W = 0 := by
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
  have hD' : Q = Dᴴ * D := hD
  have hC' : W = Cᴴ * C := hC
  have h2 : ((C * Dᴴ)ᴴ * (C * Dᴴ)).trace = 0 := by
    rw [← h, hD', hC', conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show D * Cᴴ * (C * Dᴴ) = (D * Cᴴ * C) * Dᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : C * Dᴴ = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp h2
  rw [hD', hC']
  have : D * Cᴴ = 0 := by
    have := congrArg conjTranspose h3
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  rw [show Dᴴ * D * (Cᴴ * C) = Dᴴ * (D * Cᴴ) * C by simp only [Matrix.mul_assoc], this]
  simp

theorem supportProj_spec (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    WildeQIT.Recover.supportProj A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  unfold WildeQIT.Recover.supportProj WildeQIT.Recover.spectralFun
  rw [dif_pos hA, Matrix.star_eq_conjTranspose]

theorem supportProj_mul_self (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    WildeQIT.Recover.supportProj A * A = A := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hspec := spectral A hA
  rw [supportProj_spec A hA]
  calc U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * star U * A
      = U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * star U *
          (U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star U) := by
        exact congrArg (fun M => U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) *
          star U * M) hspec
    _ = U * (diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * (star U * U) *
          diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star U := by
        rw [unitary_star_mul A hA, Matrix.mul_one, diagonal_mul_diagonal]
        have hf : (fun i => (if hA.eigenvalues i = 0 then (0 : ℂ) else 1) *
            ((hA.eigenvalues i : ℝ) : ℂ)) = (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
          funext i
          split_ifs with h
          · simp [h]
          · simp
        rw [hf]
    _ = A := hspec.symm

theorem one_sub_supportProj_psd (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (1 - WildeQIT.Recover.supportProj A).PosSemidef := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hd : (diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1)).PosSemidef :=
    PosSemidef.diagonal (fun i => by simp only [Pi.zero_apply]; split_ifs <;> simp)
  have e : 1 - WildeQIT.Recover.supportProj A =
      U * diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * star U := by
    rw [supportProj_spec A hA]
    have : diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1) =
        1 - diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_mul_star A hA]
  rw [e]
  have := hd.mul_mul_conjTranspose_same U
  simpa [Matrix.star_eq_conjTranspose] using this

section Bipartite
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem trace_kron_one_mul (X : Matrix U U ℂ) (W : Matrix (U × V) (U × V) ℂ) :
    (kroneckerMap (· * ·) X (1 : Matrix V V ℂ) * W).trace = (X * QAlgorithms.traceRight W).trace := by
  simp only [Matrix.trace, diag_apply, mul_apply, kroneckerMap_apply, QAlgorithms.traceRight,
    Matrix.of_apply, Fintype.sum_prod_type, one_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · simp

theorem trace_one_kron_mul (Y : Matrix V V ℂ) (W : Matrix (U × V) (U × V) ℂ) :
    (kroneckerMap (· * ·) (1 : Matrix U U ℂ) Y * W).trace = (Y * QAlgorithms.traceLeft W).trace := by
  have lhs : (kroneckerMap (· * ·) (1 : Matrix U U ℂ) Y * W).trace =
      ∑ a : U, ∑ b : V, ∑ b' : V, Y b b' * W (a, b') (a, b) := by
    simp only [Matrix.trace, diag_apply, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [Ne.symm ha']
    · simp
  have rhs : (Y * QAlgorithms.traceLeft W).trace =
      ∑ b : V, ∑ b' : V, ∑ a : U, Y b b' * W (a, b') (a, b) := by
    simp only [Matrix.trace, diag_apply, mul_apply, QAlgorithms.traceLeft, Matrix.of_apply, Finset.mul_sum]
  rw [lhs, rhs]
  calc ∑ a : U, ∑ b : V, ∑ b' : V, Y b b' * W (a, b') (a, b)
      = ∑ b : V, ∑ a : U, ∑ b' : V, Y b b' * W (a, b') (a, b) := Finset.sum_comm
    _ = ∑ b : V, ∑ b' : V, ∑ a : U, Y b b' * W (a, b') (a, b) :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

theorem traceRight_isHermitian (W : Matrix (U × V) (U × V) ℂ) (hW : W.IsHermitian) :
    (QAlgorithms.traceRight W).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, QAlgorithms.traceRight, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have := congrFun (congrFun hW (j, h)) (k, h)
  rw [conjTranspose_apply] at this
  exact this

theorem traceLeft_isHermitian (W : Matrix (U × V) (U × V) ℂ) (hW : W.IsHermitian) :
    (QAlgorithms.traceLeft W).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, QAlgorithms.traceLeft, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have := congrFun (congrFun hW (h, j)) (h, k)
  rw [conjTranspose_apply] at this
  exact this

theorem kron_one_psd (X : Matrix U U ℂ) (hX : X.PosSemidef) :
    (kroneckerMap (· * ·) X (1 : Matrix V V ℂ)).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have hB' : X = Bᴴ * B := hB
  have hk : kroneckerMap (· * ·) X (1 : Matrix V V ℂ) =
      (kroneckerMap (· * ·) B (1 : Matrix V V ℂ))ᴴ * kroneckerMap (· * ·) B (1 : Matrix V V ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, ← hB']
  rw [hk]
  exact posSemidef_conjTranspose_mul_self _

theorem one_kron_psd (Y : Matrix V V ℂ) (hY : Y.PosSemidef) :
    (kroneckerMap (· * ·) (1 : Matrix U U ℂ) Y).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  have hB' : Y = Bᴴ * B := hB
  have hk : kroneckerMap (· * ·) (1 : Matrix U U ℂ) Y =
      (kroneckerMap (· * ·) (1 : Matrix U U ℂ) B)ᴴ * kroneckerMap (· * ·) (1 : Matrix U U ℂ) B := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, ← hB']
  rw [hk]
  exact posSemidef_conjTranspose_mul_self _

theorem marginal_support (W : Matrix (U × V) (U × V) ℂ) (hW : WildeQIT.IsDensityOperator W) :
    kroneckerMap (· * ·) (WildeQIT.Recover.supportProj (QAlgorithms.traceRight W))
      (WildeQIT.Recover.supportProj (QAlgorithms.traceLeft W)) * W = W := by
  set WA := QAlgorithms.traceRight W
  set WB := QAlgorithms.traceLeft W
  have hWA := traceRight_isHermitian W hW.1.isHermitian
  have hWB := traceLeft_isHermitian W hW.1.isHermitian
  set PA := WildeQIT.Recover.supportProj WA
  set PB := WildeQIT.Recover.supportProj WB
  -- left factor
  have hA : kroneckerMap (· * ·) PA (1 : Matrix V V ℂ) * W = W := by
    have hQ := kron_one_psd (V := V) (1 - PA) (one_sub_supportProj_psd WA hWA)
    have htr : (kroneckerMap (· * ·) (1 - PA) (1 : Matrix V V ℂ) * W).trace = 0 := by
      rw [trace_kron_one_mul, Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self WA hWA, sub_self,
        Matrix.trace_zero]
    have h0 := psd_mul_eq_zero _ _ hQ hW.1 htr
    have e : kroneckerMap (· * ·) (1 - PA) (1 : Matrix V V ℂ) =
        1 - kroneckerMap (· * ·) PA (1 : Matrix V V ℂ) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [e, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hB : kroneckerMap (· * ·) (1 : Matrix U U ℂ) PB * W = W := by
    have hQ := one_kron_psd (U := U) (1 - PB) (one_sub_supportProj_psd WB hWB)
    have htr : (kroneckerMap (· * ·) (1 : Matrix U U ℂ) (1 - PB) * W).trace = 0 := by
      rw [trace_one_kron_mul, Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self WB hWB, sub_self,
        Matrix.trace_zero]
    have h0 := psd_mul_eq_zero _ _ hQ hW.1 htr
    have e : kroneckerMap (· * ·) (1 : Matrix U U ℂ) (1 - PB) =
        1 - kroneckerMap (· * ·) (1 : Matrix U U ℂ) PB := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [kroneckerMap_apply, Matrix.sub_apply, mul_sub, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [e, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hsplit : kroneckerMap (· * ·) PA PB =
      kroneckerMap (· * ·) PA (1 : Matrix V V ℂ) * kroneckerMap (· * ·) (1 : Matrix U U ℂ) PB := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsplit, Matrix.mul_assoc, hB, hA]

end Bipartite

/-! ### Variational formula, contraction, Fuchs–van de Graaf -/

theorem posSemidef_finset_sum'' {k : Type} [Fintype k] {ι : Type} (s : Finset ι)
    (A : ι → Matrix k k ℂ) (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem trace_mul_im_zero {k : Type} [Fintype k] [DecidableEq k] (E X : Matrix k k ℂ)
    (hE : E.IsHermitian) (hX : X.IsHermitian) : (E * X).trace.im = 0 := by
  have h : star (E * X).trace = (E * X).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hE.eq, hX.eq, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  simp at this
  linarith

theorem norm_eq_abs_re {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
  have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  simp

theorem variational {k : Type} [Fintype k] [DecidableEq k] (ρ σ : Matrix k k ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ) :
    (∀ E : Matrix k k ℂ, QAlgorithms.IsEffect E →
        ‖(E * (ρ - σ)).trace‖ ≤ traceDistance ρ σ) ∧
      ∃ E : Matrix k k ℂ, QAlgorithms.IsEffect E ∧ ‖(E * (ρ - σ)).trace‖ = traceDistance ρ σ := by
  have hX : (ρ - σ).IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  have hX0 : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρ.2, hσ.2, sub_self]
  refine ⟨fun E hE => ?_, ?_⟩
  · rw [norm_eq_abs_re (trace_mul_im_zero E _ hE.1.isHermitian hX)]
    exact effect_bound (ρ - σ) E hX hX0 hE
  · obtain ⟨P, hP, hPtr⟩ := effect_attains (ρ - σ) hX hX0
    refine ⟨P, hP, ?_⟩
    rw [norm_eq_abs_re (trace_mul_im_zero P _ hP.1.isHermitian hX), hPtr]
    have : 0 ≤ (1 / 2 : ℝ) * WildeQIT.traceNorm (ρ - σ) := by
      have h := effect_bound (ρ - σ) 0 hX hX0 ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩
      simp at h
      linarith [abs_nonneg ((0 : Matrix k k ℂ) * (ρ - σ)).trace.re]
    rw [abs_of_nonneg this]
    rfl

theorem contraction {k l : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (Φ : QAlgorithms.Superop k l) (hΦ : QAlgorithms.IsChannel Φ) (ρ σ : Matrix k k ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ) :
    traceDistance (Φ ρ) (Φ σ) ≤ traceDistance ρ σ := by
  obtain ⟨r, Ek, hK, hΦ⟩ := hΦ
  set X := ρ - σ with hXdef
  have hX : X.IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  have hX0 : X.trace = 0 := by rw [hXdef, Matrix.trace_sub, hρ.2, hσ.2, sub_self]
  have hY : Φ ρ - Φ σ = ∑ j, Ek j * X * (Ek j)ᴴ := by
    rw [hΦ, hΦ]
    unfold QAlgorithms.krausApply
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hXdef, Matrix.mul_sub, Matrix.sub_mul]
  have hYh : (∑ j, Ek j * X * (Ek j)ᴴ).IsHermitian := by
    show (∑ j, Ek j * X * (Ek j)ᴴ)ᴴ = ∑ j, Ek j * X * (Ek j)ᴴ
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl (fun j _ => (isHermitian_mul_mul_conjTranspose _ hX).eq)
  have hY0 : (∑ j, Ek j * X * (Ek j)ᴴ).trace = 0 := by
    rw [Matrix.trace_sum]
    have : ∀ j, (Ek j * X * (Ek j)ᴴ).trace = ((Ek j)ᴴ * Ek j * X).trace := by
      intro j
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [this]
    rw [← Matrix.trace_sum, ← Finset.sum_mul]
    unfold QAlgorithms.IsKrausFamily at hK
    rw [hK, Matrix.one_mul, hX0]
  obtain ⟨P, hP, hPtr⟩ := effect_attains _ hYh hY0
  set G := ∑ j, (Ek j)ᴴ * P * Ek j with hG
  have hGeff : QAlgorithms.IsEffect G := by
    refine ⟨?_, ?_⟩
    · rw [hG]
      exact posSemidef_finset_sum'' _ _ (fun j _ => hP.1.conjTranspose_mul_mul_same (Ek j))
    · have e : 1 - G = ∑ j, (Ek j)ᴴ * (1 - P) * Ek j := by
        unfold QAlgorithms.IsKrausFamily at hK
        rw [hG, ← hK, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [e]
      exact posSemidef_finset_sum'' _ _ (fun j _ => hP.2.conjTranspose_mul_mul_same (Ek j))
  have htr : (P * ∑ j, Ek j * X * (Ek j)ᴴ).trace = (G * X).trace := by
    rw [hG, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show P * (Ek j * X * (Ek j)ᴴ) = (P * Ek j * X) * (Ek j)ᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hb := effect_bound X G hX hX0 hGeff
  unfold traceDistance
  rw [hY, ← hPtr, htr]
  exact (le_abs_self _).trans hb

theorem fvdg {k : Type} [Fintype k] [DecidableEq k] (ρ σ : Matrix k k ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ) :
    traceDistance ρ σ ≤ Real.sqrt (1 - WildeQIT.rootFidelity ρ σ ^ 2) := by
  have := (WildeQIT.Compression.Supplement.theorem_9_3_1 ρ σ hρ hσ).2
  unfold WildeQIT.fidelity at this
  exact this

end DS53

open DS53 in
theorem solution {U V n m : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    (∀ ω : Matrix (U × V) (U × V) ℂ, WildeQIT.IsDensityOperator ω →
      Matrix.kroneckerMap (· * ·) (WildeQIT.Recover.supportProj (QAlgorithms.traceRight ω))
        (WildeQIT.Recover.supportProj (QAlgorithms.traceLeft ω)) * ω = ω) ∧
    (∀ ρ σ : Matrix n n ℂ, WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator σ →
      (∀ E : Matrix n n ℂ, QAlgorithms.IsEffect E →
        ‖(E * (ρ - σ)).trace‖ ≤ traceDistance ρ σ) ∧
      ∃ E : Matrix n n ℂ, QAlgorithms.IsEffect E ∧ ‖(E * (ρ - σ)).trace‖ = traceDistance ρ σ) ∧
    (∀ Φ : QAlgorithms.Superop n m, QAlgorithms.IsChannel Φ →
      ∀ ρ σ : Matrix n n ℂ, WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator σ →
        traceDistance (Φ ρ) (Φ σ) ≤ traceDistance ρ σ) ∧
    (∀ ρ σ : Matrix n n ℂ, WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator σ →
      traceDistance ρ σ ≤ Real.sqrt (1 - WildeQIT.rootFidelity ρ σ ^ 2)) :=
  ⟨fun ω hω => marginal_support ω hω, fun ρ σ hρ hσ => variational ρ σ hρ hσ,
    fun Φ hΦ ρ σ hρ hσ => contraction Φ hΦ ρ σ hρ hσ, fun ρ σ hρ hσ => fvdg ρ σ hρ hσ⟩
