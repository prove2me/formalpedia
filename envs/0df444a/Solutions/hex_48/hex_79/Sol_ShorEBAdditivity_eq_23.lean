-- Prove2me | solution 1 for ShorEBAdditivity.eq_23
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:47:35.194628+00:00
-- url     : https://prove2.me/submissions/f1a8a652-3a66-4eac-a056-e4ae799b949e

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_42.hex_06.Def_ShorEBAdditivity_sigmaABC

open Matrix
open scoped Kronecker ComplexOrder

namespace ShorAux

lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    have : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) = (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma vn_mul_log {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    QAlgorithms.vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_eq A hH]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.logb]
  field_simp

lemma vn_decomp {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    QAlgorithms.vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [vn_mul_log A hH, sum_eig_eq A U hU d hA hH]


lemma unitary_row {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (k : n) : ∑ l, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 hW) k) k
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ l, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma unitary_col {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (l : n) : ∑ k, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hW) l) l
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ k, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma diag_conj_re {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (d : n → ℝ) (k : n) :
    ((W * diagonal (fun i => (d i : ℂ)) * Wᴴ) k k).re = ∑ l, Complex.normSq (W k l) * d l := by
  simp only [mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (W k l), mul_assoc, Complex.star_def, Complex.mul_conj]
  simp [mul_comm]

lemma peierls_aux {n : Type*} [Fintype n] [DecidableEq n] (B U V : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (lam : n → ℝ)
    (hl : ∀ l, 0 ≤ lam l) (hBd : B = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ) :
    ∑ l, Real.negMulLog (lam l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re := by
  set W := Vᴴ * U
  have hW : W ∈ Matrix.unitaryGroup n ℂ := by
    refine Submonoid.mul_mem _ ?_ hU
    have : Vᴴ = star V := rfl
    rw [this]; exact Unitary.star_mem hV
  have hc : ∀ k, ((Vᴴ * B * V) k k).re = ∑ l, Complex.normSq (W k l) * lam l := by
    intro k
    rw [← diag_conj_re]
    congr 2
    rw [hBd]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp_rw [hc]
  have hj : ∀ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l)
      ≤ Real.negMulLog (∑ l, Complex.normSq (W k l) * lam l) := by
    intro k
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun l => Complex.normSq (W k l)) (p := fun l => lam l)
      (fun l _ => Complex.normSq_nonneg _) (unitary_row W hW k)
      (fun l _ => Set.mem_Ici.2 (hl l))
    simpa [smul_eq_mul] using this
  calc ∑ l, Real.negMulLog (lam l)
      = ∑ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul, unitary_col W hW l, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hj k

lemma peierls {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (hB : B.PosSemidef)
    (V : Matrix n n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    ∑ l, Real.negMulLog (hB.1.eigenvalues l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re :=
  peierls_aux B _ V (hB.1.eigenvectorUnitary).2 hV _ (hB.eigenvalues_nonneg)
    hB.1.spectral_theorem

lemma vn_concave {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (A : ι → Matrix n n ℂ)
    (hA : ∀ j, (A j).PosSemidef) :
    ∑ j, w j * QAlgorithms.vnEntropy (A j) ≤
      QAlgorithms.vnEntropy (∑ j, ((w j : ℝ) : ℂ) • A j) := by
  set M := ∑ j, ((w j : ℝ) : ℂ) • A j
  have hM : M.PosSemidef := by
    apply Matrix.posSemidef_sum
    intro j _
    exact (hA j).smul (Complex.zero_le_real.2 (hw0 j))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_le_mul_iff_of_pos_right hl, vn_mul_log M hM.1, Finset.sum_mul]
  simp_rw [mul_assoc, vn_mul_log _ (hA _).1]
  set V : Matrix n n ℂ := (hM.1.eigenvectorUnitary : Matrix n n ℂ)
  have hV : V ∈ Matrix.unitaryGroup n ℂ := (hM.1.eigenvectorUnitary).2
  have hD : Vᴴ * M * V = diagonal (fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) := by
    have := hM.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have hx : ∀ k, hM.1.eigenvalues k = ∑ j, w j * ((Vᴴ * A j * V) k k).re := by
    intro k
    have h1 := congrFun (congrFun hD k) k
    rw [diagonal_apply_eq] at h1
    have h2 : (Vᴴ * M * V) k k = ∑ j, ((w j : ℝ) : ℂ) * (Vᴴ * A j * V) k k := by
      simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.re_sum] at h3
    simp only [Complex.ofReal_re] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hpos : ∀ j k, 0 ≤ ((Vᴴ * A j * V) k k).re := by
    intro j k
    have := ((hA j).conjTranspose_mul_mul_same V).diag_nonneg (i := k)
    have h' : Vᴴ * A j * V = Vᴴ * A j * V := rfl
    exact (Complex.nonneg_iff.1 this).1
  calc ∑ j, w j * ∑ l, Real.negMulLog ((hA j).1.eigenvalues l)
      ≤ ∑ j, w j * ∑ k, Real.negMulLog ((Vᴴ * A j * V) k k).re := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (peierls (A j) (hA j) V hV) (hw0 j)
    _ = ∑ k, ∑ j, w j * Real.negMulLog ((Vᴴ * A j * V) k k).re := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ k, Real.negMulLog (hM.1.eigenvalues k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hx k]
        have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
          (w := w) (p := fun j => ((Vᴴ * A j * V) k k).re)
          (fun j _ => hw0 j) hw1 (fun j _ => Set.mem_Ici.2 (hpos j k))
        simpa [smul_eq_mul] using this


lemma vn_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) (hX : X.IsHermitian) (e : n ≃ m) :
    QAlgorithms.vnEntropy (X.submatrix e e) * Real.log 2 =
      QAlgorithms.vnEntropy X * Real.log 2 := by
  set U : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ)
  have hU : U ∈ Matrix.unitaryGroup m ℂ := (hX.eigenvectorUnitary).2
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    hX.spectral_theorem
  rw [vn_mul_log X hX]
  have hU' : U.submatrix e e ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 : star (U.submatrix e e) = (star U).submatrix e e := by
      simp [Matrix.star_eq_conjTranspose, conjTranspose_submatrix]
    rw [h1, submatrix_mul_equiv, (Matrix.mem_unitaryGroup_iff).1 hU, submatrix_one_equiv]
  rw [vn_decomp (X.submatrix e e) (U.submatrix e e) hU' (fun i => hX.eigenvalues (e i))]
  · exact Equiv.sum_comp e (fun i => Real.negMulLog (hX.eigenvalues i))
  · conv_lhs => rw [hXd]
    rw [← submatrix_mul_equiv (e₂ := e), ← submatrix_mul_equiv (e₂ := e), submatrix_diagonal_equiv,
      conjTranspose_submatrix]
    rfl

lemma vn_blockDiagonal {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : ι → Matrix α α ℂ) (hC : ∀ i, (C i).IsHermitian) :
    QAlgorithms.vnEntropy (blockDiagonal C) * Real.log 2 =
      ∑ i, QAlgorithms.vnEntropy (C i) * Real.log 2 := by
  set U : ι → Matrix α α ℂ := fun i => ((hC i).eigenvectorUnitary : Matrix α α ℂ)
  have hU : ∀ i, U i ∈ Matrix.unitaryGroup α ℂ := fun i => ((hC i).eigenvectorUnitary).2
  have hUb : blockDiagonal U ∈ Matrix.unitaryGroup (α × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have : (fun k => U k * (U k)ᴴ) = 1 := by
      funext k
      exact (Matrix.mem_unitaryGroup_iff).1 (hU k)
    rw [this, blockDiagonal_one]
  rw [vn_decomp (blockDiagonal C) (blockDiagonal U) hUb
    (fun ik => (hC ik.2).eigenvalues ik.1)]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vn_mul_log (C i) (hC i)]
  · have : C = fun i => U i * diagonal (fun x => (((hC i).eigenvalues x : ℝ) : ℂ)) * (U i)ᴴ := by
      funext i
      exact (hC i).spectral_theorem
    conv_lhs => rw [this]
    rw [blockDiagonal_mul, blockDiagonal_mul, ← blockDiagonal_conjTranspose,
      blockDiagonal_diagonal]

lemma vn_smul {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) (B : Matrix α α ℂ)
    (hB : B.IsHermitian) :
    QAlgorithms.vnEntropy (((c : ℝ) : ℂ) • B) * Real.log 2 =
      Real.negMulLog c * (B.trace).re + c * (QAlgorithms.vnEntropy B * Real.log 2) := by
  set U : Matrix α α ℂ := (hB.eigenvectorUnitary : Matrix α α ℂ)
  have hU : U ∈ Matrix.unitaryGroup α ℂ := (hB.eigenvectorUnitary).2
  have hBd : B = U * diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * Uᴴ := hB.spectral_theorem
  rw [vn_decomp _ U hU (fun x => c * hB.eigenvalues x), vn_mul_log B hB]
  · rw [hB.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.negMulLog_mul]
    have : (((hB.eigenvalues x : ℝ) : ℂ)).re = hB.eigenvalues x := Complex.ofReal_re _
    erw [this]
    ring
  · conv_lhs => rw [hBd]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp [diagonal_apply]

lemma vn_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    QAlgorithms.vnEntropy (diagonal fun i => ((d i : ℝ) : ℂ)) * Real.log 2 =
      ∑ i, Real.negMulLog (d i) :=
  vn_decomp _ 1 (Submonoid.one_mem _) d (by simp)

lemma traceRight_eq_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    QAlgorithms.traceRight M = ∑ h : β,
      (Matrix.of fun (r : α × β) (a : α) => if r = (a, h) then (1 : ℂ) else 0)ᴴ * M *
      (Matrix.of fun (r : α × β) (a : α) => if r = (a, h) then (1 : ℂ) else 0) := by
  ext j k
  simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.sum_apply, mul_apply,
    conjTranspose_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [apply_ite, ite_mul]

lemma traceLeft_eq_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    QAlgorithms.traceLeft M = ∑ h : α,
      (Matrix.of fun (r : α × β) (b : β) => if r = (h, b) then (1 : ℂ) else 0)ᴴ * M *
      (Matrix.of fun (r : α × β) (b : β) => if r = (h, b) then (1 : ℂ) else 0) := by
  ext j k
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.sum_apply, mul_apply,
    conjTranspose_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [apply_ite, ite_mul]

lemma traceRight_psd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceRight M).PosSemidef := by
  rw [traceRight_eq_sum]
  exact Matrix.posSemidef_sum _ fun h _ => hM.conjTranspose_mul_mul_same _

lemma traceLeft_psd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceLeft M).PosSemidef := by
  rw [traceLeft_eq_sum]
  exact Matrix.posSemidef_sum _ fun h _ => hM.conjTranspose_mul_mul_same _

lemma trace_traceRight {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : (QAlgorithms.traceRight M).trace = M.trace := by
  simp [QAlgorithms.traceRight, Matrix.trace, Fintype.sum_prod_type]

lemma trace_traceLeft {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : (QAlgorithms.traceLeft M).trace = M.trace := by
  simp [QAlgorithms.traceLeft, Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_comm


set_option linter.unusedSectionVars false

lemma vn_kron {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α α ℂ) (Y : Matrix β β ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    QAlgorithms.vnEntropy (X ⊗ₖ Y) * Real.log 2 =
      (Y.trace).re * (QAlgorithms.vnEntropy X * Real.log 2) +
        (X.trace).re * (QAlgorithms.vnEntropy Y * Real.log 2) := by
  set U : Matrix α α ℂ := (hX.eigenvectorUnitary : Matrix α α ℂ)
  set V : Matrix β β ℂ := (hY.eigenvectorUnitary : Matrix β β ℂ)
  have hU : U ∈ Matrix.unitaryGroup α ℂ := (hX.eigenvectorUnitary).2
  have hV : V ∈ Matrix.unitaryGroup β ℂ := (hY.eigenvectorUnitary).2
  have hUV : U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := Matrix.kronecker_mem_unitary hU hV
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := hX.spectral_theorem
  have hYd : Y = V * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) * Vᴴ := hY.spectral_theorem
  have tX : (X.trace).re = ∑ i, hX.eigenvalues i := by
    rw [hX.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
  have tY : (Y.trace).re = ∑ i, hY.eigenvalues i := by
    rw [hY.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
  rw [vn_decomp (X ⊗ₖ Y) (U ⊗ₖ V) hUV (fun ik => hX.eigenvalues ik.1 * hY.eigenvalues ik.2),
    vn_mul_log X hX, vn_mul_log Y hY, tX, tY]
  · rw [Fintype.sum_prod_type]
    simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ k, hY.eigenvalues k * Real.negMulLog (hX.eigenvalues i) =
        (∑ k, hY.eigenvalues k) * ∑ i, Real.negMulLog (hX.eigenvalues i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
    have e2 : ∑ i, ∑ k, hX.eigenvalues i * Real.negMulLog (hY.eigenvalues k) =
        (∑ i, hX.eigenvalues i) * ∑ k, Real.negMulLog (hY.eigenvalues k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    rw [e1, e2]
  · conv_lhs => rw [hXd, hYd]
    rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      conjTranspose_kronecker]
    congr 2
    ext ik
    push_cast; rfl

lemma vn_single {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    QAlgorithms.vnEntropy (Matrix.single j j (1 : ℂ)) = 0 := by
  have h : Matrix.single j j (1 : ℂ) =
      diagonal (fun i => (((if i = j then 1 else 0 : ℝ)) : ℂ)) := by
    ext a b
    simp only [Matrix.single_apply, Matrix.diagonal_apply]
    by_cases ha : a = j <;> by_cases hb : b = j <;> by_cases hab : a = b <;> simp_all [eq_comm]
  have := vn_diagonal (fun i => (if i = j then 1 else 0 : ℝ))
  rw [← h] at this
  have h2 : ∑ i, Real.negMulLog (if i = j then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
  rw [h2] at this
  exact (mul_eq_zero.1 this).resolve_right (Real.log_pos (by norm_num)).ne'

lemma single_herm {ι : Type*} [DecidableEq ι] (j : ι) :
    (Matrix.single j j (1 : ℂ)).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, Matrix.single_apply]
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp_all [eq_comm]

lemma blk {G : Type*} [DecidableEq G] {m : ℕ} (c : Fin m → ℂ) (M : Fin m → Matrix G G ℂ) :
    ∑ j, c j • (M j ⊗ₖ Matrix.single j j (1 : ℂ)) = blockDiagonal (fun j => c j • M j) := by
  ext ⟨g, k⟩ ⟨g', k'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, blockDiagonal_apply, smul_eq_mul]
  by_cases h : k = k'
  · subst h; simp
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : j = k <;> by_cases h2 : j = k' <;> simp_all

lemma pure_herm {ι : Type*} (b : EuclideanSpace ℂ ι) :
    (QAlgorithms.pureDensity b).IsHermitian := by
  ext x y
  simp [QAlgorithms.pureDensity, mul_comm]

lemma pure_psd {ι : Type*} [Fintype ι] (b : EuclideanSpace ℂ ι) :
    (QAlgorithms.pureDensity b).PosSemidef := by
  have : QAlgorithms.pureDensity b = vecMulVec (fun i => b i) (star fun i => b i) := by
    ext x y; simp [QAlgorithms.pureDensity, vecMulVec]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

lemma norm_sum_one {ι : Type*} [Fintype ι] (b : EuclideanSpace ℂ ι) (hb : ‖b‖ = 1) :
    ∑ k, b k * (starRingEnd ℂ) (b k) = 1 := by
  have h := hb
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Complex.mul_conj]
  rw [← Complex.ofReal_one, ← h, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]

lemma trace_pure {ι : Type*} [Fintype ι] (a : EuclideanSpace ℂ ι) (ha : ‖a‖ = 1) :
    (QAlgorithms.pureDensity a).trace = 1 := by
  rw [← norm_sum_one a ha]; rfl

lemma vn_pure {ι : Type*} [Fintype ι] [DecidableEq ι] (b : EuclideanSpace ℂ ι) (hb : ‖b‖ = 1) :
    QAlgorithms.vnEntropy (QAlgorithms.pureDensity b) = 0 := by
  set P := QAlgorithms.pureDensity b
  have hH : P.IsHermitian := pure_herm b
  have hPP : P * P = P := by
    ext x y
    simp only [P, QAlgorithms.pureDensity, mul_apply, Matrix.of_apply]
    have := norm_sum_one b hb
    calc ∑ k, b x * (starRingEnd ℂ) (b k) * (b k * (starRingEnd ℂ) (b y))
        = b x * (starRingEnd ℂ) (b y) * ∑ k, b k * (starRingEnd ℂ) (b k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ = _ := by rw [this, mul_one]
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := (hH.eigenvectorUnitary).2
  have hD : Vᴴ * P * V = diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).1 hV
  have hDD : (Vᴴ * P * V) * (Vᴴ * P * V) = Vᴴ * P * V := by
    calc (Vᴴ * P * V) * (Vᴴ * P * V) = Vᴴ * P * (V * Vᴴ) * P * V := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * P * V := by rw [hVV, Matrix.mul_one, Matrix.mul_assoc Vᴴ P P, hPP]
  rw [hD, diagonal_mul_diagonal] at hDD
  have he : ∀ i, Real.negMulLog (hH.eigenvalues i) = 0 := by
    intro i
    have h1 := congrFun (diagonal_injective hDD) i
    have h2 : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast h1
    have : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
      rcases mul_eq_zero.1 (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases this with h | h <;> simp [h]
  have := vn_mul_log P hH
  simp only [he, Finset.sum_const_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (Real.log_pos (by norm_num)).ne'

lemma chan_psd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : QAlgorithms.Superop ι κ) (hΨ : QAlgorithms.IsChannel Ψ) (X : Matrix ι ι ℂ)
    (hX : X.PosSemidef) : (Ψ X).PosSemidef := by
  obtain ⟨m, E, -, hE⟩ := hΨ
  rw [hE, QAlgorithms.krausApply]
  exact Matrix.posSemidef_sum _ fun j _ => hX.mul_mul_conjTranspose_same _

lemma chan_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : QAlgorithms.Superop ι κ) (hΨ : QAlgorithms.IsChannel Ψ) (X : Matrix ι ι ℂ) :
    (Ψ X).trace = X.trace := by
  obtain ⟨m, E, hK, hE⟩ := hΨ
  rw [hE, QAlgorithms.krausApply, Matrix.trace_sum]
  have : ∀ j, (E j * X * (E j)ᴴ).trace = ((E j)ᴴ * E j * X).trace := fun j => by
    rw [Matrix.trace_mul_cycle]
  simp_rw [this, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hK, Matrix.one_mul]

lemma traceLeft_kron {α β : Type*} [Fintype α] (C : Matrix α α ℂ) (D : Matrix β β ℂ) :
    QAlgorithms.traceLeft (C ⊗ₖ D) = C.trace • D := by
  ext b b'
  simp [QAlgorithms.traceLeft, Matrix.kronecker, Matrix.trace, Finset.sum_mul]

lemma traceLeft_sum {α β ι : Type*} [Fintype α] (s : Finset ι) (c : ι → ℂ)
    (M : ι → Matrix (α × β) (α × β) ℂ) :
    QAlgorithms.traceLeft (∑ i ∈ s, c i • M i) = ∑ i ∈ s, c i • QAlgorithms.traceLeft (M i) := by
  ext b b'
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]; simp [Finset.mul_sum]

end ShorAux

open ShorAux QAlgorithms ShorEBAdditivity in
theorem solution {A A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B'] [DecidableEq B'] (Ψ : Superop A A') (hΨ : IsChannel Ψ) {m : ℕ}
    (q : Fin m → ℝ) (hq : ∀ j, 0 ≤ q j) (a : Fin m → EuclideanSpace ℂ A) (ha : ∀ j, ‖a j‖ = 1)
    (b : Fin m → EuclideanSpace ℂ B') (hb : ∀ j, ‖b j‖ = 1) :
    vnEntropy (sigmaABC Ψ q a b) -
        vnEntropy (traceLeft ((sigmaABC Ψ q a b).reindex (Equiv.prodAssoc A' B' (Fin m))
          (Equiv.prodAssoc A' B' (Fin m)))) =
      ∑ j, q j * vnEntropy (Ψ (pureDensity (a j))) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X : Fin m → Matrix A' A' ℂ := fun j => Ψ (pureDensity (a j)) with hXdef
  have hXp : ∀ j, (X j).PosSemidef := fun j => chan_psd Ψ hΨ _ (pure_psd _)
  have hXt : ∀ j, (X j).trace = 1 := fun j => by
    simp only [X]; rw [chan_trace Ψ hΨ, trace_pure _ (ha j)]
  have hPt : ∀ j, (pureDensity (b j)).trace = 1 := fun j => trace_pure _ (hb j)
  have hBC : traceLeft ((sigmaABC Ψ q a b).reindex (Equiv.prodAssoc A' B' (Fin m))
          (Equiv.prodAssoc A' B' (Fin m))) =
      blockDiagonal (fun j => (q j : ℂ) • pureDensity (b j)) := by
    rw [← blk, sigmaABC]
    have : ∀ (M : Fin m → Matrix ((A' × B') × Fin m) ((A' × B') × Fin m) ℂ),
        (∑ j, (q j : ℂ) • M j).reindex (Equiv.prodAssoc A' B' (Fin m))
          (Equiv.prodAssoc A' B' (Fin m)) =
        ∑ j, (q j : ℂ) • (M j).reindex (Equiv.prodAssoc A' B' (Fin m))
          (Equiv.prodAssoc A' B' (Fin m)) := by
      intro M; ext x y; simp [Matrix.sum_apply]
    rw [this, traceLeft_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kronecker_assoc, traceLeft_kron, hXt, one_smul]
  have hσ : sigmaABC Ψ q a b =
      blockDiagonal (fun j => (q j : ℂ) • (X j ⊗ₖ pureDensity (b j))) := by
    rw [← blk]; rfl
  have hkp : ∀ j, (X j ⊗ₖ pureDensity (b j)).IsHermitian := fun j => by
    unfold IsHermitian; rw [conjTranspose_kronecker, (hXp j).1, pure_herm]
  apply mul_right_cancel₀ hL.ne'
  rw [sub_mul, hBC, hσ,
    vn_blockDiagonal _ (fun j => by
      unfold IsHermitian; rw [conjTranspose_smul, (hkp j)]; simp [Complex.conj_ofReal]),
    vn_blockDiagonal _ (fun j => by
      unfold IsHermitian; rw [conjTranspose_smul, (pure_herm (b j))]; simp [Complex.conj_ofReal]),
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vn_smul _ _ (hkp j), vn_smul _ _ (pure_herm _), vn_kron _ _ (hXp j).1 (pure_herm _),
    vn_pure _ (hb j), trace_kronecker, hXt, hPt]
  simp only [X]
  simp
  ring
