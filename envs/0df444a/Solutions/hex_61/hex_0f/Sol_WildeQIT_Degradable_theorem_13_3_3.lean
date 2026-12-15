-- Prove2me | solution 1 for WildeQIT.Degradable.theorem_13_3_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:14:41.925996+00:00
-- url     : https://prove2.me/submissions/884ce9a5-49e1-49c4-a0cd-d9183c01d16a

import Definitions.hex_0c.hex_eb.Def_WildeQIT_Degradable_cqState
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

open Matrix
open scoped Kronecker ComplexOrder

namespace P2MAux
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

lemma vn_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] (X V : Matrix n n ℂ)
    (hX : X.IsHermitian) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    QAlgorithms.vnEntropy (V * X * Vᴴ) = QAlgorithms.vnEntropy X := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := (hX.eigenvectorUnitary).2
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  rw [vn_mul_log X hX]
  have hVU : V * U ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ hV hU
  refine vn_decomp _ (V * U) hVU (fun i => hX.eigenvalues i) ?_
  conv_lhs => rw [hXd]
  simp only [conjTranspose_mul, Matrix.mul_assoc]


open WildeQIT WildeQIT.Degradable in
lemma cq_eq {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] (p : X → ℝ)
    (σ : X → Matrix B B ℂ) :
    cqState p σ = (blockDiagonal (fun x => ((p x : ℝ) : ℂ) • σ x)).submatrix
      (Equiv.prodComm X B) (Equiv.prodComm X B) := by
  ext ⟨x, b⟩ ⟨x', b'⟩
  simp only [cqState, Matrix.sum_apply, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases h : x = x'
  · subst h
    simp [Finset.sum_ite_eq]
  · simp only [h, if_false]
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with hy
    · exact absurd (hy.1.symm.trans hy.2) h
    · simp

open WildeQIT WildeQIT.Degradable in
lemma cq_traceRight {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : X → ℝ) (σ : X → Matrix B B ℂ) (hσ : ∀ x, (σ x).trace = 1) :
    QAlgorithms.traceRight (cqState p σ) = diagonal (fun x => ((p x : ℝ) : ℂ)) := by
  ext x x'
  simp only [QAlgorithms.traceRight, cqState, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply]
  rw [Finset.sum_comm]
  by_cases h : x = x'
  · subst h
    have h1 : ∀ y, ∑ b, (if y = x ∧ y = x then ((p y : ℝ) : ℂ) else 0) * σ y b b =
        if y = x then ((p y : ℝ) : ℂ) else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy
        have ht : ∑ b, σ y b b = 1 := by
          have := hσ y
          rw [Matrix.trace] at this
          simpa [Matrix.diag] using this
        simp only [and_self, if_true, ← Finset.mul_sum, ht, mul_one]
      · simp [hy]
    simp_rw [h1]
    simp
  · simp only [h, if_false]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hy
    · exact absurd (hy.1.symm.trans hy.2) h
    · simp

open WildeQIT WildeQIT.Degradable in
lemma cq_traceLeft {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : X → ℝ) (σ : X → Matrix B B ℂ) :
    QAlgorithms.traceLeft (cqState p σ) = ∑ x, ((p x : ℝ) : ℂ) • σ x := by
  ext b b'
  simp only [QAlgorithms.traceLeft, cqState, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_ite_eq]

open WildeQIT WildeQIT.Degradable in
lemma mi_formula {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : X → ℝ) (σ : X → Matrix B B ℂ) (hσ : ∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) :
    DattaDiscord.mutualInfo (cqState p σ) =
      QAlgorithms.vnEntropy (∑ x, ((p x : ℝ) : ℂ) • σ x) - ∑ x, p x * QAlgorithms.vnEntropy (σ x) := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  have hH : ∀ x, ((((p x : ℝ) : ℂ)) • σ x).IsHermitian := fun x => by
    have := (hσ x).1.1
    rw [Matrix.IsHermitian] at this ⊢
    rw [Matrix.conjTranspose_smul, this]; simp
  have e1 := vn_submatrix (blockDiagonal (fun x => ((p x : ℝ) : ℂ) • σ x))
    (by
      rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
      congr 1; funext x; exact hH x) (Equiv.prodComm X B)
  have e2 := vn_blockDiagonal (fun x => ((p x : ℝ) : ℂ) • σ x) hH
  have e3 : ∀ x, QAlgorithms.vnEntropy (((p x : ℝ) : ℂ) • σ x) * Real.log 2 =
      Real.negMulLog (p x) + p x * (QAlgorithms.vnEntropy (σ x) * Real.log 2) := by
    intro x
    rw [vn_smul _ _ (hσ x).1.1, (hσ x).2]; simp
  have e4 := vn_diagonal p
  unfold DattaDiscord.mutualInfo
  rw [cq_traceRight p σ (fun x => (hσ x).2), cq_traceLeft, cq_eq, sub_mul, add_mul, e4, e1, e2,
    sub_mul]
  simp_rw [e3]
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

open WildeQIT WildeQIT.Degradable in
lemma chan_density {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (ρ : Matrix a a ℂ) (h : IsDensityOperator ρ) :
    (N.apply ρ).PosSemidef ∧ (N.apply ρ).trace = 1 := by
  constructor
  · unfold QChannel.apply
    apply Matrix.posSemidef_sum
    intro i _
    exact h.1.mul_mul_conjTranspose_same (N.K i)
  · unfold QChannel.apply
    rw [Matrix.trace_sum]
    have : ∀ i, (N.K i * ρ * (N.K i)ᴴ).trace = (ρ * ((N.K i)ᴴ * N.K i)).trace := by
      intro i
      rw [Matrix.trace_mul_comm (N.K i * ρ), ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp_rw [this]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, N.complete, mul_one]
    exact h.2

open WildeQIT WildeQIT.Degradable in
lemma wsum_eq {X B : Type} [Fintype X] (lam : ℝ) (p q : X → ℝ) (σ : X → Matrix B B ℂ) :
    ∑ x, (((lam * p x + (1 - lam) * q x : ℝ)) : ℂ) • σ x =
      ((lam : ℝ) : ℂ) • (∑ x, ((p x : ℝ) : ℂ) • σ x) +
      (((1 - lam : ℝ)) : ℂ) • (∑ x, ((q x : ℝ) : ℂ) • σ x) := by
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  push_cast; ring

end P2MAux

open WildeQIT WildeQIT.Degradable P2MAux

theorem solution {X a b : Type} [Fintype X] [DecidableEq X] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (N : QChannel a b) (ρ : X → Matrix a a ℂ)
    (hρ : ∀ x, IsDensityOperator (ρ x)) (p q : FinDist X) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) :
    lam * DattaDiscord.mutualInfo (cqState p.prob fun x => N.apply (ρ x)) +
        (1 - lam) * DattaDiscord.mutualInfo (cqState q.prob fun x => N.apply (ρ x)) ≤
      DattaDiscord.mutualInfo (cqState (fun x => lam * p.prob x + (1 - lam) * q.prob x)
        fun x => N.apply (ρ x)) := by
  have hd : ∀ x, (N.apply (ρ x)).PosSemidef ∧ (N.apply (ρ x)).trace = 1 :=
    fun x => chan_density N _ (hρ x)
  rw [mi_formula _ _ hd, mi_formula _ _ hd, mi_formula _ _ hd]
  rw [wsum_eq]
  have hc := vn_concave (n := b) (ι := Bool) (fun t => if t then lam else 1 - lam)
    (by intro t; cases t <;> simp <;> linarith) (by simp)
    (fun t => if t then ∑ x, ((p.prob x : ℝ) : ℂ) • N.apply (ρ x)
      else ∑ x, ((q.prob x : ℝ) : ℂ) • N.apply (ρ x))
    (by
      intro t
      cases t
      · simp only [Bool.false_eq_true, if_false]
        exact Matrix.posSemidef_sum _ fun x _ => (hd x).1.smul (Complex.zero_le_real.2 (q.nonneg x))
      · simp only [if_true]
        exact Matrix.posSemidef_sum _ fun x _ => (hd x).1.smul (Complex.zero_le_real.2 (p.nonneg x)))
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at hc
  have hsum : ∑ x, (lam * p.prob x + (1 - lam) * q.prob x) * QAlgorithms.vnEntropy (N.apply (ρ x)) =
      lam * ∑ x, p.prob x * QAlgorithms.vnEntropy (N.apply (ρ x)) +
      (1 - lam) * ∑ x, q.prob x * QAlgorithms.vnEntropy (N.apply (ρ x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hsum]
  push_cast at hc ⊢
  linarith
