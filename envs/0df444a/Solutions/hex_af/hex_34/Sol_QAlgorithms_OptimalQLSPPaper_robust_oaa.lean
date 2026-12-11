-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.robust_oaa
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T09:33:54.902359+00:00
-- url     : https://prove2.me/submissions/09b6197f-2557-4b98-9fdd-12fadd0a1ab0

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

set_option autoImplicit false

open scoped Matrix ComplexConjugate ENNReal ComplexOrder
open QAlgorithms QAlgorithms.OptimalQLSPPaper

namespace RobustOAAProof

open scoped Matrix.Norms.L2Operator

private lemma specNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : specNorm A = ‖A‖ := rfl

private lemma specNorm_nonneg' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ specNorm A :=
  norm_nonneg A

private lemma specNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    specNorm (0 : Matrix m n ℂ) = 0 :=
  norm_zero

private lemma specNorm_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : specNorm (A + B) ≤ specNorm A + specNorm B :=
  norm_add_le A B

private lemma specNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : specNorm (A - B) ≤ specNorm A + specNorm B :=
  norm_sub_le A B

private lemma specNorm_mul_le {m n l : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    specNorm (A * B) ≤ specNorm A * specNorm B :=
  Matrix.l2_opNorm_mul A B

private lemma specNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℂ) : specNorm Aᴴ = specNorm A :=
  Matrix.l2_opNorm_conjTranspose A

private lemma specNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix m n ℂ) : specNorm (c • A) = ‖c‖ * specNorm A :=
  norm_smul c A

private lemma specNorm_real_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℝ) (A : Matrix m n ℂ) : specNorm ((r : ℂ) • A) = |r| * specNorm A := by
  rw [specNorm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma specNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    specNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  rw [specNorm_eq_norm, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h1 : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 : Matrix ι ι ℂ) x = x := by
    change act (1 : Matrix ι ι ℂ) x = x
    simp [act]
  rw [h1, one_mul]

private lemma specNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    specNorm U ≤ 1 := by
  rw [specNorm_eq_norm, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖act U x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact le_of_eq (act_norm_of_mem_unitaryGroup hU x)

private def blockOf {κ ι : Type*} (z0 : κ) (A : Matrix (κ × ι) (κ × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => A (z0, i) (z0, j)

private lemma specNorm_blockOf_le {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) (A : Matrix (κ × ι) (κ × ι) ℂ) :
    specNorm (blockOf z0 A) ≤ specNorm A := by
  rw [specNorm_eq_norm, specNorm_eq_norm, Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let xLift : EuclideanSpace ℂ (κ × ι) :=
    WithLp.toLp 2 (fun p : κ × ι => if p.1 = z0 then x p.2 else 0)
  have hx_sq : ‖xLift‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z0]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [xLift]
    · intro z _ hz
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [xLift, hz]
    · intro hmem
      exact absurd (Finset.mem_univ z0) hmem
  have hx_norm : ‖xLift‖ = ‖x‖ := by
    nlinarith [norm_nonneg xLift, norm_nonneg x]
  have hact : ∀ i : ι,
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x) i =
        (Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift) (z0, i) := by
    intro i
    change (act (blockOf z0 A) x) i = (act A xLift) (z0, i)
    simp only [act, Matrix.mulVec, dotProduct, blockOf, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [xLift]
    · intro z _ hz
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [xLift, hz]
    · intro hmem
      exact absurd (Finset.mem_univ z0) hmem
  have h_le_sq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hcoord : ∀ i : ι,
        ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x) i‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift) (z0, i)‖ ^ 2 := by
      intro i
      rw [hact i]
    simp_rw [hcoord]
    let g : κ → ℝ := fun z =>
      ∑ i : ι, ‖(Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift) (z, i)‖ ^ 2
    change g z0 ≤ ∑ z ∈ Finset.univ, g z
    exact Finset.single_le_sum (f := g) (fun z _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (Finset.mem_univ z0)
  have h_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x‖ ≤
      ‖Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift‖ := by
    by_contra hlt
    push Not at hlt
    have hsq : ‖Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift‖ ^ 2 <
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x‖ ^ 2 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift)]
    linarith
  exact le_trans h_le (by
    simpa [hx_norm] using ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A) xLift)

private def headTailEquiv (a n : ℕ) :
    Qubits (a + 1) × Fin n ≃ Bool × (Qubits a × Fin n) where
  toFun p := (p.1 0, (Fin.tail p.1, p.2))
  invFun q := (Fin.cons q.1 q.2.1, q.2.2)
  left_inv p := Prod.ext (Fin.cons_self_tail p.1) rfl
  right_inv q := by
    rcases q with ⟨b, z, i⟩
    dsimp
    rw [Fin.cons_zero, Fin.tail_cons]

private lemma headTailEquiv_zeroAnc (a n : ℕ) (i : Fin n) :
    headTailEquiv a n (zeroAnc (a + 1), i) = (false, (zeroAnc a, i)) :=
  Prod.ext rfl (Prod.ext (by funext j; rfl) rfl)

private def oaaLayout (a n : ℕ) : Qubits (a + 1) × Fin n ≃ BlockSlot a n 0 × Fin 2 :=
  (headTailEquiv a n).trans
    ((Equiv.prodComm Bool (BlockSlot a n 0)).trans
      (Equiv.prodCongr (Equiv.refl (BlockSlot a n 0)) finTwoEquiv.symm))

private noncomputable def diluteMat (s : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool =>
    match a, b with
    | false, false => (s : ℂ)
    | false, true => -((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ)
    | true, false => ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ)
    | true, true => (s : ℂ)

private lemma diluteMat_mem_unitary {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    diluteMat s ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  ext a b
  cases a <;> cases b <;>
    simp [diluteMat, Matrix.mul_apply, Matrix.star_apply, Complex.conj_ofReal]
  · norm_cast; nlinarith [hsq]
  · ring
  · ring
  · norm_cast; nlinarith [hsq]

private lemma kronecker_apply' {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ)
    (i₁ : l) (i₂ : n) (j₁ : m) (j₂ : p) :
    Matrix.kronecker A B (i₁, i₂) (j₁, j₂) = A i₁ j₁ * B i₂ j₂ :=
  rfl

private lemma kronecker_mul_kronecker {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) (A' : Matrix l' m' ℂ) (B' : Matrix m' n' ℂ) :
    Matrix.kronecker A A' * Matrix.kronecker B B' = Matrix.kronecker (A * B) (A' * B') :=
  (Matrix.mul_kronecker_mul A B A' B').symm

private lemma kronecker_conjTranspose {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (Matrix.kronecker A B)ᴴ = Matrix.kronecker Aᴴ Bᴴ :=
  Matrix.conjTranspose_kronecker A B

private lemma submatrix_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix κ κ ℂ}
    (hM : M ∈ Matrix.unitaryGroup κ ℂ) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, show (M.submatrix e e)ᴴ = Mᴴ.submatrix e e from rfl,
    Matrix.submatrix_mul_equiv M Mᴴ e e e, ← Matrix.star_eq_conjTranspose, hM,
    Matrix.submatrix_one_equiv]

private def liftBool {a n : ℕ} (A : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) :
    Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ :=
  (Matrix.kronecker (1 : Matrix Bool Bool ℂ) A).submatrix
    (headTailEquiv a n) (headTailEquiv a n)

private lemma liftBool_star {a n : ℕ} (A : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) :
    liftBool (star A) = star (liftBool A) := by
  have h1 : (Matrix.kronecker (1 : Matrix Bool Bool ℂ) A)ᴴ =
      Matrix.kronecker (1 : Matrix Bool Bool ℂ) Aᴴ := by
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one]
  change (Matrix.kronecker (1 : Matrix Bool Bool ℂ) Aᴴ).submatrix
      (headTailEquiv a n) (headTailEquiv a n) =
    ((Matrix.kronecker (1 : Matrix Bool Bool ℂ) A).submatrix
      (headTailEquiv a n) (headTailEquiv a n))ᴴ
  rw [← h1]
  rfl

private lemma query_mat_eq {a n : ℕ}
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) (adj : Bool) :
    FiniteOracleStep.mat O
        (FiniteOracleStep.query (J := BlockSlot a n) (allowControl := fun _ => true)
          0 adj 2 (oaaLayout a n)) =
      liftBool (if adj then star (O 0) else O 0) := by
  ext p q
  simp only [FiniteOracleStep.mat, liftBool, Matrix.submatrix_apply]
  have hp1 : (oaaLayout a n p).1 = (Fin.tail p.1, p.2) := rfl
  have hq1 : (oaaLayout a n q).1 = (Fin.tail q.1, q.2) := rfl
  have hp2 : (oaaLayout a n p).2 = finTwoEquiv.symm (p.1 0) := rfl
  have hq2 : (oaaLayout a n q).2 = finTwoEquiv.symm (q.1 0) := rfl
  rw [← Prod.eta (oaaLayout a n p), ← Prod.eta (oaaLayout a n q), hp1, hq1, hp2, hq2,
    kronecker_apply']
  have hp' : headTailEquiv a n p = (p.1 0, (Fin.tail p.1, p.2)) := rfl
  have hq' : headTailEquiv a n q = (q.1 0, (Fin.tail q.1, q.2)) := rfl
  rw [hp', hq', kronecker_apply', Matrix.one_apply, Matrix.one_apply]
  simp only [finTwoEquiv.symm.injective.eq_iff, mul_comm]

private noncomputable def diluteGate (a n : ℕ) (s : ℝ) :
    Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ :=
  (Matrix.kronecker (diluteMat s) (1 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)).submatrix
    (headTailEquiv a n) (headTailEquiv a n)

private lemma diluteGate_mem_unitary (a n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    diluteGate a n s ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ :=
  submatrix_mem_unitary (headTailEquiv a n)
    (Matrix.kronecker_mem_unitary (diluteMat_mem_unitary hs0 hs1) (one_mem _))

private def reflP (a n : ℕ) :
    Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ :=
  Matrix.diagonal fun p => if p.1 = zeroAnc (a + 1) then (1 : ℂ) else -1

private def negReflP (a n : ℕ) :
    Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ :=
  Matrix.diagonal fun p => if p.1 = zeroAnc (a + 1) then (-1 : ℂ) else 1

private lemma reflP_mem_unitary (a n : ℕ) :
    reflP a n ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, reflP,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp; split_ifs <;> norm_num
  · simp [hpq]

private lemma negReflP_mem_unitary (a n : ℕ) :
    negReflP a n ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, negReflP,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp; split_ifs <;> norm_num
  · simp [hpq]

private lemma negReflP_eq_neg_reflP (a n : ℕ) : negReflP a n = -reflP a n := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [negReflP, reflP]; split_ifs <;> norm_num
  · simp [negReflP, reflP, hpq]

private noncomputable def cW (a n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n) :=
  [ .query 0 false 2 (oaaLayout a n),
    .known ⟨diluteGate a n s, diluteGate_mem_unitary a n hs0 hs1⟩ ]

private noncomputable def cWAdj (a n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n) :=
  [ .known ⟨star (diluteGate a n s), Unitary.star_mem (diluteGate_mem_unitary a n hs0 hs1)⟩,
    .query 0 true 2 (oaaLayout a n) ]

private noncomputable def cG (a n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n) :=
  [ .known ⟨reflP a n, reflP_mem_unitary a n⟩ ] ++ cWAdj a n s hs0 hs1 ++
    [ .known ⟨negReflP a n, negReflP_mem_unitary a n⟩ ] ++ cW a n s hs0 hs1

private noncomputable def cPow (a n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ℕ → FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)
  | 0 => []
  | k + 1 => cPow a n s hs0 hs1 k ++ cG a n s hs0 hs1

private noncomputable def cOAA (a n m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n) :=
  cW a n s hs0 hs1 ++ cPow a n s hs0 hs1 m

private lemma circuit_unitary_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (c₁ ++ c₂).unitary O = c₂.unitary O * c₁.unitary O := by
  simp only [FiniteOracleCircuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private lemma circuit_queryCount_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (k : Fin r) :
    (c₁ ++ c₂).queryCount k = c₁.queryCount k + c₂.queryCount k := by
  simp only [FiniteOracleCircuit.queryCount, List.countP_append]

private lemma cW_unitary {a n : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) :
    (cW a n s hs0 hs1).unitary O =
      (Matrix.kronecker (diluteMat s) (O 0)).submatrix (headTailEquiv a n) (headTailEquiv a n) := by
  simp only [cW, FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
  change FiniteOracleStep.mat O
      (.known ⟨diluteGate a n s, diluteGate_mem_unitary a n hs0 hs1⟩) *
    FiniteOracleStep.mat O
      (FiniteOracleStep.query (J := BlockSlot a n) (allowControl := fun _ => true)
        0 false 2 (oaaLayout a n)) = _
  rw [query_mat_eq]
  simp only [FiniteOracleStep.mat, Bool.false_eq_true, ↓reduceIte, diluteGate, liftBool]
  rw [Matrix.submatrix_mul_equiv _ _ (headTailEquiv a n) (headTailEquiv a n) (headTailEquiv a n),
    kronecker_mul_kronecker, mul_one, one_mul]

private lemma cW_blockOf {a n : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) :
    blockOf (zeroAnc (a + 1)) ((cW a n s hs0 hs1).unitary O) =
      (s : ℂ) • blockOf (zeroAnc a) (O 0) := by
  rw [cW_unitary]
  ext i j
  simp only [blockOf, Matrix.of_apply, Matrix.submatrix_apply, headTailEquiv_zeroAnc,
    Matrix.smul_apply, smul_eq_mul]
  rw [kronecker_apply']
  rfl

private lemma cW_mem_unitary {a n : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ}
    (hO : O 0 ∈ Matrix.unitaryGroup (BlockSlot a n 0) ℂ) :
    (cW a n s hs0 hs1).unitary O ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
  rw [cW_unitary]
  exact submatrix_mem_unitary (headTailEquiv a n)
    (Matrix.kronecker_mem_unitary (diluteMat_mem_unitary hs0 hs1) hO)

private lemma cWAdj_unitary {a n : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) :
    (cWAdj a n s hs0 hs1).unitary O = star ((cW a n s hs0 hs1).unitary O) := by
  have h1 : (cWAdj a n s hs0 hs1).unitary O =
      liftBool (star (O 0)) * star (diluteGate a n s) := by
    simp only [cWAdj, FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
    change FiniteOracleStep.mat O
        (FiniteOracleStep.query (J := BlockSlot a n) (allowControl := fun _ => true)
          0 true 2 (oaaLayout a n)) *
      FiniteOracleStep.mat O
        (.known ⟨star (diluteGate a n s), Unitary.star_mem (diluteGate_mem_unitary a n hs0 hs1)⟩) = _
    rw [query_mat_eq]
    simp [FiniteOracleStep.mat]
  have h2 : (cW a n s hs0 hs1).unitary O = diluteGate a n s * liftBool (O 0) := by
    simp only [cW, FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
    change FiniteOracleStep.mat O
        (.known ⟨diluteGate a n s, diluteGate_mem_unitary a n hs0 hs1⟩) *
      FiniteOracleStep.mat O
        (FiniteOracleStep.query (J := BlockSlot a n) (allowControl := fun _ => true)
          0 false 2 (oaaLayout a n)) = _
    rw [query_mat_eq]
    simp [FiniteOracleStep.mat]
  rw [h1, h2, liftBool_star, star_mul]

private lemma cG_unitary {a n : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) :
    (cG a n s hs0 hs1).unitary O =
      -((cW a n s hs0 hs1).unitary O * reflP a n *
          star ((cW a n s hs0 hs1).unitary O) * reflP a n) := by
  have hcG : cG a n s hs0 hs1 =
      ([ .known ⟨reflP a n, reflP_mem_unitary a n⟩ ] ++ cWAdj a n s hs0 hs1) ++
        ([ .known ⟨negReflP a n, negReflP_mem_unitary a n⟩ ] ++ cW a n s hs0 hs1) := by
    simp [cG, List.append_assoc]
  rw [hcG, circuit_unitary_append, circuit_unitary_append, circuit_unitary_append]
  have h1 : FiniteOracleCircuit.unitary
      ([FiniteOracleStep.known (J := BlockSlot a n) (allowControl := fun _ => true)
        ⟨reflP a n, reflP_mem_unitary a n⟩] :
        FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)) O =
      reflP a n := by
    simp [FiniteOracleCircuit.unitary, FiniteOracleStep.mat]
  have h2 : FiniteOracleCircuit.unitary
      ([FiniteOracleStep.known (J := BlockSlot a n) (allowControl := fun _ => true)
        ⟨negReflP a n, negReflP_mem_unitary a n⟩] :
        FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)) O =
      negReflP a n := by
    simp [FiniteOracleCircuit.unitary, FiniteOracleStep.mat]
  rw [h1, h2, cWAdj_unitary, negReflP_eq_neg_reflP]
  simp only [neg_mul, mul_neg, mul_assoc]

private lemma cG_mem_unitary {a n : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ}
    (hO : O 0 ∈ Matrix.unitaryGroup (BlockSlot a n 0) ℂ) :
    (cG a n s hs0 hs1).unitary O ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
  have hcG : cG a n s hs0 hs1 =
      ([ .known ⟨reflP a n, reflP_mem_unitary a n⟩ ] ++ cWAdj a n s hs0 hs1) ++
        ([ .known ⟨negReflP a n, negReflP_mem_unitary a n⟩ ] ++ cW a n s hs0 hs1) := by
    simp [cG, List.append_assoc]
  rw [hcG, circuit_unitary_append, circuit_unitary_append, circuit_unitary_append]
  have hW := cW_mem_unitary s hs0 hs1 hO
  have h1 : FiniteOracleCircuit.unitary
      ([FiniteOracleStep.known (J := BlockSlot a n) (allowControl := fun _ => true)
        ⟨reflP a n, reflP_mem_unitary a n⟩] :
        FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)) O ∈
      Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
    simpa [FiniteOracleCircuit.unitary, FiniteOracleStep.mat] using reflP_mem_unitary a n
  have h2 : FiniteOracleCircuit.unitary
      ([FiniteOracleStep.known (J := BlockSlot a n) (allowControl := fun _ => true)
        ⟨negReflP a n, negReflP_mem_unitary a n⟩] :
        FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)) O ∈
      Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
    simpa [FiniteOracleCircuit.unitary, FiniteOracleStep.mat] using negReflP_mem_unitary a n
  have hWadj : (cWAdj a n s hs0 hs1).unitary O ∈
      Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
    rw [cWAdj_unitary]
    exact Unitary.star_mem hW
  exact mul_mem (mul_mem hW h2) (mul_mem hWadj h1)

private lemma cPow_unitary (a n m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) :
    (cPow a n s hs0 hs1 m).unitary O = ((cG a n s hs0 hs1).unitary O) ^ m := by
  induction m with
  | zero =>
      simp [cPow, FiniteOracleCircuit.unitary]
  | succ k ih =>
      rw [cPow, circuit_unitary_append, ih, pow_succ']

private lemma cOAA_unitary (a n m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) :
    (cOAA a n m s hs0 hs1).unitary O =
      ((cG a n s hs0 hs1).unitary O) ^ m * (cW a n s hs0 hs1).unitary O := by
  rw [cOAA, circuit_unitary_append, cPow_unitary]

private lemma cOAA_mem_unitary (a n m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ}
    (hO : O 0 ∈ Matrix.unitaryGroup (BlockSlot a n 0) ℂ) :
    (cOAA a n m s hs0 hs1).unitary O ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
  rw [cOAA_unitary]
  exact mul_mem (pow_mem (cG_mem_unitary s hs0 hs1 hO) m) (cW_mem_unitary s hs0 hs1 hO)

private lemma cW_queryCount (a n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (cW a n s hs0 hs1).queryCount 0 = 1 := by
  simp [cW, FiniteOracleCircuit.queryCount]

private lemma cWAdj_queryCount (a n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (cWAdj a n s hs0 hs1).queryCount 0 = 1 := by
  simp [cWAdj, FiniteOracleCircuit.queryCount]

private lemma cG_queryCount (a n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (cG a n s hs0 hs1).queryCount 0 = 2 := by
  have hcG : cG a n s hs0 hs1 =
      ([ .known ⟨reflP a n, reflP_mem_unitary a n⟩ ] ++ cWAdj a n s hs0 hs1) ++
        ([ .known ⟨negReflP a n, negReflP_mem_unitary a n⟩ ] ++ cW a n s hs0 hs1) := by
    simp [cG, List.append_assoc]
  rw [hcG, circuit_queryCount_append, circuit_queryCount_append, circuit_queryCount_append,
    cWAdj_queryCount, cW_queryCount]
  simp [FiniteOracleCircuit.queryCount]

private lemma cPow_queryCount (a n m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (cPow a n s hs0 hs1 m).queryCount 0 = 2 * m := by
  induction m with
  | zero => simp [cPow, FiniteOracleCircuit.queryCount]
  | succ k ih =>
      rw [cPow, circuit_queryCount_append, ih, cG_queryCount]
      omega

private lemma cOAA_queryCount (a n m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (cOAA a n m s hs0 hs1).queryCount 0 = 2 * m + 1 := by
  rw [cOAA, circuit_queryCount_append, cW_queryCount, cPow_queryCount]
  omega

private def projPi {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (z0 : κ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.diagonal fun p => if p.1 = z0 then (1 : ℂ) else 0

private def embedBlock {κ ι : Type*} [DecidableEq κ] (z0 : κ) (A : Matrix ι ι ℂ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.of fun p q => if p.1 = z0 ∧ q.1 = z0 then A p.2 q.2 else 0

private lemma reflP_eq_two_smul_projPi_sub_one (a n : ℕ) :
    reflP a n = (2 : ℂ) • projPi (zeroAnc (a + 1)) - 1 := by
  ext p q
  by_cases hpq : p = q <;> simp [reflP, projPi, hpq]
  split_ifs <;> norm_num

private lemma projPi_mul_projPi {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) :
    projPi (ι := ι) z0 * projPi z0 = projPi z0 := by
  rw [projPi, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q <;> simp [hpq]

private lemma projPi_conjTranspose {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (z0 : κ) :
    (projPi (ι := ι) z0)ᴴ = projPi z0 := by
  rw [projPi, Matrix.diagonal_conjTranspose]
  ext p q
  by_cases hpq : p = q <;> simp [hpq]

private lemma projPi_mul_embedBlock {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) (A : Matrix ι ι ℂ) :
    projPi z0 * embedBlock z0 A = embedBlock z0 A := by
  ext p q
  rw [projPi, Matrix.diagonal_mul]
  simp only [embedBlock, Matrix.of_apply]
  by_cases hp : p.1 = z0 <;> by_cases hq : q.1 = z0 <;> simp [hp, hq]

private lemma embedBlock_mul_projPi {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) (A : Matrix ι ι ℂ) :
    embedBlock z0 A * projPi z0 = embedBlock z0 A := by
  ext p q
  rw [projPi, Matrix.mul_diagonal]
  simp only [embedBlock, Matrix.of_apply]
  by_cases hp : p.1 = z0 <;> by_cases hq : q.1 = z0 <;> simp [hp, hq]

private lemma embedBlock_add {κ ι : Type*} [DecidableEq κ] (z0 : κ) (A B : Matrix ι ι ℂ) :
    embedBlock z0 (A + B) = embedBlock z0 A + embedBlock z0 B := by
  ext p q
  simp only [embedBlock, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

private lemma embedBlock_sub {κ ι : Type*} [DecidableEq κ] (z0 : κ) (A B : Matrix ι ι ℂ) :
    embedBlock z0 (A - B) = embedBlock z0 A - embedBlock z0 B := by
  ext p q
  simp only [embedBlock, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

private lemma embedBlock_smul {κ ι : Type*} [DecidableEq κ] (z0 : κ) (c : ℂ)
    (A : Matrix ι ι ℂ) :
    embedBlock z0 (c • A) = c • embedBlock z0 A := by
  ext p q
  simp only [embedBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma embedBlock_one {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (z0 : κ) :
    embedBlock z0 (1 : Matrix ι ι ℂ) = projPi z0 := by
  ext p q
  rcases p with ⟨a, i⟩
  rcases q with ⟨b, j⟩
  simp only [embedBlock, projPi, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Prod.ext_iff]
  by_cases ha : a = z0 <;> by_cases hb : b = z0 <;> by_cases hij : i = j <;>
    simp [ha, hb, hij]
  all_goals exact Ne.symm hb

private lemma embedBlock_mul {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) (A B : Matrix ι ι ℂ) :
    embedBlock z0 (A * B) = embedBlock z0 A * embedBlock z0 B := by
  ext p q
  simp only [embedBlock, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
  · by_cases hp : p.1 = z0 <;> by_cases hq : q.1 = z0 <;> simp [hp, hq]
  · intro z _ hz
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hz]
  · intro hmem
    exact absurd (Finset.mem_univ z0) hmem

private lemma embedBlock_conjTranspose {κ ι : Type*} [DecidableEq κ] (z0 : κ)
    (A : Matrix ι ι ℂ) :
    (embedBlock z0 A)ᴴ = embedBlock z0 (Aᴴ) := by
  ext p q
  simp only [embedBlock, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hp : p.1 = z0 <;> by_cases hq : q.1 = z0 <;> simp [hp, hq]

private lemma projPi_mul_self_mul_projPi {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) (X : Matrix (κ × ι) (κ × ι) ℂ) :
    projPi z0 * X * projPi z0 = embedBlock z0 (blockOf z0 X) := by
  ext p q
  rcases p with ⟨a, i⟩
  rcases q with ⟨b, j⟩
  rw [projPi, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases ha : a = z0 <;> by_cases hb : b = z0 <;>
    simp [blockOf, embedBlock, ha, hb]

private lemma blockOf_embedBlock {κ ι : Type*} [DecidableEq κ] (z0 : κ) (A : Matrix ι ι ℂ) :
    blockOf z0 (embedBlock z0 A) = A := by
  ext i j
  simp [blockOf, embedBlock]

private lemma blockOf_projPi_mul_projPi {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) (X : Matrix (κ × ι) (κ × ι) ℂ) :
    blockOf z0 (projPi z0 * X * projPi z0) = blockOf z0 X := by
  rw [projPi_mul_self_mul_projPi, blockOf_embedBlock]

private def polyPair {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    ℕ → Matrix ι ι ℂ × Matrix ι ι ℂ
  | 0 => (0, 1)
  | k + 1 =>
      let prev := polyPair X k
      let nextA := prev.1 + (2 : ℂ) • (X * prev.2)
      let nextB := prev.2 - (2 : ℂ) • (Xᴴ * nextA)
      (nextA, nextB)

private def polyA {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k : ℕ) :
    Matrix ι ι ℂ :=
  (polyPair X k).1

private def polyB {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k : ℕ) :
    Matrix ι ι ℂ :=
  (polyPair X k).2

private def blockPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k : ℕ) :
    Matrix ι ι ℂ :=
  polyA X k + X * polyB X k

private lemma polyA_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    polyA X 0 = 0 := rfl

private lemma polyB_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    polyB X 0 = 1 := rfl

private lemma polyA_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k : ℕ) :
    polyA X (k + 1) = polyA X k + (2 : ℂ) • (X * polyB X k) := rfl

private lemma polyB_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k : ℕ) :
    polyB X (k + 1) = polyB X k - (2 : ℂ) • (Xᴴ * polyA X (k + 1)) := rfl

private lemma oaa_iterate_pow {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) {W : Matrix (κ × ι) (κ × ι) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (κ × ι) ℂ) (k : ℕ) :
    let P := projPi (ι := ι) z0
    let R := (2 : ℂ) • P - 1
    let G := -(W * R * Wᴴ * R)
    let M := blockOf z0 W
    G ^ k * (W * P) = P * embedBlock z0 (polyA M k) + (W * P) * embedBlock z0 (polyB M k) := by
  intro P R G M
  have hWW : W * Wᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hW
    simpa [Matrix.star_eq_conjTranspose] using h
  have hWW' : Wᴴ * W = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hW
    simpa [Matrix.star_eq_conjTranspose] using h
  have hPP : P * P = P := projPi_mul_projPi z0
  have hPWP : P * W * P = embedBlock z0 M := projPi_mul_self_mul_projPi z0 W
  have hP_herm : Pᴴ = P := projPi_conjTranspose z0
  have hPWstarP : P * Wᴴ * P = embedBlock z0 Mᴴ := by
    calc
      P * Wᴴ * P = Pᴴ * Wᴴ * Pᴴ := by rw [hP_herm]
      _ = (P * W * P)ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (embedBlock z0 M)ᴴ := by rw [hPWP]
      _ = embedBlock z0 Mᴴ := embedBlock_conjTranspose z0 M
  have hG_expand : G = -1 + (2 : ℂ) • P + (2 : ℂ) • (W * P * Wᴴ) -
      (4 : ℂ) • (W * P * Wᴴ * P) := by
    have hWRW : W * R * Wᴴ = (2 : ℂ) • (W * P * Wᴴ) - 1 := by
      simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hWW]
    dsimp only [G]
    rw [hWRW]
    simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    module
  have hGP : G * P = P - (W * P) * embedBlock z0 ((2 : ℂ) • Mᴴ) := by
    rw [hG_expand]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hPP]
    have h1 : W * P * Wᴴ * P = W * (P * Wᴴ * P) := by simp only [Matrix.mul_assoc]
    have h2 : W * (P * Wᴴ * P) * P = W * (P * Wᴴ * P) := by
      calc
        W * (P * Wᴴ * P) * P = W * (P * Wᴴ * (P * P)) := by simp only [Matrix.mul_assoc]
        _ = W * (P * Wᴴ * P) := by rw [hPP]
    rw [h1, h2, hPWstarP]
    have htwo : -(P) + (2 : ℂ) • P = P := by module
    have hfour : (2 : ℂ) • (W * embedBlock z0 Mᴴ) - (4 : ℂ) • (W * embedBlock z0 Mᴴ) =
        -(W * P * embedBlock z0 ((2 : ℂ) • Mᴴ)) := by
      have hw : W * P * embedBlock z0 Mᴴ = W * embedBlock z0 Mᴴ := by
        rw [Matrix.mul_assoc, projPi_mul_embedBlock]
      rw [← hw, embedBlock_smul, Matrix.mul_smul]
      module
    calc
      -P + (2 : ℂ) • P + (2 : ℂ) • (W * embedBlock z0 Mᴴ) - (4 : ℂ) • (W * embedBlock z0 Mᴴ)
          = (-P + (2 : ℂ) • P) + ((2 : ℂ) • (W * embedBlock z0 Mᴴ) -
              (4 : ℂ) • (W * embedBlock z0 Mᴴ)) := by abel
      _ = P + -(W * P * embedBlock z0 ((2 : ℂ) • Mᴴ)) := by rw [htwo, hfour]
      _ = P - W * P * embedBlock z0 ((2 : ℂ) • Mᴴ) := sub_eq_add_neg _ _
  have hGWP : G * (W * P) =
      W * P + P * embedBlock z0 ((2 : ℂ) • M) -
        (W * P) * embedBlock z0 ((4 : ℂ) • (Mᴴ * M)) := by
    rw [hG_expand]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.smul_mul]
    have t1 : P * (W * P) = embedBlock z0 M := by simpa [Matrix.mul_assoc] using hPWP
    have t2 : W * P * Wᴴ * (W * P) = W * P := by
      calc
        W * P * Wᴴ * (W * P) = W * P * (Wᴴ * W) * P := by simp [Matrix.mul_assoc]
        _ = W * (P * P) := by rw [hWW']; simp [Matrix.mul_assoc]
        _ = W * P := by rw [hPP]
    have t3 : W * P * Wᴴ * P * (W * P) = W * P * embedBlock z0 (Mᴴ * M) := by
      calc
        W * P * Wᴴ * P * (W * P) = W * (P * Wᴴ * P) * (P * W * P) := by
          calc
            W * P * Wᴴ * P * (W * P) = W * P * Wᴴ * (P * P) * (W * P) := by rw [hPP]
            _ = W * (P * Wᴴ * P) * (P * W * P) := by simp [Matrix.mul_assoc]
        _ = W * embedBlock z0 Mᴴ * embedBlock z0 M := by rw [hPWstarP, hPWP]
        _ = W * (P * embedBlock z0 Mᴴ) * embedBlock z0 M := by rw [projPi_mul_embedBlock]
        _ = W * P * (embedBlock z0 Mᴴ * embedBlock z0 M) := by simp [Matrix.mul_assoc]
        _ = W * P * embedBlock z0 (Mᴴ * M) := by rw [embedBlock_mul]
    rw [t1, t2, t3]
    have hwp : -(W * P) + (2 : ℂ) • (W * P) = W * P := by module
    have hpm : (2 : ℂ) • embedBlock z0 M = P * embedBlock z0 ((2 : ℂ) • M) := by
      rw [embedBlock_smul, Matrix.mul_smul, projPi_mul_embedBlock]
    have hfour : (4 : ℂ) • (W * P * embedBlock z0 (Mᴴ * M)) =
        W * P * embedBlock z0 ((4 : ℂ) • (Mᴴ * M)) := by
      rw [embedBlock_smul, Matrix.mul_smul]
    calc
      -(W * P) + (2 : ℂ) • embedBlock z0 M + (2 : ℂ) • (W * P) -
          (4 : ℂ) • (W * P * embedBlock z0 (Mᴴ * M))
          = (-(W * P) + (2 : ℂ) • (W * P)) + (2 : ℂ) • embedBlock z0 M -
              (4 : ℂ) • (W * P * embedBlock z0 (Mᴴ * M)) := by abel
      _ = W * P + P * embedBlock z0 ((2 : ℂ) • M) -
            W * P * embedBlock z0 ((4 : ℂ) • (Mᴴ * M)) := by rw [hwp, hpm, hfour]
  induction k with
  | zero =>
      simp only [pow_zero, Matrix.one_mul, polyA_zero, polyB_zero, embedBlock_one]
      have hz : embedBlock (κ := κ) z0 (0 : Matrix ι ι ℂ) = 0 := by
        ext p q; simp [embedBlock]
      rw [hz, Matrix.mul_zero, zero_add, Matrix.mul_assoc, hPP]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_add, ← Matrix.mul_assoc G P, hGP,
        ← Matrix.mul_assoc G (W * P), hGWP]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, ← embedBlock_mul]
      have hA : P * embedBlock z0 (polyA M k) + P * embedBlock z0 ((2 : ℂ) • M * polyB M k) =
          P * embedBlock z0 (polyA M (k + 1)) := by
        rw [Matrix.smul_mul]
        rw [polyA_succ, embedBlock_add, Matrix.mul_add, embedBlock_smul, Matrix.mul_smul]
      have hB : W * (P * embedBlock z0 (polyB M k)) -
          W * (P * embedBlock z0 ((2 : ℂ) • Mᴴ * polyA M k)) -
          W * (P * embedBlock z0 ((4 : ℂ) • (Mᴴ * M) * polyB M k)) =
          W * (P * embedBlock z0 (polyB M (k + 1))) := by
        rw [polyB_succ, polyA_succ]
        simp only [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc,
          embedBlock_sub, embedBlock_add, embedBlock_smul, Matrix.mul_sub]
        module
      rw [← hA, ← hB]
      abel

private lemma blockOf_oaa_iterate {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) {W : Matrix (κ × ι) (κ × ι) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (κ × ι) ℂ) (k : ℕ) :
    let P := projPi (ι := ι) z0
    let R := (2 : ℂ) • P - 1
    let G := -(W * R * Wᴴ * R)
    blockOf z0 (G ^ k * W) = blockPoly (blockOf z0 W) k := by
  intro P R G
  have hpow := oaa_iterate_pow z0 hW k
  change G ^ k * (W * P) = P * embedBlock z0 (polyA (blockOf z0 W) k) +
    (W * P) * embedBlock z0 (polyB (blockOf z0 W) k) at hpow
  calc
    blockOf z0 (G ^ k * W) = blockOf z0 (P * (G ^ k * W) * P) :=
      (blockOf_projPi_mul_projPi z0 (G ^ k * W)).symm
    _ = blockOf z0 (P * (G ^ k * (W * P))) := by simp only [Matrix.mul_assoc]
    _ = blockOf z0 (P * (P * embedBlock z0 (polyA (blockOf z0 W) k) +
          (W * P) * embedBlock z0 (polyB (blockOf z0 W) k))) := by rw [hpow]
    _ = blockOf z0 (embedBlock z0 (blockPoly (blockOf z0 W) k)) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc P P, projPi_mul_projPi, projPi_mul_embedBlock,
        ← Matrix.mul_assoc P (W * P), ← Matrix.mul_assoc P W P, projPi_mul_self_mul_projPi,
        ← embedBlock_mul, blockPoly, embedBlock_add]
    _ = blockPoly (blockOf z0 W) k := blockOf_embedBlock z0 _

private lemma ideal_trig_ab {n : ℕ} (theta : ℝ) (hcos : Real.cos theta ≠ 0)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : ℕ) :
    let M0 : Matrix (Fin n) (Fin n) ℂ := ((Real.sin theta : ℝ) : ℂ) • U
    polyA M0 k = ((Real.sin (2 * (k : ℝ) * theta) / Real.cos theta : ℝ) : ℂ) • U ∧
      polyB M0 k =
        ((Real.cos ((2 * (k : ℝ) + 1) * theta) / Real.cos theta : ℝ) : ℂ) •
          (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro M0
  have hUU : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using h
  induction k with
  | zero =>
      constructor
      · simp [polyA_zero]
      · simp [polyB_zero, div_self hcos]
  | succ k ih =>
      rcases ih with ⟨ihA, ihB⟩
      have hsin_step :
          Real.sin (2 * (k : ℝ) * theta) +
            2 * Real.sin theta * Real.cos ((2 * (k : ℝ) + 1) * theta) =
            Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta) := by
        have h1 : Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta) =
            Real.sin ((2 * (k : ℝ) + 1) * theta + theta) := by
          congr 1; push_cast; ring
        have h2 : Real.sin (2 * (k : ℝ) * theta) =
            Real.sin ((2 * (k : ℝ) + 1) * theta - theta) := by
          congr 1; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      have hA_succ :
          polyA M0 (k + 1) =
            ((Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta) / Real.cos theta : ℝ) : ℂ) • U := by
        rw [polyA_succ, ihA, ihB]
        simp only [M0, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← add_smul]
        congr 1
        have hreal :
            Real.sin (2 * (k : ℝ) * theta) / Real.cos theta +
              2 * (Real.cos ((2 * (k : ℝ) + 1) * theta) / Real.cos theta * Real.sin theta) =
              Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta) / Real.cos theta := by
          rw [show Real.sin (2 * (k : ℝ) * theta) / Real.cos theta +
              2 * (Real.cos ((2 * (k : ℝ) + 1) * theta) / Real.cos theta * Real.sin theta) =
              (Real.sin (2 * (k : ℝ) * theta) +
                2 * Real.sin theta * Real.cos ((2 * (k : ℝ) + 1) * theta)) / Real.cos theta by ring,
            hsin_step]
        exact_mod_cast hreal
      have hcos_step :
          Real.cos ((2 * (k : ℝ) + 1) * theta) -
            2 * Real.sin theta * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta) =
            Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * theta) := by
        have h1 : Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * theta) =
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * theta + theta) := by
          congr 1; push_cast; ring
        have h2 : Real.cos ((2 * (k : ℝ) + 1) * theta) =
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * theta - theta) := by
          congr 1; push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      have hB_succ :
          polyB M0 (k + 1) =
            ((Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * theta) / Real.cos theta : ℝ) : ℂ) •
              (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [polyB_succ, ihB, hA_succ]
        have hM0_star : M0ᴴ = ((Real.sin theta : ℝ) : ℂ) • Uᴴ := by
          simp only [M0, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        rw [hM0_star, Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul, smul_smul, ← sub_smul]
        congr 1
        have hreal :
            Real.cos ((2 * (k : ℝ) + 1) * theta) / Real.cos theta -
              2 * Real.sin theta * (Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta) / Real.cos theta) =
              Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * theta) / Real.cos theta := by
          rw [show Real.cos ((2 * (k : ℝ) + 1) * theta) / Real.cos theta -
              2 * Real.sin theta * (Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta) / Real.cos theta) =
              (Real.cos ((2 * (k : ℝ) + 1) * theta) -
                2 * Real.sin theta * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * theta)) /
                Real.cos theta by ring, hcos_step]
        exact_mod_cast hreal
      exact ⟨hA_succ, hB_succ⟩

private lemma ideal_blockPoly_eq_one {n m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    let theta : ℝ := Real.pi / (2 * (2 * (m : ℝ) + 1))
    blockPoly (((Real.sin theta : ℝ) : ℂ) • U) m = U := by
  intro theta
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * (2 * (m : ℝ) + 1) := by positivity
  have htheta_pos : 0 < theta := div_pos Real.pi_pos hden
  have htheta_le : theta ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have htheta_mem : theta ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos : Real.cos theta ≠ 0 := (Real.cos_pos_of_mem_Ioo htheta_mem).ne'
  rcases ideal_trig_ab theta hcos hU m with ⟨hAm, hBm⟩
  rw [blockPoly, hAm, hBm]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← add_smul]
  have htrig :
      Real.sin (2 * (m : ℝ) * theta) + Real.sin theta * Real.cos ((2 * (m : ℝ) + 1) * theta) =
        Real.sin ((2 * (m : ℝ) + 1) * theta) * Real.cos theta := by
    have hsub : Real.sin (2 * (m : ℝ) * theta) =
        Real.sin ((2 * (m : ℝ) + 1) * theta - theta) := by
      congr 1; ring
    rw [hsub, Real.sin_sub]
    ring
  have hangle : (2 * (m : ℝ) + 1) * theta = Real.pi / 2 := by
    dsimp only [theta]
    field_simp [show (2 * (m : ℝ) + 1 : ℝ) ≠ 0 by linarith]
  have hcoeff :
      (Real.sin (2 * (m : ℝ) * theta) +
          Real.sin theta * Real.cos ((2 * (m : ℝ) + 1) * theta)) / Real.cos theta = 1 := by
    rw [htrig, hangle, Real.sin_pi_div_two, one_mul, div_self hcos]
  have hc_real :
      Real.sin (2 * (m : ℝ) * theta) / Real.cos theta +
        Real.cos ((2 * (m : ℝ) + 1) * theta) / Real.cos theta * Real.sin theta = 1 := by
    rw [show Real.sin (2 * (m : ℝ) * theta) / Real.cos theta +
        Real.cos ((2 * (m : ℝ) + 1) * theta) / Real.cos theta * Real.sin theta =
        (Real.sin (2 * (m : ℝ) * theta) +
          Real.sin theta * Real.cos ((2 * (m : ℝ) + 1) * theta)) / Real.cos theta by ring]
    exact hcoeff
  have hc :
      ((Real.sin (2 * (m : ℝ) * theta) / Real.cos theta : ℝ) : ℂ) +
        ((Real.cos ((2 * (m : ℝ) + 1) * theta) / Real.cos theta : ℝ) : ℂ) *
          ((Real.sin theta : ℝ) : ℂ) = 1 := by
    exact_mod_cast hc_real
  rw [hc, one_smul]

private lemma poly_norm_growth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : specNorm X ≤ 1) (k : ℕ) :
    specNorm (polyA X k) ≤ (7 : ℝ) ^ k ∧ specNorm (polyB X k) ≤ (7 : ℝ) ^ k := by
  induction k with
  | zero =>
      rw [polyA_zero, polyB_zero, specNorm_zero, pow_zero]
      exact ⟨zero_le_one, specNorm_one_le⟩
  | succ k ih =>
      rcases ih with ⟨ihA, ihB⟩
      have hA_mid : specNorm (polyA X (k + 1)) ≤ 3 * (7 : ℝ) ^ k := by
        rw [polyA_succ]
        refine le_trans (specNorm_add_le _ _) ?_
        rw [specNorm_smul]
        have hmul : specNorm (X * polyB X k) ≤ (7 : ℝ) ^ k :=
          le_trans (specNorm_mul_le _ _) (by
            have h := mul_le_mul hX ihB (specNorm_nonneg' _) zero_le_one
            simpa using h)
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [htwo]
        linarith
      have hA : specNorm (polyA X (k + 1)) ≤ (7 : ℝ) ^ (k + 1) := by
        rw [pow_succ']
        have hpow : (0 : ℝ) ≤ (7 : ℝ) ^ k := by positivity
        linarith
      have hB : specNorm (polyB X (k + 1)) ≤ (7 : ℝ) ^ (k + 1) := by
        rw [polyB_succ]
        refine le_trans (specNorm_sub_le _ _) ?_
        rw [specNorm_smul]
        have hXstar : specNorm Xᴴ ≤ 1 := by rwa [specNorm_conjTranspose]
        have hmul : specNorm (Xᴴ * polyA X (k + 1)) ≤ 3 * (7 : ℝ) ^ k :=
          le_trans (specNorm_mul_le _ _) (by
            have h := mul_le_mul hXstar hA_mid (specNorm_nonneg' _) zero_le_one
            simpa using h)
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [htwo, pow_succ']
        linarith
      exact ⟨hA, hB⟩

private lemma poly_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : specNorm X ≤ 1) (hY : specNorm Y ≤ 1) (k : ℕ) :
    specNorm (polyA X k - polyA Y k) ≤ 2 * (k : ℝ) * (7 : ℝ) ^ k * specNorm (X - Y) ∧
      specNorm (polyB X k - polyB Y k) ≤ 2 * (k : ℝ) * (7 : ℝ) ^ k * specNorm (X - Y) := by
  let δ : ℝ := specNorm (X - Y)
  have hδ : 0 ≤ δ := specNorm_nonneg' (X - Y)
  induction k with
  | zero =>
      simp [polyA_zero, polyB_zero, specNorm_zero]
  | succ k ih =>
      rcases ih with ⟨ihA, ihB⟩
      have hpow_nonneg : (0 : ℝ) ≤ (7 : ℝ) ^ k * δ := mul_nonneg (by positivity) hδ
      have hgrowth := poly_norm_growth hX k
      have hBk : specNorm (polyB X k) ≤ (7 : ℝ) ^ k := hgrowth.2
      have hA_mid_growth : specNorm (polyA X (k + 1)) ≤ 3 * (7 : ℝ) ^ k := by
        rw [polyA_succ]
        refine le_trans (specNorm_add_le _ _) ?_
        rw [specNorm_smul]
        have hmul : specNorm (X * polyB X k) ≤ (7 : ℝ) ^ k :=
          le_trans (specNorm_mul_le _ _) (by
            have h := mul_le_mul hX hBk (specNorm_nonneg' _) zero_le_one
            simpa using h)
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [htwo]
        linarith [ (poly_norm_growth hX k).1 ]
      have hAdiff_eq :
          polyA X (k + 1) - polyA Y (k + 1) =
            (polyA X k - polyA Y k) + (2 : ℂ) • ((X - Y) * polyB X k) +
              (2 : ℂ) • (Y * (polyB X k - polyB Y k)) := by
        rw [polyA_succ, polyA_succ]
        simp only [sub_mul, mul_sub, smul_sub]
        abel
      have hAdiff_mid :
          specNorm (polyA X (k + 1) - polyA Y (k + 1)) ≤
            (6 * (k : ℝ) + 2) * (7 : ℝ) ^ k * δ := by
        rw [hAdiff_eq]
        refine le_trans (specNorm_add_le _ _) ?_
        refine le_trans (add_le_add (specNorm_add_le _ _) le_rfl) ?_
        rw [specNorm_smul, specNorm_smul]
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [htwo]
        have hm1 : specNorm ((X - Y) * polyB X k) ≤ δ * (7 : ℝ) ^ k :=
          le_trans (specNorm_mul_le _ _) (mul_le_mul_of_nonneg_left hBk hδ)
        have hm2 : specNorm (Y * (polyB X k - polyB Y k)) ≤
            2 * (k : ℝ) * (7 : ℝ) ^ k * δ :=
          le_trans (specNorm_mul_le _ _) (by
            have h := mul_le_mul hY ihB (specNorm_nonneg' _) zero_le_one
            simpa using h)
        nlinarith
      have hAdiff :
          specNorm (polyA X (k + 1) - polyA Y (k + 1)) ≤
            2 * ((k + 1 : ℕ) : ℝ) * (7 : ℝ) ^ (k + 1) * δ := by
        refine le_trans hAdiff_mid ?_
        rw [pow_succ']
        push_cast
        have hcoeff : 6 * (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) * 7 := by linarith
        calc
          (6 * (k : ℝ) + 2) * (7 : ℝ) ^ k * δ
              = (6 * (k : ℝ) + 2) * ((7 : ℝ) ^ k * δ) := by ring
          _ ≤ (2 * ((k : ℝ) + 1) * 7) * ((7 : ℝ) ^ k * δ) :=
              mul_le_mul_of_nonneg_right hcoeff hpow_nonneg
          _ = 2 * ((k : ℝ) + 1) * (7 * (7 : ℝ) ^ k) * δ := by ring
      have hBdiff_eq :
          polyB X (k + 1) - polyB Y (k + 1) =
            (polyB X k - polyB Y k) - (2 : ℂ) • ((X - Y)ᴴ * polyA X (k + 1)) -
              (2 : ℂ) • (Yᴴ * (polyA X (k + 1) - polyA Y (k + 1))) := by
        rw [polyB_succ, polyB_succ, Matrix.conjTranspose_sub]
        simp only [sub_mul, mul_sub, smul_sub]
        abel
      have hBdiff :
          specNorm (polyB X (k + 1) - polyB Y (k + 1)) ≤
            2 * ((k + 1 : ℕ) : ℝ) * (7 : ℝ) ^ (k + 1) * δ := by
        rw [hBdiff_eq]
        refine le_trans (specNorm_sub_le _ _) ?_
        refine le_trans (add_le_add (specNorm_sub_le _ _) le_rfl) ?_
        rw [specNorm_smul, specNorm_smul]
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [htwo]
        have hm1 : specNorm ((X - Y)ᴴ * polyA X (k + 1)) ≤ δ * (3 * (7 : ℝ) ^ k) := by
          refine le_trans (specNorm_mul_le _ _) ?_
          rw [specNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_left hA_mid_growth hδ
        have hYstar : specNorm Yᴴ ≤ 1 := by rwa [specNorm_conjTranspose]
        have hm2 : specNorm (Yᴴ * (polyA X (k + 1) - polyA Y (k + 1))) ≤
            (6 * (k : ℝ) + 2) * (7 : ℝ) ^ k * δ :=
          le_trans (specNorm_mul_le _ _) (by
            have h := mul_le_mul hYstar hAdiff_mid (specNorm_nonneg' _) zero_le_one
            simpa using h)
        have hstep :
            specNorm (polyB X k - polyB Y k) + 2 * specNorm ((X - Y)ᴴ * polyA X (k + 1)) +
              2 * specNorm (Yᴴ * (polyA X (k + 1) - polyA Y (k + 1))) ≤
              (14 * (k : ℝ) + 10) * (7 : ℝ) ^ k * δ := by
          nlinarith
        refine le_trans hstep ?_
        rw [pow_succ']
        push_cast
        have hcoeff : 14 * (k : ℝ) + 10 ≤ 2 * ((k : ℝ) + 1) * 7 := by linarith
        calc
          (14 * (k : ℝ) + 10) * (7 : ℝ) ^ k * δ
              = (14 * (k : ℝ) + 10) * ((7 : ℝ) ^ k * δ) := by ring
          _ ≤ (2 * ((k : ℝ) + 1) * 7) * ((7 : ℝ) ^ k * δ) :=
              mul_le_mul_of_nonneg_right hcoeff hpow_nonneg
          _ = 2 * ((k : ℝ) + 1) * (7 * (7 : ℝ) ^ k) * δ := by ring
      exact ⟨hAdiff, hBdiff⟩

private lemma blockPoly_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : specNorm X ≤ 1) (hY : specNorm Y ≤ 1) (m : ℕ) :
    specNorm (blockPoly X m - blockPoly Y m) ≤
      (4 * (m : ℝ) + 1) * (7 : ℝ) ^ m * specNorm (X - Y) := by
  have hdiff_eq :
      blockPoly X m - blockPoly Y m =
        (polyA X m - polyA Y m) + (X - Y) * polyB X m + Y * (polyB X m - polyB Y m) := by
    simp only [blockPoly, sub_mul, mul_sub]
    abel
  rw [hdiff_eq]
  refine le_trans (specNorm_add_le _ _) ?_
  refine le_trans (add_le_add (specNorm_add_le _ _) le_rfl) ?_
  have hgrowth := (poly_norm_growth hX m).2
  have hlip := poly_lipschitz hX hY m
  have hm1 : specNorm ((X - Y) * polyB X m) ≤ specNorm (X - Y) * (7 : ℝ) ^ m :=
    le_trans (specNorm_mul_le _ _) (mul_le_mul_of_nonneg_left hgrowth (specNorm_nonneg' _))
  have hm2 : specNorm (Y * (polyB X m - polyB Y m)) ≤
      2 * (m : ℝ) * (7 : ℝ) ^ m * specNorm (X - Y) :=
    le_trans (specNorm_mul_le _ _) (by
      have h := mul_le_mul hY hlip.2 (specNorm_nonneg' _) zero_le_one
      simpa using h)
  nlinarith [hlip.1]

theorem robust_oaa_aux (alpha : ℝ) (halpha : 1 ≤ alpha) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ a n : ℕ,
      ∃ (a' : ℕ) (c : FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits a' × Fin n)),
        c.queryCount 0 ≤ q ∧
        ∀ (U : Matrix (Fin n) (Fin n) ℂ)
          (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) (eta : ℝ),
          U ∈ Matrix.unitaryGroup (Fin n) ℂ → 0 ≤ eta →
          IsBlockEncoding (zeroAnc a) (O 0) alpha eta U →
          IsBlockEncoding (zeroAnc a') (c.unitary O) 1 (C * eta) U := by
  let m : ℕ := Nat.ceil alpha
  have hm : 1 ≤ m := by
    exact_mod_cast le_trans halpha (Nat.le_ceil alpha)
  let theta : ℝ := Real.pi / (2 * (2 * (m : ℝ) + 1))
  let s : ℝ := alpha * Real.sin theta
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * (2 * (m : ℝ) + 1) := by positivity
  have htheta_pos : 0 < theta := div_pos Real.pi_pos hden
  have htheta_le : theta ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have htheta_lt_pi : theta < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin theta := Real.sin_pos_of_pos_of_lt_pi htheta_pos htheta_lt_pi
  have hsin_le_one : Real.sin theta ≤ 1 := Real.sin_le_one theta
  have hs0 : 0 ≤ s := mul_nonneg (by linarith) hsin_pos.le
  have hs1 : s ≤ 1 := by
    have h1 : s ≤ alpha * theta := mul_le_mul_of_nonneg_left (Real.sin_le htheta_pos.le) (by linarith)
    have halpha_le_m : alpha ≤ (m : ℝ) := Nat.le_ceil alpha
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h2 : alpha * theta < 1 := by
      rw [show alpha * theta = (alpha * Real.pi) / (2 * (2 * (m : ℝ) + 1)) by ring]
      rw [div_lt_one hden]
      nlinarith
    exact le_trans h1 h2.le
  let C : ℝ := (4 * (m : ℝ) + 1) * (7 : ℝ) ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, 2 * m + 1, fun a n => ?_⟩
  refine ⟨a + 1, cOAA a n m s hs0 hs1, ?_, fun U O eta hU heta hBE => ?_⟩
  · rw [cOAA_queryCount]
  · rcases hBE with ⟨hO_unit, hO_err⟩
    refine ⟨cOAA_mem_unitary a n m s hs0 hs1 hO_unit, ?_⟩
    let M : Matrix (Fin n) (Fin n) ℂ := blockOf (zeroAnc a) (O 0)
    let Mtilde : Matrix (Fin n) (Fin n) ℂ := blockOf (zeroAnc (a + 1)) ((cW a n s hs0 hs1).unitary O)
    let M0 : Matrix (Fin n) (Fin n) ℂ := ((Real.sin theta : ℝ) : ℂ) • U
    have hM_norm : specNorm M ≤ 1 :=
      le_trans (specNorm_blockOf_le (zeroAnc a) (O 0)) (specNorm_unitary_le_one hO_unit)
    have hMtilde_eq : Mtilde = (s : ℂ) • M := cW_blockOf s hs0 hs1 O
    have hMtilde_norm : specNorm Mtilde ≤ 1 := by
      rw [hMtilde_eq, specNorm_real_smul, abs_of_nonneg hs0]
      nlinarith [specNorm_nonneg' M]
    have hU_norm : specNorm U ≤ 1 := specNorm_unitary_le_one hU
    have hM0_norm : specNorm M0 ≤ 1 := by
      dsimp only [M0]
      rw [specNorm_real_smul, abs_of_nonneg hsin_pos.le]
      nlinarith [specNorm_nonneg' U]
    have hblock_c :
        blockOf (zeroAnc (a + 1)) ((cOAA a n m s hs0 hs1).unitary O) = blockPoly Mtilde m := by
      rw [cOAA_unitary, cG_unitary]
      have hrefl : reflP a n = (2 : ℂ) • projPi (zeroAnc (a + 1)) - 1 :=
        reflP_eq_two_smul_projPi_sub_one a n
      simpa only [hrefl, Matrix.star_eq_conjTranspose] using
        blockOf_oaa_iterate (zeroAnc (a + 1)) (cW_mem_unitary s hs0 hs1 hO_unit) m
    have hblock_ideal : blockPoly M0 m = U := ideal_blockPoly_eq_one hm hU
    have hdiff_eq : Mtilde - M0 = ((Real.sin theta : ℝ) : ℂ) • ((alpha : ℂ) • M - U) := by
      rw [hMtilde_eq]
      dsimp only [M0, s]
      rw [Complex.ofReal_mul, smul_sub, smul_smul, mul_comm (Real.sin theta : ℂ) (alpha : ℂ)]
    have hδ : specNorm (Mtilde - M0) ≤ eta := by
      rw [hdiff_eq, specNorm_real_smul, abs_of_nonneg hsin_pos.le]
      have h_err : specNorm ((alpha : ℂ) • M - U) ≤ eta := hO_err
      calc
        Real.sin theta * specNorm ((alpha : ℂ) • M - U) ≤ 1 * specNorm ((alpha : ℂ) • M - U) :=
          mul_le_mul_of_nonneg_right hsin_le_one (specNorm_nonneg' _)
        _ = specNorm ((alpha : ℂ) • M - U) := one_mul _
        _ ≤ eta := h_err
    have hmain :
        specNorm (((1 : ℝ) : ℂ) •
            (Matrix.of fun i j => (cOAA a n m s hs0 hs1).unitary O (zeroAnc (a + 1), i)
              (zeroAnc (a + 1), j)) - U) ≤ C * eta := by
      have hof :
          (Matrix.of fun i j =>
              (cOAA a n m s hs0 hs1).unitary O (zeroAnc (a + 1), i) (zeroAnc (a + 1), j)) =
            blockOf (zeroAnc (a + 1)) ((cOAA a n m s hs0 hs1).unitary O) :=
        rfl
      rw [hof, Complex.ofReal_one, one_smul, hblock_c, ← hblock_ideal]
      refine le_trans (blockPoly_lipschitz hMtilde_norm hM0_norm m) ?_
      exact mul_le_mul_of_nonneg_left hδ hC_pos.le
    exact hmain

end RobustOAAProof

theorem solution (alpha : ℝ) (halpha : 1 ≤ alpha) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ a n : ℕ,
      ∃ (a' : ℕ) (c : FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits a' × Fin n)),
        c.queryCount 0 ≤ q ∧
        ∀ (U : Matrix (Fin n) (Fin n) ℂ)
          (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) (eta : ℝ),
          U ∈ Matrix.unitaryGroup (Fin n) ℂ → 0 ≤ eta →
          IsBlockEncoding (zeroAnc a) (O 0) alpha eta U →
          IsBlockEncoding (zeroAnc a') (c.unitary O) 1 (C * eta) U :=
  RobustOAAProof.robust_oaa_aux alpha halpha
