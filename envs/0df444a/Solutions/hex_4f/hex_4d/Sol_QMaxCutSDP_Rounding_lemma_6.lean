-- Prove2me | solution 1 for QMaxCutSDP.Rounding.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:49:29.509395+00:00
-- url     : https://prove2.me/submissions/c941ca10-693b-4a7c-9d7e-63bc65d86407

import Mathlib
import Definitions.hex_8c.hex_0f.Def_QMaxCutSDP_Rounding_Model

open Matrix MeasureTheory

namespace QMaxCutSDPPortLem6

open QMaxCutSDP.Rounding

/-! ### 1. Single-qubit and multi-qubit Pauli algebra -/

private lemma pauli_0 : pauli 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

private lemma pauli_isHermitian (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose]

private lemma pauli_mul_self (a : Fin 4) : pauli a * pauli a = 1 := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_anticomm {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    pauli a * pauli b = -(pauli b * pauli a) := by
  fin_cases a <;> fin_cases b <;>
    (try exact absurd rfl ha) <;> (try exact absurd rfl hb) <;> (try exact absurd rfl hab) <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two])

private lemma pauli_1_mul_2 : pauli 1 * pauli 2 = Complex.I • pauli 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_2_mul_1 : pauli 2 * pauli 1 = (-Complex.I) • pauli 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_2_mul_3 : pauli 2 * pauli 3 = Complex.I • pauli 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_3_mul_2 : pauli 3 * pauli 2 = (-Complex.I) • pauli 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_3_mul_1 : pauli 3 * pauli 1 = Complex.I • pauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_1_mul_3 : pauli 1 * pauli 3 = (-Complex.I) • pauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private def tensorOp {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Operator n :=
  fun x y => ∏ k : Fin n, A k (x k) (y k)

private lemma tensorOp_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun k => A k * B k) := by
  ext x y
  rw [Matrix.mul_apply]
  change ∑ w : BitString n, (∏ k : Fin n, A k (x k) (w k)) * (∏ k : Fin n, B k (w k) (y k)) =
    ∏ k : Fin n, ∑ b : Fin 2, A k (x k) b * B k b (y k)
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma pauliString_eq_tensorOp {n : ℕ} (s : Fin n → Fin 4) :
    pauliString s = tensorOp (fun k => pauli (s k)) := rfl

private lemma pauliString_zero {n : ℕ} : pauliString (fun _ : Fin n => (0 : Fin 4)) = 1 := by
  ext x y
  simp only [pauliString, pauli_0, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have hex : ∃ k : Fin n, x k ≠ y k := by
      by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauliString_isHermitian {n : ℕ} (s : Fin n → Fin 4) :
    (pauliString s)ᴴ = pauliString s := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString, star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congrFun (congrFun (pauli_isHermitian (s k)) (x k)) (y k)
  simpa [Matrix.conjTranspose_apply] using h

private lemma pauliAt_isHermitian {n : ℕ} (a : Fin 4) (i : Fin n) :
    (pauliAt a i)ᴴ = pauliAt a i :=
  pauliString_isHermitian _

private lemma pauliAt_mul_self {n : ℕ} (a : Fin 4) (i : Fin n) :
    pauliAt a i * pauliAt a i = 1 := by
  rw [pauliAt, pauliString_eq_tensorOp, tensorOp_mul]
  have h : (fun k : Fin n => pauli (if k = i then a else 0) * pauli (if k = i then a else 0)) =
      fun _ => pauli 0 := by
    funext k; rw [pauli_mul_self, pauli_0]
  rw [h]; exact pauliString_zero

private lemma pauliAt_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : Fin 4) :
    Commute (pauliAt a i) (pauliAt b j) := by
  unfold Commute SemiconjBy
  rw [pauliAt, pauliAt, pauliString_eq_tensorOp, pauliString_eq_tensorOp, tensorOp_mul, tensorOp_mul]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hij, pauli_0]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm, pauli_0]
    · simp [hki, hkj]

private lemma pauliAt_anticommute_same {n : ℕ} (i : Fin n) {a b : Fin 4}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    pauliAt a i * pauliAt b i = -(pauliAt b i * pauliAt a i) := by
  rw [pauliAt, pauliAt, pauliString_eq_tensorOp, pauliString_eq_tensorOp, tensorOp_mul, tensorOp_mul]
  ext x y
  simp only [tensorOp, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ k ∈ Finset.univ.erase i, (pauli (if k = i then a else 0) * pauli (if k = i then b else 0)) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i, (pauli (if k = i then b else 0) * pauli (if k = i then a else 0)) (x k) (y k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [hki]
  rw [hrest, if_pos rfl, if_pos rfl, pauli_anticomm ha hb hab]
  simp

private lemma pauliAt_mul_pair {n : ℕ} (a : Fin 4) {i j : Fin n} (hij : i ≠ j) :
    pauliAt a i * pauliAt a j = pauliString (pauliPairString a i j) := by
  rw [pauliAt, pauliAt, pauliString_eq_tensorOp, pauliString_eq_tensorOp, pauliString_eq_tensorOp, tensorOp_mul]
  congr 1; funext k
  unfold pauliPairString
  by_cases hki : k = i
  · subst hki; simp [hij, pauli_0]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm, pauli_0]
    · simp [hki, hkj, pauli_0]

private lemma pauliAt_mul_same_smul {n : ℕ} (i : Fin n) (a b c : Fin 4) (α : ℂ)
    (h : pauli a * pauli b = α • pauli c) :
    pauliAt a i * pauliAt b i = α • pauliAt c i := by
  rw [pauliAt, pauliAt, pauliAt, pauliString_eq_tensorOp, pauliString_eq_tensorOp,
      pauliString_eq_tensorOp, tensorOp_mul]
  ext x y
  simp only [tensorOp, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ k ∈ Finset.univ.erase i, (pauli (if k = i then a else 0) * pauli (if k = i then b else 0)) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i, pauli (if k = i then c else 0) (x k) (y k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [hki, pauli_0]
  rw [hrest, if_pos rfl, if_pos rfl, if_pos rfl, h]
  simp [mul_assoc]

/-! ### 2. Positivity of `hEdge i j` (for the `z i = z j` case) -/

private lemma hEdge_isHermitian {n : ℕ} (i j : Fin n) : (hEdge i j)ᴴ = hEdge i j := by
  unfold hEdge
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    pauliString_isHermitian]
  congr 1
  norm_num

private lemma hEdge_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hEdge i j * hEdge i j = hEdge i j := by
  set X := pauliAt 1 i * pauliAt 1 j
  set Y := pauliAt 2 i * pauliAt 2 j
  set Z := pauliAt 3 i * pauliAt 3 j
  have hX : pauliString (pauliPairString 1 i j) = X := (pauliAt_mul_pair 1 hij).symm
  have hY : pauliString (pauliPairString 2 i j) = Y := (pauliAt_mul_pair 2 hij).symm
  have hZ : pauliString (pauliPairString 3 i j) = Z := (pauliAt_mul_pair 3 hij).symm
  have hpair_mul : ∀ (a b c : Fin 4) (α : ℂ), pauli a * pauli b = α • pauli c →
      (pauliAt a i * pauliAt a j) * (pauliAt b i * pauliAt b j) =
        (α * α) • (pauliAt c i * pauliAt c j) := by
    intro a b c α h
    calc (pauliAt a i * pauliAt a j) * (pauliAt b i * pauliAt b j)
        = (pauliAt a i * pauliAt b i) * (pauliAt a j * pauliAt b j) := by
          rw [mul_assoc, ← mul_assoc (pauliAt a j), (pauliAt_commute_of_ne hij.symm a b).eq,
            mul_assoc, ← mul_assoc]
      _ = (α • pauliAt c i) * (α • pauliAt c j) := by
          rw [pauliAt_mul_same_smul i a b c α h, pauliAt_mul_same_smul j a b c α h]
      _ = (α * α) • (pauliAt c i * pauliAt c j) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hX2 : X * X = 1 := by
    dsimp [X]
    rw [mul_assoc, ← mul_assoc (pauliAt 1 j), (pauliAt_commute_of_ne hij.symm 1 1).eq,
      mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hY2 : Y * Y = 1 := by
    dsimp [Y]
    rw [mul_assoc, ← mul_assoc (pauliAt 2 j), (pauliAt_commute_of_ne hij.symm 2 2).eq,
      mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hZ2 : Z * Z = 1 := by
    dsimp [Z]
    rw [mul_assoc, ← mul_assoc (pauliAt 3 j), (pauliAt_commute_of_ne hij.symm 3 3).eq,
      mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hXY : X * Y = -Z := by simpa [X, Y, Z, Complex.I_sq] using hpair_mul 1 2 3 Complex.I pauli_1_mul_2
  have hYX : Y * X = -Z := by simpa [X, Y, Z, Complex.I_sq] using hpair_mul 2 1 3 (-Complex.I) pauli_2_mul_1
  have hYZ : Y * Z = -X := by simpa [X, Y, Z, Complex.I_sq] using hpair_mul 2 3 1 Complex.I pauli_2_mul_3
  have hZY : Z * Y = -X := by simpa [X, Y, Z, Complex.I_sq] using hpair_mul 3 2 1 (-Complex.I) pauli_3_mul_2
  have hZX : Z * X = -Y := by simpa [X, Y, Z, Complex.I_sq] using hpair_mul 3 1 2 Complex.I pauli_3_mul_1
  have hXZ : X * Z = -Y := by simpa [X, Y, Z, Complex.I_sq] using hpair_mul 1 3 2 (-Complex.I) pauli_1_mul_3
  unfold hEdge
  rw [hX, hY, hZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcore : (1 - X - Y - Z) * (1 - X - Y - Z) = (4 : ℂ) • (1 - X - Y - Z) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hX2, hY2, hZ2, hXY, hYX, hYZ, hZY, hZX, hXZ]
    ext a b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcore, smul_smul]
  norm_num

private lemma hEdge_expect_nonneg {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ψ : State n) :
    0 ≤ (star ψ ⬝ᵥ (hEdge i j *ᵥ ψ)).re := by
  have hEq : star ψ ⬝ᵥ (hEdge i j *ᵥ ψ) = star (hEdge i j *ᵥ ψ) ⬝ᵥ (hEdge i j *ᵥ ψ) := by
    calc star ψ ⬝ᵥ (hEdge i j *ᵥ ψ)
        = star ψ ⬝ᵥ ((hEdge i j * hEdge i j) *ᵥ ψ) := by rw [hEdge_mul_self hij]
      _ = star ψ ⬝ᵥ ((hEdge i j)ᴴ *ᵥ (hEdge i j *ᵥ ψ)) := by
          rw [hEdge_isHermitian i j, Matrix.mulVec_mulVec]
      _ = (star ψ ᵥ* (hEdge i j)ᴴ) ⬝ᵥ (hEdge i j *ᵥ ψ) := by
          rw [Matrix.dotProduct_mulVec]
      _ = star (hEdge i j *ᵥ ψ) ⬝ᵥ (hEdge i j *ᵥ ψ) := by
          rw [Matrix.star_mulVec]
  rw [hEq, dotProduct, Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith [mul_self_nonneg ((hEdge i j *ᵥ ψ) x).re, mul_self_nonneg ((hEdge i j *ᵥ ψ) x).im]

/-! ### 3. Edge generators, commuting gates, and site preservation -/

private def pIdx {n : ℕ} (z : BitString n) (i : Fin n) : Fin 4 :=
  if z i = 1 then 1 else 2

private lemma pOp_eq_pauliAt {n : ℕ} (z : BitString n) (i : Fin n) :
    pOp z i = pauliAt (pIdx z i) i := by
  unfold pOp pIdx; split_ifs <;> rfl

private lemma pIdx_eq_1_or_2 {n : ℕ} (z : BitString n) (i : Fin n) :
    pIdx z i = 1 ∨ pIdx z i = 2 := by
  unfold pIdx; split_ifs <;> simp

private lemma pIdx_ne_0 {n : ℕ} (z : BitString n) (i : Fin n) : pIdx z i ≠ 0 := by
  rcases pIdx_eq_1_or_2 z i with h | h <;> rw [h] <;> decide

private lemma pIdx_ne_3 {n : ℕ} (z : BitString n) (i : Fin n) : pIdx z i ≠ 3 := by
  rcases pIdx_eq_1_or_2 z i with h | h <;> rw [h] <;> decide

private def edgeGen {n : ℕ} (z : BitString n) (i j : Fin n) : Operator n :=
  pOp z i * pOp z j

private lemma edgeGen_symm {n : ℕ} (z : BitString n) {i j : Fin n} (hij : i ≠ j) :
    edgeGen z i j = edgeGen z j i := by
  unfold edgeGen
  rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
  exact (pauliAt_commute_of_ne hij _ _).eq

private def edgeGenSym2 {n : ℕ} (z : BitString n) (e : Sym2 (Fin n)) : Operator n :=
  Sym2.lift ⟨fun i j => if i = j then 1 else edgeGen z i j, fun i j => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, edgeGen_symm z hij]⟩ e

private lemma edgeGenSym2_mk {n : ℕ} (z : BitString n) {i j : Fin n} (hij : i ≠ j) :
    edgeGenSym2 z s(i, j) = edgeGen z i j := by
  simp [edgeGenSym2, hij]

private lemma edgeGen_isHermitian {n : ℕ} (z : BitString n) {i j : Fin n} (hij : i ≠ j) :
    (edgeGen z i j)ᴴ = edgeGen z i j := by
  unfold edgeGen
  rw [pOp_eq_pauliAt, pOp_eq_pauliAt, Matrix.conjTranspose_mul,
      pauliAt_isHermitian, pauliAt_isHermitian]
  exact (pauliAt_commute_of_ne hij _ _).symm.eq

private lemma edgeGen_mul_self {n : ℕ} (z : BitString n) {i j : Fin n} (hij : i ≠ j) :
    edgeGen z i j * edgeGen z i j = 1 := by
  unfold edgeGen
  rw [pOp_eq_pauliAt, pOp_eq_pauliAt, mul_assoc, ← mul_assoc (pauliAt (pIdx z j) j),
      (pauliAt_commute_of_ne hij.symm _ _).eq, mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]

private lemma edgeGen_mul_edgeGen_common {n : ℕ} (z : BitString n) {i j k : Fin n} (hkj : j ≠ k) :
    edgeGen z i k * edgeGen z j k = edgeGen z i j := by
  unfold edgeGen
  rw [pOp_eq_pauliAt, pOp_eq_pauliAt, pOp_eq_pauliAt]
  calc (pauliAt (pIdx z i) i * pauliAt (pIdx z k) k) * (pauliAt (pIdx z j) j * pauliAt (pIdx z k) k)
      = (pauliAt (pIdx z i) i * pauliAt (pIdx z j) j) * (pauliAt (pIdx z k) k * pauliAt (pIdx z k) k) := by
        rw [mul_assoc, ← mul_assoc (pauliAt (pIdx z k) k),
            (pauliAt_commute_of_ne hkj.symm _ _).eq, mul_assoc, ← mul_assoc]
    _ = pauliAt (pIdx z i) i * pauliAt (pIdx z j) j := by rw [pauliAt_mul_self, mul_one]

private lemma edgeGen_eq_pauliString {n : ℕ} (z : BitString n) {i j : Fin n} (hij : i ≠ j) :
    edgeGen z i j = pauliString (fun k => if k = i ∨ k = j then pIdx z k else 0) := by
  unfold edgeGen
  rw [pOp_eq_pauliAt, pOp_eq_pauliAt, pauliAt, pauliAt,
      pauliString_eq_tensorOp, pauliString_eq_tensorOp, pauliString_eq_tensorOp, tensorOp_mul]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hij, pauli_0]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm, pauli_0]
    · simp [hki, hkj, pauli_0]

private lemma edgeGen_commute {n : ℕ} (z : BitString n) {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    Commute (edgeGen z i₁ j₁) (edgeGen z i₂ j₂) := by
  unfold Commute SemiconjBy
  rw [edgeGen_eq_pauliString z h₁, edgeGen_eq_pauliString z h₂,
      pauliString_eq_tensorOp, pauliString_eq_tensorOp, tensorOp_mul, tensorOp_mul]
  congr 1; funext k
  by_cases h1 : k = i₁ ∨ k = j₁ <;> by_cases h2 : k = i₂ ∨ k = j₂ <;> simp [h1, h2, pauli_0]

private lemma edgeGenSym2_commute {n : ℕ} (z : BitString n) (e₁ e₂ : Sym2 (Fin n)) :
    Commute (edgeGenSym2 z e₁) (edgeGenSym2 z e₂) := by
  induction e₁ using Sym2.ind with
  | _ i₁ j₁ =>
    induction e₂ using Sym2.ind with
    | _ i₂ j₂ =>
      by_cases h₁ : i₁ = j₁
      · subst h₁; simp [edgeGenSym2, Commute.one_left]
      · by_cases h₂ : i₂ = j₂
        · subst h₂; simp [edgeGenSym2, Commute.one_right]
        · rw [edgeGenSym2_mk z h₁, edgeGenSym2_mk z h₂]
          exact edgeGen_commute z h₁ h₂

private lemma commute_linear_comb {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (h : Commute A B) (a b c d : ℂ) :
    Commute (a • (1 : Matrix α α ℂ) + b • A) (c • (1 : Matrix α α ℂ) + d • B) := by
  unfold Commute SemiconjBy
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, h.eq]
  ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private noncomputable def edgeGateSym2 {n : ℕ} (z : BitString n) (θ : ℝ) (e : Sym2 (Fin n)) : Operator n :=
  if e.IsDiag then 1 else
    (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • edgeGenSym2 z e

private lemma edgeGateSym2_mk {n : ℕ} (z : BitString n) (θ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    edgeGateSym2 z θ s(i, j) = gate z θ i j := by
  have hnd : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
  simp [edgeGateSym2, hnd, edgeGenSym2_mk z hij, gate, edgeGen]

private lemma edgeGateSym2_diag {n : ℕ} (z : BitString n) (θ : ℝ) (u : Fin n) :
    edgeGateSym2 z θ s(u, u) = 1 := by
  simp [edgeGateSym2]

private lemma edgeGateSym2_eq_cos_add_I_sin {n : ℕ} (z : BitString n) (θ : ℝ) {e : Sym2 (Fin n)}
    (he : ¬ e.IsDiag) :
    edgeGateSym2 z θ e = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • edgeGenSym2 z e := by
  simp [edgeGateSym2, he]

private lemma edgeGateSym2_conjTranspose {n : ℕ} (z : BitString n) (θ : ℝ) (e : Sym2 (Fin n)) :
    (edgeGateSym2 z θ e)ᴴ = edgeGateSym2 z (-θ) e := by
  by_cases hd : e.IsDiag
  · simp [edgeGateSym2, hd]
  · induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hd
      rw [edgeGateSym2_eq_cos_add_I_sin z θ hd, edgeGateSym2_eq_cos_add_I_sin z (-θ) hd,
          Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, edgeGenSym2_mk z hij, edgeGen_isHermitian z hij]
      simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, mul_neg]

private lemma edgeGateSym2_mul_add {n : ℕ} (z : BitString n) (θ₁ θ₂ : ℝ) (e : Sym2 (Fin n)) :
    edgeGateSym2 z θ₁ e * edgeGateSym2 z θ₂ e = edgeGateSym2 z (θ₁ + θ₂) e := by
  by_cases hd : e.IsDiag
  · simp [edgeGateSym2, hd]
  · induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hd
      rw [edgeGateSym2_eq_cos_add_I_sin z θ₁ hd, edgeGateSym2_eq_cos_add_I_sin z θ₂ hd,
          edgeGateSym2_eq_cos_add_I_sin z (θ₁ + θ₂) hd, edgeGenSym2_mk z hij]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, one_mul,
        edgeGen_mul_self z hij]
      rw [Real.cos_add, Real.sin_add]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul]
      ring_nf
      simp only [Complex.I_sq]
      ring

private lemma edgeGateSym2_zero {n : ℕ} (z : BitString n) (e : Sym2 (Fin n)) :
    edgeGateSym2 z 0 e = 1 := by
  by_cases hd : e.IsDiag
  · simp [edgeGateSym2, hd]
  · rw [edgeGateSym2_eq_cos_add_I_sin z 0 hd]; simp

private lemma edgeGateSym2_commute {n : ℕ} (z : BitString n) (θ₁ θ₂ : ℝ) (e₁ e₂ : Sym2 (Fin n)) :
    Commute (edgeGateSym2 z θ₁ e₁) (edgeGateSym2 z θ₂ e₂) := by
  by_cases h1 : e₁.IsDiag
  · simp [edgeGateSym2, h1, Commute.one_left]
  · by_cases h2 : e₂.IsDiag
    · simp [edgeGateSym2, h2, Commute.one_right]
    · rw [edgeGateSym2_eq_cos_add_I_sin z θ₁ h1, edgeGateSym2_eq_cos_add_I_sin z θ₂ h2]
      exact commute_linear_comb (edgeGenSym2_commute z e₁ e₂) _ _ _ _

private noncomputable def prodEdgeGates {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    (S : Finset (Sym2 (Fin n))) : Operator n :=
  S.noncommProd (fun e => edgeGateSym2 z (θ e) e) fun e₁ _ e₂ _ _ =>
    edgeGateSym2_commute z (θ e₁) (θ e₂) e₁ e₂

private lemma prodEdgeGates_empty {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ) :
    prodEdgeGates z θ ∅ = 1 :=
  Finset.noncommProd_empty _ _

private lemma prodEdgeGates_insert {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    {e : Sym2 (Fin n)} {S : Finset (Sym2 (Fin n))} (he : e ∉ S) :
    prodEdgeGates z θ (insert e S) = edgeGateSym2 z (θ e) e * prodEdgeGates z θ S :=
  Finset.noncommProd_insert_of_notMem S e _ _ he

private lemma prodEdgeGates_commute_gate {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    (S : Finset (Sym2 (Fin n))) (c : ℝ) (e : Sym2 (Fin n)) :
    Commute (prodEdgeGates z θ S) (edgeGateSym2 z c e) := by
  induction S using Finset.induction with
  | empty => rw [prodEdgeGates_empty]; exact Commute.one_left _
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ ha]
    exact (edgeGateSym2_commute z (θ a) c a e).mul_left ih

private lemma prodEdgeGates_commute {n : ℕ} (z : BitString n) (θ₁ θ₂ : Sym2 (Fin n) → ℝ)
    (S₁ S₂ : Finset (Sym2 (Fin n))) :
    Commute (prodEdgeGates z θ₁ S₁) (prodEdgeGates z θ₂ S₂) := by
  induction S₁ using Finset.induction with
  | empty => rw [prodEdgeGates_empty]; exact Commute.one_left _
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ₁ ha]
    exact (prodEdgeGates_commute_gate z θ₂ S₂ (θ₁ a) a).symm.mul_left ih

private lemma prodEdgeGates_conjTranspose {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    (S : Finset (Sym2 (Fin n))) :
    (prodEdgeGates z θ S)ᴴ = prodEdgeGates z (fun e => -θ e) S := by
  induction S using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ ha, Matrix.conjTranspose_mul, ih,
        edgeGateSym2_conjTranspose, prodEdgeGates_insert z (fun e => -θ e) ha]
    exact (prodEdgeGates_commute_gate z (fun e => -θ e) s (-θ a) a).eq

private lemma prodEdgeGates_conjTranspose_mul_self {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    (S : Finset (Sym2 (Fin n))) :
    (prodEdgeGates z θ S)ᴴ * prodEdgeGates z θ S = 1 := by
  rw [prodEdgeGates_conjTranspose]
  induction S using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z (fun e => -θ e) ha, prodEdgeGates_insert z θ ha]
    calc edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e => -θ e) s *
            (edgeGateSym2 z (θ a) a * prodEdgeGates z θ s)
        = (edgeGateSym2 z (-θ a) a * edgeGateSym2 z (θ a) a) *
            (prodEdgeGates z (fun e => -θ e) s * prodEdgeGates z θ s) := by
          rw [mul_assoc, ← mul_assoc (prodEdgeGates z (fun e => -θ e) s),
              (prodEdgeGates_commute_gate z (fun e => -θ e) s (θ a) a).eq,
              mul_assoc, ← mul_assoc]
      _ = 1 := by
          rw [edgeGateSym2_mul_add, neg_add_cancel, edgeGateSym2_zero, ih, mul_one]

private lemma prodEdgeGates_union {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    {S₁ S₂ : Finset (Sym2 (Fin n))} (hdisj : Disjoint S₁ S₂) :
    prodEdgeGates z θ (S₁ ∪ S₂) = prodEdgeGates z θ S₁ * prodEdgeGates z θ S₂ := by
  induction S₁ using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    have hdisj' : Disjoint s S₂ := Disjoint.mono_left (Finset.subset_insert a s) hdisj
    have ha2 : a ∉ S₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have hau : a ∉ s ∪ S₂ := by simp [ha, ha2]
    rw [Finset.insert_union, prodEdgeGates_insert z θ hau, prodEdgeGates_insert z θ ha,
        ih hdisj', mul_assoc]

/-! ### 4. Equivalence of `circuit G z θ` with `prodEdgeGates z θSym2 G.edgeFinset` -/

private def thetaSym2 {n : ℕ} (θ : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  Sym2.lift ⟨fun u v => if u ≤ v then θ u v else θ v u, fun u v => by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · simp [le_of_lt hlt, not_le.mpr hlt]
    · simp
    · simp [le_of_lt hgt, not_le.mpr hgt]⟩ e

private lemma thetaSym2_mk {n : ℕ} (G : SimpleGraph (Fin n)) (θ : Fin n → Fin n → ℝ)
    (hθsym : ∀ i j, G.Adj i j → θ i j = θ j i) {u v : Fin n} (hadj : G.Adj u v) :
    thetaSym2 θ s(u, v) = θ u v := by
  simp only [thetaSym2, Sym2.lift_mk]
  split_ifs
  · rfl
  · exact (hθsym u v hadj).symm

private lemma list_prod_eq_prodEdgeGates {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    (L : List (Sym2 (Fin n))) (hnd : L.Nodup) :
    (L.map fun e => edgeGateSym2 z (θ e) e).prod = prodEdgeGates z θ L.toFinset := by
  induction L with
  | nil => simp [prodEdgeGates_empty]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ t.toFinset := by simpa using hnd.1
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, prodEdgeGates_insert z θ ha_not, ih hnd.2]

private lemma circuit_eq_prodEdgeGates {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : BitString n) (θ : Fin n → Fin n → ℝ)
    (hθsym : ∀ i j, G.Adj i j → θ i j = θ j i) :
    circuit G z θ = prodEdgeGates z (thetaSym2 θ) G.edgeFinset := by
  let L : List (Sym2 (Fin n)) := (edgeList G).map fun e => s(e.1, e.2)
  have hmem_edgeList : ∀ p : Fin n × Fin n, p ∈ edgeList G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
    intro ⟨u, v⟩
    simp [edgeList, List.mem_flatMap, List.mem_finRange]
  have hnodup_edgeList : (edgeList G).Nodup := by
    unfold edgeList
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · refine ((List.nodup_finRange n).filter _).map fun a b h => by
        exact (Prod.mk.inj h).2
    · refine (List.nodup_finRange n).imp fun {i j} hij => ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hij (Prod.mk.inj h2).1.symm
  have hnodup_L : L.Nodup := by
    refine hnodup_edgeList.map_on fun p hp q hq heq => ?_
    have hp' := (hmem_edgeList p).mp hp
    have hq' := (hmem_edgeList q).mp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact lt_asymm hp'.1 (h1 ▸ h2 ▸ hq'.1)
  have htoFinset : L.toFinset = G.edgeFinset := by
    ext e
    simp only [L, List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        have hlt := (hmem_edgeList (a, b)).mp hab
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hlt.2
        · exact hlt.2.symm
      · intro hadj
        have hne : u ≠ v := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), (hmem_edgeList (u, v)).mpr ⟨hlt, hadj⟩, rfl⟩
        · exact ⟨(v, u), (hmem_edgeList (v, u)).mpr ⟨hgt, hadj.symm⟩, Sym2.eq_swap⟩
  have hmap : (edgeList G).map (fun e => gate z (θ e.1 e.2) e.1 e.2) =
      L.map (fun e => edgeGateSym2 z (thetaSym2 θ e) e) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have hp' := (hmem_edgeList p).mp hp
    dsimp only [Function.comp_def]
    rw [thetaSym2_mk G θ hθsym hp'.2, edgeGateSym2_mk z (θ p.1 p.2) (ne_of_lt hp'.1)]
  unfold circuit
  rw [hmap, list_prod_eq_prodEdgeGates z (thetaSym2 θ) L hnodup_L, htoFinset]

private lemma expect_outState_eq_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : BitString n) (θ : Fin n → Fin n → ℝ)
    (hθsym : ∀ i j, G.Adj i j → θ i j = θ j i) (Q : Operator n) :
    star (outState G z θ) ⬝ᵥ (Q *ᵥ outState G z θ) =
      ((prodEdgeGates z (thetaSym2 θ) G.edgeFinset)ᴴ * Q *
        prodEdgeGates z (thetaSym2 θ) G.edgeFinset) z z := by
  unfold outState
  rw [circuit_eq_prodEdgeGates G z θ hθsym]
  set U := prodEdgeGates z (thetaSym2 θ) G.edgeFinset
  calc star (U *ᵥ Pi.single z 1) ⬝ᵥ (Q *ᵥ (U *ᵥ Pi.single z 1))
      = (star (Pi.single z 1) ᵥ* Uᴴ) ⬝ᵥ ((Q * U) *ᵥ Pi.single z 1) := by
        rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
    _ = star (Pi.single z 1) ⬝ᵥ ((Uᴴ * (Q * U)) *ᵥ Pi.single z 1) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = (Uᴴ * Q * U) z z := by
        rw [Matrix.mul_assoc]
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-! ### 5. Master conjugation and site-peeling lemmas -/

private lemma prodEdgeGates_conjugate {n : ℕ} (z : BitString n) (θ : Sym2 (Fin n) → ℝ)
    (S : Finset (Sym2 (Fin n))) (Q : Operator n)
    (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hDich : ∀ e ∈ S,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) :
    (prodEdgeGates z θ S)ᴴ * Q * prodEdgeGates z θ S =
      prodEdgeGates z (fun e => -2 * θ e)
        (S.filter fun e => edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) * Q := by
  rw [prodEdgeGates_conjTranspose]
  induction S using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    have ha_nd : ¬ a.IsDiag := hS a (Finset.mem_insert_self a s)
    have hs_nd : ∀ e ∈ s, ¬ e.IsDiag := fun e he => hS e (Finset.mem_insert_of_mem he)
    have hs_dich : ∀ e ∈ s,
        edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
        edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e) :=
      fun e he => hDich e (Finset.mem_insert_of_mem he)
    have hstep := ih hs_nd hs_dich
    rw [prodEdgeGates_insert z (fun e => -θ e) ha, prodEdgeGates_insert z θ ha]
    have hcomm_a :
        edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e => -θ e) s * Q *
          (edgeGateSym2 z (θ a) a * prodEdgeGates z θ s) =
        edgeGateSym2 z (-θ a) a *
          (prodEdgeGates z (fun e => -θ e) s * Q * prodEdgeGates z θ s) *
          edgeGateSym2 z (θ a) a := by
      have hc := (prodEdgeGates_commute_gate z θ s (θ a) a).eq
      calc edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e => -θ e) s * Q *
              (edgeGateSym2 z (θ a) a * prodEdgeGates z θ s)
          = edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e => -θ e) s * Q *
              (prodEdgeGates z θ s * edgeGateSym2 z (θ a) a) := by rw [hc]
        _ = edgeGateSym2 z (-θ a) a *
              (prodEdgeGates z (fun e => -θ e) s * Q * prodEdgeGates z θ s) *
              edgeGateSym2 z (θ a) a := by simp [mul_assoc]
    rw [hcomm_a, hstep]
    set S_anti := s.filter fun e => edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)
    have hcomm_anti := (prodEdgeGates_commute_gate z (fun e => -2 * θ e) S_anti (-θ a) a).eq
    rw [← mul_assoc (edgeGateSym2 z (-θ a) a), ← hcomm_anti, mul_assoc, mul_assoc]
    by_cases hanti : edgeGenSym2 z a * Q = -(Q * edgeGenSym2 z a)
    · have hfilter :
          (insert a s).filter (fun e => edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
            insert a S_anti := by
        simp [Finset.filter_insert, hanti, S_anti]
      have ha_not : a ∉ S_anti := fun h => ha (Finset.mem_filter.mp h).1
      rw [hfilter, prodEdgeGates_insert z (fun e => -2 * θ e) ha_not]
      have hQa : Q * edgeGateSym2 z (θ a) a = edgeGateSym2 z (-θ a) a * Q := by
        rw [edgeGateSym2_eq_cos_add_I_sin z (θ a) ha_nd,
            edgeGateSym2_eq_cos_add_I_sin z (-θ a) ha_nd, Real.cos_neg, Real.sin_neg]
        have hQa_gen : Q * edgeGenSym2 z a = -(edgeGenSym2 z a * Q) := by rw [hanti, neg_neg]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul, hQa_gen, Complex.ofReal_neg, mul_neg, smul_neg, neg_smul, Matrix.neg_mul]
      rw [hQa, ← mul_assoc (edgeGateSym2 z (-θ a) a), edgeGateSym2_mul_add,
          show -θ a + -θ a = -2 * θ a by ring, ← mul_assoc,
          (prodEdgeGates_commute_gate z (fun e => -2 * θ e) S_anti (-2 * θ a) a).eq]
    · have hcomm_Q : edgeGenSym2 z a * Q = Q * edgeGenSym2 z a :=
        (hDich a (Finset.mem_insert_self a s)).resolve_right hanti
      have hfilter :
          (insert a s).filter (fun e => edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) = S_anti := by
        simp [Finset.filter_insert, hanti, S_anti]
      rw [hfilter]
      have hQa : Q * edgeGateSym2 z (θ a) a = edgeGateSym2 z (θ a) a * Q := by
        rw [edgeGateSym2_eq_cos_add_I_sin z (θ a) ha_nd]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul, hcomm_Q]
      rw [hQa, ← mul_assoc (edgeGateSym2 z (-θ a) a), edgeGateSym2_mul_add, neg_add_cancel,
          edgeGateSym2_zero, one_mul]

private def PreservesSite {n : ℕ} (k : Fin n) (M : Operator n) : Prop :=
  ∀ x y : BitString n, x k ≠ y k → M x y = 0

private lemma preservesSite_one {n : ℕ} (k : Fin n) : PreservesSite k (1 : Operator n) := by
  intro x y hxy
  have hne : x ≠ y := fun h => hxy (congrFun h k)
  simp [hne]

private lemma preservesSite_add {n : ℕ} {k : Fin n} {A B : Operator n}
    (hA : PreservesSite k A) (hB : PreservesSite k B) : PreservesSite k (A + B) := by
  intro x y hxy; simp [hA x y hxy, hB x y hxy]

private lemma preservesSite_smul {n : ℕ} {k : Fin n} (c : ℂ) {A : Operator n}
    (hA : PreservesSite k A) : PreservesSite k (c • A) := by
  intro x y hxy; simp [hA x y hxy]

private lemma preservesSite_mul {n : ℕ} {k : Fin n} {A B : Operator n}
    (hA : PreservesSite k A) (hB : PreservesSite k B) : PreservesSite k (A * B) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hxw : x k = w k
  · simp [hB w y (hxw ▸ hxy)]
  · simp [hA x w hxw]

private lemma preservesSite_pauliAt_of_ne {n : ℕ} {k i : Fin n} (hki : k ≠ i) (a : Fin 4) :
    PreservesSite k (pauliAt a i) := by
  intro x y hxy
  unfold pauliAt pauliString
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp [hki, pauli_0, hxy]

private lemma preservesSite_pauliAt_3 {n : ℕ} (k i : Fin n) : PreservesSite k (pauliAt 3 i) := by
  intro x y hxy
  unfold pauliAt pauliString
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  by_cases hki : k = i
  · subst hki
    dsimp only
    rw [if_pos rfl]
    generalize hxk : x k = bx; generalize hyk : y k = by_
    rw [hxk, hyk] at hxy
    clear hxk hyk
    fin_cases bx <;> fin_cases by_ <;> simp_all [pauli]
  · simp [hki, pauli_0, hxy]

private lemma preservesSite_edgeGen {n : ℕ} {m i j : Fin n} (z : BitString n)
    (hmi : m ≠ i) (hmj : m ≠ j) : PreservesSite m (edgeGen z i j) := by
  unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
  exact preservesSite_mul (preservesSite_pauliAt_of_ne hmi _) (preservesSite_pauliAt_of_ne hmj _)

private lemma preservesSite_edgeGateSym2 {n : ℕ} {k : Fin n} (z : BitString n) (c : ℝ)
    {e : Sym2 (Fin n)} (hk : k ∉ e) : PreservesSite k (edgeGateSym2 z c e) := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv; rw [edgeGateSym2_diag]; exact preservesSite_one k
    · have hku : k ≠ u := fun h => hk (by simp [h])
      have hkv : k ≠ v := fun h => hk (by simp [h])
      have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
      rw [edgeGateSym2_eq_cos_add_I_sin z c hnd, edgeGenSym2_mk z huv]
      exact preservesSite_add (preservesSite_smul _ (preservesSite_one k))
        (preservesSite_smul _ (preservesSite_edgeGen z hku hkv))

private lemma preservesSite_prodEdgeGates {n : ℕ} {k : Fin n} (z : BitString n)
    (θ : Sym2 (Fin n) → ℝ) (S : Finset (Sym2 (Fin n))) (hk : ∀ e ∈ S, k ∉ e) :
    PreservesSite k (prodEdgeGates z θ S) := by
  induction S using Finset.induction with
  | empty => rw [prodEdgeGates_empty]; exact preservesSite_one k
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ ha]
    exact preservesSite_mul
      (preservesSite_edgeGateSym2 z (θ a) (hk a (Finset.mem_insert_self a s)))
      (ih fun e he => hk e (Finset.mem_insert_of_mem he))

private lemma edgeGen_mul_apply_diag_eq_zero {n : ℕ} {k i : Fin n} (hik : i ≠ k)
    (z : BitString n) {M : Operator n} (hM : PreservesSite k M) :
    (edgeGen z i k * M) z z = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y k = z k
  · have hzero : edgeGen z i k z y = 0 := by
      rw [edgeGen_eq_pauliString z hik]
      unfold pauliString
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [or_true, ↓reduceIte, hy]
      rcases pIdx_eq_1_or_2 z k with h | h <;> rw [h] <;>
        (generalize z k = bz; fin_cases bz <;> simp [pauli])
    simp [hzero]
  · simp [hM y z hy]

private lemma edgeGate_mul_apply_diag {n : ℕ} {k i : Fin n} (hik : i ≠ k) (z : BitString n)
    (c : ℝ) {M : Operator n} (hM : PreservesSite k M) :
    (edgeGateSym2 z c s(i, k) * M) z z = (Real.cos c : ℂ) * M z z := by
  have hnd : ¬ (s(i, k) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hik
  rw [edgeGateSym2_eq_cos_add_I_sin z c hnd, edgeGenSym2_mk z hik, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    edgeGen_mul_apply_diag_eq_zero hik z hM, mul_zero, add_zero]

private lemma prodEdgeGates_star_mul_apply_diag {n : ℕ} (z : BitString n)
    (θ : Sym2 (Fin n) → ℝ) (i : Fin n) (T : Finset (Fin n)) (hi : i ∉ T)
    {M : Operator n} (hM : ∀ k ∈ T, PreservesSite k M) :
    (prodEdgeGates z θ (T.image fun k => s(i, k)) * M) z z =
      (∏ k ∈ T, (Real.cos (θ s(i, k)) : ℂ)) * M z z := by
  induction T using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert k s hk ih =>
    have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    have hnotmem : s(i, k) ∉ s.image (fun m => s(i, m)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, hmk⟩ | ⟨_, hmi⟩
      · exact hk (hmk ▸ hm)
      · exact his (hmi ▸ hm)
    rw [Finset.image_insert, prodEdgeGates_insert z θ hnotmem, mul_assoc,
        Finset.prod_insert hk, mul_assoc]
    have hpres_k : PreservesSite k (prodEdgeGates z θ (s.image fun m => s(i, m)) * M) := by
      refine preservesSite_mul ?_ (hM k (Finset.mem_insert_self k s))
      refine preservesSite_prodEdgeGates z θ _ fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hik.symm, fun h => hk (h ▸ hm)⟩
    rw [edgeGate_mul_apply_diag hik z (θ s(i, k)) hpres_k,
        ih his (fun m hm => hM m (Finset.mem_insert_of_mem hm))]

/-! ### 6. Commutation/anticommutation of `edgeGen` with `XX`, `YY`, `ZZ` -/

private lemma edgeGen_rel_XX {n : ℕ} (z : BitString n) {i j u v : Fin n} (hij : i ≠ j)
    (huv : u ≠ v) (hzi : z i = 0) (hzj : z j = 1) :
    (i ∈ s(u, v) →
      edgeGen z u v * (pauliAt 1 i * pauliAt 1 j) =
        -((pauliAt 1 i * pauliAt 1 j) * edgeGen z u v)) ∧
    (i ∉ s(u, v) →
      edgeGen z u v * (pauliAt 1 i * pauliAt 1 j) =
        (pauliAt 1 i * pauliAt 1 j) * edgeGen z u v) := by
  have hPi : pIdx z i = 2 := by simp [pIdx, hzi]
  have hPj : pIdx z j = 1 := by simp [pIdx, hzj]
  set Q := pauliAt 1 i * pauliAt 1 j
  constructor
  · intro hi_mem
    have hswap : ∃ k, k ≠ i ∧ edgeGen z u v = pauliAt 2 i * pauliAt (pIdx z k) k := by
      rcases Sym2.mem_iff.mp hi_mem with rfl | rfl
      · exact ⟨v, huv.symm, by rw [edgeGen, pOp_eq_pauliAt, pOp_eq_pauliAt, hPi]⟩
      · exact ⟨u, huv, by rw [edgeGen_symm z huv, edgeGen, pOp_eq_pauliAt, pOp_eq_pauliAt, hPi]⟩
    rcases hswap with ⟨k, hki, hgen⟩
    rw [hgen]
    have hcomm_kj : Commute (pauliAt (pIdx z k) k) (pauliAt 1 j) := by
      by_cases hkj : k = j
      · subst hkj; rw [hPj]
      · exact pauliAt_commute_of_ne hkj _ _
    have hcomm_ki := pauliAt_commute_of_ne hki (pIdx z k) 1
    have hcomm_ij := pauliAt_commute_of_ne hij 2 1
    have hanti_i := pauliAt_anticommute_same i (a := 2) (b := 1) (by decide) (by decide) (by decide)
    dsimp [Q]
    calc (pauliAt 2 i * pauliAt (pIdx z k) k) * (pauliAt 1 i * pauliAt 1 j)
        = (pauliAt 2 i * pauliAt 1 i) * (pauliAt (pIdx z k) k * pauliAt 1 j) := by
          rw [mul_assoc, ← mul_assoc (pauliAt (pIdx z k) k), hcomm_ki.eq, mul_assoc, ← mul_assoc]
      _ = (-(pauliAt 1 i * pauliAt 2 i)) * (pauliAt 1 j * pauliAt (pIdx z k) k) := by
          rw [hanti_i, hcomm_kj.eq]
      _ = -((pauliAt 1 i * pauliAt 1 j) * (pauliAt 2 i * pauliAt (pIdx z k) k)) := by
          rw [Matrix.neg_mul]; congr 1
          rw [mul_assoc, ← mul_assoc (pauliAt 2 i), hcomm_ij.eq, mul_assoc, ← mul_assoc]
  · intro hi_not
    have hui : u ≠ i := fun h => hi_not (by simp [h])
    have hvi : v ≠ i := fun h => hi_not (by simp [h])
    have hcomm_u : Commute (pauliAt (pIdx z u) u) Q := by
      dsimp [Q]
      refine Commute.mul_right (pauliAt_commute_of_ne hui _ _) ?_
      by_cases huj : u = j
      · subst huj; rw [hPj]; exact Commute.refl _
      · exact pauliAt_commute_of_ne huj _ _
    have hcomm_v : Commute (pauliAt (pIdx z v) v) Q := by
      dsimp [Q]
      refine Commute.mul_right (pauliAt_commute_of_ne hvi _ _) ?_
      by_cases hvj : v = j
      · subst hvj; rw [hPj]; exact Commute.refl _
      · exact pauliAt_commute_of_ne hvj _ _
    unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
    exact (hcomm_u.mul_left hcomm_v).eq

private lemma edgeGen_rel_YY {n : ℕ} (z : BitString n) {i j u v : Fin n} (hij : i ≠ j)
    (huv : u ≠ v) (hzi : z i = 0) (hzj : z j = 1) :
    (j ∈ s(u, v) →
      edgeGen z u v * (pauliAt 2 i * pauliAt 2 j) =
        -((pauliAt 2 i * pauliAt 2 j) * edgeGen z u v)) ∧
    (j ∉ s(u, v) →
      edgeGen z u v * (pauliAt 2 i * pauliAt 2 j) =
        (pauliAt 2 i * pauliAt 2 j) * edgeGen z u v) := by
  have hPi : pIdx z i = 2 := by simp [pIdx, hzi]
  have hPj : pIdx z j = 1 := by simp [pIdx, hzj]
  set Q := pauliAt 2 i * pauliAt 2 j
  constructor
  · intro hj_mem
    have hswap : ∃ k, k ≠ j ∧ edgeGen z u v = pauliAt 1 j * pauliAt (pIdx z k) k := by
      rcases Sym2.mem_iff.mp hj_mem with rfl | rfl
      · exact ⟨v, huv.symm, by rw [edgeGen, pOp_eq_pauliAt, pOp_eq_pauliAt, hPj]⟩
      · exact ⟨u, huv, by rw [edgeGen_symm z huv, edgeGen, pOp_eq_pauliAt, pOp_eq_pauliAt, hPj]⟩
    rcases hswap with ⟨k, hkj, hgen⟩
    rw [hgen]
    have hcomm_ki : Commute (pauliAt (pIdx z k) k) (pauliAt 2 i) := by
      by_cases hki : k = i
      · subst hki; rw [hPi]
      · exact pauliAt_commute_of_ne hki _ _
    have hcomm_kj := pauliAt_commute_of_ne hkj (pIdx z k) 2
    have hcomm_ji := pauliAt_commute_of_ne hij.symm 1 2
    have hanti_j := pauliAt_anticommute_same j (a := 1) (b := 2) (by decide) (by decide) (by decide)
    have hQswap : Q = pauliAt 2 j * pauliAt 2 i := (pauliAt_commute_of_ne hij 2 2).eq
    rw [hQswap]
    calc (pauliAt 1 j * pauliAt (pIdx z k) k) * (pauliAt 2 j * pauliAt 2 i)
        = (pauliAt 1 j * pauliAt 2 j) * (pauliAt (pIdx z k) k * pauliAt 2 i) := by
          rw [mul_assoc, ← mul_assoc (pauliAt (pIdx z k) k), hcomm_kj.eq, mul_assoc, ← mul_assoc]
      _ = (-(pauliAt 2 j * pauliAt 1 j)) * (pauliAt 2 i * pauliAt (pIdx z k) k) := by
          rw [hanti_j, hcomm_ki.eq]
      _ = -((pauliAt 2 j * pauliAt 2 i) * (pauliAt 1 j * pauliAt (pIdx z k) k)) := by
          rw [Matrix.neg_mul]; congr 1
          rw [mul_assoc, ← mul_assoc (pauliAt 1 j), hcomm_ji.eq, mul_assoc, ← mul_assoc]
  · intro hj_not
    have huj : u ≠ j := fun h => hj_not (by simp [h])
    have hvj : v ≠ j := fun h => hj_not (by simp [h])
    have hcomm_u : Commute (pauliAt (pIdx z u) u) Q := by
      dsimp [Q]
      refine Commute.mul_right ?_ (pauliAt_commute_of_ne huj _ _)
      by_cases hui : u = i
      · subst hui; rw [hPi]; exact Commute.refl _
      · exact pauliAt_commute_of_ne hui _ _
    have hcomm_v : Commute (pauliAt (pIdx z v) v) Q := by
      dsimp [Q]
      refine Commute.mul_right ?_ (pauliAt_commute_of_ne hvj _ _)
      by_cases hvi : v = i
      · subst hvi; rw [hPi]; exact Commute.refl _
      · exact pauliAt_commute_of_ne hvi _ _
    unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
    exact (hcomm_u.mul_left hcomm_v).eq

private lemma edgeGen_rel_ZZ {n : ℕ} (z : BitString n) {i j u v : Fin n} (hij : i ≠ j)
    (huv : u ≠ v) :
    (((i ∈ s(u, v) ∧ j ∉ s(u, v)) ∨ (j ∈ s(u, v) ∧ i ∉ s(u, v))) →
      edgeGen z u v * (pauliAt 3 i * pauliAt 3 j) =
        -((pauliAt 3 i * pauliAt 3 j) * edgeGen z u v)) ∧
    (¬ ((i ∈ s(u, v) ∧ j ∉ s(u, v)) ∨ (j ∈ s(u, v) ∧ i ∉ s(u, v))) →
      edgeGen z u v * (pauliAt 3 i * pauliAt 3 j) =
        (pauliAt 3 i * pauliAt 3 j) * edgeGen z u v) := by
  set Q := pauliAt 3 i * pauliAt 3 j
  have hanti_site (x : Fin n) :
      pauliAt (pIdx z x) x * pauliAt 3 x = -(pauliAt 3 x * pauliAt (pIdx z x) x) :=
    pauliAt_anticommute_same x (pIdx_ne_0 z x) (by decide) (pIdx_ne_3 z x)
  have hcomm_or_anti (x : Fin n) (hx : x = i ∨ x = j) :
      pauliAt (pIdx z x) x * Q = -(Q * pauliAt (pIdx z x) x) := by
    rcases hx with rfl | rfl
    · dsimp [Q]
      rw [← mul_assoc, hanti_site x, Matrix.neg_mul, mul_assoc,
          (pauliAt_commute_of_ne hij (pIdx z x) 3).eq, ← mul_assoc]
    · have hQswap : Q = pauliAt 3 x * pauliAt 3 i := (pauliAt_commute_of_ne hij 3 3).eq
      rw [hQswap, ← mul_assoc, hanti_site x, Matrix.neg_mul, mul_assoc,
          (pauliAt_commute_of_ne hij.symm (pIdx z x) 3).eq, ← mul_assoc]
  have hcomm_off (x : Fin n) (hxi : x ≠ i) (hxj : x ≠ j) :
      pauliAt (pIdx z x) x * Q = Q * pauliAt (pIdx z x) x :=
    ((pauliAt_commute_of_ne hxi (pIdx z x) 3).mul_right
      (pauliAt_commute_of_ne hxj (pIdx z x) 3)).eq
  have hflip_count (hu_in : u = i ∨ u = j) (hv_in : v = i ∨ v = j) :
      edgeGen z u v * Q = Q * edgeGen z u v := by
    unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
    rw [mul_assoc, hcomm_or_anti v hv_in, Matrix.mul_neg, ← mul_assoc,
        hcomm_or_anti u hu_in, Matrix.neg_mul, neg_neg, mul_assoc]
  constructor
  · intro hxor
    by_cases hu : u = i ∨ u = j
    · have hv : v ≠ i ∧ v ≠ j := by
        rcases hu with rfl | rfl
        · rcases hxor with ⟨_, hjnot⟩ | ⟨_, hinot⟩
          · exact ⟨huv.symm, fun h => hjnot (by simp [h])⟩
          · exact absurd (by simp : u ∈ s(u, v)) hinot
        · rcases hxor with ⟨_, hjnot⟩ | ⟨_, hinot⟩
          · exact absurd (by simp : u ∈ s(u, v)) hjnot
          · exact ⟨fun h => hinot (by simp [h]), huv.symm⟩
      unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
      rw [mul_assoc, hcomm_off v hv.1 hv.2, ← mul_assoc, hcomm_or_anti u hu,
          Matrix.neg_mul, mul_assoc]
    · push Not at hu
      have hv : v = i ∨ v = j := by
        rcases hxor with ⟨himem, _⟩ | ⟨hjmem, _⟩
        · rcases Sym2.mem_iff.mp himem with rfl | rfl
          · exact absurd rfl hu.1
          · exact Or.inl rfl
        · rcases Sym2.mem_iff.mp hjmem with rfl | rfl
          · exact absurd rfl hu.2
          · exact Or.inr rfl
      unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
      rw [mul_assoc, hcomm_or_anti v hv, Matrix.mul_neg, ← mul_assoc,
          hcomm_off u hu.1 hu.2, mul_assoc]
  · intro hnxor
    by_cases hu : u = i ∨ u = j
    · by_cases hv : v = i ∨ v = j
      · exact hflip_count hu hv
      · push Not at hv
        exfalso; apply hnxor
        rcases hu with rfl | rfl
        · exact Or.inl ⟨by simp, by simp [Sym2.mem_iff, hij.symm, hv.2.symm]⟩
        · exact Or.inr ⟨by simp, by simp [Sym2.mem_iff, hij, hv.1.symm]⟩
    · push Not at hu
      by_cases hv : v = i ∨ v = j
      · exfalso; apply hnxor
        rcases hv with rfl | rfl
        · exact Or.inl ⟨by simp, by simp [Sym2.mem_iff, hij.symm, hu.2.symm]⟩
        · exact Or.inr ⟨by simp, by simp [Sym2.mem_iff, hij, hu.1.symm]⟩
      · push Not at hv
        unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt]
        rw [mul_assoc, hcomm_off v hv.1 hv.2, ← mul_assoc, hcomm_off u hu.1 hu.2, mul_assoc]

private lemma edgeGen_mul_XX {n : ℕ} (z : BitString n) {i j : Fin n} (hij : i ≠ j)
    (hzi : z i = 0) (hzj : z j = 1) :
    edgeGen z i j * (pauliAt 1 i * pauliAt 1 j) = (-Complex.I) • pauliAt 3 i := by
  have hPi : pIdx z i = 2 := by simp [pIdx, hzi]
  have hPj : pIdx z j = 1 := by simp [pIdx, hzj]
  unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt, hPi, hPj]
  calc (pauliAt 2 i * pauliAt 1 j) * (pauliAt 1 i * pauliAt 1 j)
      = (pauliAt 2 i * pauliAt 1 i) * (pauliAt 1 j * pauliAt 1 j) := by
        rw [mul_assoc, ← mul_assoc (pauliAt 1 j), (pauliAt_commute_of_ne hij.symm 1 1).eq,
            mul_assoc, ← mul_assoc]
    _ = pauliAt 2 i * pauliAt 1 i := by rw [pauliAt_mul_self, mul_one]
    _ = (-Complex.I) • pauliAt 3 i := pauliAt_mul_same_smul i 2 1 3 (-Complex.I) pauli_2_mul_1

private lemma edgeGen_mul_YY {n : ℕ} (z : BitString n) {i j : Fin n} (hij : i ≠ j)
    (hzi : z i = 0) (hzj : z j = 1) :
    edgeGen z i j * (pauliAt 2 i * pauliAt 2 j) = Complex.I • pauliAt 3 j := by
  have hPi : pIdx z i = 2 := by simp [pIdx, hzi]
  have hPj : pIdx z j = 1 := by simp [pIdx, hzj]
  unfold edgeGen; rw [pOp_eq_pauliAt, pOp_eq_pauliAt, hPi, hPj]
  calc (pauliAt 2 i * pauliAt 1 j) * (pauliAt 2 i * pauliAt 2 j)
      = (pauliAt 2 i * pauliAt 2 i) * (pauliAt 1 j * pauliAt 2 j) := by
        rw [mul_assoc, ← mul_assoc (pauliAt 1 j), (pauliAt_commute_of_ne hij.symm 1 2).eq,
            mul_assoc, ← mul_assoc]
    _ = pauliAt 1 j * pauliAt 2 j := by rw [pauliAt_mul_self, one_mul]
    _ = Complex.I • pauliAt 3 j := pauliAt_mul_same_smul j 1 2 3 Complex.I pauli_1_mul_2

/-! ### 7. Expectation values of `X_i X_j`, `Y_i Y_j`, `Z_i Z_j` -/

private lemma not_comm_and_anticomm {n : ℕ} {A B : Operator n}
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hcomm : B * A = A * B) (hanti : B * A = -(A * B))
    (z : BitString n) : False := by
  have hzero : A * B = 0 := by
    have h2 : (2 : ℂ) • (A * B) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hcomm.symm.trans hanti)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h10 : (1 : Operator n) = 0 := by
    calc (1 : Operator n) = A * (A * B) * B := by rw [← mul_assoc, hA2, one_mul, hB2]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  have h10_entry := congrArg (fun M : Operator n => M z z) h10
  simp at h10_entry

private lemma not_comm_and_anticomm_pauliPair_edge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (z : BitString n) {i j : Fin n} (hij : i ≠ j) (a : Fin 4)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset)
    (hcomm : edgeGenSym2 z e * (pauliAt a i * pauliAt a j) =
      (pauliAt a i * pauliAt a j) * edgeGenSym2 z e)
    (hanti : edgeGenSym2 z e * (pauliAt a i * pauliAt a j) =
      -((pauliAt a i * pauliAt a j) * edgeGenSym2 z e)) : False := by
  have hQ2 : (pauliAt a i * pauliAt a j) * (pauliAt a i * pauliAt a j) = 1 := by
    rw [mul_assoc, ← mul_assoc (pauliAt a j), (pauliAt_commute_of_ne hij.symm a a).eq,
        mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hG2 : edgeGenSym2 z e * edgeGenSym2 z e = 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv, edgeGen_mul_self z huv]
  exact not_comm_and_anticomm hQ2 hG2 hcomm hanti z

private lemma pauliAt_3_diag {n : ℕ} (i : Fin n) (z : BitString n) :
    pauliAt 3 i z z = if z i = 0 then 1 else -1 := by
  unfold pauliAt pauliString
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ k ∈ Finset.univ.erase i, pauli (if k = i then 3 else 0) (z k) (z k) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [hki, pauli_0]
  rw [hrest, mul_one]
  dsimp only
  rw [if_pos rfl]
  generalize z i = b; fin_cases b <;> simp [pauli]

private lemma expect_XX_of_zero_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : BitString n) (θ : Fin n → Fin n → ℝ)
    (hθsym : ∀ u v, G.Adj u v → θ u v = θ v u)
    {i j : Fin n} (hadj : G.Adj i j) (hzi : z i = 0) (hzj : z j = 1) :
    star (outState G z θ) ⬝ᵥ ((pauliAt 1 i * pauliAt 1 j) *ᵥ outState G z θ) =
      ((-Real.sin (2 * θ i j) * neighborProduct G θ i j : ℝ) : ℂ) := by
  have hij : i ≠ j := G.ne_of_adj hadj
  set Q := pauliAt 1 i * pauliAt 1 j
  set θS := thetaSym2 θ
  have hedge_rel : ∀ e ∈ G.edgeFinset,
      (i ∈ e → edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
      (i ∉ e → edgeGenSym2 z e * Q = Q * edgeGenSym2 z e) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv]
      exact edgeGen_rel_XX z hij huv hzi hzj
  have hdich : ∀ e ∈ G.edgeFinset,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e) := fun e he => by
    by_cases hi : i ∈ e
    · exact Or.inr ((hedge_rel e he).1 hi)
    · exact Or.inl ((hedge_rel e he).2 hi)
  have hfilt : G.edgeFinset.filter (fun e => edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
      (G.neighborFinset i).image (fun k => s(i, k)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨he, hanti⟩
      by_cases hi : i ∈ e
      · induction e using Sym2.ind with
        | _ u v =>
          have hadj' : G.Adj u v := G.mem_edgeFinset.mp he
          rcases Sym2.mem_iff.mp hi with rfl | rfl
          · exact ⟨v, hadj', rfl⟩
          · exact ⟨u, hadj'.symm, Sym2.eq_swap⟩
      · exact False.elim (not_comm_and_anticomm_pauliPair_edge G z hij 1 he ((hedge_rel e he).2 hi) hanti)
    · rintro ⟨k, hadj', rfl⟩
      have he : s(i, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj'
      exact ⟨he, (hedge_rel s(i, k) he).1 (by simp)⟩
  rw [expect_outState_eq_diag G z θ hθsym Q,
      prodEdgeGates_conjugate z θS G.edgeFinset Q
        (fun e he => G.not_isDiag_of_mem_edgeFinset he) hdich, hfilt]
  have hj_mem : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hadj
  have hsplit : G.neighborFinset i = insert j ((G.neighborFinset i).erase j) :=
    (Finset.insert_erase hj_mem).symm
  have hnot : s(i, j) ∉ ((G.neighborFinset i).erase j).image (fun k => s(i, k)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)).symm
    rcases Sym2.eq_iff.mp heq with ⟨_, hkj'⟩ | ⟨_, hki'⟩
    · exact hkj hkj'
    · exact hki hki'
  rw [hsplit, Finset.image_insert, prodEdgeGates_insert z (fun e => -2 * θS e) hnot,
      ← (prodEdgeGates_commute_gate z (fun e => -2 * θS e) _ (-2 * θS s(i, j)) s(i, j)).eq,
      mul_assoc]
  have hi_not : i ∉ (G.neighborFinset i).erase j := fun h =>
    G.loopless.irrefl i ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp h).2)
  have hpres : ∀ k ∈ (G.neighborFinset i).erase j,
      PreservesSite k (edgeGateSym2 z (-2 * θS s(i, j)) s(i, j) * Q) := fun k hk => by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)).symm
    refine preservesSite_mul (preservesSite_edgeGateSym2 z _ (by simp [hki, hkj])) ?_
    exact preservesSite_mul (preservesSite_pauliAt_of_ne hki 1) (preservesSite_pauliAt_of_ne hkj 1)
  rw [prodEdgeGates_star_mul_apply_diag z (fun e => -2 * θS e) i ((G.neighborFinset i).erase j)
        hi_not hpres]
  have hcos_neg :
      ∏ k ∈ (G.neighborFinset i).erase j, (Real.cos (-2 * θS s(i, k)) : ℂ) =
        (neighborProduct G θ i j : ℂ) := by
    unfold neighborProduct
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hadj_ik : G.Adj i k := (G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2
    rw [show θS s(i, k) = θ i k from thetaSym2_mk G θ hθsym hadj_ik,
        show -2 * θ i k = -(2 * θ i k) by ring, Real.cos_neg]
  rw [hcos_neg]
  have hcore : (edgeGateSym2 z (-2 * θS s(i, j)) s(i, j) * Q) z z = (-Real.sin (2 * θ i j) : ℂ) := by
    have hnd : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
    rw [edgeGateSym2_eq_cos_add_I_sin z (-2 * θS s(i, j)) hnd, edgeGenSym2_mk z hij,
        show θS s(i, j) = θ i j from thetaSym2_mk G θ hθsym hadj,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hQzz : Q z z = 0 := by
      dsimp [Q]; rw [pauliAt_mul_pair 1 hij]; unfold pauliString
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [pauliPairString, hzi, pauli]
    have hGQ : edgeGen z i j * Q = (-Complex.I) • pauliAt 3 i := edgeGen_mul_XX z hij hzi hzj
    have hZzz : pauliAt 3 i z z = 1 := by rw [pauliAt_3_diag, if_pos hzi]
    rw [hQzz, mul_zero, zero_add, hGQ, Matrix.smul_apply, smul_eq_mul, hZzz, mul_one,
        show -2 * θ i j = -(2 * θ i j) by ring, Real.sin_neg, Complex.ofReal_neg]
    ring_nf; simp [Complex.I_sq]
  rw [hcore]; push_cast; ring

private lemma expect_YY_of_zero_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : BitString n) (θ : Fin n → Fin n → ℝ)
    (hθsym : ∀ u v, G.Adj u v → θ u v = θ v u)
    {i j : Fin n} (hadj : G.Adj i j) (hzi : z i = 0) (hzj : z j = 1) :
    star (outState G z θ) ⬝ᵥ ((pauliAt 2 i * pauliAt 2 j) *ᵥ outState G z θ) =
      ((-Real.sin (2 * θ i j) * neighborProduct G θ j i : ℝ) : ℂ) := by
  have hij : i ≠ j := G.ne_of_adj hadj
  set Q := pauliAt 2 i * pauliAt 2 j
  set θS := thetaSym2 θ
  have hedge_rel : ∀ e ∈ G.edgeFinset,
      (j ∈ e → edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
      (j ∉ e → edgeGenSym2 z e * Q = Q * edgeGenSym2 z e) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv]
      exact edgeGen_rel_YY z hij huv hzi hzj
  have hdich : ∀ e ∈ G.edgeFinset,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e) := fun e he => by
    by_cases hj : j ∈ e
    · exact Or.inr ((hedge_rel e he).1 hj)
    · exact Or.inl ((hedge_rel e he).2 hj)
  have hfilt : G.edgeFinset.filter (fun e => edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
      (G.neighborFinset j).image (fun k => s(j, k)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨he, hanti⟩
      by_cases hj : j ∈ e
      · induction e using Sym2.ind with
        | _ u v =>
          have hadj' : G.Adj u v := G.mem_edgeFinset.mp he
          rcases Sym2.mem_iff.mp hj with rfl | rfl
          · exact ⟨v, hadj', rfl⟩
          · exact ⟨u, hadj'.symm, Sym2.eq_swap⟩
      · exact False.elim (not_comm_and_anticomm_pauliPair_edge G z hij 2 he ((hedge_rel e he).2 hj) hanti)
    · rintro ⟨k, hadj', rfl⟩
      have he : s(j, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj'
      exact ⟨he, (hedge_rel s(j, k) he).1 (by simp)⟩
  rw [expect_outState_eq_diag G z θ hθsym Q,
      prodEdgeGates_conjugate z θS G.edgeFinset Q
        (fun e he => G.not_isDiag_of_mem_edgeFinset he) hdich, hfilt]
  have hi_mem : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr hadj.symm
  have hsplit : G.neighborFinset j = insert i ((G.neighborFinset j).erase i) :=
    (Finset.insert_erase hi_mem).symm
  have hnot : s(j, i) ∉ ((G.neighborFinset j).erase i).image (fun k => s(j, k)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (G.ne_of_adj ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hk).2)).symm
    rcases Sym2.eq_iff.mp heq with ⟨_, hki'⟩ | ⟨_, hkj'⟩
    · exact hki hki'
    · exact hkj hkj'
  rw [hsplit, Finset.image_insert, prodEdgeGates_insert z (fun e => -2 * θS e) hnot,
      ← (prodEdgeGates_commute_gate z (fun e => -2 * θS e) _ (-2 * θS s(j, i)) s(j, i)).eq,
      mul_assoc]
  have hj_not : j ∉ (G.neighborFinset j).erase i := fun h =>
    G.loopless.irrefl j ((G.mem_neighborFinset j j).mp (Finset.mem_erase.mp h).2)
  have hpres : ∀ k ∈ (G.neighborFinset j).erase i,
      PreservesSite k (edgeGateSym2 z (-2 * θS s(j, i)) s(j, i) * Q) := fun k hk => by
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (G.ne_of_adj ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hk).2)).symm
    refine preservesSite_mul (preservesSite_edgeGateSym2 z _ (by simp [hkj, hki])) ?_
    exact preservesSite_mul (preservesSite_pauliAt_of_ne hki 2) (preservesSite_pauliAt_of_ne hkj 2)
  rw [prodEdgeGates_star_mul_apply_diag z (fun e => -2 * θS e) j ((G.neighborFinset j).erase i)
        hj_not hpres]
  have hcos_neg :
      ∏ k ∈ (G.neighborFinset j).erase i, (Real.cos (-2 * θS s(j, k)) : ℂ) =
        (neighborProduct G θ j i : ℂ) := by
    unfold neighborProduct
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hadj_jk : G.Adj j k := (G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hk).2
    rw [show θS s(j, k) = θ j k from thetaSym2_mk G θ hθsym hadj_jk,
        show -2 * θ j k = -(2 * θ j k) by ring, Real.cos_neg]
  rw [hcos_neg]
  have hcore : (edgeGateSym2 z (-2 * θS s(j, i)) s(j, i) * Q) z z = (-Real.sin (2 * θ i j) : ℂ) := by
    have hnd : ¬ (s(j, i) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij.symm
    rw [edgeGateSym2_eq_cos_add_I_sin z (-2 * θS s(j, i)) hnd, edgeGenSym2_mk z hij.symm,
        edgeGen_symm z hij.symm, show (s(j, i) : Sym2 (Fin n)) = s(i, j) from Sym2.eq_swap,
        show θS s(i, j) = θ i j from thetaSym2_mk G θ hθsym hadj,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hQzz : Q z z = 0 := by
      dsimp [Q]; rw [pauliAt_mul_pair 2 hij]; unfold pauliString
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [pauliPairString, hzi, pauli]
    have hGQ : edgeGen z i j * Q = Complex.I • pauliAt 3 j := edgeGen_mul_YY z hij hzi hzj
    have hZzz : pauliAt 3 j z z = -1 := by rw [pauliAt_3_diag, if_neg (by simp [hzj])]
    rw [hQzz, mul_zero, zero_add, hGQ, Matrix.smul_apply, smul_eq_mul, hZzz, mul_neg_one,
        show -2 * θ i j = -(2 * θ i j) by ring, Real.sin_neg, Complex.ofReal_neg]
    ring_nf; simp [Complex.I_sq]
  rw [hcore]; push_cast; ring

/-! ### 8. Common-neighbor involution product and `Z_i Z_j` expectation -/

private noncomputable def prodLinearInv {W : Type*} {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix α α ℂ) (S : Finset W) (a b : W → ℂ) : Matrix α α ℂ :=
  S.noncommProd (fun k => a k • (1 : Matrix α α ℂ) + b k • G) fun _ _ _ _ _ =>
    commute_linear_comb (Commute.refl G) _ _ _ _

private lemma prodLinearInv_empty {W : Type*} {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix α α ℂ) (a b : W → ℂ) : prodLinearInv G (∅ : Finset W) a b = 1 :=
  Finset.noncommProd_empty _ _

private lemma prodLinearInv_insert {W : Type*} [DecidableEq W] {α : Type*} [Fintype α]
    [DecidableEq α] (G : Matrix α α ℂ) (a b : W → ℂ) {x : W} {s : Finset W} (hx : x ∉ s) :
    prodLinearInv G (insert x s) a b = (a x • 1 + b x • G) * prodLinearInv G s a b :=
  Finset.noncommProd_insert_of_notMem s x _ _ hx

private lemma prodLinearInv_commute {W : Type*} {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix α α ℂ) (s : Finset W) (a b : W → ℂ) (c d : ℂ) :
    Commute (c • (1 : Matrix α α ℂ) + d • G) (prodLinearInv G s a b) := by
  classical
  induction s using Finset.induction with
  | empty => rw [prodLinearInv_empty]; exact Commute.one_right _
  | insert x s' hx ih =>
    rw [prodLinearInv_insert G a b hx]
    exact (commute_linear_comb (Commute.refl G) c d (a x) (b x)).mul_right ih

private lemma prod_linear_involution {W : Type*} [DecidableEq W] {α : Type*} [Fintype α]
    [DecidableEq α] {G : Matrix α α ℂ} (hG : G * G = 1) (S : Finset W) (a b : W → ℂ) :
    prodLinearInv G S a b =
      (∑ T ∈ S.powerset.filter (fun T => Even T.card),
        (∏ k ∈ T, b k) * (∏ k ∈ S \ T, a k)) • (1 : Matrix α α ℂ) +
      (∑ T ∈ S.powerset.filter (fun T => Odd T.card),
        (∏ k ∈ T, b k) * (∏ k ∈ S \ T, a k)) • G := by
  induction S using Finset.induction with
  | empty =>
    rw [prodLinearInv_empty]
    simp [Finset.powerset_empty, Finset.filter_singleton]
  | insert x s hx ih =>
    rw [prodLinearInv_insert G a b hx, ih]
    set E := ∑ T ∈ s.powerset.filter (fun T => Even T.card), (∏ k ∈ T, b k) * (∏ k ∈ s \ T, a k)
    set O := ∑ T ∈ s.powerset.filter (fun T => Odd T.card), (∏ k ∈ T, b k) * (∏ k ∈ s \ T, a k)
    have hmul :
        (a x • (1 : Matrix α α ℂ) + b x • G) * (E • 1 + O • G) =
          (a x * E + b x * O) • 1 + (a x * O + b x * E) • G := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        mul_one, one_mul, hG]
      ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hmul]
    have hpow : (insert x s).powerset = s.powerset ∪ s.powerset.image (insert x) :=
      Finset.powerset_insert s x
    have hdisj_pow : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, -, rfl⟩
      exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x U))
    have hsdiff_ins : ∀ U ⊆ s, insert x s \ insert x U = s \ U := fun U hUs => by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hy, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact ⟨hy, fun h => hnot (Or.inr h)⟩
      · rintro ⟨hy, hnot⟩
        exact ⟨Or.inr hy, fun h => h.elim (fun h' => hx (h' ▸ hy)) hnot⟩
    have hinj : ∀ U₁ ∈ s.powerset, ∀ U₂ ∈ s.powerset, insert x U₁ = insert x U₂ → U₁ = U₂ := by
      intro U₁ hU₁ U₂ hU₂ heq
      have hx1 : x ∉ U₁ := fun h => hx (Finset.mem_powerset.mp hU₁ h)
      have hx2 : x ∉ U₂ := fun h => hx (Finset.mem_powerset.mp hU₂ h)
      have h1 := congrArg (fun A => Finset.erase A x) heq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
    have hEven :
        ∑ T ∈ (insert x s).powerset.filter (fun T => Even T.card),
          (∏ k ∈ T, b k) * (∏ k ∈ insert x s \ T, a k) = a x * E + b x * O := by
      rw [hpow, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_pow)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTs : T ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hxT : x ∉ T := fun h => hx (hTs h)
        rw [Finset.insert_sdiff_of_notMem s hxT, Finset.prod_insert (by simp [hx])]; ring
      · have hfilt_img :
            (s.powerset.image (insert x)).filter (fun T => Even T.card) =
              (s.powerset.filter (fun U => Odd U.card)).image (insert x) := by
          ext T; simp only [Finset.mem_filter, Finset.mem_image]; constructor
          · rintro ⟨⟨U, hU, rfl⟩, hEv⟩
            have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.mp hU h)
            refine ⟨U, ⟨hU, ?_⟩, rfl⟩
            rwa [Finset.card_insert_of_notMem hxU, Nat.even_add_one, Nat.not_even_iff_odd] at hEv
          · rintro ⟨U, ⟨hU, hOdd⟩, rfl⟩
            have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.mp hU h)
            refine ⟨⟨U, hU, rfl⟩, ?_⟩
            rwa [Finset.card_insert_of_notMem hxU, Nat.even_add_one, Nat.not_even_iff_odd]
        rw [hfilt_img, Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU => ?_
          have hUs : U ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
          rw [hsdiff_ins U hUs, Finset.prod_insert (fun h => hx (hUs h))]; ring
        · intro U₁ hU₁ U₂ hU₂ heq
          exact hinj U₁ (Finset.mem_filter.mp hU₁).1 U₂ (Finset.mem_filter.mp hU₂).1 heq
    have hOdd :
        ∑ T ∈ (insert x s).powerset.filter (fun T => Odd T.card),
          (∏ k ∈ T, b k) * (∏ k ∈ insert x s \ T, a k) = a x * O + b x * E := by
      rw [hpow, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_pow)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTs : T ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hxT : x ∉ T := fun h => hx (hTs h)
        rw [Finset.insert_sdiff_of_notMem s hxT, Finset.prod_insert (by simp [hx])]; ring
      · have hfilt_img :
            (s.powerset.image (insert x)).filter (fun T => Odd T.card) =
              (s.powerset.filter (fun U => Even U.card)).image (insert x) := by
          ext T; simp only [Finset.mem_filter, Finset.mem_image]; constructor
          · rintro ⟨⟨U, hU, rfl⟩, hOd⟩
            have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.mp hU h)
            refine ⟨U, ⟨hU, ?_⟩, rfl⟩
            rwa [Finset.card_insert_of_notMem hxU, Nat.odd_add_one, Nat.not_odd_iff_even] at hOd
          · rintro ⟨U, ⟨hU, hEv⟩, rfl⟩
            have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.mp hU h)
            refine ⟨⟨U, hU, rfl⟩, ?_⟩
            rwa [Finset.card_insert_of_notMem hxU, Nat.odd_add_one, Nat.not_odd_iff_even]
        rw [hfilt_img, Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU => ?_
          have hUs : U ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
          rw [hsdiff_ins U hUs, Finset.prod_insert (fun h => hx (hUs h))]; ring
        · intro U₁ hU₁ U₂ hU₂ heq
          exact hinj U₁ (Finset.mem_filter.mp hU₁).1 U₂ (Finset.mem_filter.mp hU₂).1 heq
    rw [hEven, hOdd]

private lemma prod_common_neighbors_diag {n : ℕ} (z : BitString n) (θS : Sym2 (Fin n) → ℝ)
    {i j : Fin n} (hij : i ≠ j) (Δ : Finset (Fin n)) (hi : i ∉ Δ) (hj : j ∉ Δ)
    {M : Operator n} (hM : ∀ k ∈ Δ, PreservesSite k M) :
    (prodEdgeGates z (fun e => -2 * θS e) (Δ.image (fun k => s(i, k))) *
      prodEdgeGates z (fun e => -2 * θS e) (Δ.image (fun k => s(j, k))) * M) z z =
    (prodLinearInv (edgeGen z i j) Δ
      (fun k => ((Real.cos (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)) : ℝ) : ℂ))
      (fun k => ((-Real.sin (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)) : ℝ) : ℂ)) * M) z z := by
  induction Δ using Finset.induction generalizing M with
  | empty => simp [prodEdgeGates_empty, prodLinearInv_empty]
  | insert k s hk ih =>
    have hki : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
    have hkj : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self k s)
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
    have hnot_i : s(i, k) ∉ s.image (fun m => s(i, m)) := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, hmk⟩ | ⟨_, hmi⟩
      · exact hk (hmk ▸ hm)
      · exact his (hmi ▸ hm)
    have hnot_j : s(j, k) ∉ s.image (fun m => s(j, m)) := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, hmk⟩ | ⟨_, hmj⟩
      · exact hk (hmk ▸ hm)
      · exact hjs (hmj ▸ hm)
    set F_k : Operator n :=
      ((Real.cos (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)) : ℝ) : ℂ) • 1 +
      ((-Real.sin (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)) : ℝ) : ℂ) • edgeGen z i j
    have hpair_exp :
        edgeGateSym2 z (-2 * θS s(i, k)) s(i, k) * edgeGateSym2 z (-2 * θS s(j, k)) s(j, k) =
          F_k +
          ((-Complex.I * (Real.cos (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)) : ℂ)) •
              edgeGen z j k +
           (-Complex.I * (Real.sin (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)) : ℂ)) •
              edgeGen z i k) := by
      have hndi : ¬ (s(i, k) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hki
      have hndj : ¬ (s(j, k) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hkj
      rw [edgeGateSym2_eq_cos_add_I_sin z (-2 * θS s(i, k)) hndi,
          edgeGateSym2_eq_cos_add_I_sin z (-2 * θS s(j, k)) hndj,
          edgeGenSym2_mk z hki, edgeGenSym2_mk z hkj,
          show -2 * θS s(i, k) = -(2 * θS s(i, k)) by ring,
          show -2 * θS s(j, k) = -(2 * θS s(j, k)) by ring,
          Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        mul_one, one_mul, edgeGen_mul_edgeGen_common z hkj]
      ext x y
      simp only [F_k, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_mul]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [Finset.image_insert, Finset.image_insert,
        prodEdgeGates_insert z (fun e => -2 * θS e) hnot_i,
        prodEdgeGates_insert z (fun e => -2 * θS e) hnot_j]
    set P_i := prodEdgeGates z (fun e => -2 * θS e) (s.image fun m => s(i, m))
    set P_j := prodEdgeGates z (fun e => -2 * θS e) (s.image fun m => s(j, m))
    have hreord :
        edgeGateSym2 z (-2 * θS s(i, k)) s(i, k) * P_i *
            (edgeGateSym2 z (-2 * θS s(j, k)) s(j, k) * P_j) * M =
        (edgeGateSym2 z (-2 * θS s(i, k)) s(i, k) * edgeGateSym2 z (-2 * θS s(j, k)) s(j, k)) *
            (P_i * P_j * M) := by
      have hc := (prodEdgeGates_commute_gate z (fun e => -2 * θS e)
        (s.image fun m => s(i, m)) (-2 * θS s(j, k)) s(j, k)).eq
      calc edgeGateSym2 z (-2 * θS s(i, k)) s(i, k) * P_i *
              (edgeGateSym2 z (-2 * θS s(j, k)) s(j, k) * P_j) * M
          = edgeGateSym2 z (-2 * θS s(i, k)) s(i, k) *
              (P_i * edgeGateSym2 z (-2 * θS s(j, k)) s(j, k)) * P_j * M := by simp [mul_assoc]
        _ = edgeGateSym2 z (-2 * θS s(i, k)) s(i, k) *
              (edgeGateSym2 z (-2 * θS s(j, k)) s(j, k) * P_i) * P_j * M := by rw [hc]
        _ = (edgeGateSym2 z (-2 * θS s(i, k)) s(i, k) * edgeGateSym2 z (-2 * θS s(j, k)) s(j, k)) *
              (P_i * P_j * M) := by simp [mul_assoc]
    have hpres_rest_k : PreservesSite k (P_i * P_j * M) := by
      refine preservesSite_mul (preservesSite_mul ?_ ?_) (hM k (Finset.mem_insert_self k s))
      · refine preservesSite_prodEdgeGates z _ _ fun e he => ?_
        rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
        simp only [Sym2.mem_iff, not_or]; exact ⟨hki.symm, fun h => hk (h ▸ hm)⟩
      · refine preservesSite_prodEdgeGates z _ _ fun e he => ?_
        rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
        simp only [Sym2.mem_iff, not_or]; exact ⟨hkj.symm, fun h => hk (h ▸ hm)⟩
    have hdrop :
        ((F_k +
          ((-Complex.I * (Real.cos (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)) : ℂ)) •
              edgeGen z j k +
           (-Complex.I * (Real.sin (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)) : ℂ)) •
              edgeGen z i k)) * (P_i * P_j * M)) z z =
        (F_k * (P_i * P_j * M)) z z := by
      set C_k : Operator n :=
        (-Complex.I * (Real.cos (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)) : ℂ)) • edgeGen z j k +
        (-Complex.I * (Real.sin (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)) : ℂ)) • edgeGen z i k
      have hC_zero : (C_k * (P_i * P_j * M)) z z = 0 := by
        dsimp [C_k]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          edgeGen_mul_apply_diag_eq_zero hkj z hpres_rest_k,
          edgeGen_mul_apply_diag_eq_zero hki z hpres_rest_k, mul_zero, add_zero]
      change ((F_k + C_k) * (P_i * P_j * M)) z z = (F_k * (P_i * P_j * M)) z z
      rw [Matrix.add_mul F_k C_k, Matrix.add_apply, hC_zero, add_zero]
    rw [hreord, hpair_exp, hdrop]
    have hFk_comm (S_any : Finset (Sym2 (Fin n))) :
        Commute F_k (prodEdgeGates z (fun e => -2 * θS e) S_any) := by
      have hGen_comm : Commute (edgeGen z i j) (prodEdgeGates z (fun e => -2 * θS e) S_any) := by
        induction S_any using Finset.induction with
        | empty => rw [prodEdgeGates_empty]; exact Commute.one_right _
        | insert e S' he' ihS =>
          rw [prodEdgeGates_insert z _ he']
          refine Commute.mul_right ?_ ihS
          by_cases hed : e.IsDiag
          · simp [edgeGateSym2, hed, Commute.one_right]
          · rw [edgeGateSym2_eq_cos_add_I_sin z _ hed]
            refine Commute.add_right ((Commute.one_right _).smul_right _) ?_
            have hcg := edgeGenSym2_commute z s(i, j) e
            rw [edgeGenSym2_mk z hij] at hcg
            exact hcg.smul_right _
      exact ((Commute.one_left _).smul_left _).add_left (hGen_comm.smul_left _)
    have hmove : F_k * (P_i * P_j * M) = P_i * P_j * (F_k * M) := by
      calc F_k * (P_i * P_j * M)
          = (F_k * P_i) * P_j * M := by simp [mul_assoc]
        _ = (P_i * F_k) * P_j * M := by rw [(hFk_comm _).eq]
        _ = P_i * (F_k * P_j) * M := by simp [mul_assoc]
        _ = P_i * (P_j * F_k) * M := by rw [(hFk_comm _).eq]
        _ = P_i * P_j * (F_k * M) := by simp [mul_assoc]
    have hpres_FkM : ∀ m ∈ s, PreservesSite m (F_k * M) := fun m hm => by
      have hmi : m ≠ i := fun h => his (h ▸ hm)
      have hmj : m ≠ j := fun h => hjs (h ▸ hm)
      refine preservesSite_mul ?_ (hM m (Finset.mem_insert_of_mem hm))
      exact preservesSite_add (preservesSite_smul _ (preservesSite_one m))
        (preservesSite_smul _ (preservesSite_edgeGen z hmi hmj))
    rw [hmove, ih his hjs hpres_FkM, prodLinearInv_insert _ _ _ hk]
    have hFk_comm_prod := prodLinearInv_commute (edgeGen z i j) s
      (fun m => ((Real.cos (2 * θS s(i, m)) * Real.cos (2 * θS s(j, m)) : ℝ) : ℂ))
      (fun m => ((-Real.sin (2 * θS s(i, m)) * Real.sin (2 * θS s(j, m)) : ℝ) : ℂ))
      ((Real.cos (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)) : ℝ) : ℂ)
      ((-Real.sin (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)) : ℝ) : ℂ)
    rw [← mul_assoc, ← hFk_comm_prod.eq, mul_assoc]

private lemma expect_ZZ_of_ne {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : BitString n) (θ : Fin n → Fin n → ℝ)
    (hθsym : ∀ u v, G.Adj u v → θ u v = θ v u)
    {i j : Fin n} (hij : i ≠ j) (hzn : z i ≠ z j) :
    let Δ := G.neighborFinset i ∩ G.neighborFinset j
    star (outState G z θ) ⬝ᵥ ((pauliAt 3 i * pauliAt 3 j) *ᵥ outState G z θ) =
    -(((∑ T ∈ Δ.powerset.filter (fun T => Even T.card),
        (∏ k ∈ T, Real.sin (2 * θ i k) * Real.sin (2 * θ j k)) *
        (∏ k ∈ ((G.neighborFinset i).erase j) \ T, Real.cos (2 * θ i k)) *
        (∏ k ∈ ((G.neighborFinset j).erase i) \ T, Real.cos (2 * θ j k)) : ℝ) : ℂ)) := by
  intro Δ
  set Q := pauliAt 3 i * pauliAt 3 j
  set θS := thetaSym2 θ
  have hedge_rel : ∀ e ∈ G.edgeFinset,
      (((i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)) → edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
      (¬ ((i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)) → edgeGenSym2 z e * Q = Q * edgeGenSym2 z e) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv]
      exact edgeGen_rel_ZZ z hij huv
  have hdich : ∀ e ∈ G.edgeFinset,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e) := fun e he => by
    by_cases hxor : (i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)
    · exact Or.inr ((hedge_rel e he).1 hxor)
    · exact Or.inl ((hedge_rel e he).2 hxor)
  have hfilt : G.edgeFinset.filter (fun e => edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
      ((G.neighborFinset i).erase j).image (fun k => s(i, k)) ∪
      ((G.neighborFinset j).erase i).image (fun k => s(j, k)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨he, hanti⟩
      by_cases hxor : (i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)
      · induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          rcases hxor with ⟨himem, hjnot⟩ | ⟨hjmem, hinot⟩
          · left
            rcases Sym2.mem_iff.mp himem with rfl | rfl
            · exact ⟨v, ⟨fun h => hjnot (by simp [h]), hadj⟩, rfl⟩
            · exact ⟨u, ⟨fun h => hjnot (by simp [h]), hadj.symm⟩, Sym2.eq_swap⟩
          · right
            rcases Sym2.mem_iff.mp hjmem with rfl | rfl
            · exact ⟨v, ⟨fun h => hinot (by simp [h]), hadj⟩, rfl⟩
            · exact ⟨u, ⟨fun h => hinot (by simp [h]), hadj.symm⟩, Sym2.eq_swap⟩
      · exact False.elim (not_comm_and_anticomm_pauliPair_edge G z hij 3 he ((hedge_rel e he).2 hxor) hanti)
    · rintro (⟨k, ⟨hkj, hadj⟩, rfl⟩ | ⟨k, ⟨hki, hadj⟩, rfl⟩)
      · have he : s(i, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        exact ⟨he, (hedge_rel s(i, k) he).1 (Or.inl ⟨by simp, by simp [hij.symm, hkj.symm]⟩)⟩
      · have he : s(j, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        exact ⟨he, (hedge_rel s(j, k) he).1 (Or.inr ⟨by simp, by simp [hij, hki.symm]⟩)⟩
  rw [expect_outState_eq_diag G z θ hθsym Q,
      prodEdgeGates_conjugate z θS G.edgeFinset Q
        (fun e he => G.not_isDiag_of_mem_edgeFinset he) hdich, hfilt]
  set Ni := (G.neighborFinset i).erase j
  set Nj := (G.neighborFinset j).erase i
  have hΔ_sub_Ni : Δ ⊆ Ni := fun k hk => by
    have ⟨hki, hkj⟩ := Finset.mem_inter.mp hk
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset j k).mp hkj)).symm, hki⟩
  have hΔ_sub_Nj : Δ ⊆ Nj := fun k hk => by
    have ⟨hki, hkj⟩ := Finset.mem_inter.mp hk
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset i k).mp hki)).symm, hkj⟩
  have hi_not_Ni : i ∉ Ni := fun h =>
    G.loopless.irrefl i ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp h).2)
  have hj_not_Nj : j ∉ Nj := fun h =>
    G.loopless.irrefl j ((G.mem_neighborFinset j j).mp (Finset.mem_erase.mp h).2)
  have hi_not_Δ : i ∉ Δ := fun h => hi_not_Ni (hΔ_sub_Ni h)
  have hj_not_Δ : j ∉ Δ := fun h => hj_not_Nj (hΔ_sub_Nj h)
  have hdisj_ij : Disjoint (Ni.image (fun k => s(i, k))) (Nj.image (fun k => s(j, k))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨hji, _⟩ | ⟨hk1j, _⟩
    · exact hij hji.symm
    · exact (Finset.mem_erase.mp hk1).1 hk1j.symm
  rw [prodEdgeGates_union z (fun e => -2 * θS e) hdisj_ij]
  have hNi_split : Ni = (Ni \ Δ) ∪ Δ := (Finset.sdiff_union_of_subset hΔ_sub_Ni).symm
  have hNj_split : Nj = (Nj \ Δ) ∪ Δ := (Finset.sdiff_union_of_subset hΔ_sub_Nj).symm
  have hdisj_Ni : Disjoint ((Ni \ Δ).image fun k => s(i, k)) (Δ.image fun k => s(i, k)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, hk2, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hk⟩ | ⟨_, hk2i⟩
    · exact (Finset.mem_sdiff.mp hk1).2 (hk ▸ hk2)
    · exact hi_not_Δ (hk2i ▸ hk2)
  have hdisj_Nj : Disjoint ((Nj \ Δ).image fun k => s(j, k)) (Δ.image fun k => s(j, k)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, hk2, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hk⟩ | ⟨_, hk2j⟩
    · exact (Finset.mem_sdiff.mp hk1).2 (hk ▸ hk2)
    · exact hj_not_Δ (hk2j ▸ hk2)
  rw [hNi_split, hNj_split, Finset.image_union, Finset.image_union,
      prodEdgeGates_union z (fun e => -2 * θS e) hdisj_Ni,
      prodEdgeGates_union z (fun e => -2 * θS e) hdisj_Nj]
  set P_i_only := prodEdgeGates z (fun e => -2 * θS e) ((Ni \ Δ).image fun k => s(i, k))
  set P_i_Δ := prodEdgeGates z (fun e => -2 * θS e) (Δ.image fun k => s(i, k))
  set P_j_only := prodEdgeGates z (fun e => -2 * θS e) ((Nj \ Δ).image fun k => s(j, k))
  set P_j_Δ := prodEdgeGates z (fun e => -2 * θS e) (Δ.image fun k => s(j, k))
  have hcomm_mid : Commute P_i_Δ P_j_only := prodEdgeGates_commute z _ _ _ _
  have hreord :
      P_i_only * P_i_Δ * (P_j_only * P_j_Δ) * Q =
        P_i_only * (P_j_only * (P_i_Δ * P_j_Δ * Q)) := by
    calc P_i_only * P_i_Δ * (P_j_only * P_j_Δ) * Q
        = P_i_only * (P_i_Δ * P_j_only) * P_j_Δ * Q := by simp [mul_assoc]
      _ = P_i_only * (P_j_only * P_i_Δ) * P_j_Δ * Q := by rw [hcomm_mid.eq]
      _ = P_i_only * (P_j_only * (P_i_Δ * P_j_Δ * Q)) := by simp [mul_assoc]
  rw [hreord]
  have hpres_Q (k : Fin n) : PreservesSite k Q :=
    preservesSite_mul (preservesSite_pauliAt_3 k i) (preservesSite_pauliAt_3 k j)
  have hpres_for_Ni :
      ∀ k ∈ Ni \ Δ, PreservesSite k (P_j_only * (P_i_Δ * P_j_Δ * Q)) := fun k hk => by
    have ⟨hkNi, hkΔ⟩ := Finset.mem_sdiff.mp hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hkNi).1
    have hki : k ≠ i := (G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hkNi).2)).symm
    have hk_not_Nj : k ∉ Nj := fun h => hkΔ (Finset.mem_inter.mpr
      ⟨(Finset.mem_erase.mp hkNi).2, (Finset.mem_erase.mp h).2⟩)
    refine preservesSite_mul ?_ (preservesSite_mul (preservesSite_mul ?_ ?_) (hpres_Q k))
    · refine preservesSite_prodEdgeGates z _ _ fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hkj, fun h => hk_not_Nj (h ▸ (Finset.mem_sdiff.mp hm).1)⟩
    · refine preservesSite_prodEdgeGates z _ _ fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]; exact ⟨hki, fun h => hkΔ (h ▸ hm)⟩
    · refine preservesSite_prodEdgeGates z _ _ fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]; exact ⟨hkj, fun h => hkΔ (h ▸ hm)⟩
  rw [prodEdgeGates_star_mul_apply_diag z (fun e => -2 * θS e) i (Ni \ Δ)
        (fun h => hi_not_Ni (Finset.mem_sdiff.mp h).1) hpres_for_Ni]
  have hpres_for_Nj : ∀ k ∈ Nj \ Δ, PreservesSite k (P_i_Δ * P_j_Δ * Q) := fun k hk => by
    have ⟨hkNj, hkΔ⟩ := Finset.mem_sdiff.mp hk
    have hki : k ≠ i := (Finset.mem_erase.mp hkNj).1
    have hkj : k ≠ j := (G.ne_of_adj ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hkNj).2)).symm
    refine preservesSite_mul (preservesSite_mul ?_ ?_) (hpres_Q k)
    · refine preservesSite_prodEdgeGates z _ _ fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]; exact ⟨hki, fun h => hkΔ (h ▸ hm)⟩
    · refine preservesSite_prodEdgeGates z _ _ fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]; exact ⟨hkj, fun h => hkΔ (h ▸ hm)⟩
  rw [prodEdgeGates_star_mul_apply_diag z (fun e => -2 * θS e) j (Nj \ Δ)
        (fun h => hj_not_Nj (Finset.mem_sdiff.mp h).1) hpres_for_Nj]
  rw [prod_common_neighbors_diag z θS hij Δ hi_not_Δ hj_not_Δ (fun k _ => hpres_Q k),
      prod_linear_involution (edgeGen_mul_self z hij) Δ]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hGQ_zz : (edgeGen z i j * Q) z z = 0 := edgeGen_mul_apply_diag_eq_zero hij z (hpres_Q j)
  have hQ_zz : Q z z = -1 := by
    dsimp [Q]; rw [pauliAt_mul_pair 3 hij]; unfold pauliString
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j, pauli (pauliPairString 3 i j k) (z k) (z k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [pauliPairString, hki, hkj, pauli_0]
    rw [hrest, mul_one]
    simp only [pauliPairString, true_or, or_true, ↓reduceIte]
    generalize hzi : z i = bi; generalize hzj : z j = bj
    rw [hzi, hzj] at hzn
    fin_cases bi <;> fin_cases bj <;> first | exact absurd rfl hzn | simp [pauli]
  rw [hGQ_zz, mul_zero, add_zero, hQ_zz, mul_neg_one]
  have hθS_i : ∀ k ∈ Ni, θS s(i, k) = θ i k := fun k hk =>
    thetaSym2_mk G θ hθsym ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)
  have hθS_j : ∀ k ∈ Nj, θS s(j, k) = θ j k := fun k hk =>
    thetaSym2_mk G θ hθsym ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hk).2)
  have hci :
      ∏ k ∈ Ni \ Δ, (Real.cos (-2 * θS s(i, k)) : ℂ) =
        ((∏ k ∈ Ni \ Δ, Real.cos (2 * θ i k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [hθS_i k (Finset.mem_sdiff.mp hk).1, show -2 * θ i k = -(2 * θ i k) by ring, Real.cos_neg]
  have hcj :
      ∏ k ∈ Nj \ Δ, (Real.cos (-2 * θS s(j, k)) : ℂ) =
        ((∏ k ∈ Nj \ Δ, Real.cos (2 * θ j k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [hθS_j k (Finset.mem_sdiff.mp hk).1, show -2 * θ j k = -(2 * θ j k) by ring, Real.cos_neg]
  rw [hci, hcj]
  have hterm :
      ∀ T ∈ Δ.powerset.filter (fun T => Even T.card),
        ((∏ k ∈ Ni \ Δ, Real.cos (2 * θ i k) : ℝ) : ℂ) *
          (((∏ k ∈ Nj \ Δ, Real.cos (2 * θ j k) : ℝ) : ℂ) *
            ((∏ k ∈ T, ((-Real.sin (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)) : ℝ) : ℂ)) *
              (∏ k ∈ Δ \ T, ((Real.cos (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)) : ℝ) : ℂ)))) =
        (((∏ k ∈ T, Real.sin (2 * θ i k) * Real.sin (2 * θ j k)) *
          (∏ k ∈ Ni \ T, Real.cos (2 * θ i k)) *
          (∏ k ∈ Nj \ T, Real.cos (2 * θ j k)) : ℝ) : ℂ) := by
    intro T hT
    have hTsub : T ⊆ Δ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTeven : Even T.card := (Finset.mem_filter.mp hT).2
    have hsin_eq :
        ∏ k ∈ T, (-Real.sin (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k))) =
          ∏ k ∈ T, (Real.sin (2 * θ i k) * Real.sin (2 * θ j k)) := by
      have h1 : ∏ k ∈ T, (-Real.sin (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k))) =
          ∏ k ∈ T, ((-1 : ℝ) * (Real.sin (2 * θ i k) * Real.sin (2 * θ j k))) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [hθS_i k (hΔ_sub_Ni (hTsub hk)), hθS_j k (hΔ_sub_Nj (hTsub hk))]; ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hTeven.neg_one_pow, one_mul]
    have hcos_eq :
        ∏ k ∈ Δ \ T, (Real.cos (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k))) =
          (∏ k ∈ Δ \ T, Real.cos (2 * θ i k)) * (∏ k ∈ Δ \ T, Real.cos (2 * θ j k)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkΔ := (Finset.mem_sdiff.mp hk).1
      rw [hθS_i k (hΔ_sub_Ni hkΔ), hθS_j k (hΔ_sub_Nj hkΔ)]
    have hNi_T : Ni \ T = (Ni \ Δ) ∪ (Δ \ T) := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
      · rintro ⟨hk1, hk2⟩; by_cases hkΔ : k ∈ Δ
        · exact Or.inr ⟨hkΔ, hk2⟩
        · exact Or.inl ⟨hk1, hkΔ⟩
      · rintro (⟨hk1, hk2⟩ | ⟨hk1, hk2⟩)
        · exact ⟨hk1, fun h => hk2 (hTsub h)⟩
        · exact ⟨hΔ_sub_Ni hk1, hk2⟩
    have hNj_T : Nj \ T = (Nj \ Δ) ∪ (Δ \ T) := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
      · rintro ⟨hk1, hk2⟩; by_cases hkΔ : k ∈ Δ
        · exact Or.inr ⟨hkΔ, hk2⟩
        · exact Or.inl ⟨hk1, hkΔ⟩
      · rintro (⟨hk1, hk2⟩ | ⟨hk1, hk2⟩)
        · exact ⟨hk1, fun h => hk2 (hTsub h)⟩
        · exact ⟨hΔ_sub_Nj hk1, hk2⟩
    have hdisj1 : Disjoint (Ni \ Δ) (Δ \ T) :=
      Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hdisj2 : Disjoint (Nj \ Δ) (Δ \ T) :=
      Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hreal :
        (∏ k ∈ Ni \ Δ, Real.cos (2 * θ i k)) *
          ((∏ k ∈ Nj \ Δ, Real.cos (2 * θ j k)) *
            ((∏ k ∈ T, (-Real.sin (2 * θS s(i, k)) * Real.sin (2 * θS s(j, k)))) *
              (∏ k ∈ Δ \ T, (Real.cos (2 * θS s(i, k)) * Real.cos (2 * θS s(j, k)))))) =
        (∏ k ∈ T, Real.sin (2 * θ i k) * Real.sin (2 * θ j k)) *
          (∏ k ∈ Ni \ T, Real.cos (2 * θ i k)) *
          (∏ k ∈ Nj \ T, Real.cos (2 * θ j k)) := by
      rw [hsin_eq, hcos_eq, hNi_T, hNj_T, Finset.prod_union hdisj1, Finset.prod_union hdisj2]
      ring
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
    simpa [Complex.ofReal_mul, Complex.ofReal_prod] using hcast
  rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
  congr 1
  rw [← hNi_split, ← hNj_split, Complex.ofReal_sum]
  exact Finset.sum_congr rfl hterm

end QMaxCutSDPPortLem6

open QMaxCutSDP.Rounding

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : BitString n) (θ : Fin n → Fin n → ℝ)
    (hθsym : ∀ i j, G.Adj i j → θ i j = θ j i)
    (hθrange : ∀ i j, G.Adj i j → 0 ≤ θ i j ∧ θ i j ≤ Real.pi / 4)
    (i j : Fin n) (hij : G.Adj i j) :
    (if z i ≠ z j then
      1 + Real.sin (2 * θ i j) * (neighborProduct G θ i j + neighborProduct G θ j i) +
        neighborProduct G θ i j * neighborProduct G θ j i
     else (0 : ℝ)) ≤
    4 * (star (outState G z θ) ⬝ᵥ (hEdge i j *ᵥ outState G z θ)).re := by
  have hne : i ≠ j := G.ne_of_adj hij
  by_cases hzn : z i ≠ z j
  · rw [if_pos hzn]
    set ψ := outState G z θ
    have h4hEdge : (4 : ℂ) • hEdge i j =
        1 - pauliAt 1 i * pauliAt 1 j - pauliAt 2 i * pauliAt 2 j - pauliAt 3 i * pauliAt 3 j := by
      unfold hEdge
      rw [smul_smul, show (4 : ℂ) * (1 / 4) = 1 by norm_num, one_smul,
          QMaxCutSDPPortLem6.pauliAt_mul_pair 1 hne,
          QMaxCutSDPPortLem6.pauliAt_mul_pair 2 hne,
          QMaxCutSDPPortLem6.pauliAt_mul_pair 3 hne]
    have h4re : 4 * (star ψ ⬝ᵥ (hEdge i j *ᵥ ψ)).re =
        (star ψ ⬝ᵥ ((1 : Operator n) *ᵥ ψ)).re -
        (star ψ ⬝ᵥ ((pauliAt 1 i * pauliAt 1 j) *ᵥ ψ)).re -
        (star ψ ⬝ᵥ ((pauliAt 2 i * pauliAt 2 j) *ᵥ ψ)).re -
        (star ψ ⬝ᵥ ((pauliAt 3 i * pauliAt 3 j) *ᵥ ψ)).re := by
      have h1 : ((4 : ℝ) : ℂ) * (star ψ ⬝ᵥ (hEdge i j *ᵥ ψ)) =
          star ψ ⬝ᵥ (((4 : ℂ) • hEdge i j) *ᵥ ψ) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; norm_num
      have h2 := congrArg Complex.re h1
      rw [Complex.re_ofReal_mul] at h2
      rw [h2, h4hEdge]
      simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have hone : (star ψ ⬝ᵥ ((1 : Operator n) *ᵥ ψ)).re = 1 := by
      rw [QMaxCutSDPPortLem6.expect_outState_eq_diag G z θ hθsym 1, Matrix.mul_one,
          QMaxCutSDPPortLem6.prodEdgeGates_conjTranspose_mul_self]
      simp
    have hcases : (z i = 0 ∧ z j = 1) ∨ (z i = 1 ∧ z j = 0) := by
      generalize hzi : z i = bi; generalize hzj : z j = bj
      rw [hzi, hzj] at hzn
      fin_cases bi <;> fin_cases bj <;> simp_all
    have hXY :
        (star ψ ⬝ᵥ ((pauliAt 1 i * pauliAt 1 j) *ᵥ ψ)).re +
        (star ψ ⬝ᵥ ((pauliAt 2 i * pauliAt 2 j) *ᵥ ψ)).re =
        -(Real.sin (2 * θ i j) * (neighborProduct G θ i j + neighborProduct G θ j i)) := by
      rcases hcases with ⟨hzi, hzj⟩ | ⟨hzi, hzj⟩
      · rw [QMaxCutSDPPortLem6.expect_XX_of_zero_one G z θ hθsym hij hzi hzj,
            QMaxCutSDPPortLem6.expect_YY_of_zero_one G z θ hθsym hij hzi hzj,
            Complex.ofReal_re, Complex.ofReal_re]; ring
      · rw [(QMaxCutSDPPortLem6.pauliAt_commute_of_ne hne 1 1).eq,
            (QMaxCutSDPPortLem6.pauliAt_commute_of_ne hne 2 2).eq,
            QMaxCutSDPPortLem6.expect_XX_of_zero_one G z θ hθsym hij.symm hzj hzi,
            QMaxCutSDPPortLem6.expect_YY_of_zero_one G z θ hθsym hij.symm hzj hzi,
            Complex.ofReal_re, Complex.ofReal_re, hθsym i j hij]; ring
    set Δ := G.neighborFinset i ∩ G.neighborFinset j
    have hZZ : (star ψ ⬝ᵥ ((pauliAt 3 i * pauliAt 3 j) *ᵥ ψ)).re =
        -(∑ T ∈ Δ.powerset.filter (fun T => Even T.card),
          (∏ k ∈ T, Real.sin (2 * θ i k) * Real.sin (2 * θ j k)) *
          (∏ k ∈ ((G.neighborFinset i).erase j) \ T, Real.cos (2 * θ i k)) *
          (∏ k ∈ ((G.neighborFinset j).erase i) \ T, Real.cos (2 * θ j k))) := by
      rw [QMaxCutSDPPortLem6.expect_ZZ_of_ne G z θ hθsym hne hzn, Complex.neg_re, Complex.ofReal_re]
    have hempty_mem : (∅ : Finset (Fin n)) ∈ Δ.powerset.filter (fun T => Even T.card) := by simp
    have hnonneg : ∀ T ∈ Δ.powerset.filter (fun T => Even T.card),
        0 ≤ (∏ k ∈ T, Real.sin (2 * θ i k) * Real.sin (2 * θ j k)) *
            (∏ k ∈ ((G.neighborFinset i).erase j) \ T, Real.cos (2 * θ i k)) *
            (∏ k ∈ ((G.neighborFinset j).erase i) \ T, Real.cos (2 * θ j k)) := by
      intro T hT
      have hTsub : T ⊆ Δ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_
      · refine Finset.prod_nonneg fun k hk => mul_nonneg ?_ ?_
        · obtain ⟨h0, h4⟩ := hθrange i k ((G.mem_neighborFinset i k).mp (Finset.mem_inter.mp (hTsub hk)).1)
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        · obtain ⟨h0, h4⟩ := hθrange j k ((G.mem_neighborFinset j k).mp (Finset.mem_inter.mp (hTsub hk)).2)
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · refine Finset.prod_nonneg fun k hk => ?_
        obtain ⟨h0, h4⟩ := hθrange i k ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2)
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      · refine Finset.prod_nonneg fun k hk => ?_
        obtain ⟨h0, h4⟩ := hθrange j k ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2)
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hge_empty := Finset.single_le_sum hnonneg hempty_mem
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at hge_empty
    have hAB : neighborProduct G θ i j * neighborProduct G θ j i =
        (∏ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * θ i k)) *
          (∏ k ∈ (G.neighborFinset j).erase i, Real.cos (2 * θ j k)) := rfl
    linarith
  · rw [if_neg hzn]
    exact mul_nonneg (by norm_num) (QMaxCutSDPPortLem6.hEdge_expect_nonneg hne _)
