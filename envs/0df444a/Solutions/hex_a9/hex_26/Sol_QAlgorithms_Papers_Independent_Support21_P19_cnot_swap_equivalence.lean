-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P19.cnot_swap_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:29:00.431494+00:00
-- url     : https://prove2.me/submissions/35aff06e-fc09-4cb2-ae2b-3dc95657e082

import Definitions.hex_4c.hex_35.Def_QAlgorithms_Papers_Independent_Support21_P19

open QAlgorithms QAlgorithms.Papers.Independent.Support21.P19
open scoped Matrix Kronecker ComplexConjugate

noncomputable section

private theorem conj_entry {ι κ : Type} [Fintype ι]
    (A : Matrix κ ι ℂ) (M : Matrix ι ι ℂ) (i j : κ) :
    conjSuperop A M i j = ∑ x, ∑ y, A i x * M x y * star (A j y) := by
  simp only [conjSuperop, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem conj_comp {ι κ τ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℂ) (B : Matrix τ κ ℂ) :
    conjSuperop B ∘ conjSuperop A = conjSuperop (B * A) := by
  funext M
  simp only [Function.comp_apply, conjSuperop, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem conj_single {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℂ) (x y : ι) (i j : κ) :
    conjSuperop A (Matrix.single x y 1) i j = A i x * star (A j y) := by
  simp [conj_entry, Matrix.single_apply, ite_and, mul_ite, ite_mul, Finset.sum_ite_eq]

private theorem channel_of_isometry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℂ) (h : Aᴴ * A = 1) : IsChannel (conjSuperop A) :=
  ⟨1, fun _ => A, by simpa [IsKrausFamily] using h, fun M => by simp [krausApply, conjSuperop]⟩

private theorem local_conj {a b c d : ℕ}
    (A : Matrix (Fin c) (Fin a) ℂ) (B : Matrix (Fin d) (Fin b) ℂ) :
    localMap (conjSuperop A) (conjSuperop B) = conjSuperop (A ⊗ₖ B) := by
  funext M i j
  change conjSuperop B (Matrix.of fun x y => conjSuperop A (Matrix.of fun u v => M (u, x) (v, y)) i.1 j.1)
      i.2 j.2 = _
  simp only [conj_entry, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, xb]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun (xb : Fin b) (xa : Fin a) => ∑ yb, ∑ ya,
    B i.2 xb * (A i.1 xa * M (xa, xb) (ya, yb) * star (A j.1 ya)) * star (B j.2 yb))]
  apply Finset.sum_congr rfl
  intro xa _
  apply Finset.sum_congr rfl
  intro xb _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ya _
  apply Finset.sum_congr rfl
  intro yb _
  change _ = (A i.1 xa * B i.2 xb) * M (xa, xb) (ya, yb) *
    star (A j.1 ya * B j.2 yb)
  rw [star_mul]
  ring

private theorem seq_local {L : Kind → Resource} {a b c d : ℕ}
    (A : Matrix (Fin c) (Fin a) ℂ) (B : Matrix (Fin d) (Fin b) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    Sequential (D := Unit) L a b c d (fun _ => 0) (fun _ => conjSuperop (A ⊗ₖ B)) := by
  rw [← local_conj]
  exact Sequential.localStep (fun _ => conjSuperop A) (conjSuperop B)
    (fun _ => channel_of_isometry _ hA) (channel_of_isometry _ hB)

private theorem seq_mul {L : Kind → Resource} {a b c d e f : ℕ} {v w : Kind → ℕ}
    {A : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ}
    {B : Matrix (Fin e × Fin f) (Fin c × Fin d) ℂ}
    (hA : Sequential (D := Unit) L a b c d v (fun _ => conjSuperop A))
    (hB : Sequential (D := Unit) L c d e f w (fun _ => conjSuperop B)) :
    Sequential (D := Unit) L a b e f (fun k => v k + w k) (fun _ => conjSuperop (B * A)) := by
  rw [← conj_comp]
  exact hA.compose hB

private def ports (a b c d : ℕ) :
    (Fin (a*c) × Fin (b*d)) ≃ (Fin a × Fin b) × (Fin c × Fin d) :=
  (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans (Equiv.prodProdProdComm _ _ _ _)

@[simp] private theorem ports_apply {a b c d : ℕ} (i : Fin (a*c) × Fin (b*d)) :
    ports a b c d i = (((split i.1).1, (split i.2).1), ((split i.1).2, (split i.2).2)) := rfl

@[simp] private theorem ports_symm_apply {a b c d : ℕ} (i : (Fin a × Fin b) × (Fin c × Fin d)) :
    (ports a b c d).symm i = (joinRegisters i.1.1 i.2.1, joinRegisters i.1.2 i.2.2) := rfl

@[simp] private theorem ports_join {a b c d : ℕ} (x : Fin a × Fin b) (y : Fin c × Fin d) :
    ports a b c d (joinRegisters x.1 y.1, joinRegisters x.2 y.2) = (x, y) :=
  (ports a b c d).apply_symm_apply (x, y)

private def combine {a b c d e f g h : ℕ}
    (A : Matrix (Fin e × Fin f) (Fin a × Fin b) ℂ)
    (B : Matrix (Fin g × Fin h) (Fin c × Fin d) ℂ) :
    Matrix (Fin (e*g) × Fin (f*h)) (Fin (a*c) × Fin (b*d)) ℂ :=
  (A ⊗ₖ B).submatrix (ports e f g h) (ports a b c d)

private theorem combine_entry {a b c d e f g h : ℕ}
    (A : Matrix (Fin e × Fin f) (Fin a × Fin b) ℂ)
    (B : Matrix (Fin g × Fin h) (Fin c × Fin d) ℂ)
    (i : Fin (e*g) × Fin (f*h)) (j : Fin (a*c) × Fin (b*d)) :
    combine A B i j = A (ports e f g h i).1 (ports a b c d j).1 *
      B (ports e f g h i).2 (ports a b c d j).2 := rfl

private abbrev fromMatrix {a b c d : ℕ} (A : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ) : Resource :=
  ⟨a, b, c, d, conjSuperop A⟩

private theorem sum_ports {a b c d : ℕ} (f : (Fin (a*c) × Fin (b*d)) → ℂ) :
    ∑ z, f z = ∑ x, ∑ y, f ((ports a b c d).symm (x, y)) := by
  rw [← Equiv.sum_comp (ports a b c d).symm f, Fintype.sum_prod_type]

private theorem tensor_matrix {a b c d e f g h : ℕ}
    (A : Matrix (Fin e × Fin f) (Fin a × Fin b) ℂ)
    (B : Matrix (Fin g × Fin h) (Fin c × Fin d) ℂ) :
    tensorResources (fromMatrix A) (fromMatrix B) = fromMatrix (combine A B) := by
  unfold tensorResources fromMatrix
  congr 1
  funext M i j
  change (∑ x : Fin a × Fin b, ∑ y : Fin a × Fin b, ∑ u : Fin c × Fin d, ∑ v : Fin c × Fin d,
    M _ _ * conjSuperop A (Matrix.single x y 1) (ports e f g h i).1 (ports e f g h j).1 *
      conjSuperop B (Matrix.single u v 1) (ports e f g h i).2 (ports e f g h j).2) = _
  simp_rw [conj_entry (combine A B), sum_ports (a := a) (b := b) (c := c) (d := d)]
  apply Finset.sum_congr rfl
  intro x _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [conj_single, combine_entry, ports_symm_apply, ports_join, star_mul]
  ring

private theorem extend_matrix {a b c d : ℕ}
    (A : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ) (ma mb : ℕ) :
    extend (fromMatrix A) ma mb =
      conjSuperop (combine A (1 : Matrix (Fin ma × Fin mb) (Fin ma × Fin mb) ℂ)) := by
  funext M i j
  change conjSuperop A (Matrix.of fun x y => M _ _) (ports c d ma mb i).1 (ports c d ma mb j).1 = _
  simp_rw [conj_entry, Matrix.of_apply, sum_ports (a := a) (b := b) (c := ma) (d := mb)]
  simp only [
    combine_entry, ports_join, Matrix.one_apply, mul_ite, ite_mul, apply_ite star,
    star_zero, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ports_symm_apply]
  apply Finset.sum_congr rfl
  intro x _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rfl

private def signed {ι κ : Type} [DecidableEq ι] (s : κ → ℂ) (f : κ → ι) : Matrix κ ι ℂ :=
  Matrix.of fun i j => if f i = j then s i else 0

private abbrev perm {ι κ : Type} [DecidableEq ι] (f : κ → ι) : Matrix κ ι ℂ :=
  signed (fun _ => 1) f

@[simp] private theorem signed_mul_entry {ι κ τ : Type} [Fintype ι] [DecidableEq ι]
    (s : κ → ℂ) (f : κ → ι) (M : Matrix ι τ ℂ) (i : κ) (j : τ) :
    (signed s f * M) i j = s i * M (f i) j := by
  simp [signed, Matrix.mul_apply, ite_mul, Finset.sum_ite_eq]

private theorem perm_id {ι : Type} [DecidableEq ι] : perm (id : ι → ι) = 1 := by
  ext i j
  simp [signed, Matrix.one_apply]

private theorem signed_isometry {ι κ : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (s : κ → ℂ) (hs : ∀ i, star (s i) * s i = 1) :
    (signed s e)ᴴ * signed s e = 1 := by
  have ht : (signed s e)ᴴ = signed (fun i => star (s (e.symm i))) e.symm := by
    ext i j
    have h : e.symm i = j ↔ e j = i := by rw [← e.apply_eq_iff_eq, e.apply_symm_apply, eq_comm]
    simp only [signed, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero, h]
    split_ifs with h'
    · rw [← h']
      simp
    · rfl
  rw [ht]
  ext i j
  rw [signed_mul_entry]
  simp only [signed, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.one_apply, mul_ite, hs, mul_zero]

private theorem perm_isometry {ι κ : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) :
    (perm e)ᴴ * perm e = 1 := signed_isometry _ _ (by simp)

private theorem signed_kron {ι κ ι' κ' : Type} [DecidableEq ι] [DecidableEq ι']
    (s : κ → ℂ) (t : κ' → ℂ) (f : κ → ι) (g : κ' → ι') :
    signed s f ⊗ₖ signed t g =
    signed (fun i => s i.1 * t i.2) (fun i => (f i.1, g i.2)) := by
  ext i j
  obtain ⟨i, i'⟩ := i
  obtain ⟨j, j'⟩ := j
  simp only [signed, Matrix.kronecker_apply, Matrix.of_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem combine_perm {a b c d e f g h : ℕ}
    (p : (Fin e × Fin f) → (Fin a × Fin b)) (q : (Fin g × Fin h) → (Fin c × Fin d)) :
    combine (perm p) (perm q) = perm (fun i => (ports a b c d).symm
      (p (ports e f g h i).1, q (ports e f g h i).2)) := by
  unfold combine
  rw [signed_kron]
  ext i j
  simp only [signed, Matrix.submatrix_apply, Matrix.of_apply, mul_one]
  simp only [Equiv.symm_apply_eq]

private theorem combine_mul {a b c d e f g h u v w z : ℕ}
    (A : Matrix (Fin u × Fin v) (Fin e × Fin f) ℂ)
    (B : Matrix (Fin w × Fin z) (Fin g × Fin h) ℂ)
    (C : Matrix (Fin e × Fin f) (Fin a × Fin b) ℂ)
    (D : Matrix (Fin g × Fin h) (Fin c × Fin d) ℂ) :
    combine (A * C) (B * D) = combine A B * combine C D := by
  unfold combine
  rw [Matrix.mul_kronecker_mul, Matrix.submatrix_mul_equiv]

private abbrev Bit := Fin 2

private def tog (x y : Bit) : Bit := x + y

private theorem tog_cancel (x y : Bit) : tog (tog x y) y = x := by decide +revert

@[simp] private theorem tog_zero (x : Bit) : tog x 0 = x := by decide +revert
@[simp] private theorem zero_tog (x : Bit) : tog 0 x = x := by decide +revert
@[simp] private theorem tog_one_one : tog 1 1 = 0 := by decide

private def selfInverse {α : Type} (f : α → α) (h : Function.Involutive f) : α ≃ α :=
  ⟨f, f, h, h⟩

private def cPull : Bit × Bit ≃ Bit × Bit :=
  selfInverse (fun i => (i.1, tog i.2 i.1)) (by intro i; simp [tog_cancel])

private def sPull : Bit × Bit ≃ Bit × Bit := Equiv.prodComm _ _

private def rPull : Bit × Bit ≃ Bit × Bit :=
  selfInverse (fun i => (tog i.1 i.2, i.2)) (by intro i; simp [tog_cancel])

private theorem cnot_matrix : cnotResource = fromMatrix (perm cPull) := by
  unfold cnotResource fromMatrix
  congr 2
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private theorem swap_matrix : swapResource = fromMatrix (perm sPull) := by
  unfold swapResource fromMatrix
  congr 2
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private def normBell : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem normBell_mul : normBell * normBell = 2⁻¹ := by
  unfold normBell
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv]
  norm_num

private def bell : Matrix (Bit × Bit) (Fin 1 × Fin 1) ℂ :=
  Matrix.of fun i _ => if i.1 = i.2 then normBell else 0

private theorem ebit_matrix : entangled 2 = fromMatrix bell := by
  unfold entangled fromMatrix
  congr 1
  funext M i j
  rw [conj_entry]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, bell, Matrix.of_apply]
  change _ = ((if i.1 = i.2 then normBell else 0) * M (0, 0) (0, 0)) *
    star (if j.1 = j.2 then normBell else 0)
  simp [maximallyEntangledKet, finiteMaxEntangled, pureDensity, normBell]
  split_ifs <;> ring

private theorem normBell_star : star normBell = normBell := Complex.conj_ofReal _

private def H : Matrix Bit Bit ℂ := Matrix.of fun i j =>
  if i = 1 ∧ j = 1 then -normBell else normBell

private theorem H_adjoint : Hᴴ = H := by
  ext i j
  simp [H, Matrix.conjTranspose_apply, and_comm, apply_ite star, normBell_star]

private theorem H_sq : H * H = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, H, normBell_mul, neg_mul, mul_neg]

private theorem H_isometry : Hᴴ * H = 1 := by rw [H_adjoint, H_sq]

private def sign (b : Bool) : ℂ := if b then -1 else 1

private theorem sign_unit (b : Bool) : star (sign b) * sign b = 1 := by
  cases b <;> simp [sign]

private def phaseGate : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  signed (fun i => sign (decide (i.1 = 1) && decide (i.2 = 1))) id

private theorem hadamard_cnot :
    (1 ⊗ₖ H) * (phaseGate * (1 ⊗ₖ H)) = perm cPull := by
  ext ⟨a, b⟩ ⟨c, d⟩
  unfold phaseGate
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, signed_mul_entry, Matrix.kronecker_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.one_apply, H, phaseGate, sign, normBell_mul, mul_assoc, neg_mul, mul_neg,
      signed, cPull, selfInverse]

private theorem hadamard_reverse :
    (H ⊗ₖ H) * (perm cPull * (H ⊗ₖ H)) = perm rPull := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, signed_mul_entry, Matrix.kronecker_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [H, signed, cPull, rPull, selfInverse, ← mul_assoc, normBell_mul, neg_mul, mul_neg]

private def localTensor {a b c d : ℕ}
    (A : Matrix (Fin c) (Fin a) ℂ) (B : Matrix (Fin d) (Fin b) ℂ) :
    Matrix (Fin (c*d)) (Fin (a*b)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem kron_adjoint {ι κ ι' κ' : Type}
    (A : Matrix κ ι ℂ) (B : Matrix κ' ι' ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  change star (A j i * B j' i') = star (A j i) * star (B j' i')
  rw [star_mul, mul_comm]

private theorem localTensor_isometry {a b c d : ℕ}
    (A : Matrix (Fin c) (Fin a) ℂ) (B : Matrix (Fin d) (Fin b) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (localTensor A B)ᴴ * localTensor A B = 1 := by
  rw [localTensor, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, kron_adjoint,
    ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem id_isometry {ι : Type} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp

private theorem localTensor_one {a b : ℕ} :
    localTensor (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
  rw [localTensor, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem combine_local {a b c d e f g h : ℕ}
    (A : Matrix (Fin e) (Fin a) ℂ) (B : Matrix (Fin f) (Fin b) ℂ)
    (C : Matrix (Fin g) (Fin c) ℂ) (D : Matrix (Fin h) (Fin d) ℂ) :
    combine (A ⊗ₖ B) (C ⊗ₖ D) = (localTensor A C) ⊗ₖ (localTensor B D) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [combine_entry, ports_apply, Matrix.kronecker_apply, localTensor, Matrix.submatrix_apply]
  change (A (split i).1 (split j).1 * B (split i').1 (split j').1) *
      (C (split i).2 (split j).2 * D (split i').2 (split j').2) =
    (A (split i).1 (split j).1 * C (split i).2 (split j).2) *
      (B (split i').1 (split j').1 * D (split i').2 (split j').2)
  ring

private abbrev pad {a b c d : ℕ} (A : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ) (m n : ℕ) :=
  combine A (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)

private theorem pad_mul {a b c d e f : ℕ}
    (A : Matrix (Fin e × Fin f) (Fin c × Fin d) ℂ)
    (B : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ) (m n : ℕ) :
    pad A m n * pad B m n = pad (A * B) m n := by
  rw [← combine_mul, one_mul]

private theorem pad_perm {a b c d : ℕ}
    (f : (Fin c × Fin d) → (Fin a × Fin b)) (m n : ℕ) :
    pad (perm f) m n = perm (fun i => (ports a b m n).symm
      (f (ports c d m n i).1, (ports c d m n i).2)) := by
  change combine (perm f) (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) = _
  rw [← perm_id, combine_perm]
  rfl

private def packed {a b c d : ℕ} (e : Fin a × Fin b ≃ Fin c × Fin d) :
    Fin (a*b) ≃ Fin (c*d) := (finProdFinEquiv.symm.trans e).trans finProdFinEquiv

@[simp] private theorem split_join {a b : ℕ} (x : Fin a) (y : Fin b) :
    split (joinRegisters x y) = (x, y) := finProdFinEquiv.symm_apply_apply (x, y)

@[simp] private theorem packed_join {a b c d : ℕ} (e : Fin a × Fin b ≃ Fin c × Fin d)
    (x : Fin a) (y : Fin b) :
    packed e (joinRegisters x y) = joinRegisters (e (x, y)).1 (e (x, y)).2 := by
  exact congrArg (fun i => finProdFinEquiv (e i)) (split_join x y)

@[simp] private theorem split_one_left_bit (x : Bit) : split (a := 1) (b := 2) x = (0, x) := by
  fin_cases x <;> rfl

@[simp] private theorem split_one_right_bit (x : Bit) : split (a := 2) (b := 1) x = (x, 0) := by
  fin_cases x <;> rfl

@[simp] private theorem split_one_left_four (x : Fin 4) : split (a := 1) (b := 4) x = (0, x) := by
  fin_cases x <;> rfl

@[simp] private theorem split_one_right_four (x : Fin 4) : split (a := 4) (b := 1) x = (x, 0) := by
  fin_cases x <;> rfl

private theorem ext_output {n m a b c d : ℕ}
    {A B : Matrix (Fin (a*b) × Fin (c*d)) (Fin n × Fin m) ℂ}
    (h : ∀ x r y s j, A (joinRegisters x r, joinRegisters y s) j =
      B (joinRegisters x r, joinRegisters y s) j) : A = B := by
  ext i j
  obtain ⟨⟨⟨x, y⟩, ⟨r, s⟩⟩, hi⟩ := (ports a c b d).symm.surjective i
  rw [← hi]
  exact h x r y s j

private abbrev fPreA := packed (rPull.trans sPull)
private abbrev fPreB := packed (cPull.trans sPull)
private abbrev fPostA := packed cPull
private abbrev fPostB := packed rPull

-- After the forward and backward CNOTs, the two final local CNOTs restore
-- the Bell index shifted by Bob's input bit. The shift permutes the Bell summands.
private theorem forward_product :
    (perm fPostA ⊗ₖ perm fPostB) * (pad (perm rPull) 2 2 * (pad (perm cPull) 2 2 *
      ((perm fPreA ⊗ₖ perm fPreB) * pad bell 2 2))) = combine (perm sPull) bell := by
  apply ext_output
  intro x r y s j
  rw [signed_kron, signed_kron, pad_perm, pad_perm]
  simp only [signed_mul_entry, one_mul, mul_one]
  simp only [packed_join, ports_symm_apply, combine_entry, ports_apply, split_join, split_one_left_bit, split_one_right_bit,
    Equiv.trans_apply, cPull, rPull, sPull, selfInverse, Equiv.coe_fn_mk,
    Equiv.prodComm_apply, Matrix.one_apply, bell, signed, Matrix.of_apply]
  -- This is an equality of the two support conditions, with equal Bell amplitudes.
  fin_cases x <;> fin_cases r <;> fin_cases y <;> fin_cases s <;> simp [tog]

private theorem forward_H_local : ∀ {L : Kind → Resource},
    Sequential (D := Unit) L 4 4 4 4 (fun _ => 0) (fun _ => conjSuperop (pad (H ⊗ₖ H) 2 2)) := by
  intro L
  have h : pad (H ⊗ₖ H) 2 2 = localTensor H (1 : Matrix Bit Bit ℂ) ⊗ₖ localTensor H (1 : Matrix Bit Bit ℂ) := by
    simpa only [Matrix.one_kronecker_one] using
      (combine_local H H (1 : Matrix Bit Bit ℂ) (1 : Matrix Bit Bit ℂ))
  rw [h]
  exact seq_local _ _ (localTensor_isometry H 1 H_isometry id_isometry)
    (localTensor_isometry H 1 H_isometry id_isometry)

private def bit₁ (x : Fin 4) : Bit := (split (a := 2) (b := 2) x).1
private def bit₂ (x : Fin 4) : Bit := (split (a := 2) (b := 2) x).2

private def mask (f : Fin 4 → Bit) : Bit × Fin 4 ≃ Bit × Fin 4 :=
  selfInverse (fun i => (tog i.1 (f i.2), i.2)) (by intro i; simp [tog_cancel])

private def signedPhase (g : Fin 4 → Bit) (i : Fin 8) : ℂ :=
  let (r, x) := split (a := 2) (b := 4) i
  sign (decide (r = 1) && decide (g x = 1))

-- Before and after the SWAP, each party phases its active qubit with
-- one input bit, and uses its other input bit to mask that active qubit.
private def maskPhase (f g : Fin 4 → Bit) : Matrix (Fin 8) (Fin 8) ℂ :=
  signed (fun i => signedPhase g (packed (mask f) i)) (packed (mask f))

private def unmaskIndex (f : Fin 4 → Bit) : Fin 8 ≃ Fin 8 :=
  packed ((Equiv.prodComm (Fin 4) Bit).trans (mask f))

private theorem maskIndex_join (f : Fin 4 → Bit) (r : Bit) (x : Fin 4) :
    packed (mask f) (joinRegisters r x) = joinRegisters (tog r (f x)) x := by
  rw [packed_join]
  rfl

private theorem unmaskIndex_join (f : Fin 4 → Bit) (x : Fin 4) (r : Bit) :
    unmaskIndex f (joinRegisters x r) = joinRegisters (tog r (f x)) x := by
  unfold unmaskIndex
  rw [packed_join]
  rfl

private theorem signedPhase_join (f : Fin 4 → Bit) (r : Bit) (x : Fin 4) :
    signedPhase f (joinRegisters r x) = sign (decide (r = 1) && decide (f x = 1)) := by
  simp only [signedPhase, split_join]

private def unmaskPhase (f g : Fin 4 → Bit) : Matrix (Fin 8) (Fin 8) ℂ :=
  signed (fun i => signedPhase g (unmaskIndex f i)) (unmaskIndex f)

private theorem maskPhase_isometry (f g : Fin 4 → Bit) :
    (maskPhase f g)ᴴ * maskPhase f g = 1 :=
  signed_isometry _ _ (fun _ => sign_unit _)

private theorem unmaskPhase_isometry (f g : Fin 4 → Bit) :
    (unmaskPhase f g)ᴴ * unmaskPhase f g = 1 :=
  signed_isometry _ _ (fun _ => sign_unit _)

private theorem parallel_phase : combine phaseGate phaseGate = signed
    (fun i => sign (decide (bit₁ i.1 = 1) && decide (bit₁ i.2 = 1)) *
      sign (decide (bit₂ i.1 = 1) && decide (bit₂ i.2 = 1))) id := by
  unfold combine phaseGate
  rw [signed_kron]
  ext i j
  simp only [signed, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
    (ports 2 2 2 2).apply_eq_iff_eq]
  rfl

private theorem twoBits (x : Fin 4) : ∃ a b : Bit, joinRegisters a b = x := by
  obtain ⟨⟨a, b⟩, h⟩ := (finProdFinEquiv : Bit × Bit ≃ Fin 4).surjective x
  exact ⟨a, b, h⟩

private theorem backward_core :
    (unmaskPhase bit₁ bit₂ ⊗ₖ unmaskPhase bit₂ bit₁) * (pad (perm sPull) 4 4 *
      ((maskPhase bit₁ bit₂ ⊗ₖ maskPhase bit₂ bit₁) * pad bell 4 4)) =
    combine (combine phaseGate phaseGate) bell := by
  apply ext_output (a := 4) (b := 2) (c := 4) (d := 2)
  intro x r y s j
  obtain ⟨a, b, rfl⟩ := twoBits x
  obtain ⟨c, d, rfl⟩ := twoBits y
  unfold maskPhase unmaskPhase
  rw [signed_kron, signed_kron, pad_perm, parallel_phase]
  simp only [signed_mul_entry, one_mul]
  simp only [maskIndex_join, unmaskIndex_join, ports_symm_apply, combine_entry, ports_apply,
    split_join, split_one_left_four, split_one_right_four, sPull, Equiv.prodComm_apply,
    signedPhase_join, bit₁, bit₂, Matrix.one_apply, bell, signed, id_eq, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases r <;> fin_cases s <;>
    simp [sign, tog]

private abbrev localH₂ : Matrix (Fin 4) (Fin 4) ℂ := localTensor H H
private abbrev dataBasis : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ localH₂

private theorem dataBasis_parallel : dataBasis = combine ((1 : Matrix Bit Bit ℂ) ⊗ₖ H) ((1 : Matrix Bit Bit ℂ) ⊗ₖ H) := by
  rw [combine_local, localTensor_one]

private theorem dataBasisCZ : dataBasis * (combine phaseGate phaseGate * dataBasis) =
    combine (perm cPull) (perm cPull) := by
  rw [dataBasis_parallel, ← combine_mul, ← combine_mul, hadamard_cnot]

private theorem dataBasis_local {L : Kind → Resource} :
    Sequential (D := Unit) L 4 4 4 4 (fun _ => 0) (fun _ => conjSuperop dataBasis) :=
  seq_local _ _ id_isometry (localTensor_isometry H H H_isometry H_isometry)

private theorem dataBasis_pad_local {L : Kind → Resource} :
    Sequential (D := Unit) L 8 8 8 8 (fun _ => 0) (fun _ => conjSuperop (pad dataBasis 2 2)) := by
  have h : pad dataBasis 2 2 = (1 : Matrix (Fin 8) (Fin 8) ℂ) ⊗ₖ localTensor localH₂ (1 : Matrix Bit Bit ℂ) := by
    simpa only [Matrix.one_kronecker_one, localTensor_one] using
      (combine_local (1 : Matrix (Fin 4) (Fin 4) ℂ) localH₂ (1 : Matrix Bit Bit ℂ) (1 : Matrix Bit Bit ℂ))
  rw [h]
  exact seq_local _ _ id_isometry (localTensor_isometry _ _
    (localTensor_isometry H H H_isometry H_isometry) id_isometry)

private theorem unit_resource : idle 1 1 = fromMatrix
    (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
  unfold idle fromMatrix
  congr 1
  funext M
  simp [conjSuperop]

private abbrev scalarIdentity : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1

private theorem bell_right_unit : combine bell scalarIdentity = bell := by
  ext i j
  simp only [combine_entry, ports_apply, split_one_right_bit, Matrix.one_apply]
  rw [if_pos (Subsingleton.elim _ _), mul_one]
  exact congrArg (bell i) (Subsingleton.elim _ _)

private theorem gate_right_unit (A : Matrix (Bit × Bit) (Bit × Bit) ℂ) :
    combine A scalarIdentity = A := by
  ext i j
  simp only [combine_entry, ports_apply, split_one_right_bit, Matrix.one_apply, if_true, mul_one]

private theorem four_right_unit (A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    combine A scalarIdentity = A := by
  ext i j
  simp only [combine_entry, ports_apply, split_one_right_four, Matrix.one_apply, if_true, mul_one]

private theorem catalyst_matrix : resourceTensorCopies (entangled 2) 1 = fromMatrix bell := by
  change tensorResources (entangled 2) (idle 1 1) = _
  rw [ebit_matrix, unit_resource, tensor_matrix, bell_right_unit]

private theorem cnot_pair_matrix : resourceTensorCopies cnotResource 2 =
    fromMatrix (combine (perm cPull) (perm cPull)) := by
  change tensorResources cnotResource (tensorResources cnotResource (idle 1 1)) = _
  rw [cnot_matrix, unit_resource, tensor_matrix, gate_right_unit, tensor_matrix]

private theorem seq_call {L : Kind → Resource} (k : Kind) {R : Resource} (hR : L k = R) (m n : ℕ) :
    Sequential (D := Unit) L (R.ai*m) (R.bi*n) (R.ao*m) (R.bo*n) (oneCall k)
      (fun _ => extend R m n) := by
  cases hR
  exact Sequential.callStep k m n

private theorem seq_bell (U : Resource) (m n : ℕ) :
    Sequential (D := Unit) (library U) (1*m) (1*n) (2*m) (2*n) (oneCall .ebit)
      (fun _ => conjSuperop (pad bell m n)) := by
  have h : library U .ebit = fromMatrix bell := ebit_matrix
  simpa only [extend_matrix] using seq_call .ebit h m n

private theorem seq_cnot (m n : ℕ) :
    Sequential (D := Unit) (library cnotResource) (2*m) (2*n) (2*m) (2*n) (oneCall .main)
      (fun _ => conjSuperop (pad (perm cPull) m n)) := by
  have h : library cnotResource .main = fromMatrix (perm cPull) := cnot_matrix
  simpa only [extend_matrix] using seq_call .main h m n

private theorem seq_swap (m n : ℕ) :
    Sequential (D := Unit) (library swapResource) (2*m) (2*n) (2*m) (2*n) (oneCall .main)
      (fun _ => conjSuperop (pad (perm sPull) m n)) := by
  have h : library swapResource .main = fromMatrix (perm sPull) := swap_matrix
  simpa only [extend_matrix] using seq_call .main h m n

private theorem seq_replace {L : Kind → Resource} {a b c d : ℕ} {v : Kind → ℕ}
    {A B : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ}
    (h : Sequential (D := Unit) L a b c d v (fun _ => conjSuperop A)) (e : A = B) :
    Sequential (D := Unit) L a b c d v (fun _ => conjSuperop B) := by
  cases e
  exact h

private theorem seq_reverseCnot :
    Sequential (D := Unit) (library cnotResource) 4 4 4 4 (oneCall .main)
      (fun _ => conjSuperop (pad (perm rPull) 2 2)) := by
  have h := seq_mul (seq_mul forward_H_local (seq_cnot 2 2)) forward_H_local
  have he : pad (H ⊗ₖ H) 2 2 * (pad (perm cPull) 2 2 * pad (H ⊗ₖ H) 2 2) =
      pad (perm rPull) 2 2 := by
    calc
      _ = pad (H ⊗ₖ H) 2 2 * pad (perm cPull * (H ⊗ₖ H)) 2 2 :=
        congrArg (fun M => pad (H ⊗ₖ H) 2 2 * M) (pad_mul (perm cPull) (H ⊗ₖ H) 2 2)
      _ = pad ((H ⊗ₖ H) * (perm cPull * (H ⊗ₖ H))) 2 2 := pad_mul _ _ _ _
      _ = _ := congrArg (fun M => pad M 2 2) hadamard_reverse
  simpa only [zero_add, add_zero] using seq_replace h he

private theorem forward_exact :
    Exact cnotResource (budget 2 1 0 0 0 0 0 0)
      (tensorResources swapResource (resourceTensorCopies (entangled 2) 1)) := by
  rw [swap_matrix, catalyst_matrix, tensor_matrix]
  refine ⟨fun k => oneCall .ebit k + oneCall .main k + oneCall .main k, ?_, ?_⟩
  · intro k
    cases k <;> decide
  · have pre := seq_local (L := library cnotResource) (perm fPreA) (perm fPreB)
      (perm_isometry fPreA) (perm_isometry fPreB)
    have post := seq_local (L := library cnotResource) (perm fPostA) (perm fPostB)
      (perm_isometry fPostA) (perm_isometry fPostB)
    have circuit := seq_mul (seq_mul (seq_mul (seq_mul (seq_bell cnotResource 2 2) pre)
      (seq_cnot 2 2)) seq_reverseCnot) post
    simpa only [add_zero] using seq_replace circuit forward_product

private theorem backward_product : pad dataBasis 2 2 * (combine (combine phaseGate phaseGate) bell * dataBasis) =
    combine (combine (perm cPull) (perm cPull)) bell := by
  calc
    _ = pad dataBasis 2 2 * (combine (combine phaseGate phaseGate) bell * pad dataBasis 1 1) := by
      exact congrArg (fun M => pad dataBasis 2 2 * (combine (combine phaseGate phaseGate) bell * M))
        (four_right_unit dataBasis).symm
    _ = _ := by
      change combine dataBasis _ * (combine (combine phaseGate phaseGate) bell * combine dataBasis _) = _
      rw [← combine_mul, Matrix.mul_one, ← combine_mul, Matrix.one_mul, dataBasisCZ]

private theorem backward_exact :
    Exact swapResource (budget 1 1 0 0 0 0 0 0)
      (tensorResources (resourceTensorCopies cnotResource 2) (resourceTensorCopies (entangled 2) 1)) := by
  rw [cnot_pair_matrix, catalyst_matrix, tensor_matrix]
  refine ⟨fun k => oneCall .ebit k + oneCall .main k, ?_, ?_⟩
  · intro k
    cases k <;> decide
  · have pre := seq_local (L := library swapResource) (maskPhase bit₁ bit₂) (maskPhase bit₂ bit₁)
      (maskPhase_isometry _ _) (maskPhase_isometry _ _)
    have post := seq_local (L := library swapResource) (unmaskPhase bit₁ bit₂) (unmaskPhase bit₂ bit₁)
      (unmaskPhase_isometry _ _) (unmaskPhase_isometry _ _)
    have core := seq_mul (seq_mul (seq_mul (seq_bell swapResource 4 4) pre) (seq_swap 4 4)) post
    have circuit := seq_mul (seq_mul dataBasis_local (seq_replace core backward_core)) dataBasis_pad_local
    simpa only [zero_add, add_zero] using seq_replace circuit backward_product

/-- Harrow's catalytic equivalence, realized with one Bell pair in each direction. -/
theorem solution :
    ∃ k : ℕ,
      Exact cnotResource (budget 2 k 0 0 0 0 0 0)
        (tensorResources swapResource (resourceTensorCopies (entangled 2) k)) ∧
      Exact swapResource (budget 1 k 0 0 0 0 0 0)
        (tensorResources (resourceTensorCopies cnotResource 2) (resourceTensorCopies (entangled 2) k)) :=
  ⟨1, forward_exact, backward_exact⟩
