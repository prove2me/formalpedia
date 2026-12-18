-- Prove2me | solution 1 for NestedCollisionTS.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:01:22.186494+00:00
-- url     : https://prove2.me/submissions/033d6245-d8ef-48c9-bcec-87e01ed8ae4a

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS
open scoped ComplexOrder

namespace N84

open Matrix

section unitary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma permMat_mem (σ : ι ≃ ι) : permMat σ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  have h : ∀ x : ι, (if i = σ x then (1 : ℂ) else 0) * star (if j = σ x then (1 : ℂ) else 0) =
      if x = σ.symm i then (if j = i then 1 else 0) else 0 := by
    intro x
    by_cases hx : x = σ.symm i
    · subst hx; simp
    · have : i ≠ σ x := by
        intro h; apply hx; rw [h, Equiv.symm_apply_apply]
      simp [this, hx]
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_ite_eq']
  simp [eq_comm]

lemma diagonal_mem (f : ι → ℂ) (hf : ∀ i, f i * star (f i) = 1) :
    diagonal f ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have : (fun i => f i * (star f) i) = fun _ => (1 : ℂ) := by
    funext i; exact hf i
  rw [this, Matrix.diagonal_one]

lemma kron_one_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix α α ℂ) (hU : U ∈ unitaryGroup α ℂ) :
    (Matrix.of fun (i j : α × β) => if i.2 = j.2 then U i.1 j.1 else 0) ∈
      unitaryGroup (α × β) ℂ := by
  have heq : (Matrix.of fun (i j : α × β) => if i.2 = j.2 then U i.1 j.1 else 0) =
      Matrix.kroneckerMap (· * ·) U (1 : Matrix β β ℂ) := by
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [heq, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.one_kronecker_one]

lemma submatrix_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (K : Matrix α α ℂ) (hK : K ∈ unitaryGroup α ℂ) (e : β ≃ α) :
    K.submatrix e e ∈ unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hK
  rw [hK, Matrix.submatrix_one_equiv]

end unitary

section steps
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ}

lemma sgn_mul_star {k : ℕ} (a b : Fin (2 ^ k)) : sgn a b * star (sgn a b) = 1 := by
  unfold sgn
  rw [star_pow, star_neg, star_one, ← mul_pow]
  simp

lemma matStd_mem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (s : AStep Wk M l n) :
    s.matStd ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ := by
  cases s with
  | unitary U hU => exact kron_one_mem U hU
  | qH p =>
    apply diagonal_mem
    intro i
    split
    · exact sgn_mul_star _ _
    · simp
  | out p => exact permMat_mem _

lemma foldl_mem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (L : List (AStep Wk M l n))
    (acc : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (hacc : acc ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ) :
    L.foldl (fun acc s => s.matStd * acc) acc ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons s L ih =>
    simp only [List.foldl_cons]
    exact ih _ (Submonoid.mul_mem _ (matStd_mem s) hacc)

lemma op_mem (A' : AdvAlg Q M l n) :
    A'.op ∈ unitaryGroup (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  foldl_mem _ 1 (Submonoid.one_mem _)

lemma storeMat_mem {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (storeMat : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) ∈ unitaryGroup (Sys8 Wk Dr M l) ℂ :=
  permMat_mem _

lemma genMat_real [NeZero M] (hm : (Fintype.card (Tup M l) : ℝ) ≠ 1) :
    ∀ x z : Tup M l,
      ∑ y : Tup M l, ((if x = y then 1 else 0 : ℝ) -
          ((if x = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) *
          ((if y = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) /
          (1 - (Real.sqrt (Fintype.card (Tup M l)))⁻¹)) *
        ((if z = y then 1 else 0 : ℝ) -
          ((if z = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) *
          ((if y = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) /
          (1 - (Real.sqrt (Fintype.card (Tup M l)))⁻¹)) = if x = z then 1 else 0 := by
  set m : ℝ := (Fintype.card (Tup M l) : ℝ) with hm_def
  set s : ℝ := (Real.sqrt m)⁻¹ with hs_def
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    have : 0 < Fintype.card (Tup M l) := Fintype.card_pos
    exact_mod_cast this
  have hm2 : 1 < m := lt_of_le_of_ne hm1 (Ne.symm hm)
  have hsqrt : 1 < Real.sqrt m := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hm2
  have hs_lt : s < 1 := by rw [hs_def]; exact inv_lt_one_of_one_lt₀ hsqrt
  have hs1 : 1 - s ≠ 0 := by linarith
  have hss : s ^ 2 * m = 1 := by
    rw [hs_def, inv_pow, Real.sq_sqrt (by linarith)]; field_simp
  set v : Tup M l → ℝ := fun y => (if y = tup0 then 1 else 0) - s with hv_def
  have hS2 : ∑ y, v y ^ 2 = 2 * (1 - s) := by
    have h1 : ∀ y, v y ^ 2 = (if y = tup0 then (1 - s) ^ 2 - s ^ 2 else 0) + s ^ 2 := by
      intro y; by_cases hy : y = tup0 <;> simp [hv_def, hy]
    rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm_def]
    nlinarith [hss]
  intro x z
  have e : ∀ y, ((if x = y then 1 else 0 : ℝ) - v x * v y / (1 - s)) *
      ((if z = y then 1 else 0 : ℝ) - v z * v y / (1 - s)) =
      (if x = y then 1 else 0 : ℝ) * (if z = y then 1 else 0 : ℝ) -
        (if x = y then 1 else 0 : ℝ) * (v z * v y / (1 - s)) -
        (if z = y then 1 else 0 : ℝ) * (v x * v y / (1 - s)) +
        v x * v z / (1 - s) ^ 2 * v y ^ 2 := by
    intro y; field_simp; ring
  show ∑ y : Tup M l, ((if x = y then 1 else 0 : ℝ) - v x * v y / (1 - s)) *
      ((if z = y then 1 else 0 : ℝ) - v z * v y / (1 - s)) = if x = z then 1 else 0
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hS2]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hxz : x = z
  · subst hxz; simp only [if_true]; field_simp; ring
  · simp only [hxz, if_false, Ne.symm hxz]; field_simp; ring

lemma genMat_mem [NeZero M] :
    (genMat : Matrix (Tup M l) (Tup M l) ℂ) ∈ unitaryGroup (Tup M l) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  by_cases hm : (Fintype.card (Tup M l) : ℝ) = 1
  · have : (genMat : Matrix (Tup M l) (Tup M l) ℂ) = 1 := by
      ext x y
      simp only [genMat, Matrix.of_apply, hm, if_true, Matrix.one_apply]
    rw [this, star_one, Matrix.mul_one]
  · ext x z
    simp only [Matrix.mul_apply, Matrix.star_apply, genMat, Matrix.of_apply, hm, if_false,
      Matrix.one_apply]
    have key := genMat_real hm x z
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, key]
    split_ifs <;> simp

/-- The reordering of the full system putting the challenge register `S` first. -/
def eS {Wk Dr : Type} :
    Sys8 Wk Dr M l ≃ Tup M l × (Wk × (OutReg M l 1 × (Dr × Fin (2 ^ 1)))) where
  toFun i := (i.2.2.2.1, (i.1, (i.2.1, (i.2.2.1, i.2.2.2.2))))
  invFun a := (a.2.1, (a.2.2.1, (a.2.2.2.1, (a.1, a.2.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

lemma genSys_mem [NeZero M] {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr]
    [DecidableEq Dr] :
    (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) ∈ unitaryGroup (Sys8 Wk Dr M l) ℂ := by
  have heq : (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) =
      (Matrix.of fun (a b : Tup M l × (Wk × (OutReg M l 1 × (Dr × Fin (2 ^ 1))))) =>
        if a.2 = b.2 then (genMat : Matrix (Tup M l) (Tup M l) ℂ) a.1 b.1 else 0).submatrix
        eS eS := by
    ext i j
    simp only [genSys, Matrix.submatrix_apply, Matrix.of_apply, eS, Equiv.coe_fn_mk,
      Prod.mk.injEq]
  rw [heq]
  exact submatrix_mem _ (kron_one_mem _ genMat_mem) _

end steps

section proj
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma diag01_idem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (diagonal fun i => if p i then (1 : ℂ) else 0) * (diagonal fun i => if p i then (1 : ℂ) else 0) =
      diagonal fun i => if p i then (1 : ℂ) else 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

lemma diag01_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (diagonal fun i => if p i then (1 : ℂ) else 0).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp

lemma piReset_eq {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) =
      diagonal fun i => if i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 then (1 : ℂ) else 0 := by
  unfold piReset
  congr
  exact Subsingleton.elim _ _

lemma piReset_idem {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) * piReset = piReset := by
  rw [piReset_eq, diag01_idem]

lemma piReset_herm {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ).IsHermitian := by
  rw [piReset_eq]; exact diag01_herm _

lemma piStep5_eq {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) =
      diagonal fun i => if i.2.2.2.2.val = 1 ∧ IsValid i.2.2.2.1 ∧
        tupleSum i.2.2.1 i.2.2.2.1 = yH i.2.2.1 then (1 : ℂ) else 0 := by
  unfold piStep5
  congr
  exact Subsingleton.elim _ _

lemma piStep5_idem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * piStep5 yH =
      piStep5 yH := by
  rw [piStep5_eq, diag01_idem]

lemma piStep5_herm {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ).IsHermitian := by
  rw [piStep5_eq]; exact diag01_herm _

/-- The unitary `V` with `Π_FlipTest = V† Π₅ V`. -/
noncomputable def Vmat (A' : AdvAlg Q M l n) :
    Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  (storeMat)ᴴ * A'.op * storeMat * genSys

lemma Vmat_mem (A' : AdvAlg Q M l n) :
    Vmat A' ∈ unitaryGroup (Sys8 (Q × A'.A) (DStd M n) M l) ℂ := by
  unfold Vmat
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (op_mem A'))
    storeMat_mem) genSys_mem
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem storeMat_mem

lemma piFT_eq (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    piFT A' yH = star (Vmat A') * piStep5 yH * Vmat A' := by
  unfold piFT Vmat
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma piFT_idem (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    piFT A' yH * piFT A' yH = piFT A' yH := by
  have hV := Vmat_mem A'
  rw [Matrix.mem_unitaryGroup_iff] at hV
  rw [piFT_eq]
  calc star (Vmat A') * piStep5 yH * Vmat A' * (star (Vmat A') * piStep5 yH * Vmat A')
      = star (Vmat A') * piStep5 yH * (Vmat A' * star (Vmat A')) * piStep5 yH * Vmat A' := by
        simp only [Matrix.mul_assoc]
    _ = star (Vmat A') * (piStep5 yH * piStep5 yH) * Vmat A' := by
        rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = star (Vmat A') * piStep5 yH * Vmat A' := by rw [piStep5_idem]

lemma piFT_herm (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    (piFT A' yH).IsHermitian := by
  rw [piFT_eq, Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (piStep5_herm yH).eq,
    Matrix.mul_assoc]

end proj

section algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma powAB (A B : Matrix ι ι ℂ) (hA : A * A = A) (j : ℕ) :
    (A * B) ^ (j + 1) = (A * B * A) ^ j * (A * B) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (A * B) ^ (j + 1 + 1) = (A * B) ^ (j + 1) * (A * B) := pow_succ _ _
      _ = (A * B * A) ^ j * (A * B) * (A * B) := by rw [ih]
      _ = (A * B * A) ^ j * (A * B * A) * (A * B) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A A B, hA]
      _ = (A * B * A) ^ (j + 1) * (A * B) := by rw [pow_succ]

lemma powBA (A B : Matrix ι ι ℂ) (hA : A * A = A) (j : ℕ) :
    (B * A) ^ (j + 1) = (B * A) * (A * B * A) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hBA : (B * A) * (A * B * A) = (B * A) * (B * A) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A A, hA]
    calc (B * A) ^ (j + 1 + 1) = (B * A) * (B * A) ^ (j + 1) := pow_succ' _ _
      _ = (B * A) * ((B * A) * (A * B * A) ^ j) := by rw [ih]
      _ = ((B * A) * (B * A)) * (A * B * A) ^ j := by simp only [Matrix.mul_assoc]
      _ = ((B * A) * (A * B * A)) * (A * B * A) ^ j := by rw [hBA]
      _ = (B * A) * (A * B * A) ^ (j + 1) := by rw [pow_succ' (A * B * A) j, Matrix.mul_assoc]

lemma powABBA (A B : Matrix ι ι ℂ) (hA : A * A = A) (hB : B * B = B) (j : ℕ) :
    (A * B) ^ (j + 1) * (B * A) ^ (j + 1) = (A * B * A) ^ (2 * j + 1) := by
  rw [powAB A B hA, powBA A B hA]
  have hmid : (A * B) * (B * A) = A * B * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B A, hB, Matrix.mul_assoc]
  calc (A * B * A) ^ j * (A * B) * ((B * A) * (A * B * A) ^ j)
      = (A * B * A) ^ j * ((A * B) * (B * A)) * (A * B * A) ^ j := by
        simp only [Matrix.mul_assoc]
    _ = (A * B * A) ^ j * (A * B * A) * (A * B * A) ^ j := by rw [hmid]
    _ = (A * B * A) ^ (2 * j + 1) := by
        rw [← pow_succ, ← pow_add]; congr 1; ring

lemma trace_spectral (ρ M : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hM : M.PosSemidef) :
    ∃ (w μ : ι → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ μ i) ∧
      ∀ p : ℕ, (ρ * M ^ p).trace.re = ∑ i, w i * μ i ^ p := by
  have hMH := hM.1
  set U : Matrix ι ι ℂ := (hMH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have hspec := hMH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set μ := hMH.eigenvalues with hμ_def
  have hμ : ∀ i, 0 ≤ μ i := hM.eigenvalues_nonneg
  have hpow : ∀ p : ℕ, M ^ p = U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U := by
    intro p
    induction p with
    | zero => simp [hUU']
    | succ p ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [hspec]
      calc U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U *
            (U * diagonal (RCLike.ofReal ∘ hMH.eigenvalues) * star U)
          = U * (diagonal (fun i => ((μ i : ℂ)) ^ p) * (star U * U) *
              diagonal (RCLike.ofReal ∘ hMH.eigenvalues)) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => ((μ i : ℂ)) ^ (p + 1)) * star U := by
            rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
            congr 2
  set X : Matrix ι ι ℂ := star U * ρ * U with hX
  have hXpsd : X.PosSemidef := by
    rw [hX, Matrix.star_eq_conjTranspose]
    exact hρ.conjTranspose_mul_mul_same U
  refine ⟨fun i => (X i i).re, μ, fun i => ?_, hμ, fun p => ?_⟩
  · have := hXpsd.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  · rw [hpow p]
    have htr : (ρ * (U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U)).trace =
        (X * diagonal (fun i => ((μ i : ℂ)) ^ p)).trace := by
      rw [hX, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]

lemma cs_pow (w μ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i) (j : ℕ) :
    (∑ i, w i * μ i ^ (2 * j + 3)) ^ 2 ≤
      (∑ i, w i * μ i ^ (2 * j + 1)) * (∑ i, w i * μ i ^ (2 * j + 5)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i))
    (fun i => Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i))
  have e1 : ∀ i, Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i) *
      (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i)) = w i * μ i ^ (2 * j + 3) := by
    intro i
    have h1 := Real.mul_self_sqrt (hw i)
    have h2 := Real.mul_self_sqrt (hμ i)
    calc Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i) *
          (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i))
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (Real.sqrt (μ i) * Real.sqrt (μ i)) *
            μ i ^ (2 * j + 2) := by ring
      _ = w i * μ i ^ (2 * j + 3) := by rw [h1, h2]; ring
  have e2 : ∀ i, (Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i)) ^ 2 = w i * μ i ^ (2 * j + 1) := by
    intro i
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hμ i)]; ring
  have e3 : ∀ i, (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i)) ^ 2 =
      w i * μ i ^ (2 * j + 5) := by
    intro i
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hμ i)]; ring
  simp only [e1, e2, e3] at hcs
  exact hcs

lemma ratio_of_logconvex (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ a * c) : b / a ≤ c / b := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · rw [← hb0, zero_div, div_zero]
  · have hapos : 0 < a := by
      rcases eq_or_lt_of_le ha with ha0 | hapos
      · rw [← ha0, zero_mul] at h; nlinarith
      · exact hapos
    rw [div_le_div_iff₀ hapos hbpos]
    nlinarith

end algebra

section rho
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma rhoStd_psd (A' : AdvAlg Q M l n) : (rhoStd A').PosSemidef := by
  classical
  let good : Sys8 (Q × A'.A) (DStd M n) M l → Prop := fun i =>
    i.1.2 = A'.a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0
  let v : Q → Sys8 (Q × A'.A) (DStd M n) M l → ℂ := fun q i => if i.1.1 = q ∧ good i then 1 else 0
  set c : ℝ := ((Fintype.card Q : ℝ) * Fintype.card (DStd M n))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have h : rhoStd A' = ∑ q, c • vecMulVec (v q) (star (v q)) := by
    ext i j
    simp only [rhoStd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply]
    by_cases hij : i.1.1 = j.1.1 ∧ good i ∧ good j
    · obtain ⟨h1, hi, hj⟩ := hij
      rw [if_pos ⟨h1, hi.1, hj.1, hi.2.1, hj.2.1, hi.2.2.1, hj.2.2.1, hi.2.2.2, hj.2.2.2⟩]
      rw [Finset.sum_eq_single i.1.1]
      · have hv1 : v i.1.1 i = 1 := by simp [v, hi]
        have hv2 : v i.1.1 j = 1 := by simp [v, hj, h1]
        rw [hv1, hv2, star_one, mul_one, Complex.real_smul, mul_one, hc]
      · intro q _ hq
        simp [v, Ne.symm hq]
      · simp
    · rw [if_neg]
      · symm
        apply Finset.sum_eq_zero
        intro q _
        simp only [v]
        by_cases hq1 : i.1.1 = q ∧ good i
        · by_cases hq2 : j.1.1 = q ∧ good j
          · exfalso; exact hij ⟨hq1.1.trans hq2.1.symm, hq1.2, hq2.2⟩
          · simp [hq2]
        · simp [hq1]
      · rintro ⟨h1, hi1, hj1, hi2, hj2, hi3, hj3, hi4, hj4⟩
        exact hij ⟨h1, ⟨hi1, hi2, hi3, hi4⟩, ⟨hj1, hj2, hj3, hj4⟩⟩
  rw [h]
  apply Matrix.posSemidef_sum
  intro q _
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul hc0

end rho

end N84

namespace N85

open Matrix N84

section expt

lemma proj_eq {ι : Type*} (u : ι → ℂ) : proj u = vecMulVec u (star u) := by
  ext i j; rfl

lemma proj_conj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    A * proj u * Aᴴ = proj (A *ᵥ u) := by
  rw [proj_eq, proj_eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

lemma trace_proj_re {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (Matrix.trace (proj u)).re = ∑ i, Complex.normSq (u i) := by
  simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma list_sum_map_fsum {β ι : Type*} [Fintype ι] (L : List β) (c : ι → ℝ) (g : β → ι → ℝ) :
    (L.map fun b => ∑ q, c q * g b q).sum = ∑ q, c q * (L.map fun b => g b q).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib, mul_add]

lemma exptGo_lin {ι κ : Type} [Fintype ι] [Fintype κ] (R : List Outcome)
    (stages : List (List (Branch ι))) (c : κ → ℝ) (ρ : κ → Matrix ι ι ℂ) (labs : List Outcome) :
    exptGo R stages (∑ q, c q • ρ q) labs = ∑ q, c q * exptGo R stages (ρ q) labs := by
  induction stages generalizing ρ labs with
  | nil =>
    simp only [exptGo]
    split_ifs
    · rw [Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    · simp
  | cons st rest ih =>
    simp only [exptGo]
    have h1 : ∀ b : Branch ι, b.op * (∑ q, c q • ρ q) * (b.op)ᴴ =
        ∑ q, c q • (b.op * ρ q * (b.op)ᴴ) := by
      intro b
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [h1, ih]
    exact list_sum_map_fsum st c _

end expt

section rho
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

/-- The "initialized" registers: `A = a₀`, `R = 0`, `S = 0`, `B = 0`. -/
abbrev goodS (A' : AdvAlg Q M l n) {Dr : Type} (i : Sys8 (Q × A'.A) Dr M l) : Prop :=
  i.1.2 = A'.a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0

/-- The pure components of `ρ_standard` (up to normalization). -/
noncomputable def vq (A' : AdvAlg Q M l n) (q : Q) : Sys8 (Q × A'.A) (DStd M n) M l → ℂ := by
  classical
  exact fun i => if i.1.1 = q ∧ goodS A' i then 1 else 0

/-- The normalization `(|Q| N^M)⁻¹`. -/
noncomputable def cR (Q : Type) [Fintype Q] (M n : ℕ) : ℝ :=
  ((Fintype.card Q : ℝ) * Fintype.card (DStd M n))⁻¹

lemma rhoStd_decomp (A' : AdvAlg Q M l n) :
    rhoStd A' = ∑ q, cR Q M n • proj (vq A' q) := by
  classical
  ext i j
  simp only [rhoStd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, proj, vq]
  by_cases hij : i.1.1 = j.1.1 ∧ goodS A' i ∧ goodS A' j
  · obtain ⟨h1, hi, hj⟩ := hij
    rw [if_pos ⟨h1, hi.1, hj.1, hi.2.1, hj.2.1, hi.2.2.1, hj.2.2.1, hi.2.2.2, hj.2.2.2⟩]
    rw [Finset.sum_eq_single i.1.1]
    · rw [if_pos ⟨rfl, hi⟩, if_pos ⟨h1.symm, hj⟩]
      simp [cR, Complex.real_smul]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  · rw [if_neg]
    · symm
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq1 : i.1.1 = q ∧ goodS A' i
      · by_cases hq2 : j.1.1 = q ∧ goodS A' j
        · exfalso; exact hij ⟨hq1.1.trans hq2.1.symm, hq1.2, hq2.2⟩
        · simp [hq2]
      · simp [hq1]
    · rintro ⟨h1, hi1, hj1, hi2, hj2, hi3, hj3, hi4, hj4⟩
      exact hij ⟨h1, ⟨hi1, hi2, hi3, hi4⟩, ⟨hj1, hj2, hj3, hj4⟩⟩

end rho

section nsq
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared norm of a vector. -/
noncomputable def nsq (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

lemma nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma nsq_eq_dot (v : ι → ℂ) : (nsq v : ℂ) = star v ⬝ᵥ v := by
  unfold nsq
  push_cast
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma nsq_mulVec_eq (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    (nsq (U *ᵥ v) : ℂ) = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by
  rw [nsq_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma nsq_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    nsq (U *ᵥ v) = nsq v := by
  apply Complex.ofReal_injective
  rw [nsq_mulVec_eq, nsq_eq_dot]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.one_mulVec]

lemma nsq_proj_split (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hI : P * P = P) (v : ι → ℂ) :
    nsq (P *ᵥ v) + nsq ((1 - P) *ᵥ v) = nsq v := by
  apply Complex.ofReal_injective
  push_cast
  rw [nsq_mulVec_eq, nsq_mulVec_eq, nsq_eq_dot, ← dotProduct_add, ← Matrix.add_mulVec]
  have hM : Pᴴ * P + (1 - P)ᴴ * (1 - P) = 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hI]
    abel
  rw [hM, Matrix.one_mulVec]

lemma nsq_proj_le (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hI : P * P = P) (v : ι → ℂ) :
    nsq (P *ᵥ v) ≤ nsq v := by
  have := nsq_proj_split P hH hI v
  have := nsq_nonneg ((1 - P) *ᵥ v)
  linarith

lemma nsq_add_le (u v : ι → ℂ) : nsq (u + v) ≤ 2 * nsq u + 2 * nsq v := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  have h1 := Complex.normSq_add (u i) (v i)
  have h2 : 0 ≤ Complex.normSq (u i - v i) := Complex.normSq_nonneg _
  rw [Complex.normSq_sub] at h2
  linarith

lemma nsq_sub_le (u v : ι → ℂ) : nsq (u - v) ≤ 2 * nsq u + 2 * nsq v := by
  have := nsq_add_le u (-v)
  have hn : nsq (-v) = nsq v := by unfold nsq; simp [Complex.normSq_neg]
  rw [sub_eq_add_neg]; linarith

lemma nsq_diag01 (f : ι → Prop) [DecidablePred f] (v : ι → ℂ) :
    nsq (Matrix.diagonal (fun i => if f i then (1 : ℂ) else 0) *ᵥ v) =
      ∑ i, if f i then Complex.normSq (v i) else 0 := by
  unfold nsq
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma perm_apply (σ : ι ≃ ι) (v : ι → ℂ) (i : ι) : (permMat σ *ᵥ v) i = v (σ.symm i) := by
  simp only [mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; rw [h, Equiv.symm_apply_apply]
  · simp

lemma nsq_perm (σ : ι ≃ ι) (v : ι → ℂ) : nsq (permMat σ *ᵥ v) = nsq v := by
  unfold nsq
  simp only [perm_apply]
  exact Equiv.sum_comp σ.symm (fun i => Complex.normSq (v i))

/-- Pythagoras for vectors with disjoint supports indexed by a function `key`. -/
lemma nsq_sum_disjoint {κ : Type*} [Fintype κ] (key : ι → κ) (u : κ → ι → ℂ)
    (hu : ∀ s i, key i ≠ s → u s i = 0) :
    nsq (∑ s, u s) = ∑ s, nsq (u s) := by
  unfold nsq
  have h1 : ∀ i, (∑ s, u s) i = u (key i) i := by
    intro i
    rw [Finset.sum_apply, Finset.sum_eq_single (key i)]
    · intro s _ hs; exact hu s i (Ne.symm hs)
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (key i)]
  · intro s _ hs; rw [hu s i (Ne.symm hs), map_zero]
  · simp

lemma diag_comm_perm (d : ι → ℂ) (σ : ι ≃ ι) (hd : ∀ j, d (σ j) = d j) :
    Matrix.diagonal d * permMat σ = permMat σ * Matrix.diagonal d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, permMat, Matrix.of_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases h : i = σ j
  · rw [if_pos h, if_pos h, h, hd]
  · rw [if_neg h, if_neg h]

lemma perm_comm_perm (σ τ : ι ≃ ι) (h : ∀ j, σ (τ j) = τ (σ j)) :
    permMat σ * permMat τ = permMat τ * permMat σ := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (τ j), Finset.sum_eq_single (σ j)]
  · simp only [if_true, h]
  · intro l _ hl; simp [hl]
  · simp
  · intro l _ hl; simp [hl]
  · simp

lemma diag_comm_diag (d e : ι → ℂ) :
    Matrix.diagonal d * Matrix.diagonal e = Matrix.diagonal e * Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

end nsq

section ops
variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}

/-- An operator on the working register, tensored with the identity. -/
def Lw {Dr : Type} [DecidableEq Dr] (U : Matrix Wk Wk ℂ) :
    Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 then U i.1 j.1 else 0

lemma mul_perm_apply {Dr : Type} [Fintype Dr] [DecidableEq Dr]
    (A : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) (σ : Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l)
    (i j : Sys8 Wk Dr M l) : (A * permMat σ) i j = A i (σ j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma perm_mul_apply {Dr : Type} [Fintype Dr] [DecidableEq Dr]
    (A : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) (σ : Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l)
    (i j : Sys8 Wk Dr M l) : (permMat σ * A) i j = A (σ.symm i) j := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro l _ hl
    rw [if_neg]
    intro h; apply hl; rw [h, Equiv.symm_apply_apply]
  · simp

lemma Lw_comm_perm {Dr : Type} [Fintype Dr] [DecidableEq Dr] (U : Matrix Wk Wk ℂ)
    (τ : (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1)))) ≃ (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1))))) :
    Lw (M := M) (l := l) (Dr := Dr) U * permMat (Equiv.prodCongr (Equiv.refl Wk) τ) =
      permMat (Equiv.prodCongr (Equiv.refl Wk) τ) * Lw U := by
  ext i j
  rw [mul_perm_apply, perm_mul_apply]
  simp only [Lw, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_apply_eq]

lemma Lw_comm_diag {Dr : Type} [Fintype Dr] [DecidableEq Dr] (U : Matrix Wk Wk ℂ)
    (d : (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1)))) → ℂ) :
    Lw (M := M) (l := l) (Dr := Dr) U * Matrix.diagonal (fun i => d i.2) =
      Matrix.diagonal (fun i => d i.2) * Lw U := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Lw, Matrix.of_apply]
  split_ifs with h
  · rw [h]; ring
  · simp

/-- An operator acting on the `S ⊗ B` registers through a bijection. -/
def permSB {Dr : Type} (τ : (Tup M l × Fin (2 ^ 1)) ≃ (Tup M l × Fin (2 ^ 1))) :
    Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l :=
  Equiv.prodCongr (Equiv.refl Wk) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) τ))

lemma outEquivSys_permSB {Dr : Type} (p : Port Wk (Tup M l) (Fin (2 ^ 1)))
    (τ : (Tup M l × Fin (2 ^ 1)) ≃ (Tup M l × Fin (2 ^ 1))) (j : Sys8 Wk Dr M l) :
    outEquivSys p (permSB τ j) = permSB τ (outEquivSys p j) := rfl

variable {n : ℕ}

lemma step_comm_permSB (st : AStep Wk M l n) (τ : (Tup M l × Fin (2 ^ 1)) ≃ (Tup M l × Fin (2 ^ 1))) :
    st.matStd * permMat (permSB (Dr := DStd M n) τ) = permMat (permSB (Dr := DStd M n) τ) * st.matStd := by
  cases st with
  | unitary U hU => exact Lw_comm_perm U _
  | qH p =>
    apply diag_comm_perm
    intro j
    rfl
  | out p =>
    apply perm_comm_perm
    intro j
    exact (outEquivSys_permSB p τ j).symm

lemma step_comm_diag (st : AStep Wk M l n)
    (d : (DStd M n × (Tup M l × Fin (2 ^ 1))) → ℂ) :
    st.matStd * Matrix.diagonal (fun i : Sys8 Wk (DStd M n) M l => d i.2.2) =
      Matrix.diagonal (fun i : Sys8 Wk (DStd M n) M l => d i.2.2) * st.matStd := by
  cases st with
  | unitary U hU => exact Lw_comm_diag U (fun r => d r.2)
  | qH p => exact diag_comm_diag _ _
  | out p =>
    symm
    apply diag_comm_perm
    intro j
    rfl

lemma op_comm {Q : Type} [Fintype Q] [DecidableEq Q] (A' : AdvAlg Q M l n) (X : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
    (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) (hX : ∀ st : AStep (Q × A'.A) M l n, st.matStd * X = X * st.matStd) :
    A'.op * X = X * A'.op := by
  have key : ∀ (L : List (AStep (Q × A'.A) M l n)) (acc : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
      (Sys8 (Q × A'.A) (DStd M n) M l) ℂ), acc * X = X * acc →
      (L.foldl (fun acc s => s.matStd * acc) acc) * X = X * (L.foldl (fun acc s => s.matStd * acc) acc) := by
    intro L
    induction L with
    | nil => intro acc h; simpa using h
    | cons st L ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
  exact key A'.steps 1 (by simp)

end ops

section core
variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} [NeZero M]

/-- `Gen`'s column at `|0⟩_S`: the uniform amplitude `T^{-1/2}`. -/
noncomputable def c0 (M l : ℕ) : ℂ := (((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ : ℝ) : ℂ)

lemma genMat_col (x : Tup M l) : (genMat : Matrix (Tup M l) (Tup M l) ℂ) x tup0 = c0 M l := by
  unfold genMat c0
  simp only [Matrix.of_apply]
  by_cases hm : (Fintype.card (Tup M l) : ℝ) = 1
  · rw [if_pos hm]
    have h1 : Fintype.card (Tup M l) = 1 := by exact_mod_cast hm
    have hx : x = tup0 := by
      have := Fintype.card_le_one_iff.mp (le_of_eq h1) x tup0
      exact this
    rw [if_pos hx, hm, Real.sqrt_one, inv_one]; simp
  · rw [if_neg hm]
    set s : ℝ := (Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ with hs
    have hm1 : 1 ≤ (Fintype.card (Tup M l) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hm2 : 1 < (Fintype.card (Tup M l) : ℝ) := lt_of_le_of_ne hm1 (Ne.symm hm)
    have hsq : 1 < Real.sqrt (Fintype.card (Tup M l) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hm2
    have hs1 : s < 1 := by rw [hs]; exact inv_lt_one_of_one_lt₀ hsq
    have hs0 : 1 - s ≠ 0 := by linarith
    congr 1
    by_cases hx : x = tup0
    · subst hx; simp only [if_true]; field_simp; ring
    · rw [if_neg hx, if_pos trivial]; field_simp; ring

/-- The `B`-flip. -/
def XB : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  permMat (permSB (Equiv.prodCongr (Equiv.refl (Tup M l)) Fin.revPerm))

/-- The swap `|0⟩_S ↔ |s⟩_S`. -/
def TS (s : Tup M l) : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  permMat (permSB (Equiv.prodCongr (Equiv.swap tup0 s) (Equiv.refl (Fin (2 ^ 1)))))

/-- The projector onto `B = c`. -/
noncomputable def Bp (c : ℕ) : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  Matrix.diagonal fun i => if i.2.2.2.2.val = c then 1 else 0

/-- The projector onto `S = s`. -/
noncomputable def Sp (s : Tup M l) : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  Matrix.diagonal fun i => if i.2.2.2.1 = s then 1 else 0

/-- The projector onto `s ∈ Y_H` (`H` read from `D`). -/
noncomputable def Yp (yH : DStd M n → Fin (2 ^ n)) (s : Tup M l) :
    Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  Matrix.diagonal fun i => if IsValid s ∧ tupleSum i.2.2.1 s = yH i.2.2.1 then 1 else 0

/-- The projector onto `R_s ≠ 0`. -/
noncomputable def Ep (s : Tup M l) : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  Matrix.diagonal fun i => if (i.2.1 s).val ≠ 0 then 1 else 0

lemma TS_apply (s : Tup M l) (x : Sys8 Wk (DStd M n) M l → ℂ) (i : Sys8 Wk (DStd M n) M l) :
    (TS s *ᵥ x) i = x (i.1, (i.2.1, (i.2.2.1, (Equiv.swap tup0 s i.2.2.2.1, i.2.2.2.2)))) := by
  unfold TS
  rw [perm_apply]
  rfl

lemma XB_apply (x : Sys8 Wk (DStd M n) M l → ℂ) (i : Sys8 Wk (DStd M n) M l) :
    (XB *ᵥ x) i = x (i.1, (i.2.1, (i.2.2.1, (i.2.2.2.1, Fin.rev i.2.2.2.2)))) := by
  unfold XB
  rw [perm_apply]
  rfl

lemma gen_supp (x : Sys8 Wk (DStd M n) M l → ℂ) (hx : ∀ i, i.2.2.2.1 ≠ tup0 → x i = 0) :
    genSys *ᵥ x = c0 M l • ∑ s : Tup M l, TS s *ᵥ x := by
  funext i
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp only [TS_apply]
  rw [Finset.sum_eq_single i.2.2.2.1]
  · rw [Equiv.swap_apply_right]
    simp only [mulVec, dotProduct, genSys, Matrix.of_apply]
    rw [Finset.sum_eq_single (i.1, (i.2.1, (i.2.2.1, (tup0, i.2.2.2.2))))]
    · simp only [and_self, if_true]
      rw [genMat_col]
    · intro j _ hj
      by_cases hc : i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2
      · rw [hx j, mul_zero]
        intro hs
        apply hj
        obtain ⟨h1, h2, h3, h4⟩ := hc
        rw [h1, h2, h3, h4, ← hs]
      · rw [if_neg hc, zero_mul]
    · simp
  · intro s _ hs
    apply hx
    simp only
    by_cases h0 : i.2.2.2.1 = tup0
    · rw [h0, Equiv.swap_apply_left]
      intro h; apply hs; rw [h0, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h0 (Ne.symm hs)]; exact h0
  · simp

lemma bxor_fin2 (b c : Fin (2 ^ 1)) : bxor b c = if c.val = 0 then b else Fin.rev b := by
  revert b c; decide

lemma permMat_conjTranspose {ι : Type*} [DecidableEq ι] (σ : ι ≃ ι) :
    (permMat σ)ᴴ = permMat σ.symm := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
  by_cases h : j = σ i
  · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply])]; simp
  · rw [if_neg h, if_neg (by intro h2; apply h; rw [h2, Equiv.apply_symm_apply])]; simp

lemma storeEquiv_symm : (storeEquiv : Sys8 Wk (DStd M n) M l ≃ Sys8 Wk (DStd M n) M l).symm =
    storeEquiv := by
  ext i <;> rfl

lemma storeMat_conjTranspose :
    (storeMat : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)ᴴ = storeMat := by
  unfold storeMat
  rw [permMat_conjTranspose, storeEquiv_symm]

lemma comm_vec {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (h : A * B = B * A) (v : ι → ℂ) :
    A *ᵥ (B *ᵥ v) = B *ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]

lemma store_on_S (s : Tup M l) (z : Sys8 Wk (DStd M n) M l → ℂ)
    (hz : ∀ i, i.2.2.2.1 ≠ s → z i = 0) :
    (storeMat : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) *ᵥ z =
      Ep s *ᵥ (XB *ᵥ z) + (1 - Ep s) *ᵥ z := by
  funext i
  have hst : (storeMat : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) *ᵥ z =
      permMat storeEquiv *ᵥ z := rfl
  rw [hst, perm_apply, storeEquiv_symm]
  simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Ep,
    Matrix.mulVec_diagonal, XB_apply]
  show z (i.1, (i.2.1, (i.2.2.1, (i.2.2.2.1, bxor i.2.2.2.2 (i.2.1 i.2.2.2.1))))) = _
  by_cases hs : i.2.2.2.1 = s
  · rw [bxor_fin2]
    subst hs
    by_cases h0 : (i.2.1 i.2.2.2.1).val = 0
    · rw [if_pos h0]
      simp [h0]
    · rw [if_neg h0]
      simp [h0]
  · have h1 := hz (i.1, (i.2.1, (i.2.2.1, (i.2.2.2.1, bxor i.2.2.2.2 (i.2.1 i.2.2.2.1))))) hs
    have h2 := hz (i.1, (i.2.1, (i.2.2.1, (i.2.2.2.1, Fin.rev i.2.2.2.2)))) hs
    have h3 := hz i hs
    rw [h1, h2, h3]
    simp

lemma Bp1_XB : (Bp 1 : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * XB =
    XB * Bp 0 := by
  ext i j
  unfold XB
  rw [mul_perm_apply, perm_mul_apply]
  unfold Bp
  by_cases h : i = (permSB (Equiv.prodCongr (Equiv.refl (Tup M l)) Fin.revPerm)) j
  · subst h
    rw [Matrix.diagonal_apply, if_pos rfl, Equiv.symm_apply_apply, Matrix.diagonal_apply, if_pos rfl]
    have : ∀ b : Fin (2 ^ 1), ((Fin.rev b).val = 1) ↔ (b.val = 0) := by decide
    show (if (Fin.rev j.2.2.2.2).val = 1 then (1 : ℂ) else 0) = if j.2.2.2.2.val = 0 then 1 else 0
    simp only [this]
  · rw [Matrix.diagonal_apply, if_neg h, Matrix.diagonal_apply,
      if_neg (fun h2 => h (by rw [← h2, Equiv.apply_symm_apply]))]

lemma Bp0_XB : (Bp 0 : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * XB =
    XB * Bp 1 := by
  ext i j
  unfold XB
  rw [mul_perm_apply, perm_mul_apply]
  unfold Bp
  by_cases h : i = (permSB (Equiv.prodCongr (Equiv.refl (Tup M l)) Fin.revPerm)) j
  · subst h
    rw [Matrix.diagonal_apply, if_pos rfl, Equiv.symm_apply_apply, Matrix.diagonal_apply, if_pos rfl]
    have : ∀ b : Fin (2 ^ 1), ((Fin.rev b).val = 0) ↔ (b.val = 1) := by decide
    show (if (Fin.rev j.2.2.2.2).val = 0 then (1 : ℂ) else 0) = if j.2.2.2.2.val = 1 then 1 else 0
    simp only [this]
  · rw [Matrix.diagonal_apply, if_neg h, Matrix.diagonal_apply,
      if_neg (fun h2 => h (by rw [← h2, Equiv.apply_symm_apply]))]

lemma Ep_XB (s : Tup M l) : (Ep s : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * XB =
    XB * Ep s := diag_comm_perm _ _ (fun _ => rfl)

lemma Ep_TS (s t : Tup M l) :
    (Ep s : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * TS t = TS t * Ep s :=
  diag_comm_perm _ _ (fun _ => rfl)

lemma Yp_XB (yH : DStd M n → Fin (2 ^ n)) (s : Tup M l) :
    (Yp yH s : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * XB = XB * Yp yH s :=
  diag_comm_perm _ _ (fun _ => rfl)

lemma Yp_TS (yH : DStd M n → Fin (2 ^ n)) (s t : Tup M l) :
    (Yp yH s : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * TS t = TS t * Yp yH s :=
  diag_comm_perm _ _ (fun _ => rfl)

lemma XB_TS (t : Tup M l) :
    (XB : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * TS t = TS t * XB := by
  unfold XB TS
  apply perm_comm_perm
  intro j; rfl

end core

section main
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma op_Bp (A' : AdvAlg Q M l n) (c : ℕ) : A'.op * Bp c = Bp c * A'.op :=
  op_comm A' _ (fun st => step_comm_diag st (fun r => if r.2.2.val = c then 1 else 0))

lemma op_Yp (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) (s : Tup M l) :
    A'.op * Yp yH s = Yp yH s * A'.op :=
  op_comm A' _ (fun st => step_comm_diag st
    (fun r => if IsValid s ∧ tupleSum r.1 s = yH r.1 then 1 else 0))

lemma op_Sp (A' : AdvAlg Q M l n) (s : Tup M l) : A'.op * Sp s = Sp s * A'.op :=
  op_comm A' _ (fun st => step_comm_diag st (fun r => if r.2.1 = s then 1 else 0))

lemma op_XB (A' : AdvAlg Q M l n) : A'.op * XB = XB * A'.op :=
  op_comm A' _ (fun st => step_comm_permSB st _)

lemma op_TS (A' : AdvAlg Q M l n) (t : Tup M l) : A'.op * TS t = TS t * A'.op :=
  op_comm A' _ (fun st => step_comm_permSB st _)

variable (A' : AdvAlg Q M l n)

lemma vBpEp (c : ℕ) (s : Tup M l) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    Bp c *ᵥ (Ep s *ᵥ v) = Ep s *ᵥ (Bp c *ᵥ v) := comm_vec _ _ (diag_comm_diag _ _) v

lemma vBpOneSubEp (c : ℕ) (s : Tup M l) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    Bp c *ᵥ ((1 - Ep s) *ᵥ v) = (1 - Ep s) *ᵥ (Bp c *ᵥ v) := by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    vBpEp]

lemma vBp1XB (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    Bp 1 *ᵥ (XB *ᵥ v) = XB *ᵥ (Bp 0 *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Bp1_XB, ← Matrix.mulVec_mulVec]

lemma vBp0XB (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    Bp 0 *ᵥ (XB *ᵥ v) = XB *ᵥ (Bp 1 *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Bp0_XB, ← Matrix.mulVec_mulVec]

lemma vBpOp (c : ℕ) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    Bp c *ᵥ (A'.op *ᵥ v) = A'.op *ᵥ (Bp c *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← op_Bp, ← Matrix.mulVec_mulVec]

lemma store_supp (s : Tup M l) (y : Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (hyS : ∀ i, i.2.2.2.1 ≠ s → y i = 0) :
    ∀ i, i.2.2.2.1 ≠ s →
      ((storeMat : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) *ᵥ y) i = 0 := by
  intro i hi
  have hst : (storeMat : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) *ᵥ y =
      permMat storeEquiv *ᵥ y := rfl
  rw [hst, perm_apply]
  exact hyS _ hi

lemma op_supp (s : Tup M l) (z : Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (hz : ∀ i, i.2.2.2.1 ≠ s → z i = 0) :
    ∀ i, i.2.2.2.1 ≠ s → (A'.op *ᵥ z) i = 0 := by
  have hzS : z = Sp s *ᵥ z := by
    funext i
    rw [Sp, Matrix.mulVec_diagonal]
    by_cases h : i.2.2.2.1 = s
    · rw [if_pos h, one_mul]
    · rw [if_neg h, zero_mul, hz i h]
  intro i hi
  rw [hzS, Matrix.mulVec_mulVec, op_Sp, ← Matrix.mulVec_mulVec, Sp, Matrix.mulVec_diagonal,
    if_neg hi, zero_mul]

lemma per_s (s : Tup M l) (y : Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (hyS : ∀ i, i.2.2.2.1 ≠ s → y i = 0) (hyB : ∀ i, i.2.2.2.2.val ≠ 0 → y i = 0) :
    Bp 1 *ᵥ ((storeMat : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) *ᵥ
      (A'.op *ᵥ (storeMat *ᵥ y))) =
      Ep s *ᵥ (XB *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ y))) +
        (1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ (XB *ᵥ y))) := by
  have hB0 : Bp 0 *ᵥ y = y := by
    funext i
    rw [Bp, Matrix.mulVec_diagonal]
    by_cases h : i.2.2.2.2.val = 0
    · rw [if_pos h, one_mul]
    · rw [if_neg h, zero_mul, hyB i h]
  have hB1 : Bp 1 *ᵥ y = 0 := by
    funext i
    rw [Bp, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases h : i.2.2.2.2.val = 1
    · rw [hyB i (by omega), mul_zero]
    · rw [if_neg h, zero_mul]
  have hopS := op_supp A' s _ (store_supp A' s y hyS)
  rw [store_on_S s _ hopS, store_on_S s y hyS, Matrix.mulVec_add]
  congr 1
  · rw [vBpEp, vBp1XB, vBpOp, Matrix.mulVec_add, vBpEp, vBp0XB, hB1, Matrix.mulVec_zero,
      Matrix.mulVec_zero, zero_add, vBpOneSubEp, hB0]
  · rw [vBpOneSubEp, vBpOp, Matrix.mulVec_add, vBpEp, vBp1XB, hB0, vBpOneSubEp, hB1,
      Matrix.mulVec_zero, add_zero]

lemma nsq_Ep_split (s : Tup M l) (u v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    nsq (Ep s *ᵥ u + (1 - Ep s) *ᵥ v) = nsq (Ep s *ᵥ u) + nsq ((1 - Ep s) *ᵥ v) := by
  unfold nsq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Ep,
    Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma nsq_smul (c : ℂ) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    nsq (c • v) = Complex.normSq c * nsq v := by
  unfold nsq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

lemma TS_supp (s : Tup M l) (x : Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (hxS : ∀ i, i.2.2.2.1 ≠ tup0 → x i = 0) :
    ∀ i, i.2.2.2.1 ≠ s → (TS s *ᵥ x) i = 0 := by
  intro i hi
  rw [TS_apply]
  apply hxS
  simp only
  by_cases h0 : i.2.2.2.1 = tup0
  · rw [h0, Equiv.swap_apply_left]; intro h; apply hi; rw [h0, h]
  · rw [Equiv.swap_apply_of_ne_of_ne h0 hi]; exact h0

lemma TS_suppB (s : Tup M l) (x : Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (hxB : ∀ i, i.2.2.2.2.val ≠ 0 → x i = 0) :
    ∀ i, i.2.2.2.2.val ≠ 0 → (TS s *ᵥ x) i = 0 := by
  intro i hi
  rw [TS_apply]
  exact hxB _ hi

lemma nsq_F (yH : DStd M n → Fin (2 ^ n)) (x : Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (hxS : ∀ i, i.2.2.2.1 ≠ tup0 → x i = 0) (hxB : ∀ i, i.2.2.2.2.val ≠ 0 → x i = 0) :
    nsq (piFT A' yH *ᵥ x) = Complex.normSq (c0 M l) * ∑ s : Tup M l,
      (nsq (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ x)))) +
        nsq (Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))))) := by
  -- remove the unitary `V†`
  rw [piFT_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    nsq_unitary _ (Unitary.star_mem (Vmat_mem A'))]
  unfold Vmat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, storeMat_conjTranspose,
    gen_supp x hxS]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sum]
  rw [nsq_smul]
  congr 1
  rw [nsq_sum_disjoint (fun i : Sys8 (Q × A'.A) (DStd M n) M l => i.2.2.2.1)]
  · apply Finset.sum_congr rfl
    intro s _
    -- `Π₅ = Y_s B₁` on the sector `S = s`
    have hyS := TS_supp A' s x hxS
    have hyB := TS_suppB A' s x hxB
    have hw := store_supp A' s _ (op_supp A' s _ (store_supp A' s _ hyS))
    have h5 : piStep5 yH *ᵥ ((storeMat : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
        (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) *ᵥ (A'.op *ᵥ (storeMat *ᵥ (TS s *ᵥ x)))) =
        Yp yH s *ᵥ (Bp 1 *ᵥ (storeMat *ᵥ (A'.op *ᵥ (storeMat *ᵥ (TS s *ᵥ x))))) := by
      funext i
      rw [piStep5_eq, Matrix.mulVec_diagonal, Yp, Matrix.mulVec_diagonal, Bp,
        Matrix.mulVec_diagonal]
      by_cases hi : i.2.2.2.1 = s
      · rw [hi]
        by_cases h1 : i.2.2.2.2.val = 1
        · by_cases h2 : IsValid s ∧ tupleSum i.2.2.1 s = yH i.2.2.1
          · rw [if_pos ⟨h1, h2.1, h2.2⟩, if_pos h2, if_pos h1]; ring
          · rw [if_neg (fun h => h2 ⟨h.2.1, h.2.2⟩), if_neg h2]; ring
        · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
      · rw [hw i hi]; ring
    rw [h5, per_s A' s _ hyS hyB]
    -- move `XB` and `TS` to the front
    have hOS : ∀ v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ,
        (1 - (Ep s : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)) *ᵥ
          (TS s *ᵥ v) = TS s *ᵥ ((1 - Ep s) *ᵥ v) := by
      intro v
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, comm_vec _ _ (Ep_TS s s)]
    have hOX : ∀ v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ,
        (1 - (Ep s : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)) *ᵥ
          (XB *ᵥ v) = XB *ᵥ ((1 - Ep s) *ᵥ v) := by
      intro v
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, comm_vec _ _ (Ep_XB s)]
    have e1 : Yp yH s *ᵥ (Ep s *ᵥ (XB *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ (TS s *ᵥ x))))) =
        XB *ᵥ (TS s *ᵥ (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ x))))) := by
      rw [hOS, comm_vec _ _ (op_TS A' s), comm_vec _ _ (Ep_XB s), comm_vec _ _ (Yp_XB yH s),
        comm_vec _ _ (Ep_TS s s), comm_vec _ _ (Yp_TS yH s s)]
    have e2 : Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ (XB *ᵥ (TS s *ᵥ x))))) =
        XB *ᵥ (TS s *ᵥ (Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))))) := by
      rw [comm_vec _ _ (Ep_XB s), comm_vec _ _ (Ep_TS s s), comm_vec _ _ (op_XB A'),
        comm_vec _ _ (op_TS A' s), hOX, hOS, comm_vec _ _ (Yp_XB yH s), comm_vec _ _ (Yp_TS yH s s)]
    rw [Matrix.mulVec_add, e1, e2, ← Matrix.mulVec_add, ← Matrix.mulVec_add]
    unfold XB TS
    rw [nsq_perm, nsq_perm]
    have c1 : Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ x))) =
        Ep s *ᵥ (Yp yH s *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ x))) := comm_vec _ _ (diag_comm_diag _ _) _
    have c2 : Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))) =
        (1 - Ep s) *ᵥ (Yp yH s *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))) := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, comm_vec (Yp yH s) (Ep s) (diag_comm_diag _ _)]
    rw [c1, c2, nsq_Ep_split]
  · intro t i hi
    rw [piStep5_eq, Matrix.mulVec_diagonal,
      store_supp A' t _ (op_supp A' t _ (store_supp A' t _ (TS_supp A' t x hxS))) i hi, mul_zero]

lemma nsq_Ep_le (s : Tup M l) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) : nsq (Ep s *ᵥ v) ≤ nsq v := by
  unfold nsq
  apply Finset.sum_le_sum
  intro i _
  rw [Ep, Matrix.mulVec_diagonal]
  split_ifs <;> simp [Complex.normSq_nonneg]

lemma nsq_oneSubEp_le (s : Tup M l) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    nsq ((1 - Ep s) *ᵥ v) ≤ nsq v := by
  unfold nsq
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Ep, Matrix.mulVec_diagonal]
  split_ifs <;> simp [Complex.normSq_nonneg]

lemma bound_s (yH : DStd M n → Fin (2 ^ n)) (s : Tup M l) (x : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    nsq (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ x)))) +
        nsq (Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ x)))) ≤
      2 * nsq (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ x))) + 3 * nsq (Yp yH s *ᵥ (Ep s *ᵥ x)) := by
  have hU := op_mem A'
  have h1 : Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ x))) =
      Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ x)) - Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
      Matrix.mulVec_sub]
  have h2 : nsq (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ (Ep s *ᵥ x)))) ≤ nsq (Yp yH s *ᵥ (Ep s *ᵥ x)) := by
    rw [comm_vec (Yp yH s) (Ep s) (diag_comm_diag _ _)]
    refine le_trans (nsq_Ep_le A' s _) ?_
    rw [comm_vec _ _ (op_Yp A' yH s).symm, nsq_unitary _ hU]
  have h3 : nsq (Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ x)))) ≤ nsq (Yp yH s *ᵥ (Ep s *ᵥ x)) := by
    have hc : Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))) =
        (1 - Ep s) *ᵥ (Yp yH s *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))) := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, comm_vec (Yp yH s) (Ep s) (diag_comm_diag _ _)]
    rw [hc]
    refine le_trans (nsq_oneSubEp_le A' s _) ?_
    rw [comm_vec _ _ (op_Yp A' yH s).symm, nsq_unitary _ hU]
  have h4 := nsq_sub_le (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ x)))
    (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))))
  rw [h1]
  linarith

lemma piAcc_eq (K : ℕ) :
    (piAcc K : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) =
      Matrix.diagonal fun i => if ∃ y : Fin (2 ^ n), K ≤ (Finset.univ.filter fun t : Tup M l =>
        IsValid t ∧ (i.2.1 t).val ≠ 0 ∧ tupleSum i.2.2.1 t = y).card then 1 else 0 := by
  ext i j
  unfold piAcc
  simp only [Matrix.diagonal_apply]
  split_ifs <;> first | rfl | (exfalso; tauto) | simp_all

lemma nsq_piAcc (K : ℕ) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    nsq (piAcc K *ᵥ v) = ∑ i, if (∃ y : Fin (2 ^ n), K ≤ (Finset.univ.filter fun t : Tup M l =>
        IsValid t ∧ (i.2.1 t).val ≠ 0 ∧ tupleSum i.2.2.1 t = y).card) then Complex.normSq (v i) else 0 := by
  rw [piAcc_eq, nsq_diag01]

lemma count_bound (yH : DStd M n → Fin (2 ^ n)) (K : ℕ) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    ∑ s : Tup M l, nsq (Yp yH s *ᵥ (Ep s *ᵥ v)) ≤
      (Fintype.card (Tup M l) : ℝ) * nsq (piAcc K *ᵥ v) + K * nsq v := by
  classical
  have hs : ∀ s : Tup M l, nsq (Yp yH s *ᵥ (Ep s *ᵥ v)) = ∑ i, if ((IsValid s ∧
      tupleSum i.2.2.1 s = yH i.2.2.1) ∧ (i.2.1 s).val ≠ 0) then Complex.normSq (v i) else 0 := by
    intro s
    unfold nsq
    apply Finset.sum_congr rfl
    intro i _
    rw [Yp, Matrix.mulVec_diagonal, Ep, Matrix.mulVec_diagonal]
    split_ifs with h1 h2 h3 <;> simp_all
  simp only [hs]
  rw [Finset.sum_comm]
  rw [nsq_piAcc, Finset.mul_sum]
  unfold nsq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set N := (Finset.univ.filter fun s : Tup M l => (IsValid s ∧ tupleSum i.2.2.1 s = yH i.2.2.1) ∧
    (i.2.1 s).val ≠ 0).card with hN
  have hnq := Complex.normSq_nonneg (v i)
  have hNT : (N : ℝ) ≤ Fintype.card (Tup M l) := by
    exact_mod_cast Finset.card_filter_le _ _
  by_cases hacc : ∃ y : Fin (2 ^ n), K ≤ (Finset.univ.filter fun t : Tup M l =>
      IsValid t ∧ (i.2.1 t).val ≠ 0 ∧ tupleSum i.2.2.1 t = y).card
  · rw [if_pos hacc]
    have hK : (0 : ℝ) ≤ K := by positivity
    nlinarith
  · rw [if_neg hacc]
    have hfeq : (Finset.univ.filter fun s : Tup M l => (IsValid s ∧
        tupleSum i.2.2.1 s = yH i.2.2.1) ∧ (i.2.1 s).val ≠ 0) =
        (Finset.univ.filter fun t : Tup M l =>
          IsValid t ∧ (i.2.1 t).val ≠ 0 ∧ tupleSum i.2.2.1 t = yH i.2.2.1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hNK : N < K := by
      push_neg at hacc
      rw [hN, hfeq]
      exact hacc (yH i.2.2.1)
    have : (N : ℝ) ≤ K := by exact_mod_cast hNK.le
    nlinarith

lemma normSq_c0 : Complex.normSq (c0 M l) = ((Fintype.card (Tup M l) : ℝ))⁻¹ := by
  unfold c0
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity)]

lemma pure_ineq (yH : DStd M n → Fin (2 ^ n)) (K : ℕ) (x : Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (hxS : ∀ i, i.2.2.2.1 ≠ tup0 → x i = 0) (hxB : ∀ i, i.2.2.2.2.val ≠ 0 → x i = 0) :
    nsq (piFT A' yH *ᵥ x) ≤ 8 * (K : ℝ) / (Fintype.card (Tup M l) : ℝ) * nsq x +
      4 * nsq (piAcc K *ᵥ x) + 4 * (nsq (piAcc K *ᵥ (A'.op *ᵥ (piAcc K *ᵥ x))) +
        nsq (piAcc K *ᵥ (A'.op *ᵥ ((1 - piAcc K) *ᵥ x)))) := by
  rw [nsq_F A' yH x hxS hxB, normSq_c0]
  set T : ℝ := (Fintype.card (Tup M l) : ℝ) with hT_def
  have hT : 0 < T := by rw [hT_def]; exact_mod_cast Fintype.card_pos
  have hS0 := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => bound_s A' yH s x)
  have hR : ∑ s : Tup M l, (2 * nsq (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ x))) +
      3 * nsq (Yp yH s *ᵥ (Ep s *ᵥ x))) = 2 * ∑ s : Tup M l, nsq (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ x))) +
      3 * ∑ s : Tup M l, nsq (Yp yH s *ᵥ (Ep s *ᵥ x)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hR] at hS0
  have hS := hS0
  have hc1 := count_bound A' yH K (A'.op *ᵥ x)
  have hc2 := count_bound A' yH K x
  rw [nsq_unitary _ (op_mem A')] at hc1
  have hsplit : piAcc K *ᵥ (A'.op *ᵥ x) = piAcc K *ᵥ (A'.op *ᵥ (piAcc K *ᵥ x)) +
      piAcc K *ᵥ (A'.op *ᵥ ((1 - piAcc K) *ᵥ x)) := by
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.add_mulVec]
    simp
  have ha := nsq_add_le (piAcc K *ᵥ (A'.op *ᵥ (piAcc K *ᵥ x)))
    (piAcc K *ᵥ (A'.op *ᵥ ((1 - piAcc K) *ᵥ x)))
  rw [← hsplit] at ha
  have hn0 := nsq_nonneg x
  have hn1 := nsq_nonneg (piAcc K *ᵥ x)
  have hK0 : (0 : ℝ) ≤ K := by positivity
  set S := ∑ s : Tup M l, (nsq (Yp yH s *ᵥ (Ep s *ᵥ (A'.op *ᵥ ((1 - Ep s) *ᵥ x)))) +
      nsq (Yp yH s *ᵥ ((1 - Ep s) *ᵥ (A'.op *ᵥ (Ep s *ᵥ x))))) with hS_def
  have key : S ≤ 8 * K * nsq x + 4 * T * nsq (piAcc K *ᵥ x) +
      4 * T * (nsq (piAcc K *ᵥ (A'.op *ᵥ (piAcc K *ᵥ x))) +
        nsq (piAcc K *ᵥ (A'.op *ᵥ ((1 - piAcc K) *ᵥ x)))) := by
    have h1 : T * nsq (piAcc K *ᵥ (A'.op *ᵥ x)) ≤
        T * (2 * nsq (piAcc K *ᵥ (A'.op *ᵥ (piAcc K *ᵥ x))) +
          2 * nsq (piAcc K *ᵥ (A'.op *ᵥ ((1 - piAcc K) *ᵥ x)))) :=
      mul_le_mul_of_nonneg_left ha hT.le
    have h2 : 0 ≤ T * nsq (piAcc K *ᵥ x) := mul_nonneg hT.le hn1
    have h3 : 0 ≤ (K : ℝ) * nsq x := mul_nonneg hK0 hn0
    linarith
  calc T⁻¹ * S ≤ T⁻¹ * (8 * K * nsq x + 4 * T * nsq (piAcc K *ᵥ x) +
        4 * T * (nsq (piAcc K *ᵥ (A'.op *ᵥ (piAcc K *ᵥ x))) +
          nsq (piAcc K *ᵥ (A'.op *ᵥ ((1 - piAcc K) *ᵥ x))))) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hT.le)
    _ = 8 * (K : ℝ) / T * nsq x + 4 * nsq (piAcc K *ᵥ x) +
        4 * (nsq (piAcc K *ᵥ (A'.op *ᵥ (piAcc K *ᵥ x))) +
          nsq (piAcc K *ᵥ (A'.op *ᵥ ((1 - piAcc K) *ᵥ x)))) := by
        field_simp

end main

section assemble
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exptGo_FT_ppacc (P F : Matrix ι ι ℂ) (v : ι → ℂ) :
    exptGo [.predicatePassed, .accepted] [meas P .predicatePassed .predicateFailed,
      meas F .accepted .rejected] (proj v) [] = nsq (F *ᵥ (P *ᵥ v)) := by
  simp [exptGo, meas, proj_conj, trace_proj_re, nsq]

lemma exptGo_FT_pp (P F : Matrix ι ι ℂ) (hH : F.IsHermitian) (hI : F * F = F) (v : ι → ℂ) :
    exptGo [.predicatePassed] [meas P .predicatePassed .predicateFailed,
      meas F .accepted .rejected] (proj v) [] = nsq (P *ᵥ v) := by
  have := nsq_proj_split F hH hI (P *ᵥ v)
  simp only [Matrix.mulVec_mulVec] at this
  unfold nsq at this ⊢
  simp [exptGo, meas, proj_conj, trace_proj_re]
  linarith

lemma exptGo_Std_pp (P Acc Op : Matrix ι ι ℂ) (hH : Acc.IsHermitian) (hI : Acc * Acc = Acc)
    (hU : Op ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    exptGo [.predicatePassed] [meas P .predicatePassed .predicateFailed, meas Acc .accept0 .rejected0,
      [⟨Op, none⟩], meas Acc .accept1 .rejected1] (proj v) [] = nsq (P *ᵥ v) := by
  have s1 := nsq_proj_split Acc hH hI (Op *ᵥ (Acc *ᵥ (P *ᵥ v)))
  have s2 := nsq_proj_split Acc hH hI (Op *ᵥ ((1 - Acc) *ᵥ (P *ᵥ v)))
  have u1 := nsq_unitary Op hU (Acc *ᵥ (P *ᵥ v))
  have u2 := nsq_unitary Op hU ((1 - Acc) *ᵥ (P *ᵥ v))
  have s3 := nsq_proj_split Acc hH hI (P *ᵥ v)
  simp only [Matrix.mulVec_mulVec] at s1 s2 u1 u2 s3
  unfold nsq at s1 s2 u1 u2 s3 ⊢
  simp [exptGo, meas, proj_conj, trace_proj_re]
  linarith

lemma exptGo_Std_ppA0 (P Acc Op : Matrix ι ι ℂ) (hH : Acc.IsHermitian) (hI : Acc * Acc = Acc)
    (hU : Op ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    exptGo [.predicatePassed, .accept0] [meas P .predicatePassed .predicateFailed,
      meas Acc .accept0 .rejected0, [⟨Op, none⟩], meas Acc .accept1 .rejected1] (proj v) [] =
      nsq (Acc *ᵥ (P *ᵥ v)) := by
  have s1 := nsq_proj_split Acc hH hI (Op *ᵥ (Acc *ᵥ (P *ᵥ v)))
  have u1 := nsq_unitary Op hU (Acc *ᵥ (P *ᵥ v))
  simp only [Matrix.mulVec_mulVec] at s1 u1
  unfold nsq at s1 u1 ⊢
  simp only [Matrix.mulVec_mulVec]
  simp [exptGo, meas, proj_conj, trace_proj_re]
  linarith

lemma exptGo_Std_ppA1 (P Acc Op : Matrix ι ι ℂ) (v : ι → ℂ) :
    exptGo [.predicatePassed, .accept1] [meas P .predicatePassed .predicateFailed,
      meas Acc .accept0 .rejected0, [⟨Op, none⟩], meas Acc .accept1 .rejected1] (proj v) [] =
      nsq (Acc *ᵥ (Op *ᵥ (Acc *ᵥ (P *ᵥ v)))) + nsq (Acc *ᵥ (Op *ᵥ ((1 - Acc) *ᵥ (P *ᵥ v)))) := by
  unfold nsq
  simp only [Matrix.mulVec_mulVec]
  simp [exptGo, meas, proj_conj, trace_proj_re]

end assemble

end N85

open N84 N85 Matrix

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (k K : ℕ) (hk : 1 ≤ k) :
    exptFlipTest A' yH k [.predicatePassed] =
        exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed] ∧
      exptFlipTest A' yH k [.predicatePassed, .accepted] ≤
        8 * (K : ℝ) / (M : ℝ) ^ l *
            exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed] +
          4 * exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed, .accept0] +
          4 * exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed, .accept1] := by
  have hAccH : (piAcc K : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
      (Sys8 (Q × A'.A) (DStd M n) M l) ℂ).IsHermitian := by
    rw [piAcc_eq]; exact diag01_herm _
  have hAccI : (piAcc K : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
      (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) * piAcc K = piAcc K := by
    rw [piAcc_eq]; exact diag01_idem _
  have hU := op_mem A'
  have hFH := piFT_herm A' yH
  have hFI := piFT_idem A' yH
  have hsupp : ∀ q : Q, (∀ i, i.2.2.2.1 ≠ tup0 → (piAlter A' yH (k - 1) *ᵥ vq A' q) i = 0) ∧
      (∀ i, i.2.2.2.2.val ≠ 0 → (piAlter A' yH (k - 1) *ᵥ vq A' q) i = 0) := by
    intro q
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · unfold piAlter
      rw [h0, pow_zero, Matrix.one_mulVec]
      constructor
      · intro i hi
        simp only [vq, goodS]
        rw [if_neg]
        intro h; exact hi h.2.2.2.1
      · intro i hi
        simp only [vq, goodS]
        rw [if_neg]
        intro h; exact hi h.2.2.2.2
    · obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
      unfold piAlter
      rw [hj, pow_succ' (piReset * piFT A' yH) j, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        piReset_eq]
      constructor
      · intro i hi
        rw [Matrix.mulVec_diagonal, if_neg (fun h => hi h.1), zero_mul]
      · intro i hi
        rw [Matrix.mulVec_diagonal, if_neg (fun h => hi h.2), zero_mul]
  have hcard : (Fintype.card (Tup M l) : ℝ) = (M : ℝ) ^ l := by
    simp [Tup, Fintype.card_fun]
  unfold exptFlipTest exptStandard exptProb
  rw [rhoStd_decomp]
  simp only [exptGo_lin]
  simp only [exptGo_FT_pp _ _ hFH hFI, exptGo_FT_ppacc, exptGo_Std_pp _ _ _ hAccH hAccI hU,
    exptGo_Std_ppA0 _ _ _ hAccH hAccI hU, exptGo_Std_ppA1]
  refine ⟨trivial, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hc : 0 ≤ cR Q M n := by unfold cR; positivity
  have key := pure_ineq A' yH K (piAlter A' yH (k - 1) *ᵥ vq A' q) (hsupp q).1 (hsupp q).2
  rw [hcard] at key
  have := mul_le_mul_of_nonneg_left key hc
  linarith
