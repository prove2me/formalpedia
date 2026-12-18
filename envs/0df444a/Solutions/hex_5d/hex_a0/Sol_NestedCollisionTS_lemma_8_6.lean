-- Prove2me | solution 1 for NestedCollisionTS.lemma_8_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:36:15.66147+00:00
-- url     : https://prove2.me/submissions/ea5a53f0-284a-4148-b9de-4b41c8e17335

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace N86

open Matrix

section walsh
variable {k : ℕ}

lemma bxor_val (a b : Fin (2 ^ k)) : (bxor a b).val = a.val ^^^ b.val := by
  simp [bxor]

lemma testBit_bxor (a b : Fin (2 ^ k)) (i : ℕ) :
    (bxor a b).val.testBit i = (a.val.testBit i ^^ b.val.testBit i) := by
  rw [bxor_val, Nat.testBit_xor]

/-- The number of common one-bits. -/
def bcount (a z : Fin (2 ^ k)) : ℕ :=
  ∑ i : Fin k, (if (a.val.testBit i.val && z.val.testBit i.val) then 1 else 0)

lemma bdot_eq (a z : Fin (2 ^ k)) : bdot a z = bcount a z % 2 := rfl

lemma bcount_add (u v z : Fin (2 ^ k)) :
    bcount u z + bcount v z = bcount (bxor v u) z +
      2 * ∑ i : Fin k, (if (u.val.testBit i.val && v.val.testBit i.val && z.val.testBit i.val)
        then 1 else 0) := by
  unfold bcount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [testBit_bxor]
  cases u.val.testBit i.val <;> cases v.val.testBit i.val <;> cases z.val.testBit i.val <;> simp

lemma neg_one_pow_mod2 (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  simp

lemma sgn_mul_left (u v z : Fin (2 ^ k)) : sgn u z * sgn v z = sgn (bxor v u) z := by
  unfold sgn
  rw [← pow_add, bdot_eq, bdot_eq, bdot_eq, neg_one_pow_mod2 (bcount u z % 2 + bcount v z % 2)]
  congr 1
  have := bcount_add u v z
  omega

lemma bdot_comm (a b : Fin (2 ^ k)) : bdot a b = bdot b a := by
  unfold bdot
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma sgn_comm (a b : Fin (2 ^ k)) : sgn a b = sgn b a := by
  unfold sgn; rw [bdot_comm]

lemma sgn_mul_right (w z e : Fin (2 ^ k)) : sgn w z * sgn w e = sgn w (bxor z e) := by
  rw [sgn_comm w z, sgn_comm w e, sgn_comm w (bxor z e), mul_comm, sgn_mul_left]

lemma sgn_zero_left (z : Fin (2 ^ k)) : sgn (0 : Fin (2 ^ k)) z = 1 := by
  unfold sgn bdot
  simp

lemma star_sgn (a b : Fin (2 ^ k)) : star (sgn a b) = sgn a b := by
  unfold sgn
  simp

lemma walsh_sum (w : Fin (2 ^ k)) :
    ∑ z : Fin (2 ^ k), sgn w z = if w = 0 then ((2 : ℂ) ^ k) else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [sgn_zero_left]
  · rw [if_neg hw]
    have hwv : w.val ≠ 0 := by
      intro h; apply hw; exact Fin.ext (by simpa using h)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hwv
    have hik : i < k := by
      by_contra h
      push_neg at h
      have : w.val < 2 ^ i := lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by norm_num) h)
      rw [Nat.testBit_lt_two_pow this] at hi
      exact absurd hi (by simp)
    let e : Fin (2 ^ k) := ⟨2 ^ i, Nat.pow_lt_pow_right (by norm_num) hik⟩
    have hse : sgn w e = -1 := by
      unfold sgn bdot
      have : ∑ j : Fin k, (if (w.val.testBit j.val && e.val.testBit j.val) then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨i, hik⟩]
        · simp [e, Nat.testBit_two_pow, hi]
        · intro j _ hj
          have hij : i ≠ j.val := by
            intro h; apply hj; exact Fin.ext h.symm
          simp [e, Nat.testBit_two_pow, hij]
        · simp
      rw [this]; norm_num
    have hinv : Function.Involutive (fun z : Fin (2 ^ k) => bxor z e) := by
      intro z; apply Fin.ext; simp only [bxor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have key : ∑ z, sgn w z = ∑ z, sgn w (bxor z e) :=
      (Equiv.sum_comp hinv.toPerm (sgn w)).symm
    have key2 : ∑ z, sgn w (bxor z e) = -∑ z, sgn w z := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [← sgn_mul_right, hse]; ring
    have h3 := key.trans key2
    linear_combination h3 / 2

end walsh

section entry
variable {k : ℕ}

lemma c_sq : invSqrtPow k * invSqrtPow k * (2 : ℂ) ^ k = 1 := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  field_simp

lemma star_c : star (invSqrtPow k) = invSqrtPow k := by
  unfold invSqrtPow; rw [Complex.star_def, Complex.conj_ofReal]

lemma inv_two_pow_eq : (((((2 : ℝ) ^ k)⁻¹ : ℝ)) : ℂ) = invSqrtPow k * invSqrtPow k := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

/-- The phase of `CPhO'` on one entry. -/
noncomputable def phaseV (u : Fin (2 ^ k)) (o : Option (Fin (2 ^ k))) : ℂ :=
  match o with
  | none => 1
  | some v => sgn u v

end entry

section sd
variable {k : ℕ}

lemma sdMat_symm (o o' : Option (Fin (2 ^ k))) : sdMat k o o' = sdMat k o' o := by
  rcases o with _ | z <;> rcases o' with _ | w <;> simp [sdMat, eq_comm]

lemma sdMat_star (o o' : Option (Fin (2 ^ k))) : star (sdMat k o o') = sdMat k o o' := by
  rcases o with _ | z <;> rcases o' with _ | w <;>
    simp [sdMat, star_c, Complex.star_def, Complex.conj_ofReal, apply_ite]

lemma sdMat_sq (o o' : Option (Fin (2 ^ k))) :
    ∑ o1, sdMat k o o1 * sdMat k o1 o' = if o = o' then 1 else 0 := by
  have hc := c_sq (k := k)
  have h2 := inv_two_pow_eq (k := k)
  rw [Fintype.sum_option]
  rcases o with _ | z <;> rcases o' with _ | w
  · simp only [sdMat, Matrix.of_apply, mul_zero, zero_add, if_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination hc
  · simp only [sdMat, Matrix.of_apply, zero_mul, zero_add, reduceCtorEq, if_false]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, h2]
    push_cast
    linear_combination (-(invSqrtPow k)) * hc
  · simp only [sdMat, Matrix.of_apply, mul_zero, zero_add, reduceCtorEq, if_false]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, h2]
    push_cast
    linear_combination (-(invSqrtPow k)) * hc
  · simp only [sdMat, Matrix.of_apply, Option.some.injEq]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2]
    by_cases hzw : z = w
    · subst hzw; simp only [if_true]; push_cast; linear_combination (invSqrtPow k * invSqrtPow k) * hc
    · simp only [hzw, if_false]; push_cast; linear_combination (invSqrtPow k * invSqrtPow k) * hc

/-- The column `S|y⟩` of `StdDecomp` on one entry. -/
noncomputable def colJ (y : Fin (2 ^ k)) : Option (Fin (2 ^ k)) → ℂ := fun o => sdMat k o (some y)

lemma colJ_orth (y y' : Fin (2 ^ k)) :
    ∑ o, star (colJ y o) * colJ y' o = if y = y' then 1 else 0 := by
  simp only [colJ, sdMat_star]
  have : ∀ o, sdMat k o (some y) * sdMat k o (some y') = sdMat k (some y) o * sdMat k o (some y') := by
    intro o; rw [sdMat_symm o (some y)]
  simp only [this, sdMat_sq, Option.some.injEq]

lemma S_colJ (y : Fin (2 ^ k)) : sdMat k *ᵥ colJ y = ket (some y) := by
  funext o
  simp only [mulVec, dotProduct, colJ, sdMat_sq, ket]

lemma S_ket (y : Fin (2 ^ k)) : sdMat k *ᵥ ket (some y) = colJ y := by
  funext o
  simp only [mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, colJ]

lemma phase_ket (u y : Fin (2 ^ k)) :
    (fun o => phaseV u o * ket (some y) o) = sgn u y • ket (some y) := by
  funext o
  rcases o with _ | z
  · simp [phaseV, ket]
  · by_cases h : z = y
    · subst h; simp [phaseV, ket]
    · simp [phaseV, ket, h]

lemma S_smul_ket (s : ℂ) (y : Fin (2 ^ k)) : sdMat k *ᵥ (s • ket (some y)) = s • colJ y := by
  rw [Matrix.mulVec_smul, S_ket]

lemma sum_colJ (o : Option (Fin (2 ^ k))) :
    ∑ y : Fin (2 ^ k), colJ y o =
      if o = none then (((Real.sqrt ((2 : ℝ) ^ k)) : ℝ) : ℂ) else 0 := by
  rcases o with _ | z
  · simp only [colJ, sdMat, Matrix.of_apply, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold invSqrtPow
    have hs : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) = 2 ^ k :=
      Real.mul_self_sqrt (by positivity)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    push_cast
    field_simp
    linarith
  · simp only [colJ, sdMat, Matrix.of_apply, reduceCtorEq, if_false]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

end sd

section iso
variable {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}

lemma Wgen_orth (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ)
    (horth : ∀ v v', ∑ o, star (col v o) * col v' o = if v = v' then 1 else 0)
    (Dh Dh' : SDB α k) :
    ∑ Dc : CDB α k, star (∏ b, col (Dh b) (Dc b)) * ∏ b, col (Dh' b) (Dc b) =
      if Dh = Dh' then 1 else 0 := by
  have h1 : ∀ Dc : CDB α k, star (∏ b, col (Dh b) (Dc b)) * ∏ b, col (Dh' b) (Dc b) =
      ∏ b, (star (col (Dh b) (Dc b)) * col (Dh' b) (Dc b)) := by
    intro Dc
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun b (o : Option (Fin (2 ^ k))) => star (col (Dh b) o) * col (Dh' b) o)]
  simp only [horth]
  rw [Finset.prod_boole]
  by_cases h : Dh = Dh'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hall
    apply h
    funext b
    exact hall b (Finset.mem_univ b)

lemma Wgen_iso (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ)
    (horth : ∀ v v', ∑ o, star (col v o) * col v' o = if v = v' then 1 else 0)
    (g : SDB α k → ℂ) :
    ∑ Dc : CDB α k, Complex.normSq (∑ Dh : SDB α k, (∏ b, col (Dh b) (Dc b)) * g Dh) =
      ∑ Dh : SDB α k, Complex.normSq (g Dh) := by
  apply Complex.ofReal_injective
  push_cast
  have hn : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := by
    intro z; rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hn, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ Dh : SDB α k, ∑ Dc : CDB α k, ∑ Dh' : SDB α k,
      star (∏ b, col (Dh b) (Dc b)) * star (g Dh) * ((∏ b, col (Dh' b) (Dc b)) * g Dh') =
      star (g Dh) * g Dh := by
    intro Dh
    rw [Finset.sum_comm]
    have h3 : ∀ Dh' : SDB α k, ∑ Dc : CDB α k,
        star (∏ b, col (Dh b) (Dc b)) * star (g Dh) * ((∏ b, col (Dh' b) (Dc b)) * g Dh') =
        (star (g Dh) * g Dh') * ∑ Dc : CDB α k,
          star (∏ b, col (Dh b) (Dc b)) * ∏ b, col (Dh' b) (Dc b) := by
      intro Dh'
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Dc _; ring
    simp only [h3, Wgen_orth col horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl (fun Dh _ => h2 Dh)

end iso

section sys
variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}

lemma sum_key {Dr : Type} [Fintype Dr] (i0 : Wk) (r0 : OutReg M l 1)
    (s0 : Tup M l × Fin (2 ^ 1)) (g : Sys8 Wk Dr M l → ℂ)
    (hg : ∀ j : Sys8 Wk Dr M l, ¬(j.1 = i0 ∧ j.2.1 = r0 ∧ j.2.2.2 = s0) → g j = 0) :
    ∑ j, g j = ∑ D : Dr, g (i0, (r0, (D, s0))) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
    (fun j : Sys8 Wk Dr M l => j.1 = i0 ∧ j.2.1 = r0 ∧ j.2.2.2 = s0)))]
  · apply Finset.sum_nbij' (fun j => j.2.2.1) (fun D => (i0, (r0, (D, s0))))
    · intro j _; simp
    · intro D _; simp
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨h1, h2, h3⟩ := hj
      rw [← h1, ← h2, ← h3]
    · intro D _; rfl
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨h1, h2, h3⟩ := hj
      rw [← h1, ← h2, ← h3]
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hg j hj

/-- A product vector on the full system with compressed oracle register. -/
def prodVec8 (w0 : Wk) (r0 : OutReg M l 1) (s0 : Tup M l × Fin (2 ^ 1))
    (f : Fin M → Option (Fin (2 ^ n)) → ℂ) : Sys8 Wk (DCmp M n) M l → ℂ :=
  fun i => if i.1 = w0 ∧ i.2.1 = r0 ∧ i.2.2.2 = s0 then ∏ a, f a (i.2.2.1 a) else 0

/-- The isometry `I ⊗ J^{⊗M}` from standard to compressed oracle registers, `J|y⟩ = S|y⟩`. -/
noncomputable def Jmat : Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  Matrix.of fun i j => prodVec8 j.1 j.2.1 j.2.2.2 (fun a => colJ (j.2.2.1 a)) i

lemma J_apply (v : Sys8 Wk (DStd M n) M l → ℂ) (i : Sys8 Wk (DCmp M n) M l) :
    (Jmat *ᵥ v) i =
      ∑ H : DStd M n, (∏ a, colJ (H a) (i.2.2.1 a)) * v (i.1, (i.2.1, (H, i.2.2.2))) := by
  simp only [mulVec, dotProduct, Jmat, Matrix.of_apply, prodVec8]
  rw [sum_key i.1 i.2.1 i.2.2.2]
  · simp
  · intro j hj
    rw [if_neg (fun h => hj ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩), zero_mul]

/-- Separating the oracle register from the rest of the system. -/
def eK {Dr : Type} : Sys8 Wk Dr M l ≃ (Wk × OutReg M l 1 × (Tup M l × Fin (2 ^ 1))) × Dr where
  toFun i := ((i.1, i.2.1, i.2.2.2), i.2.2.1)
  invFun x := (x.1.1, (x.1.2.1, (x.2, x.1.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_eK {Dr : Type} [Fintype Dr] (F : Sys8 Wk Dr M l → ℝ) :
    ∑ i, F i = ∑ key : Wk × OutReg M l 1 × (Tup M l × Fin (2 ^ 1)), ∑ D : Dr,
      F (key.1, (key.2.1, (D, key.2.2))) := by
  rw [← Equiv.sum_comp (eK (Wk := Wk) (M := M) (l := l) (Dr := Dr)).symm, Fintype.sum_prod_type]
  rfl

lemma J_iso (v : Sys8 Wk (DStd M n) M l → ℂ) :
    ∑ i, Complex.normSq ((Jmat *ᵥ v) i) = ∑ j, Complex.normSq (v j) := by
  rw [sum_eK, sum_eK]
  apply Finset.sum_congr rfl
  intro key _
  simp only [J_apply]
  exact Wgen_iso colJ colJ_orth (fun H => v (key.1, (key.2.1, (H, key.2.2))))

/-- An operator on the working register, tensored with the identity. -/
def Lw {Dr : Type} [DecidableEq Dr] (U : Matrix Wk Wk ℂ) :
    Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 then U i.1 j.1 else 0

lemma Lw_apply {Dr : Type} [Fintype Dr] [DecidableEq Dr] (U : Matrix Wk Wk ℂ)
    (v : Sys8 Wk Dr M l → ℂ) (i : Sys8 Wk Dr M l) :
    (Lw (M := M) (l := l) (Dr := Dr) U *ᵥ v) i = ∑ w1, U i.1 w1 * v (w1, i.2) := by
  simp only [mulVec, dotProduct, Lw, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w1 _
  rw [Finset.sum_eq_single i.2]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp

lemma Lw_J (U : Matrix Wk Wk ℂ) (v : Sys8 Wk (DStd M n) M l → ℂ) :
    Lw (M := M) (l := l) (Dr := DCmp M n) U *ᵥ (Jmat *ᵥ v) =
      Jmat *ᵥ (Lw (M := M) (l := l) (Dr := DStd M n) U *ᵥ v) := by
  funext i
  rw [Lw_apply, J_apply]
  simp only [J_apply, Lw_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro H _
  apply Finset.sum_congr rfl; intro w1 _
  ring

lemma perm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) (v : ι → ℂ) (i : ι) :
    (permMat σ *ᵥ v) i = v (σ.symm i) := by
  simp only [mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; rw [h, Equiv.symm_apply_apply]
  · simp

lemma outEquivSys_symm_apply {Dr : Type} (p : Port Wk (Tup M l) (Fin (2 ^ 1)))
    (i : Sys8 Wk Dr M l) :
    (outEquivSys p).symm i = (((writeEquiv p).symm (i.1, i.2.1)).1,
      (((writeEquiv p).symm (i.1, i.2.1)).2, (i.2.2.1, i.2.2.2))) := rfl

lemma out_J (p : Port Wk (Tup M l) (Fin (2 ^ 1))) (v : Sys8 Wk (DStd M n) M l → ℂ) :
    permMat (outEquivSys (Dr := DCmp M n) p) *ᵥ (Jmat *ᵥ v) =
      Jmat *ᵥ (permMat (outEquivSys (Dr := DStd M n) p) *ᵥ v) := by
  funext i
  rw [perm_apply, J_apply, J_apply]
  simp only [perm_apply, outEquivSys_symm_apply]

end sys

section upd
variable {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}

lemma sum_agree (x : α) (D : CDB α k) (F : CDB α k → ℂ) :
    ∑ D2 : CDB α k, (if (∀ b, b ≠ x → D b = D2 b) then F D2 else 0) =
      ∑ o : Option (Fin (2 ^ k)), F (Function.update D x o) := by
  rw [← Finset.sum_filter]
  have hli : ∀ D2 ∈ Finset.univ.filter (fun D2 : CDB α k => ∀ b, b ≠ x → D b = D2 b),
      Function.update D x (D2 x) = D2 := by
    intro D2 hD2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD2
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb]; exact hD2 b hb
  apply Finset.sum_nbij' (fun D2 => D2 x) (fun o => Function.update D x o)
  · intro D2 _; simp
  · intro o _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b hb
    rw [Function.update_of_ne hb]
  · exact hli
  · intro o _; simp
  · intro D2 hD2
    rw [hli D2 hD2]

lemma sum_agree_dec (x : α) (D : CDB α k) (F : CDB α k → ℂ)
    (dec : ∀ D2 : CDB α k, Decidable (∀ b, b ≠ x → D b = D2 b)) :
    ∑ D2 : CDB α k, @ite ℂ (∀ b, b ≠ x → D b = D2 b) (dec D2) (F D2) 0 =
      ∑ o : Option (Fin (2 ^ k)), F (Function.update D x o) := by
  rw [← sum_agree x D F]
  apply Finset.sum_congr rfl
  intro D2 _
  by_cases h : (∀ b, b ≠ x → D b = D2 b)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

lemma prod_update_eval (f : α → Option (Fin (2 ^ k)) → ℂ) (D : CDB α k) (x : α)
    (o : Option (Fin (2 ^ k))) :
    ∏ b, f b (Function.update D x o b) = f x o * ∏ b ∈ Finset.univ.erase x, f b (D b) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma prod_update_fun (f : α → Option (Fin (2 ^ k)) → ℂ) (D : CDB α k) (x : α)
    (g : Option (Fin (2 ^ k)) → ℂ) :
    ∏ b, (Function.update f x g) b (D b) = g (D x) * ∏ b ∈ Finset.univ.erase x, f b (D b) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

end upd

section qh
variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}

lemma SD8_inl (p : Port Wk (Fin M) (Fin (2 ^ n))) (w0 : Wk) (r0 : OutReg M l 1)
    (s0 : Tup M l × Fin (2 ^ 1)) (f : Fin M → Option (Fin (2 ^ n)) → ℂ)
    (t : Fin M × Fin (2 ^ n) × p.W) (ht : p.e w0 = Sum.inl t) :
    stdDecompPort (l := l) p *ᵥ prodVec8 w0 r0 s0 f =
      prodVec8 w0 r0 s0 (Function.update f t.1 (sdMat n *ᵥ f t.1)) := by
  funext i
  simp only [mulVec, dotProduct]
  rw [sum_key i.1 i.2.1 i.2.2.2]
  · simp only [stdDecompPort, prodVec8, Matrix.of_apply, and_self, if_true]
    by_cases hk : i.1 = w0 ∧ i.2.1 = r0 ∧ i.2.2.2 = s0
    · obtain ⟨h1, h2, h3⟩ := hk
      simp only [h1, h2, h3, and_self, if_true, ht]
      have e1 : ∀ D : DCmp M n, (if (∀ b, b ≠ t.1 → i.2.2.1 b = D b) then
          sdMat n (i.2.2.1 t.1) (D t.1) else 0) * ∏ a, f a (D a) =
          if (∀ b, b ≠ t.1 → i.2.2.1 b = D b) then
            sdMat n (i.2.2.1 t.1) (D t.1) * ∏ a, f a (D a) else 0 := by
        intro D; split_ifs <;> simp
      simp only [e1]
      refine (sum_agree_dec t.1 i.2.2.1
        (fun D => sdMat n (i.2.2.1 t.1) (D t.1) * ∏ a, f a (D a)) _).trans ?_
      rw [prod_update_fun]
      simp only [Function.update_self, prod_update_eval, mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      ring
    · have : ¬(i.1 = w0 ∧ i.2.1 = r0 ∧ i.2.2.2 = s0) := hk
      simp only [this, if_false, mul_zero, Finset.sum_const_zero]
  · intro j hj
    simp only [stdDecompPort, Matrix.of_apply]
    rw [if_neg (fun h => hj ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩), zero_mul]

lemma SD8_inr (p : Port Wk (Fin M) (Fin (2 ^ n))) (w0 : Wk) (r0 : OutReg M l 1)
    (s0 : Tup M l × Fin (2 ^ 1)) (f : Fin M → Option (Fin (2 ^ n)) → ℂ)
    (z : p.Z) (hz : p.e w0 = Sum.inr z) :
    stdDecompPort (l := l) p *ᵥ prodVec8 w0 r0 s0 f = prodVec8 w0 r0 s0 f := by
  funext i
  simp only [mulVec, dotProduct]
  rw [sum_key i.1 i.2.1 i.2.2.2]
  · simp only [stdDecompPort, prodVec8, Matrix.of_apply, and_self, if_true]
    by_cases hk : i.1 = w0 ∧ i.2.1 = r0 ∧ i.2.2.2 = s0
    · obtain ⟨h1, h2, h3⟩ := hk
      simp only [h1, h2, h3, and_self, if_true, hz, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    · have : ¬(i.1 = w0 ∧ i.2.1 = r0 ∧ i.2.2.2 = s0) := hk
      simp only [this, if_false, mul_zero, Finset.sum_const_zero]
  · intro j hj
    simp only [stdDecompPort, Matrix.of_apply]
    rw [if_neg (fun h => hj ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩), zero_mul]

lemma CP8_inl (p : Port Wk (Fin M) (Fin (2 ^ n))) (w0 : Wk) (r0 : OutReg M l 1)
    (s0 : Tup M l × Fin (2 ^ 1)) (f : Fin M → Option (Fin (2 ^ n)) → ℂ)
    (t : Fin M × Fin (2 ^ n) × p.W) (ht : p.e w0 = Sum.inl t) :
    cphoPrimePort (l := l) p *ᵥ prodVec8 w0 r0 s0 f =
      prodVec8 w0 r0 s0 (Function.update f t.1 (fun o => phaseV t.2.1 o * f t.1 o)) := by
  funext i
  rw [cphoPrimePort, Matrix.mulVec_diagonal]
  unfold prodVec8
  by_cases hk : i.1 = w0 ∧ i.2.1 = r0 ∧ i.2.2.2 = s0
  · obtain ⟨h1, h2, h3⟩ := hk
    rw [if_pos ⟨h1, h2, h3⟩, if_pos ⟨h1, h2, h3⟩, prod_update_fun,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ t.1)]
    simp only [h1, ht]
    rcases hD : i.2.2.1 t.1 with _ | v
    · simp only [phaseV]; ring
    · simp only [phaseV]; ring
  · rw [if_neg hk, if_neg hk, mul_zero]

lemma CP8_inr (p : Port Wk (Fin M) (Fin (2 ^ n))) (w0 : Wk) (r0 : OutReg M l 1)
    (s0 : Tup M l × Fin (2 ^ 1)) (f : Fin M → Option (Fin (2 ^ n)) → ℂ)
    (z : p.Z) (hz : p.e w0 = Sum.inr z) :
    cphoPrimePort (l := l) p *ᵥ prodVec8 w0 r0 s0 f = prodVec8 w0 r0 s0 f := by
  funext i
  rw [cphoPrimePort, Matrix.mulVec_diagonal]
  unfold prodVec8
  by_cases hk : i.1 = w0 ∧ i.2.1 = r0 ∧ i.2.2.2 = s0
  · obtain ⟨h1, h2, h3⟩ := hk
    rw [if_pos ⟨h1, h2, h3⟩]
    simp only [h1, hz, one_mul]
  · rw [if_neg hk, mul_zero]

lemma prodVec8_update_smul (w0 : Wk) (r0 : OutReg M l 1) (s0 : Tup M l × Fin (2 ^ 1))
    (F : Fin M → Option (Fin (2 ^ n)) → ℂ) (x : Fin M) (c : ℂ) :
    prodVec8 w0 r0 s0 (Function.update F x (c • F x)) = c • prodVec8 w0 r0 s0 F := by
  funext i
  simp only [prodVec8, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [prod_update_fun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp

/-- The diagonal entry of the standard `PhO` step. -/
noncomputable def dStd (p : Port Wk (Fin M) (Fin (2 ^ n))) (j : Sys8 Wk (DStd M n) M l) : ℂ :=
  match p.e j.1 with
  | Sum.inl t => sgn t.2.1 (j.2.2.1 t.1)
  | Sum.inr _ => 1

lemma col_qH (p : Port Wk (Fin M) (Fin (2 ^ n))) (j : Sys8 Wk (DStd M n) M l) :
    (AStep.qH (l := l) p).matCmp *ᵥ prodVec8 j.1 j.2.1 j.2.2.2 (fun a => colJ (j.2.2.1 a)) =
      dStd p j • prodVec8 j.1 j.2.1 j.2.2.2 (fun a => colJ (j.2.2.1 a)) := by
  show (stdDecompPort p * cphoPrimePort p * stdDecompPort p) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rcases ht : p.e j.1 with t | z
  · rw [SD8_inl p _ _ _ _ t ht, CP8_inl p _ _ _ _ t ht, SD8_inl p _ _ _ _ t ht]
    have hd : dStd p j = sgn t.2.1 (j.2.2.1 t.1) := by
      simp only [dStd, ht]
    rw [hd, ← prodVec8_update_smul j.1 j.2.1 j.2.2.2 (fun a => colJ (j.2.2.1 a)) t.1]
    congr 1
    funext b
    by_cases hb : b = t.1
    · subst hb
      simp only [Function.update_self]
      rw [S_colJ, phase_ket, S_smul_ket]
    · simp only [Function.update_of_ne hb]
  · rw [SD8_inr p _ _ _ _ z ht, CP8_inr p _ _ _ _ z ht, SD8_inr p _ _ _ _ z ht]
    have hd : dStd p j = 1 := by simp only [dStd, ht]
    rw [hd, one_smul]

lemma qH_J (p : Port Wk (Fin M) (Fin (2 ^ n))) (v : Sys8 Wk (DStd M n) M l → ℂ) :
    (AStep.qH (l := l) p).matCmp *ᵥ (Jmat *ᵥ v) = Jmat *ᵥ ((AStep.qH (l := l) p).matStd *ᵥ v) := by
  funext i
  have lhs : ((AStep.qH (l := l) p).matCmp *ᵥ (Jmat *ᵥ v)) i =
      ∑ j, v j * ((AStep.qH (l := l) p).matCmp *ᵥ
        prodVec8 j.1 j.2.1 j.2.2.2 (fun a => colJ (j.2.2.1 a))) i := by
    simp only [mulVec, dotProduct, Jmat, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro x _
    ring
  rw [lhs]
  simp only [col_qH, Pi.smul_apply, smul_eq_mul]
  have hstd : (AStep.qH (l := l) p).matStd = Matrix.diagonal (dStd (l := l) p) := by
    show Matrix.diagonal _ = _
    congr 1
    funext j
    rcases h : p.e j.1 with t | z
    · simp only [dStd, h]
    · simp only [dStd, h]
  rw [hstd]
  simp only [mulVec, dotProduct, Jmat, Matrix.of_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma step_J (s : AStep Wk M l n) (v : Sys8 Wk (DStd M n) M l → ℂ) :
    s.matCmp *ᵥ (Jmat *ᵥ v) = Jmat *ᵥ (s.matStd *ᵥ v) := by
  cases s with
  | unitary U hU => exact Lw_J U v
  | qH p => exact qH_J p v
  | out p => exact out_J p v

lemma foldl_J (L : List (AStep Wk M l n))
    (accC : Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ)
    (accS : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (hacc : ∀ v, accC *ᵥ (Jmat *ᵥ v) = Jmat *ᵥ (accS *ᵥ v)) :
    ∀ v, (L.foldl (fun acc s => s.matCmp * acc) accC) *ᵥ (Jmat *ᵥ v) =
      Jmat *ᵥ ((L.foldl (fun acc s => s.matStd * acc) accS) *ᵥ v) := by
  induction L generalizing accC accS with
  | nil => simpa using hacc
  | cons s L ih =>
    simp only [List.foldl_cons]
    apply ih
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hacc, step_J]

end qh

section primed
variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}

lemma sum_eK' {Dr : Type} [Fintype Dr] (F : Sys8 Wk Dr M l → ℂ) :
    ∑ i, F i = ∑ key : Wk × OutReg M l 1 × (Tup M l × Fin (2 ^ 1)), ∑ D : Dr,
      F (key.1, (key.2.1, (D, key.2.2))) := by
  rw [← Equiv.sum_comp (eK (Wk := Wk) (M := M) (l := l) (Dr := Dr)).symm, Fintype.sum_prod_type]
  rfl

lemma sum_allsome (G : DStd M n → ℂ) :
    ∑ Dc : DCmp M n, (if (∀ a, Dc a ≠ none) then G (fun a => dval (Dc a)) else 0) =
      ∑ H : DStd M n, G H := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun Dc => fun a => dval (Dc a)) (fun H => fun a => some (H a))
  · intro Dc _; simp
  · intro H _; simp
  · intro Dc hDc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hDc
    funext a
    rcases h : Dc a with _ | v
    · exact absurd h (hDc a)
    · simp [dval, h]
  · intro H _; funext a; simp [dval]
  · intro Dc _; rfl

lemma sum_allsome_dec (G : DStd M n → ℂ) (dec : ∀ Dc : DCmp M n, Decidable (∀ a, Dc a ≠ none)) :
    ∑ Dc : DCmp M n, @ite ℂ (∀ a, Dc a ≠ none) (dec Dc) (G (fun a => dval (Dc a))) 0 =
      ∑ H : DStd M n, G H := by
  rw [← sum_allsome G]
  apply Finset.sum_congr rfl
  intro Dc _
  by_cases h : ∀ a, Dc a ≠ none
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- The embedding of standard oracle states into compressed ones (databases without `⊥`). -/
noncomputable def Ev (w : Sys8 Wk (DStd M n) M l → ℂ) : Sys8 Wk (DCmp M n) M l → ℂ :=
  fun i => if (∀ a, i.2.2.1 a ≠ none) then w (i.1, (i.2.1, (fun a => dval (i.2.2.1 a), i.2.2.2)))
    else 0

lemma DA_J (v : Sys8 Wk (DStd M n) M l → ℂ) :
    decompressAll (Wk := Wk) (M := M) (n := n) (l := l) *ᵥ (Jmat *ᵥ v) = Ev v := by
  funext i
  simp only [mulVec, dotProduct]
  rw [sum_key i.1 i.2.1 i.2.2.2]
  · simp only [decompressAll, Matrix.of_apply, and_self, if_true]
    have h1 : ∀ D' : DCmp M n, (∏ a, sdMat n (i.2.2.1 a) (D' a)) *
        ∑ j : Sys8 Wk (DStd M n) M l, Jmat (i.1, (i.2.1, (D', i.2.2.2))) j * v j =
        ∑ H : DStd M n, (∏ a, (sdMat n (i.2.2.1 a) (D' a) * colJ (H a) (D' a))) *
          v (i.1, (i.2.1, (H, i.2.2.2))) := by
      intro D'
      have := J_apply v (i.1, (i.2.1, (D', i.2.2.2)))
      simp only [mulVec, dotProduct] at this
      rw [this, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro H _
      rw [Finset.prod_mul_distrib]; ring
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ H : DStd M n, ∑ D' : DCmp M n, (∏ a, (sdMat n (i.2.2.1 a) (D' a) *
        colJ (H a) (D' a))) * v (i.1, (i.2.1, (H, i.2.2.2))) =
        (if ∀ a, i.2.2.1 a = some (H a) then 1 else 0) * v (i.1, (i.2.1, (H, i.2.2.2))) := by
      intro H
      rw [← Finset.sum_mul]
      congr 1
      rw [← Fintype.prod_sum (fun a (o : Option (Fin (2 ^ n))) => sdMat n (i.2.2.1 a) o * colJ (H a) o)]
      simp only [colJ, sdMat_sq]
      rw [Finset.prod_boole]
      simp
    simp only [h2]
    unfold Ev
    by_cases hall : ∀ a, i.2.2.1 a ≠ none
    · rw [if_pos hall]
      rw [Finset.sum_eq_single (fun a => dval (i.2.2.1 a))]
      · rw [if_pos]
        · ring
        · intro a
          rcases h : i.2.2.1 a with _ | y
          · exact absurd h (hall a)
          · simp [dval, h]
      · intro H _ hH
        rw [if_neg, zero_mul]
        intro h
        apply hH
        funext a
        rw [h a]; rfl
      · simp
    · rw [if_neg hall]
      apply Finset.sum_eq_zero
      intro H _
      rw [if_neg, zero_mul]
      intro h
      apply hall
      intro a
      rw [h a]
      simp
  · intro j hj
    simp only [decompressAll, Matrix.of_apply]
    rw [if_neg (fun h => hj ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩), zero_mul]

lemma toStd_some (D : DCmp M n) (h : ∀ a, D a ≠ none) :
    toStd D = some (fun a => dval (D a)) := by
  unfold toStd; rw [if_pos h]

lemma toStd_none (D : DCmp M n) (h : ¬ ∀ a, D a ≠ none) : toStd D = none := by
  unfold toStd; rw [if_neg h]

lemma liftCmp_Ev (P : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (w : Sys8 Wk (DStd M n) M l → ℂ) :
    liftCmp P *ᵥ Ev w = Ev (P *ᵥ w) := by
  funext i
  simp only [mulVec, dotProduct]
  by_cases hall : ∀ a, i.2.2.1 a ≠ none
  · have h1 : ∀ j : Sys8 Wk (DCmp M n) M l, liftCmp P i j * Ev w j =
        if (∀ a, j.2.2.1 a ≠ none) then
          P (i.1, (i.2.1, (fun a => dval (i.2.2.1 a), i.2.2.2)))
            (j.1, (j.2.1, (fun a => dval (j.2.2.1 a), j.2.2.2))) *
          w (j.1, (j.2.1, (fun a => dval (j.2.2.1 a), j.2.2.2))) else 0 := by
      intro j
      by_cases hj : ∀ a, j.2.2.1 a ≠ none
      · rw [if_pos hj]
        simp only [liftCmp, Matrix.of_apply, toStd_some _ hall, toStd_some _ hj, Ev, if_pos hj]
      · rw [if_neg hj]
        simp only [Ev, if_neg hj, mul_zero]
    simp only [h1]
    rw [sum_eK']
    unfold Ev
    rw [if_pos hall]
    calc ∑ key : Wk × OutReg M l 1 × (Tup M l × Fin (2 ^ 1)), ∑ Dc : DCmp M n,
          (if (∀ a, Dc a ≠ none) then
            P (i.1, (i.2.1, (fun a => dval (i.2.2.1 a), i.2.2.2)))
              (key.1, (key.2.1, (fun a => dval (Dc a), key.2.2))) *
            w (key.1, (key.2.1, (fun a => dval (Dc a), key.2.2))) else 0)
        = ∑ key : Wk × OutReg M l 1 × (Tup M l × Fin (2 ^ 1)), ∑ H : DStd M n,
            P (i.1, (i.2.1, (fun a => dval (i.2.2.1 a), i.2.2.2))) (key.1, (key.2.1, (H, key.2.2))) *
            w (key.1, (key.2.1, (H, key.2.2))) :=
          Finset.sum_congr rfl (fun key _ => sum_allsome_dec (fun H =>
            P (i.1, (i.2.1, (fun a => dval (i.2.2.1 a), i.2.2.2))) (key.1, (key.2.1, (H, key.2.2))) *
            w (key.1, (key.2.1, (H, key.2.2)))) _)
      _ = ∑ j, P (i.1, (i.2.1, (fun a => dval (i.2.2.1 a), i.2.2.2))) j * w j :=
          (sum_eK' (fun j => P (i.1, (i.2.1, (fun a => dval (i.2.2.1 a), i.2.2.2))) j * w j)).symm
  · have h1 : ∀ j : Sys8 Wk (DCmp M n) M l, liftCmp P i j = 0 := by
      intro j
      simp only [liftCmp, Matrix.of_apply, toStd_none _ hall]
    simp only [h1, zero_mul, Finset.sum_const_zero]
    unfold Ev
    rw [if_neg hall]

lemma DAH_Ev (w : Sys8 Wk (DStd M n) M l → ℂ) :
    (decompressAll (Wk := Wk) (M := M) (n := n) (l := l))ᴴ *ᵥ Ev w = Jmat *ᵥ w := by
  funext i
  rw [J_apply]
  simp only [mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [sum_key i.1 i.2.1 i.2.2.2]
  · simp only [decompressAll, Matrix.of_apply, and_self, if_true, star_prod, sdMat_star]
    have h1 : ∀ Dc : DCmp M n, (∏ a, sdMat n (Dc a) (i.2.2.1 a)) *
        Ev w (i.1, (i.2.1, (Dc, i.2.2.2))) =
        if (∀ a, Dc a ≠ none) then
          (fun H : DStd M n => (∏ a, colJ (H a) (i.2.2.1 a)) * w (i.1, (i.2.1, (H, i.2.2.2))))
            (fun a => dval (Dc a)) else 0 := by
      intro Dc
      unfold Ev
      by_cases hDc : ∀ a, Dc a ≠ none
      · simp only [if_pos hDc]
        congr 1
        apply Finset.prod_congr rfl
        intro a _
        rw [colJ, sdMat_symm]
        congr 1
        rcases h : Dc a with _ | y
        · exact absurd h (hDc a)
        · simp [dval]
      · simp only [if_neg hDc, mul_zero]
    simp only [h1]
    exact sum_allsome_dec (fun H : DStd M n =>
      (∏ a, colJ (H a) (i.2.2.1 a)) * w (i.1, (i.2.1, (H, i.2.2.2)))) _
  · intro j hj
    simp only [decompressAll, Matrix.of_apply]
    rw [if_neg (fun h => hj ⟨h.1, h.2.1, h.2.2⟩), star_zero, zero_mul]

lemma primed_J (P : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (v : Sys8 Wk (DStd M n) M l → ℂ) :
    primed P *ᵥ (Jmat *ᵥ v) = Jmat *ᵥ (P *ᵥ v) := by
  unfold primed
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, DA_J, liftCmp_Ev, DAH_Ev]

end primed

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

variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}

/-- Two branches are related when their labels agree and the compressed operator is the
standard one transported by `J`. -/
def BrRel (bC : Branch (Sys8 Wk (DCmp M n) M l)) (bS : Branch (Sys8 Wk (DStd M n) M l)) : Prop :=
  bC.lbl = bS.lbl ∧ ∀ v, bC.op *ᵥ (Jmat *ᵥ v) = Jmat *ᵥ (bS.op *ᵥ v)

lemma exptGo_transport (R : List Outcome) :
    ∀ (stagesC : List (List (Branch (Sys8 Wk (DCmp M n) M l))))
      (stagesS : List (List (Branch (Sys8 Wk (DStd M n) M l)))),
      List.Forall₂ (List.Forall₂ BrRel) stagesC stagesS →
      ∀ (v : Sys8 Wk (DStd M n) M l → ℂ) (labs : List Outcome),
        exptGo R stagesC (proj (Jmat *ᵥ v)) labs = exptGo R stagesS (proj v) labs := by
  intro stagesC stagesS h
  induction h with
  | nil =>
    intro v labs
    simp only [exptGo]
    split_ifs
    · rw [trace_proj_re, trace_proj_re, J_iso]
    · rfl
  | @cons stC stS restC restS hst hrest ih =>
    intro v labs
    simp only [exptGo]
    induction hst with
    | nil => rfl
    | @cons bC bS LC LS hb hL ihL =>
      simp only [List.map_cons, List.sum_cons]
      rw [ihL]
      congr 1
      rw [proj_conj, proj_conj, hb.2, hb.1, ih]

lemma meas_rel (PC : Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ)
    (PS : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (h : ∀ v, PC *ᵥ (Jmat *ᵥ v) = Jmat *ᵥ (PS *ᵥ v)) (yes no : Outcome) :
    List.Forall₂ BrRel (meas PC yes no) (meas PS yes no) := by
  unfold meas
  refine List.Forall₂.cons ⟨rfl, h⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
  intro v
  simp only
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, h,
    Matrix.mulVec_sub]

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

lemma Jvq (A' : AdvAlg Q M l n) (q : Q) (i : Sys8 (Q × A'.A) (DCmp M n) M l) :
    (Jmat *ᵥ vq A' q) i = if (i.1.1 = q ∧ goodS A' i ∧ ∀ a, i.2.2.1 a = none) then
      (((Real.sqrt ((2 : ℝ) ^ n)) : ℝ) : ℂ) ^ M else 0 := by
  classical
  rw [J_apply]
  have hv : ∀ H : DStd M n, vq A' q (i.1, (i.2.1, (H, i.2.2.2))) =
      if (i.1.1 = q ∧ goodS A' i) then 1 else 0 := by
    intro H
    simp only [vq, goodS]
    try (split_ifs <;> first | rfl | (exfalso; tauto))
  simp only [hv]
  by_cases hc : i.1.1 = q ∧ goodS A' i
  · simp only [if_pos hc, mul_one]
    rw [← Fintype.prod_sum (fun a y => colJ y (i.2.2.1 a))]
    simp only [sum_colJ]
    by_cases hn : ∀ a, i.2.2.1 a = none
    · rw [if_pos ⟨hc.1, hc.2, hn⟩]
      simp [hn]
    · rw [if_neg (fun h => hn h.2.2)]
      push_neg at hn
      obtain ⟨a, ha⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [if_neg ha])
  · simp only [if_neg hc, mul_zero, Finset.sum_const_zero]
    rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩)]

lemma rhoCmp_decomp (A' : AdvAlg Q M l n) :
    rhoCmp A' = ∑ q, cR Q M n • proj (Jmat *ᵥ vq A' q) := by
  classical
  have hs : (((Real.sqrt ((2 : ℝ) ^ n)) : ℝ) : ℂ) ^ M * star ((((Real.sqrt ((2 : ℝ) ^ n)) : ℝ) : ℂ) ^ M)
      = (Fintype.card (DStd M n) : ℂ) := by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    simp [DStd, SDB]
  ext i j
  simp only [rhoCmp, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, proj, Jvq]
  by_cases hij : i.1.1 = j.1.1 ∧ (goodS A' i ∧ ∀ a, i.2.2.1 a = none) ∧
      (goodS A' j ∧ ∀ a, j.2.2.1 a = none)
  · obtain ⟨h1, ⟨hi, hi'⟩, ⟨hj, hj'⟩⟩ := hij
    rw [if_pos ⟨h1, hi.1, hj.1, hi.2.1, hj.2.1, hi', hj', hi.2.2.1, hj.2.2.1, hi.2.2.2, hj.2.2.2⟩]
    rw [Finset.sum_eq_single i.1.1]
    · rw [if_pos ⟨rfl, hi, hi'⟩, if_pos ⟨h1.symm, hj, hj'⟩, hs, Complex.real_smul]
      unfold cR
      have hD : (0 : ℝ) < Fintype.card (DStd M n) := by exact_mod_cast Fintype.card_pos
      push_cast
      field_simp
    · intro q _ hq
      rw [if_neg (fun h => hq h.1.symm), zero_mul, smul_zero]
    · simp
  · rw [if_neg]
    · symm
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq1 : i.1.1 = q ∧ goodS A' i ∧ ∀ a, i.2.2.1 a = none
      · by_cases hq2 : j.1.1 = q ∧ goodS A' j ∧ ∀ a, j.2.2.1 a = none
        · exfalso
          exact hij ⟨hq1.1.trans hq2.1.symm, ⟨hq1.2.1, hq1.2.2⟩, ⟨hq2.2.1, hq2.2.2⟩⟩
        · rw [if_neg hq2, star_zero, mul_zero, smul_zero]
      · rw [if_neg hq1, zero_mul, smul_zero]
    · rintro ⟨h1, hi1, hj1, hi2, hj2, hi3, hj3, hi4, hj4, hi5, hj5⟩
      exact hij ⟨h1, ⟨⟨hi1, hi2, hi4, hi5⟩, hi3⟩, ⟨⟨hj1, hj2, hj4, hj5⟩, hj3⟩⟩

end rho

end N86

open N86

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (Ppred : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    (K : ℕ) (R : List Outcome) :
    exptStandard A' Ppred K R = exptCompressed A' Ppred K R := by
  unfold exptStandard exptCompressed exptProb
  rw [rhoStd_decomp, rhoCmp_decomp, exptGo_lin, exptGo_lin]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  symm
  apply exptGo_transport
  refine List.Forall₂.cons (meas_rel _ _ (primed_J Ppred) _ _)
    (List.Forall₂.cons (meas_rel _ _ (primed_J (piAcc K)) _ _)
      (List.Forall₂.cons (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        (List.Forall₂.cons (meas_rel _ _ (primed_J (piAcc K)) _ _) List.Forall₂.nil)))
  intro v
  exact foldl_J A'.steps 1 1 (by simp) v
