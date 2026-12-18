-- Prove2me | solution 1 for NestedCollisionTS.proposition_5_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:02:44.351567+00:00
-- url     : https://prove2.me/submissions/07e66409-dd71-46eb-8ae1-c2c4084e92ae

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Matrix

namespace NestedCollisionTS

section Sgn

private lemma sgn_zero_left {n : ℕ} (y : Fin (2 ^ n)) : sgn (0 : Fin (2 ^ n)) y = 1 := by
  unfold sgn bdot
  simp

private lemma cnt_split {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j := by
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]

private lemma sum_sgn {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) : ∑ y : Fin (2 ^ n), sgn u y = 0 := by
  obtain ⟨j, hj, -⟩ := Nat.exists_most_significant_bit (show u.val ≠ 0 from fun h => hu (Fin.ext h))
  have hjn : j < n := by
    by_contra hc
    push Not at hc
    have : u.val < 2 ^ j := lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by norm_num) hc)
    rw [Nat.testBit_eq_false_of_lt this] at hj
    exact absurd hj (by simp)
  set i : Fin n := ⟨j, hjn⟩
  have hlt : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hjn
  let fl : Fin (2 ^ n) → Fin (2 ^ n) := fun y => ⟨y.val ^^^ 2 ^ j, Nat.xor_lt_two_pow y.isLt hlt⟩
  have hinv : Function.Involutive fl := by
    intro y; apply Fin.ext; simp [fl, Nat.xor_assoc]
  have hflip : ∀ y, sgn u (fl y) = - sgn u y := by
    intro y
    unfold sgn bdot
    rw [← neg_one_pow_eq_pow_mod_two, ← neg_one_pow_eq_pow_mod_two]
    set c : Fin n → Fin (2 ^ n) → ℕ := fun k z => if (u.val.testBit k.val && z.val.testBit k.val) then 1 else 0
    have h1 := cnt_split i (fun k => c k (fl y))
    have h2 := cnt_split i (fun k => c k y)
    have hrest : ∑ k ∈ Finset.univ.erase i, c k (fl y) = ∑ k ∈ Finset.univ.erase i, c k y := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hki : k.val ≠ j := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      simp only [c, fl, Nat.testBit_xor, Nat.testBit_two_pow, Bool.xor_false]
      simp [Ne.symm hki]
    have hi : c i (fl y) + c i y = 1 := by
      simp only [c, fl, Nat.testBit_xor, Nat.testBit_two_pow]
      simp only [i, hj, decide_true, Bool.true_and]
      cases y.val.testBit j <;> simp
    show (-1 : ℂ) ^ (∑ k, c k (fl y)) = -(-1 : ℂ) ^ (∑ k, c k y)
    rw [h1, h2, hrest]
    have : c i (fl y) = 1 - c i y := by omega
    have hc01 : c i y = 0 ∨ c i y = 1 := by simp only [c]; split_ifs <;> simp
    rcases hc01 with h0 | h0
    · rw [this, h0]; simp [pow_add]
    · rw [this, h0]; simp [pow_add]
  have hsum : ∑ y, sgn u (fl y) = ∑ y, sgn u y :=
    Fintype.sum_bijective fl hinv.bijective _ _ (fun _ => rfl)
  simp only [hflip, Finset.sum_neg_distrib] at hsum
  have : (2 : ℂ) * ∑ y, sgn u y = 0 := by linear_combination -hsum
  simpa using this

private lemma sgn_sq' {n : ℕ} (u y : Fin (2 ^ n)) : sgn u y * sgn u y = 1 := by
  unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; simp

private lemma norm_sgn {n : ℕ} (u y : Fin (2 ^ n)) : ‖sgn u y‖ = 1 := by
  unfold sgn; simp

end Sgn

section Unit

private lemma invSqrtPow_sq (k : ℕ) : invSqrtPow k * invSqrtPow k = (((2 : ℝ) ^ k)⁻¹ : ℝ) := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

private lemma invSqrtPow_star (k : ℕ) : star (invSqrtPow k) = invSqrtPow k := by
  unfold invSqrtPow; simp [Complex.conj_ofReal]

private lemma sdMat_herm (k : ℕ) : (sdMat k)ᴴ = sdMat k := by
  ext o o'
  rcases o with _ | z <;> rcases o' with _ | w <;>
    simp [sdMat, conjTranspose_apply, invSqrtPow_star, Complex.conj_ofReal, eq_comm]

private lemma sdMat_sq (k : ℕ) : sdMat k * sdMat k = 1 := by
  have hN : ((Fintype.card (Fin (2 ^ k)) : ℝ)) = (2 : ℝ) ^ k := by simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hs := invSqrtPow_sq k
  ext o o'
  rcases o with _ | z <;> rcases o' with _ | w
  · simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, one_apply_eq]
    rw [mul_zero, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  · rw [one_apply_ne (by simp)]
    simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, zero_mul, zero_add]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [mul_comm (((2 : ℝ) ^ k : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, mul_one, sub_self]
  · rw [one_apply_ne (by simp)]
    simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, mul_zero, zero_add]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul, sub_self]
  · simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply]
    rw [hs]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    by_cases hzw : z = w
    · subst hzw; simp only [if_true, one_apply_eq]
      push_cast
      field_simp
      ring
    · rw [if_neg hzw, one_apply_ne (fun h => hzw (Option.some_injective _ h))]
      push_cast
      field_simp
      ring

private lemma sum_update {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (d : α → β) (x : α) [inst : ∀ d' : α → β, Decidable (∀ b, b ≠ x → d b = d' b)] (g : (α → β) → ℂ) :
    ∑ d' : α → β, (if ∀ b, b ≠ x → d b = d' b then g d' else 0) = ∑ o : β, g (Function.update d x o) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d' => d' x) (fun o => Function.update d x o) ?_ ?_ ?_ ?_ ?_
  · intro d' _; exact Finset.mem_univ _
  · intro o _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b hb; rw [Function.update_of_ne hb]
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq] at hd'
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb, hd' b hb]
  · intro o _; simp
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    congr 1
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb, hd' b hb]


private lemma lift_unitary {Wk T : Type} [Fintype Wk] [DecidableEq Wk] [Fintype T] [DecidableEq T]
    (U : Matrix Wk Wk ℂ) (hU : Uᴴ * U = 1) :
    (Matrix.of fun (i j : Wk × T) => if i.2 = j.2 then U i.1 j.1 else 0)ᴴ *
      (Matrix.of fun (i j : Wk × T) => if i.2 = j.2 then U i.1 j.1 else 0) = 1 := by
  ext ⟨w, r⟩ ⟨w', r'⟩
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, Matrix.of_apply]
  have h := congrFun (congrFun hU w) w'
  rw [mul_apply] at h
  simp only [conjTranspose_apply] at h
  by_cases hr : r = r'
  · subst hr
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp only [if_true]
      rw [h, one_apply, one_apply]
      by_cases hw : w = w' <;> simp [hw]
    · intro r2 _ hr2; simp [hr2]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [one_apply_ne (fun h' => hr (Prod.ext_iff.mp h').2)]
    refine Finset.sum_eq_zero (fun w2 _ => Finset.sum_eq_zero (fun r2 _ => ?_))
    by_cases h1 : r2 = r
    · subst h1; simp [Ne.symm hr, hr]
    · simp [h1]

end Unit

section CPhO

private noncomputable def phiU {n : ℕ} (u : Fin (2 ^ n)) : Option (Fin (2 ^ n)) → ℂ := fun o =>
  match o with
  | none => 1
  | some v => sgn u v

private noncomputable def Cu {n : ℕ} (u : Fin (2 ^ n)) : Matrix (Option (Fin (2 ^ n))) (Option (Fin (2 ^ n))) ℂ :=
  sdMat n * diagonal (phiU u) * sdMat n

private lemma Cu_apply {n : ℕ} (u : Fin (2 ^ n)) (a c : Option (Fin (2 ^ n))) :
    Cu u a c = ∑ o, sdMat n a o * phiU u o * sdMat n o c := by
  unfold Cu
  simp only [mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma Cu_zero {n : ℕ} : Cu (0 : Fin (2 ^ n)) = 1 := by
  unfold Cu
  have : phiU (0 : Fin (2 ^ n)) = fun _ => 1 := by
    funext o; rcases o with _ | v
    · rfl
    · exact sgn_zero_left v
  rw [this, diagonal_one, Matrix.mul_one, sdMat_sq]

private lemma Cu_some_none {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 : Fin (2 ^ n)) :
    Cu u (some y0) none = sgn u y0 * invSqrtPow n := by
  rw [Cu_apply, Fintype.sum_option]
  simp only [sdMat, Matrix.of_apply, phiU, mul_one, zero_mul, mul_zero, zero_add]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sgn u hu]
  ring

private lemma Cu_some_some {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 y : Fin (2 ^ n)) (hy : y ≠ y0) :
    Cu u (some y0) (some y) = (((2 : ℝ) ^ n)⁻¹ : ℝ) * (1 - sgn u y0 - sgn u y) := by
  rw [Cu_apply, Fintype.sum_option]
  simp only [sdMat, Matrix.of_apply, phiU, mul_one]
  rw [invSqrtPow_sq]
  have hs := sum_sgn u hu
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [if_neg (Ne.symm hy)]
  have e1 : ∑ x : Fin (2 ^ n), (((2 : ℝ) ^ n)⁻¹ : ℝ) * sgn u x * (((2 : ℝ) ^ n)⁻¹ : ℝ) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hs]; ring
  rw [e1]
  ring

private lemma norm_Cu_some_some {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 y : Fin (2 ^ n)) (hy : y ≠ y0) :
    ‖Cu u (some y0) (some y)‖ ≤ 3 / (2 : ℝ) ^ n := by
  rw [Cu_some_some u hu y0 y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖(1 : ℂ) - sgn u y0 - sgn u y‖ ≤ 3 := by
    calc ‖(1 : ℂ) - sgn u y0 - sgn u y‖ ≤ ‖(1 : ℂ) - sgn u y0‖ + ‖sgn u y‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖sgn u y0‖) + ‖sgn u y‖ := by gcongr; exact norm_sub_le _ _
      _ = 3 := by rw [norm_sgn, norm_sgn, norm_one]; norm_num
  rw [div_eq_inv_mul]
  gcongr

private lemma norm_Cu_some_none {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 : Fin (2 ^ n)) :
    ‖Cu u (some y0) none‖ = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  rw [Cu_some_none u hu, norm_mul, norm_sgn, one_mul]
  unfold invSqrtPow
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

variable {M n0 : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

private def Ctl {A D : Type} [DecidableEq A] (G : A → Matrix D D ℂ) : Matrix (A × D) (A × D) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then G i.1 i.2 j.2 else 0

private lemma Ctl_mul {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] (G H : A → Matrix D D ℂ) :
    Ctl G * Ctl H = Ctl (fun a => G a * H a) := by
  ext i j
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i.1]
  · simp only [Ctl, Matrix.of_apply, if_true]
    by_cases h : i.1 = j.1
    · simp only [h, if_true, mul_apply]
    · simp only [h, if_false, mul_zero, Finset.sum_const_zero]
  · intro a ha
    refine Finset.sum_eq_zero (fun d _ => ?_)
    simp only [Ctl, Matrix.of_apply]
    rw [if_neg (fun h => ha h.symm), zero_mul]

private noncomputable def sdAt {M n : ℕ} (x : Fin M) : Matrix (CDB (Fin M) n) (CDB (Fin M) n) ℂ :=
  fun d d' => if ∀ b, b ≠ x → d b = d' b then sdMat n (d x) (d' x) else 0

private lemma stdDecomp_eq :
    stdDecomp (X := Fin M) (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)) =
      Ctl (fun A => sdAt A.1) := by
  ext i j
  simp only [stdDecomp, Ctl, Matrix.of_apply, sdAt]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    split_ifs <;> rfl
  · simp only [h, if_false]

private lemma cphoPrime_eq :
    cphoPrime (X := Fin M) (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)) =
      Ctl (fun A => diagonal (fun D : CDB (Fin M) n0 => phiU A.2.1 (D A.1))) := by
  ext i j
  simp only [cphoPrime, Ctl, Matrix.of_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [if_true]
    rcases i.2 i.1.1 with _ | v <;> rfl
  · rw [if_neg h]
    by_cases h1 : i.1 = j.1
    · rw [if_pos h1, if_neg (fun h2 => h (Prod.ext h1 h2))]
    · rw [if_neg h1]

private lemma core_mat (x : Fin M) (u : Fin (2 ^ n0)) :
    sdAt (n := n0) x * diagonal (fun D : CDB (Fin M) n0 => phiU u (D x)) * sdAt x =
      Matrix.of fun d d'' => if ∀ b, b ≠ x → d b = d'' b then Cu u (d x) (d'' x) else 0 := by
  ext d d''
  rw [mul_apply, Matrix.of_apply]
  simp only [Matrix.mul_diagonal, sdAt, ite_mul, zero_mul]
  refine Eq.trans (sum_update d x (fun d' => sdMat n0 (d x) (d' x) * phiU u (d' x) *
    (if ∀ b, b ≠ x → d' b = d'' b then sdMat n0 (d' x) (d'' x) else 0))) ?_
  simp only [Function.update_self]
  have hcond : ∀ o : Option (Fin (2 ^ n0)), (∀ b, b ≠ x → Function.update d x o b = d'' b) ↔
      (∀ b, b ≠ x → d b = d'' b) := by
    intro o
    constructor
    · intro h b hb; rw [← h b hb, Function.update_of_ne hb]
    · intro h b hb; rw [Function.update_of_ne hb, h b hb]
  simp only [hcond]
  by_cases h : ∀ b, b ≠ x → d b = d'' b
  · have h' : (∀ b, b ≠ x → d b = d'' b) = True := propext ⟨fun _ => trivial, fun _ => h⟩
    simp only [h', if_true]
    rw [Cu_apply]
  · have h' : (∀ b, b ≠ x → d b = d'' b) = False := propext ⟨fun h2 => h h2, fun h2 => h2.elim⟩
    simp only [h', if_false, mul_zero, Finset.sum_const_zero]

private lemma cPhO_apply (i j : AReg (Fin M) W R n0 × CDB (Fin M) n0) :
    cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)) i j =
      if i.1 = j.1 then (if ∀ b, b ≠ i.1.1 → i.2 b = j.2 b then Cu i.1.2.1 (i.2 i.1.1) (j.2 i.1.1) else 0)
      else 0 := by
  unfold cPhO
  rw [stdDecomp_eq, cphoPrime_eq, Ctl_mul, Ctl_mul]
  simp only [Ctl, Matrix.of_apply]
  by_cases h : i.1 = j.1
  · rw [if_pos h, if_pos h, core_mat, Matrix.of_apply]
  · rw [if_neg h, if_neg h]

private lemma cPhO_mulVec (ξ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) :
    (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M))).mulVec ξ i =
      ∑ o, Cu i.1.2.1 (i.2 i.1.1) o * ξ (i.1, Function.update i.2 i.1.1 o) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_eq_single i.1]
  · simp only [cPhO_apply, if_true, ite_mul, zero_mul]
    refine Eq.trans (sum_update i.2 i.1.1 (fun d' => Cu i.1.2.1 (i.2 i.1.1) (d' i.1.1) * ξ (i.1, d'))) ?_
    simp only [Function.update_self]
  · intro a ha
    refine Finset.sum_eq_zero (fun d _ => ?_)
    rw [cPhO_apply, if_neg (fun h => ha h.symm), zero_mul]

end CPhO

section Main

variable {M N n0 : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
variable (Lbl : Fin M → Fin N) (ystar : Fin N)

open Classical in
private noncomputable def pcd (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) : ℂ :=
  if HasLblCollision Lbl ystar i.2 then 1 else 0

private lemma output_eq (v : ℕ) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ)
    (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) :
    ((pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * (1 - pColl Lbl ystar)).mulVec φ) i =
      ((if lblCount Lbl ystar i.2 = v then (1 : ℂ) else 0) * pcd Lbl ystar i) *
        ∑ o, Cu i.1.2.1 (i.2 i.1.1) o *
          ((1 - pcd Lbl ystar (i.1, Function.update i.2 i.1.1 o)) * φ (i.1, Function.update i.2 i.1.1 o)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  unfold pV
  rw [← Matrix.mulVec_mulVec]
  unfold piV pColl
  simp only [mulVec_diagonal]
  rw [cPhO_mulVec]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_diagonal, Pi.sub_apply, pcd]
  rw [mul_assoc]
  congr 2
  refine Finset.sum_congr rfl (fun o _ => ?_)
  ring

def Sg (v : ℕ) (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) : Prop :=
  Lbl i.1.1 = ystar ∧ i.1.2.1 ≠ 0 ∧ lblCount Lbl ystar i.2 = v ∧
    ∃ a, a ≠ i.1.1 ∧ i.2 a = i.2 i.1.1 ∧ i.2 i.1.1 ≠ none ∧ Lbl a = ystar

open Classical in
private noncomputable def aV (v : ℕ) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ)
    (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) : ℝ :=
  if Sg Lbl ystar v i then (Real.sqrt ((2 : ℝ) ^ n0))⁻¹ * ‖φ (i.1, Function.update i.2 i.1.1 none)‖ else 0

open Classical in
private noncomputable def bV (v : ℕ) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ)
    (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) : ℝ :=
  if Sg Lbl ystar v i then (3 / (2 : ℝ) ^ n0) * ∑ y : Fin (2 ^ n0), ‖φ (i.1, Function.update i.2 i.1.1 (some y))‖
  else 0

private lemma norm_ind_le (c : Prop) [Decidable c] : ‖(if c then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

private lemma norm_one_sub_pcd_le (j : AReg (Fin M) W R n0 × CDB (Fin M) n0) : ‖1 - pcd Lbl ystar j‖ ≤ 1 := by
  unfold pcd; split_ifs <;> simp

private lemma pcd_eq_one (j : AReg (Fin M) W R n0 × CDB (Fin M) n0) (h : HasLblCollision Lbl ystar j.2) :
    pcd Lbl ystar j = 1 := by
  unfold pcd; rw [if_pos h]

private lemma pointwise (v : ℕ) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ)
    (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) :
    ‖((pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * (1 - pColl Lbl ystar)).mulVec φ) i‖ ≤
      aV Lbl ystar v φ i + bV Lbl ystar v φ i := by
  rw [output_eq]
  rcases i with ⟨⟨x, u, w, r⟩, D⟩
  dsimp only
  by_cases hS : Sg Lbl ystar v ((x, u, w, r), D)
  · have hS' := hS
    dsimp only [Sg] at hS'
    obtain ⟨hlx, hu, hcnt, a, hax, hDa, hDx, hla⟩ := hS'
    obtain ⟨y0, hy0⟩ := Option.ne_none_iff_exists'.mp hDx
    have hcollD : HasLblCollision Lbl ystar D := ⟨a, x, hax, hDa, by rw [hDa]; exact hDx, hla, hlx⟩
    simp only [aV, bV, if_pos hS]
    rw [norm_mul]
    have hpre : ‖(if lblCount Lbl ystar D = v then (1 : ℂ) else 0) * pcd Lbl ystar ((x, u, w, r), D)‖ ≤ 1 := by
      rw [norm_mul]
      have h1 := norm_ind_le (lblCount Lbl ystar D = v)
      have h2 : ‖pcd Lbl ystar ((x, u, w, r), D)‖ ≤ 1 := by unfold pcd; split_ifs <;> simp
      nlinarith [norm_nonneg ((if lblCount Lbl ystar D = v then (1 : ℂ) else 0)), norm_nonneg (pcd Lbl ystar ((x, u, w, r), D))]
    have hsum : ‖∑ o, Cu u (D x) o * ((1 - pcd Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o)) *
        φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o))‖ ≤
        (Real.sqrt ((2 : ℝ) ^ n0))⁻¹ * ‖φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x none)‖ +
          (3 / (2 : ℝ) ^ n0) * ∑ y : Fin (2 ^ n0), ‖φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y))‖ := by
      rw [Fintype.sum_option]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, hy0, norm_Cu_some_none u hu y0]
        have := norm_one_sub_pcd_le Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x none)
        have h0 := norm_nonneg (φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x none))
        have h00 : 0 ≤ (Real.sqrt ((2 : ℝ) ^ n0))⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this h0]
      · refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun y _ => ?_)
        by_cases hy : y = y0
        · subst hy
          have hup : Function.update D x (some y) = D := by
            rw [← hy0]; exact Function.update_eq_self x D
          rw [hup, pcd_eq_one Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), D) hcollD, sub_self, zero_mul, mul_zero, norm_zero]
          positivity
        · rw [norm_mul, norm_mul, hy0]
          have hC := norm_Cu_some_some u hu y0 y hy
          have h1 := norm_one_sub_pcd_le Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y))
          have h0 := norm_nonneg (φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y)))
          have hC0 := norm_nonneg (Cu u (some y0) (some y))
          have h10 := norm_nonneg (1 - pcd Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y)))
          calc ‖Cu u (some y0) (some y)‖ * (‖1 - pcd Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y))‖ *
                ‖φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y))‖)
              ≤ (3 / (2 : ℝ) ^ n0) * (1 * ‖φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y))‖) := by
                apply mul_le_mul hC _ (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right h1 h0
            _ = (3 / (2 : ℝ) ^ n0) * ‖φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x (some y))‖ := by ring
    have hsn := norm_nonneg (∑ o, Cu u (D x) o * ((1 - pcd Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o)) *
        φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o)))
    calc ‖(if lblCount Lbl ystar D = v then (1 : ℂ) else 0) * pcd Lbl ystar ((x, u, w, r), D)‖ *
          ‖∑ o, Cu u (D x) o * ((1 - pcd Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o)) * φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o))‖
        ≤ 1 * ‖∑ o, Cu u (D x) o * ((1 - pcd Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o)) *
            φ (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o))‖ := mul_le_mul_of_nonneg_right hpre hsn
      _ ≤ _ := by rw [one_mul]; exact hsum
  · simp only [aV, bV, if_neg hS, add_zero]
    rw [norm_le_zero_iff]
    by_cases hp : lblCount Lbl ystar D = v ∧ HasLblCollision Lbl ystar D
    · obtain ⟨hcnt, a1, a2, h12, hD12, hDn, hl1, hl2⟩ := hp
      by_cases hx : a1 ≠ x ∧ a2 ≠ x
      · apply mul_eq_zero_of_right
        refine Finset.sum_eq_zero (fun o _ => ?_)
        have hc : HasLblCollision Lbl ystar (Function.update D x o) := by
          refine ⟨a1, a2, h12, ?_, ?_, hl1, hl2⟩
          · rw [Function.update_of_ne hx.1, Function.update_of_ne hx.2, hD12]
          · rw [Function.update_of_ne hx.1]; exact hDn
        rw [pcd_eq_one Lbl ystar (((x, u, w, r) : AReg (Fin M) W R n0), Function.update D x o) hc, sub_self, zero_mul, mul_zero]
      · have hu0 : u = 0 := by
          by_contra hu
          apply hS
          have hor : a1 = x ∨ a2 = x := by
            by_contra hc; push Not at hc; exact hx hc
          rcases hor with h1 | h2
          · subst h1
            exact ⟨hl1, hu, hcnt, a2, Ne.symm h12, hD12.symm, hDn, hl2⟩
          · subst h2
            exact ⟨hl2, hu, hcnt, a1, h12, hD12, by show D a2 ≠ none; rw [← hD12]; exact hDn, hl1⟩
        apply mul_eq_zero_of_right
        rw [hu0, Cu_zero]
        rw [Finset.sum_eq_single (D x)]
        · rw [Function.update_eq_self, one_apply_eq]
          have hcollD : HasLblCollision Lbl ystar D := ⟨a1, a2, h12, hD12, hDn, hl1, hl2⟩
          rw [pcd_eq_one Lbl ystar (((x, 0, w, r) : AReg (Fin M) W R n0), D) hcollD, sub_self, zero_mul, mul_zero]
        · intro o _ ho
          rw [one_apply_ne (Ne.symm ho), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    · apply mul_eq_zero_of_left
      by_cases hc : lblCount Lbl ystar D = v
      · have hnc : ¬ HasLblCollision Lbl ystar D := fun h => hp ⟨hc, h⟩
        unfold pcd
        rw [if_neg hnc, mul_zero]
      · rw [if_neg hc, zero_mul]

private lemma reidx {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : (α → β) → ℝ) (x : α) (b0 : β) :
    ∑ D, G D = ∑ D ∈ Finset.univ.filter (fun D : α → β => D x = b0), ∑ o, G (Function.update D x o) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun D => (Function.update D x b0, D x)) (fun p => Function.update p.1 x p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro D _; simp
  · intro p _; exact Finset.mem_univ _
  · intro D _; simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    rw [← hp, Function.update_eq_self]
  · intro D _; simp

private lemma lblCount_update (D : CDB (Fin M) n0) (x : Fin M) (hx : D x = none) (hl : Lbl x = ystar)
    (y : Fin (2 ^ n0)) : lblCount Lbl ystar (Function.update D x (some y)) = lblCount Lbl ystar D + 1 := by
  unfold lblCount
  have : (Finset.univ.filter fun a => Function.update D x (some y) a ≠ none ∧ Lbl a = ystar) =
      insert x (Finset.univ.filter fun a => D a ≠ none ∧ Lbl a = ystar) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases ha : a = x
    · subst ha; simp [hl]
    · rw [Function.update_of_ne ha]; simp [ha]
  rw [this, Finset.card_insert_of_notMem]
  simp [hx]

open Classical in
private lemma count_le (v : ℕ) (hv : 0 < v) (A : AReg (Fin M) W R n0) (D : CDB (Fin M) n0) (hD : D A.1 = none) :
    (∑ o : Option (Fin (2 ^ n0)), (if Sg Lbl ystar v (A, Function.update D A.1 o) then (1 : ℝ) else 0)) ≤
      ((v : ℝ) - 1) * (if lblCount Lbl ystar D = v - 1 ∧ Lbl A.1 = ystar then 1 else 0) := by
  rw [Finset.sum_boole]
  by_cases hex : ∃ o, Sg Lbl ystar v (A, Function.update D A.1 o)
  · obtain ⟨o0, ho0⟩ := hex
    obtain ⟨hl, hu, hcnt, a, hax, hDa, hDx, hla⟩ := ho0
    simp only [Function.update_self] at hDa hDx hcnt
    obtain ⟨y0, rfl⟩ := Option.ne_none_iff_exists'.mp hDx
    rw [lblCount_update Lbl ystar D A.1 hD hl] at hcnt
    have hc1 : lblCount Lbl ystar D = v - 1 := by omega
    rw [if_pos ⟨hc1, hl⟩, mul_one]
    have hsub : (Finset.univ.filter fun o => Sg Lbl ystar v (A, Function.update D A.1 o)) ⊆
        (Finset.univ.filter fun a => D a ≠ none ∧ Lbl a = ystar).image D := by
      intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
      obtain ⟨_, _, _, b, hbx, hDb, hDbx, hlb⟩ := ho
      simp only [Function.update_self] at hDb hDbx
      rw [Function.update_of_ne hbx] at hDb
      rw [Finset.mem_image]
      exact ⟨b, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by rw [hDb]; exact hDbx, hlb⟩, hDb⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.univ.filter fun a => D a ≠ none ∧ Lbl a = ystar) (f := D)
    have h3 : (Finset.univ.filter fun a => D a ≠ none ∧ Lbl a = ystar).card = v - 1 := hc1
    have h4 : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h4]
    exact_mod_cast h1.trans (h2.trans h3.le)
  · push Not at hex
    have : (Finset.univ.filter fun o => Sg Lbl ystar v (A, Function.update D A.1 o)) = ∅ := by
      ext o; simp [hex o]
    rw [this, Finset.card_empty, Nat.cast_zero]
    have : (1 : ℝ) ≤ v := by exact_mod_cast hv
    split_ifs <;> nlinarith

open Classical in
private lemma sumA (v : ℕ) (hv : 0 < v) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    ∑ i, (aV Lbl ystar v φ i) ^ 2 ≤
      ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ i : AReg (Fin M) W R n0 × CDB (Fin M) n0,
        (if lblCount Lbl ystar i.2 = v - 1 then ‖φ i‖ ^ 2 else 0) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n0 := by positivity
  have hv1 : (0 : ℝ) ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hv)
  have key : ∀ A : AReg (Fin M) W R n0, ∑ D : CDB (Fin M) n0, (aV Lbl ystar v φ (A, D)) ^ 2 ≤
      ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ D : CDB (Fin M) n0,
        (if lblCount Lbl ystar D = v - 1 then ‖φ (A, D)‖ ^ 2 else 0) := by
    intro A
    rw [Finset.mul_sum]
    have e : ∀ D : CDB (Fin M) n0, (aV Lbl ystar v φ (A, D)) ^ 2 =
        (if Sg Lbl ystar v (A, D) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ n0)⁻¹ * ‖φ (A, Function.update D A.1 none)‖ ^ 2) := by
      intro D
      unfold aV
      split_ifs
      · rw [mul_pow, inv_pow, Real.sq_sqrt hN.le]; ring
      · ring
    simp_rw [e]
    rw [reidx (fun D => (if Sg Lbl ystar v (A, D) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ n0)⁻¹ * ‖φ (A, Function.update D A.1 none)‖ ^ 2)) A.1 none]
    have step1 : ∀ D' ∈ Finset.univ.filter (fun D : CDB (Fin M) n0 => D A.1 = none),
        ∑ o, (if Sg Lbl ystar v (A, Function.update D' A.1 o) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ n0)⁻¹ * ‖φ (A, Function.update (Function.update D' A.1 o) A.1 none)‖ ^ 2) ≤
        ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * (if lblCount Lbl ystar D' = v - 1 then ‖φ (A, D')‖ ^ 2 else 0) := by
      intro D' hD'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD'
      have hupd : ∀ o, Function.update (Function.update D' A.1 o) A.1 none = D' := by
        intro o; rw [Function.update_idem, ← hD', Function.update_eq_self]
      simp_rw [hupd]
      rw [← Finset.sum_mul]
      have hc := count_le Lbl ystar v hv A D' hD'
      have hnn : 0 ≤ ((2 : ℝ) ^ n0)⁻¹ * ‖φ (A, D')‖ ^ 2 := by positivity
      calc (∑ o, if Sg Lbl ystar v (A, Function.update D' A.1 o) then (1 : ℝ) else 0) *
            (((2 : ℝ) ^ n0)⁻¹ * ‖φ (A, D')‖ ^ 2)
          ≤ (((v : ℝ) - 1) * (if lblCount Lbl ystar D' = v - 1 ∧ Lbl A.1 = ystar then 1 else 0)) *
            (((2 : ℝ) ^ n0)⁻¹ * ‖φ (A, D')‖ ^ 2) := mul_le_mul_of_nonneg_right hc hnn
        _ ≤ ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * (if lblCount Lbl ystar D' = v - 1 then ‖φ (A, D')‖ ^ 2 else 0) := by
            by_cases h1 : lblCount Lbl ystar D' = v - 1
            · rw [if_pos h1]
              split_ifs
              · rw [div_eq_mul_inv]; ring_nf; exact le_refl _
              · rw [mul_zero, zero_mul]; positivity
            · rw [if_neg h1, if_neg (fun h => h1 h.1)]; simp
    refine (Finset.sum_le_sum step1).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro D _ _
    have : (0 : ℝ) ≤ if lblCount Lbl ystar D = v - 1 then ‖φ (A, D)‖ ^ 2 else 0 := by split_ifs <;> positivity
    positivity
  calc ∑ i, (aV Lbl ystar v φ i) ^ 2
      = ∑ A : AReg (Fin M) W R n0, ∑ D : CDB (Fin M) n0, (aV Lbl ystar v φ (A, D)) ^ 2 := Fintype.sum_prod_type _
    _ ≤ ∑ A : AReg (Fin M) W R n0, ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ D : CDB (Fin M) n0,
          (if lblCount Lbl ystar D = v - 1 then ‖φ (A, D)‖ ^ 2 else 0) := Finset.sum_le_sum (fun A _ => key A)
    _ = ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ i : AReg (Fin M) W R n0 × CDB (Fin M) n0,
          (if lblCount Lbl ystar i.2 = v - 1 then ‖φ i‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Fintype.sum_prod_type (fun i : AReg (Fin M) W R n0 × CDB (Fin M) n0 =>
          if lblCount Lbl ystar i.2 = v - 1 then ‖φ i‖ ^ 2 else 0)).symm

open Classical in
private lemma sumB (v : ℕ) (hv : 0 < v) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    ∑ i, (bV Lbl ystar v φ i) ^ 2 ≤
      9 * ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ i : AReg (Fin M) W R n0 × CDB (Fin M) n0,
        (if lblCount Lbl ystar i.2 = v then ‖φ i‖ ^ 2 else 0) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n0 := by positivity
  have hv1 : (0 : ℝ) ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hv)
  have key : ∀ A : AReg (Fin M) W R n0, ∑ D : CDB (Fin M) n0, (bV Lbl ystar v φ (A, D)) ^ 2 ≤
      9 * ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ D : CDB (Fin M) n0,
        (if lblCount Lbl ystar D = v then ‖φ (A, D)‖ ^ 2 else 0) := by
    intro A
    set Hs : CDB (Fin M) n0 → ℝ := fun D => ∑ y : Fin (2 ^ n0), ‖φ (A, Function.update D A.1 (some y))‖ ^ 2
      with hHs
    have e : ∀ D : CDB (Fin M) n0, (bV Lbl ystar v φ (A, D)) ^ 2 ≤
        (if Sg Lbl ystar v (A, D) then (1 : ℝ) else 0) * ((9 / (2 : ℝ) ^ n0) * Hs D) := by
      intro D
      unfold bV
      split_ifs with hS
      · have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (2 ^ n0))))
          (f := fun y => ‖φ (A, Function.update D A.1 (some y))‖)
        simp only [Finset.card_univ, Fintype.card_fin] at hcs
        rw [mul_pow, one_mul]
        have : (3 / (2 : ℝ) ^ n0) ^ 2 * ((2 ^ n0 : ℕ) : ℝ) = 9 / (2 : ℝ) ^ n0 := by
          push_cast; field_simp; ring
        calc (3 / (2 : ℝ) ^ n0) ^ 2 * (∑ y : Fin (2 ^ n0), ‖φ (A, Function.update D A.1 (some y))‖) ^ 2
            ≤ (3 / (2 : ℝ) ^ n0) ^ 2 * (((2 ^ n0 : ℕ) : ℝ) * ∑ y : Fin (2 ^ n0),
                ‖φ (A, Function.update D A.1 (some y))‖ ^ 2) := by
              apply mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = 9 / (2 : ℝ) ^ n0 * Hs D := by rw [← mul_assoc, this]
      · simp
    have hsum1 : ∑ D, (bV Lbl ystar v φ (A, D)) ^ 2 ≤
        ∑ D, (if Sg Lbl ystar v (A, D) then (1 : ℝ) else 0) * ((9 / (2 : ℝ) ^ n0) * Hs D) :=
      Finset.sum_le_sum (fun D _ => e D)
    refine hsum1.trans ?_
    rw [reidx (fun D => (if Sg Lbl ystar v (A, D) then (1 : ℝ) else 0) * ((9 / (2 : ℝ) ^ n0) * Hs D)) A.1 none]
    have hHs_upd : ∀ D' o, Hs (Function.update D' A.1 o) = Hs D' := by
      intro D' o; simp only [hHs, Function.update_idem]
    simp_rw [hHs_upd]
    have step1 : ∀ D' ∈ Finset.univ.filter (fun D : CDB (Fin M) n0 => D A.1 = none),
        ∑ o, (if Sg Lbl ystar v (A, Function.update D' A.1 o) then (1 : ℝ) else 0) * ((9 / (2 : ℝ) ^ n0) * Hs D') ≤
        9 * ((v : ℝ) - 1) / (2 : ℝ) ^ n0 *
          ((if lblCount Lbl ystar D' = v - 1 ∧ Lbl A.1 = ystar then (1 : ℝ) else 0) * Hs D') := by
      intro D' hD'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD'
      rw [← Finset.sum_mul]
      have hc := count_le Lbl ystar v hv A D' hD'
      have hnn : 0 ≤ (9 / (2 : ℝ) ^ n0) * Hs D' := by
        apply mul_nonneg (by positivity); exact Finset.sum_nonneg (fun _ _ => by positivity)
      calc (∑ o, if Sg Lbl ystar v (A, Function.update D' A.1 o) then (1 : ℝ) else 0) * ((9 / (2 : ℝ) ^ n0) * Hs D')
          ≤ (((v : ℝ) - 1) * (if lblCount Lbl ystar D' = v - 1 ∧ Lbl A.1 = ystar then 1 else 0)) *
            ((9 / (2 : ℝ) ^ n0) * Hs D') := mul_le_mul_of_nonneg_right hc hnn
        _ = 9 * ((v : ℝ) - 1) / (2 : ℝ) ^ n0 *
              ((if lblCount Lbl ystar D' = v - 1 ∧ Lbl A.1 = ystar then (1 : ℝ) else 0) * Hs D') := by ring
    refine (Finset.sum_le_sum step1).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [reidx (fun D => if lblCount Lbl ystar D = v then ‖φ (A, D)‖ ^ 2 else 0) A.1 none]
    apply Finset.sum_le_sum
    intro D' hD'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD'
    rw [Fintype.sum_option]
    have h0 : (0 : ℝ) ≤ if lblCount Lbl ystar (Function.update D' A.1 none) = v then
        ‖φ (A, Function.update D' A.1 none)‖ ^ 2 else 0 := by split_ifs <;> positivity
    refine le_trans ?_ (le_add_of_nonneg_left h0)
    by_cases hc : lblCount Lbl ystar D' = v - 1 ∧ Lbl A.1 = ystar
    · rw [if_pos hc, one_mul, hHs]
      apply le_of_eq
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [if_pos]
      rw [lblCount_update Lbl ystar D' A.1 hD' hc.2 y, hc.1]
      omega
    · rw [if_neg hc, zero_mul]
      exact Finset.sum_nonneg (fun y _ => by split_ifs <;> positivity)
  calc ∑ i, (bV Lbl ystar v φ i) ^ 2
      = ∑ A : AReg (Fin M) W R n0, ∑ D : CDB (Fin M) n0, (bV Lbl ystar v φ (A, D)) ^ 2 := Fintype.sum_prod_type _
    _ ≤ ∑ A : AReg (Fin M) W R n0, 9 * ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ D : CDB (Fin M) n0,
          (if lblCount Lbl ystar D = v then ‖φ (A, D)‖ ^ 2 else 0) := Finset.sum_le_sum (fun A _ => key A)
    _ = 9 * ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ i : AReg (Fin M) W R n0 × CDB (Fin M) n0,
          (if lblCount Lbl ystar i.2 = v then ‖φ i‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Fintype.sum_prod_type (fun i : AReg (Fin M) W R n0 × CDB (Fin M) n0 =>
          if lblCount Lbl ystar i.2 = v then ‖φ i‖ ^ 2 else 0)).symm

private lemma vnorm_piV (w : ℕ) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    vnorm ((piV (W := W) (R := R) Lbl ystar w).mulVec φ) =
      Real.sqrt (∑ i : AReg (Fin M) W R n0 × CDB (Fin M) n0,
        (if lblCount Lbl ystar i.2 = w then ‖φ i‖ ^ 2 else 0)) := by
  unfold vnorm piV
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mulVec_diagonal, Complex.normSq_eq_norm_sq]
  split_ifs <;> simp

private lemma minkowski {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  have hA := Real.sqrt_nonneg (∑ i, a i ^ 2)
  have hB := Real.sqrt_nonneg (∑ i, b i ^ 2)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hA2 := Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (a i)))
  have hB2 := Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (b i)))
  rw [Real.sqrt_le_left (by positivity)]
  have e : ∑ i, (a i + b i) ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
  rw [e]
  nlinarith

private lemma main_bound (v : ℕ) (hv : 0 < v) (φ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    vnorm ((pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * (1 - pColl Lbl ystar)).mulVec φ) ≤
      3 * Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) * vnorm ((piV (W := W) (R := R) Lbl ystar v).mulVec φ) +
        Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) * vnorm ((piV (W := W) (R := R) Lbl ystar (v - 1)).mulVec φ) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n0 := by positivity
  have hv1 : (0 : ℝ) ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hv)
  have hc : (0 : ℝ) ≤ ((v : ℝ) - 1) / 2 ^ n0 := div_nonneg hv1 hN.le
  set Ω := (pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * (1 - pColl Lbl ystar)).mulVec φ
  have hpt : ∀ i, ‖Ω i‖ ≤ aV Lbl ystar v φ i + bV Lbl ystar v φ i := fun i => pointwise Lbl ystar v φ i
  have h1 : vnorm Ω ≤ Real.sqrt (∑ i, (aV Lbl ystar v φ i + bV Lbl ystar v φ i) ^ 2) := by
    unfold vnorm
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2
  have h2 := minkowski (aV Lbl ystar v φ) (bV Lbl ystar v φ)
  have hA := sumA Lbl ystar v hv φ
  have hB := sumB Lbl ystar v hv φ
  have hA' : Real.sqrt (∑ i, (aV Lbl ystar v φ i) ^ 2) ≤
      Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) * vnorm ((piV (W := W) (R := R) Lbl ystar (v - 1)).mulVec φ) := by
    rw [vnorm_piV, ← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt hA
  have hB' : Real.sqrt (∑ i, (bV Lbl ystar v φ i) ^ 2) ≤
      3 * Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) * vnorm ((piV (W := W) (R := R) Lbl ystar v).mulVec φ) := by
    rw [vnorm_piV]
    have h3 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h3, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ∑ i, (bV Lbl ystar v φ i) ^ 2 ≤ 9 * ((v : ℝ) - 1) / (2 : ℝ) ^ n0 * ∑ i : AReg (Fin M) W R n0 × CDB (Fin M) n0,
          (if lblCount Lbl ystar i.2 = v then ‖φ i‖ ^ 2 else 0) := hB
      _ = 9 * (((v : ℝ) - 1) / 2 ^ n0) * ∑ i : AReg (Fin M) W R n0 × CDB (Fin M) n0,
          (if lblCount Lbl ystar i.2 = v then ‖φ i‖ ^ 2 else 0) := by ring
  linarith

private lemma liftA_comm {dd : DecidableEq (AReg (Fin M) W R n0 × CDB (Fin M) n0)}
    (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ) (f : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ)
    (hf : ∀ i j : AReg (Fin M) W R n0 × CDB (Fin M) n0, i.2 = j.2 → f i = f j) :
    liftA (Dr := CDB (Fin M) n0) U * @diagonal _ ℂ dd _ f =
      @diagonal _ ℂ dd _ f * liftA (Dr := CDB (Fin M) n0) U := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [liftA, Matrix.of_apply]
  by_cases h : i.2 = j.2
  · rw [if_pos h, hf i j h]; ring
  · rw [if_neg h]; ring

private lemma liftA_iso (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ)
    (hU : Uᴴ * U = 1) (ξ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    vnorm ((liftA (Dr := CDB (Fin M) n0) U).mulVec ξ) = vnorm ξ := by
  have hL : (liftA (Dr := CDB (Fin M) n0) U)ᴴ * liftA (Dr := CDB (Fin M) n0) U = 1 := lift_unitary U hU
  unfold vnorm
  congr 1
  have key : ∀ z : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ,
      ((∑ i, Complex.normSq (z i) : ℝ) : ℂ) = star z ⬝ᵥ z := by
    intro z
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rfl
  have h2 : star ((liftA (Dr := CDB (Fin M) n0) U).mulVec ξ) ⬝ᵥ (liftA (Dr := CDB (Fin M) n0) U).mulVec ξ =
      star ξ ⬝ᵥ ξ := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hL, one_mulVec]
  exact_mod_cast (key _).trans (h2.trans (key ξ).symm)

end Main

end NestedCollisionTS

open NestedCollisionTS in
theorem solution {M N n0 : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] (Lbl : Fin M → Fin N) (ystar : Fin N)
    (ψ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ)
    (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (AReg (Fin M) W R n0) ℂ) (v : ℕ) (hv : 0 < v) :
    vnorm ((pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * liftA U *
        (1 - pColl Lbl ystar)).mulVec ψ) ≤
      3 * Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) * vnorm ((piV (W := W) (R := R) Lbl ystar v).mulVec ψ) +
        Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) *
          vnorm ((piV (W := W) (R := R) Lbl ystar (v - 1)).mulVec ψ) := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  set L := liftA (Dr := CDB (Fin M) n0) U with hLdef
  have hP : L * pColl (W := W) (R := R) (k := n0) Lbl ystar = pColl Lbl ystar * L := by
    unfold pColl
    refine liftA_comm U _ ?_
    rintro ⟨A, D⟩ ⟨B, E⟩ h
    simp only at h
    subst h
    rfl
  have hV : ∀ w, L * piV (W := W) (R := R) (k := n0) Lbl ystar w = piV Lbl ystar w * L := by
    intro w
    unfold piV
    refine liftA_comm U _ ?_
    rintro ⟨A, D⟩ ⟨B, E⟩ h
    simp only at h
    subst h
    rfl
  have h1P : L * (1 - pColl (W := W) (R := R) (k := n0) Lbl ystar) = (1 - pColl Lbl ystar) * L := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP]
  have hmat : pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * L * (1 - pColl Lbl ystar) =
      (pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * (1 - pColl Lbl ystar)) * L := by
    rw [Matrix.mul_assoc _ L, h1P, ← Matrix.mul_assoc]
  rw [hmat, ← Matrix.mulVec_mulVec]
  have hb := main_bound Lbl ystar v hv (L.mulVec ψ)
  have hpv : ∀ w, vnorm ((piV (W := W) (R := R) Lbl ystar w).mulVec (L.mulVec ψ)) =
      vnorm ((piV (W := W) (R := R) Lbl ystar w).mulVec ψ) := by
    intro w
    rw [Matrix.mulVec_mulVec, ← hV w, ← Matrix.mulVec_mulVec, hLdef, liftA_iso U hU']
  rw [hpv, hpv] at hb
  exact hb
