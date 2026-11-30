-- Prove2me | solution 1 for CryptologyCity.ddh_to_cdh
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T13:39:50.674054+00:00
-- url     : https://prove2.me/submissions/15e76d01-6516-4924-a874-e10e5067bce8

import Mathlib
import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames
open scoped ENNReal
open CryptologyCity

variable {G : Type*} [Group G] [DecidableEq G]

lemma map_false (q : PMF G) (Z : G) : (q.map fun Z' => decide (Z' ≠ Z)) false = q Z := by
  rw [PMF.map_apply]
  simp only [eq_comm (a := false), decide_eq_false_iff_not, not_not]
  rw [tsum_eq_single Z (fun b hb => by simp [hb])]; simp

lemma map_true (q : PMF G) (Z : G) : (q.map fun Z' => decide (Z' ≠ Z)) true = 1 - q Z := by
  have h := PMF.tsum_coe (q.map fun Z' => decide (Z' ≠ Z))
  rw [tsum_bool, map_false] at h
  exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top q Z) (by rw [add_comm]; exact h)

lemma bind_dec (r : PMF Bool) (b : Bool) :
    (r.bind fun b' => PMF.pure (decide (b' = b))) true = r b := by
  rw [PMF.bind_apply, tsum_bool]; cases b <;> simp

lemma ddh_val (g : G) (p : ℕ) [NeZero p] (A : CDHAdversary G) :
    ddhGame g p (fun X Y Z => (A X Y).map fun Z' => decide (Z' ≠ Z)) true =
      ∑ x : ZMod p, (p : ℝ≥0∞)⁻¹ * ∑ y : ZMod p, (p : ℝ≥0∞)⁻¹ * ∑ z : ZMod p, (p : ℝ≥0∞)⁻¹ *
        (2⁻¹ * (1 - A (g ^ x.val) (g ^ y.val) (g ^ z.val)) +
          2⁻¹ * A (g ^ x.val) (g ^ y.val) (g ^ (x * y).val)) := by
  simp only [ddhGame, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, bind_dec,
    Fintype.sum_bool, ZMod.card, Fintype.card_bool, if_true, map_true, map_false]
  norm_num

lemma cdh_val (g : G) (p : ℕ) [NeZero p] (A : CDHAdversary G) :
    cdhGame g p A true =
      ∑ x : ZMod p, (p : ℝ≥0∞)⁻¹ * ∑ y : ZMod p, (p : ℝ≥0∞)⁻¹ *
        A (g ^ x.val) (g ^ y.val) (g ^ (x * y).val) := by
  simp only [cdhGame, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card]
  congr 1; ext x; congr 1; congr 1; ext y; congr 1
  rw [tsum_eq_single (g ^ (x * y).val) (fun b hb => by simp [hb])]; simp

lemma pow_val_inj (g : G) (p : ℕ) [NeZero p] (hg : IsCyclicGroupOfOrder g p) :
    Function.Injective (fun z : ZMod p => g ^ z.val) := by
  intro z1 z2 h
  simp only at h
  rw [pow_eq_pow_iff_modEq, hg.orderOf_eq] at h
  apply ZMod.val_injective
  exact Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt z1) (ZMod.val_lt z2)

lemma sum_le_one (g : G) (p : ℕ) [NeZero p] (hg : IsCyclicGroupOfOrder g p) (q : PMF G) :
    ∑ z : ZMod p, q (g ^ z.val) ≤ 1 := by
  calc ∑ z : ZMod p, q (g ^ z.val) = ∑' z : ZMod p, q (g ^ z.val) := (tsum_fintype _).symm
    _ ≤ ∑' Z, q Z := ENNReal.tsum_comp_le_tsum_of_injective (pow_val_inj g p hg) q
    _ = 1 := PMF.tsum_coe q

theorem main (g : G) (p : ℕ) [NeZero p] (hg : IsCyclicGroupOfOrder g p) (A : CDHAdversary G) :
    cdhGame g p A true + 1 ≤
      2 * ddhGame g p (fun X Y Z => (A X Y).map fun Z' => decide (Z' ≠ Z)) true + (p : ℝ≥0∞)⁻¹ := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hpp : (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hp0 (ENNReal.natCast_ne_top p)
  have avg : ∀ c : ℝ≥0∞, ∑ _x : ZMod p, (p : ℝ≥0∞)⁻¹ * c = c := by
    intro c; rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, hpp, one_mul]
  have avg1 : ∑ _x : ZMod p, (p : ℝ≥0∞)⁻¹ = 1 := by simpa using avg 1
  have two : ∀ w : ℝ≥0∞, 2 * (2⁻¹ * w) = w := fun w => by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [ddh_val, cdh_val]
  set q := fun x y : ZMod p => A (g ^ x.val) (g ^ y.val)
  set I := fun x y : ZMod p =>
    ∑ z : ZMod p, (p : ℝ≥0∞)⁻¹ * (2⁻¹ * (1 - q x y (g ^ z.val)) + 2⁻¹ * q x y (g ^ (x * y).val))
  have inner : ∀ x y : ZMod p, q x y (g ^ (x * y).val) + 1 ≤ 2 * I x y + (p : ℝ≥0∞)⁻¹ := by
    intro x y
    have e : 2 * I x y = (∑ z : ZMod p, (p : ℝ≥0∞)⁻¹ * (1 - q x y (g ^ z.val))) +
        q x y (g ^ (x * y).val) := by
      simp only [I]
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun z _ => show 2 * ((p : ℝ≥0∞)⁻¹ *
          (2⁻¹ * (1 - q x y (g ^ z.val)) + 2⁻¹ * q x y (g ^ (x * y).val))) =
          (p : ℝ≥0∞)⁻¹ * (1 - q x y (g ^ z.val)) + (p : ℝ≥0∞)⁻¹ * q x y (g ^ (x * y).val) by
            rw [mul_left_comm, mul_add, two, two, mul_add]),
        Finset.sum_add_distrib, avg]
    rw [e]
    have hS := sum_le_one g p hg (q x y)
    have h1 : (1 : ℝ≥0∞) ≤ (∑ z : ZMod p, (p : ℝ≥0∞)⁻¹ * (1 - q x y (g ^ z.val))) + (p : ℝ≥0∞)⁻¹ := by
      calc (1 : ℝ≥0∞) = ∑ _z : ZMod p, (p : ℝ≥0∞)⁻¹ * 1 := (avg 1).symm
        _ = ∑ z : ZMod p, ((p : ℝ≥0∞)⁻¹ * (1 - q x y (g ^ z.val)) + (p : ℝ≥0∞)⁻¹ * q x y (g ^ z.val)) :=
            Finset.sum_congr rfl fun z _ => by
              rw [← mul_add, tsub_add_cancel_of_le (PMF.coe_le_one _ _)]
        _ = (∑ z : ZMod p, (p : ℝ≥0∞)⁻¹ * (1 - q x y (g ^ z.val))) +
              (p : ℝ≥0∞)⁻¹ * ∑ z : ZMod p, q x y (g ^ z.val) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := by gcongr; exact mul_le_of_le_one_right' hS
    calc q x y (g ^ (x * y).val) + 1 ≤ q x y (g ^ (x * y).val) +
          ((∑ z : ZMod p, (p : ℝ≥0∞)⁻¹ * (1 - q x y (g ^ z.val))) + (p : ℝ≥0∞)⁻¹) := by gcongr
      _ = _ := by ring
  have step1 : (∑ x : ZMod p, (p : ℝ≥0∞)⁻¹ * ∑ y : ZMod p, (p : ℝ≥0∞)⁻¹ * q x y (g ^ (x * y).val)) + 1
      = ∑ x : ZMod p, (p : ℝ≥0∞)⁻¹ * ∑ y : ZMod p, (p : ℝ≥0∞)⁻¹ * (q x y (g ^ (x * y).val) + 1) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, avg1, avg]
  have step3 : (∑ x : ZMod p, (p : ℝ≥0∞)⁻¹ * ∑ y : ZMod p, (p : ℝ≥0∞)⁻¹ * (2 * I x y + (p : ℝ≥0∞)⁻¹))
      = 2 * (∑ x : ZMod p, (p : ℝ≥0∞)⁻¹ * ∑ y : ZMod p, (p : ℝ≥0∞)⁻¹ * I x y) + (p : ℝ≥0∞)⁻¹ := by
    simp only [mul_add, Finset.sum_add_distrib, avg]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [step1, ← step3]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_right (inner x y) _) _

theorem solution {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (A : CDHAdversary G) :
    (cdhAdv g p A).toReal - 1 / (p : ℝ) ≤
      ddhAdv g p (fun X Y Z => (A X Y).map fun Z' => decide (Z' ≠ Z)) := by
  have h := main g p hg A
  set P := ddhGame g p (fun X Y Z => (A X Y).map fun Z' => decide (Z' ≠ Z)) true
  have hP : P ≠ ⊤ := PMF.apply_ne_top _ _
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hfin : 2 * P + (p : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hP, ENNReal.inv_ne_top.mpr hp0⟩
  have hr := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.one_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hP) (ENNReal.inv_ne_top.mpr hp0),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hr
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat] at hr
  unfold ddhAdv cdhAdv
  rw [one_div]
  calc (cdhGame g p A true).toReal - (p : ℝ)⁻¹ ≤ 2 * P.toReal - 1 := by linarith
    _ ≤ _ := le_abs_self _
