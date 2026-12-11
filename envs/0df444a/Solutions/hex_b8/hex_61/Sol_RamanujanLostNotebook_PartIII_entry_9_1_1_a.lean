-- Prove2me | solution 1 for RamanujanLostNotebook.PartIII.entry_9_1_1_a
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T05:06:35.063343+00:00
-- url     : https://prove2.me/submissions/32287666-deb0-4f1f-ac37-b695b2971b3a

import Definitions.hex_26.hex_7d.Def_RamanujanLostNotebook_PartIII_ch09_ch09FTerm
import Definitions.hex_23.hex_dc.Def_RamanujanLostNotebook_PartIII_ch09_ch09Factor
import Definitions.hex_83.hex_05.Def_RamanujanLostNotebook_PartIII_ch09_ch09ResidueTerm
import Definitions.hex_4b.hex_7d.Def_RamanujanLostNotebook_PartIII_shared_ramanujanTheta

set_option autoImplicit false

open RamanujanLostNotebook.PartIII

section Entry911aHelpers

/-! ### Step 1: Integer quadratic forms and Cauchy-Schwarz nonnegativity -/

private def triPlus (k : ℤ) : ℕ := (k * (k + 1) / 2).toNat
private def triMinus (k : ℤ) : ℕ := (k * (k - 1) / 2).toNat

private lemma mul_add_one_nonneg_int (k : ℤ) : 0 ≤ k * (k + 1) := by
  by_cases hk : 0 ≤ k
  · exact mul_nonneg hk (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma two_mul_triPlus (k : ℤ) : (2 : ℤ) * (triPlus k : ℤ) = k * (k + 1) := by
  have hnn : 0 ≤ k * (k + 1) / 2 := Int.ediv_nonneg (mul_add_one_nonneg_int k) (by norm_num)
  have hto : (triPlus k : ℤ) = k * (k + 1) / 2 := Int.toNat_of_nonneg hnn
  rw [hto]
  rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have h : 2 * c * (2 * c + 1) = (c * (2 * c + 1)) * 2 := by ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
    ring
  · have h : (2 * c + 1) * (2 * c + 1 + 1) = ((2 * c + 1) * (c + 1)) * 2 := by ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
    ring

private lemma two_mul_triMinus (k : ℤ) : (2 : ℤ) * (triMinus k : ℤ) = k * (k - 1) := by
  have hrel : triMinus k = triPlus (-k) := by
    dsimp [triMinus, triPlus]
    have : k * (k - 1) = (-k) * (-k + 1) := by ring
    rw [this]
  rw [hrel, two_mul_triPlus]
  ring

private lemma cauchy_schwarz_int {n : ℕ} (m : Fin n → ℤ) :
    0 ≤ (n : ℤ) * (∑ i : Fin n, (m i) ^ 2) - (∑ i : Fin n, m i) ^ 2 := by
  have hid : (∑ i : Fin n, ∑ j : Fin n, (m i - m j) ^ 2) =
      2 * ((n : ℤ) * (∑ i : Fin n, (m i) ^ 2) - (∑ i : Fin n, m i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, ∑ _j : Fin n, (m i) ^ 2) = (n : ℤ) * ∑ i : Fin n, (m i) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have h2 : (∑ _i : Fin n, ∑ j : Fin n, (m j) ^ 2) = (n : ℤ) * ∑ j : Fin n, (m j) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * m i * m j) = 2 * (∑ i : Fin n, m i) ^ 2 := by
      rw [sq (∑ i : Fin n, m i), Finset.sum_mul]
      have hinner : ∀ i : Fin n, (∑ j : Fin n, 2 * m i * m j) =
          2 * (m i * ∑ j : Fin n, m j) := by
        intro i
        calc (∑ j : Fin n, 2 * m i * m j) = ∑ j : Fin n, (2 * m i) * m j := rfl
          _ = (2 * m i) * ∑ j : Fin n, m j := (Finset.mul_sum _ _ _).symm
          _ = 2 * (m i * ∑ j : Fin n, m j) := by ring
      simp_rw [hinner, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  have hnn : (0 : ℤ) ≤ ∑ i : Fin n, ∑ j : Fin n, (m i - m j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

/-! ### Step 2: Complex power identities holding for all `z : ℂ` (including `0`) -/

private lemma cpow_nonneg_div_add (z : ℂ) {p q d : ℕ} (hd : 0 < d) :
    z ^ ((p : ℂ) / (d : ℂ)) * z ^ ((q : ℂ) / (d : ℂ)) =
      z ^ (((p + q : ℕ) : ℂ) / (d : ℂ)) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  by_cases hz : z = 0
  · subst hz
    by_cases hpq : p + q = 0
    · have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      simp
    · have hsum_ne : (((p + q : ℕ) : ℂ) / (d : ℂ)) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hpq) hd_ne
      rw [Complex.zero_cpow hsum_ne]
      by_cases hp : p = 0
      · have hq : q ≠ 0 := by omega
        have hq_ne : ((q : ℂ) / (d : ℂ)) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hq) hd_ne
        rw [Complex.zero_cpow hq_ne, mul_zero]
      · have hp_ne : ((p : ℂ) / (d : ℂ)) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hp) hd_ne
        rw [Complex.zero_cpow hp_ne, zero_mul]
  · rw [← Complex.cpow_add _ _ hz]
    congr 1
    push_cast
    ring

private lemma finset_prod_cpow_nonneg_div {ι : Type*} (s : Finset ι) (z : ℂ) (p : ι → ℕ)
    {d : ℕ} (hd : 0 < d) [DecidableEq ι] :
    (∏ i ∈ s, z ^ ((p i : ℂ) / (d : ℂ))) = z ^ (((∑ i ∈ s, p i : ℕ) : ℂ) / (d : ℂ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, cpow_nonneg_div_add z hd]

private lemma cpow_half_pow_nat (z : ℂ) (E : ℕ) :
    (z ^ (1 / 2 : ℂ)) ^ E = z ^ ((E : ℂ) / 2) := by
  by_cases hz : z = 0
  · subst hz
    rcases E with _ | m
    · simp
    · have h1 : (1 / 2 : ℂ) ≠ 0 := by norm_num
      have h2 : (((m + 1 : ℕ) : ℂ) / 2) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
      rw [Complex.zero_cpow h1, Complex.zero_cpow h2, zero_pow (by omega)]
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    congr 1
    ring

/-! ### Step 3: 1-D Gaussian summability on `ℤ` -/

private def eInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => (k : ℤ)
    | Sum.inr k => -((k : ℤ) + 1)
  invFun m := if 0 ≤ m then Sum.inl m.natAbs else Sum.inr (m.natAbs - 1)
  left_inv x := by
    cases x with
    | inl k => dsimp
    | inr k =>
      dsimp
      have h : ¬ ((0 : ℤ) ≤ -((k : ℤ) + 1)) := by omega
      rw [if_neg h]
      have ha : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
      rw [ha]
      simp
  right_inv m := by
    dsimp
    by_cases h : 0 ≤ m
    · rw [if_pos h]; dsimp; omega
    · rw [if_neg h]; dsimp; omega

private lemma summable_sum_compl {α β : Type*} {f : α ⊕ β → ℂ}
    (h1 : Summable (fun a => f (Sum.inl a))) (h2 : Summable (fun b => f (Sum.inr b))) :
    Summable f ∧ (∑' x, f x) = (∑' a, f (Sum.inl a)) + (∑' b, f (Sum.inr b)) := by
  have hs := h1.hasSum.sum h2.hasSum
  exact ⟨hs.summable, hs.tsum_eq⟩

private lemma norm_cpow_ofReal {z : ℂ} (hz : z ≠ 0) (y : ℝ) :
    ‖z ^ (y : ℂ)‖ = ‖z‖ ^ y := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * (y : ℂ)).re = y * Real.log ‖z‖ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]
    ring
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]

private lemma summable_gaussian_real {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C)
    {n : ℕ} (hn : 0 < n) :
    Summable (fun j : ℕ => q ^ (((j : ℝ) ^ 2) / (2 * (n : ℝ))) * C ^ j) := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  by_cases hqz : q = 0
  · subst hqz
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) (fun j hj => ?_)
    have hj0 : j ≠ 0 := by simpa using hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    have hexp_ne : ((j : ℝ) ^ 2) / (2 * (n : ℝ)) ≠ 0 := by positivity
    rw [Real.zero_rpow hexp_ne, zero_mul]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
    have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq1
    have hneg_pos : 0 < -Real.log q := by linarith
    have h2C_pos : 0 < 2 * (C + 1) := by linarith
    obtain ⟨J0, hJ0⟩ := exists_nat_gt ((2 * (n : ℝ)) * Real.log (2 * (C + 1)) / (-Real.log q))
    rw [← summable_nat_add_iff J0]
    have hgeom : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ J0) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom
    set j : ℕ := m + J0
    have hj_ge : (J0 : ℝ) ≤ (j : ℝ) := by dsimp [j]; exact_mod_cast Nat.le_add_left J0 m
    have hj_gt : (2 * (n : ℝ)) * Real.log (2 * (C + 1)) / (-Real.log q) < (j : ℝ) :=
      lt_of_lt_of_le hJ0 hj_ge
    have hmul_lt : (2 * (n : ℝ)) * Real.log (2 * (C + 1)) < (j : ℝ) * (-Real.log q) :=
      (div_lt_iff₀ hneg_pos).mp hj_gt
    have hdiv_lt : ((j : ℝ) / (2 * (n : ℝ))) * Real.log q < -Real.log (2 * (C + 1)) := by
      have h1 : Real.log (2 * (C + 1)) < ((j : ℝ) / (2 * (n : ℝ))) * (-Real.log q) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hn_pos]
        linarith
      linarith
    have h_rpow_lt : q ^ ((j : ℝ) / (2 * (n : ℝ))) < (2 * (C + 1))⁻¹ := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm (Real.log q)]
      calc Real.exp ((j : ℝ) / (2 * (n : ℝ)) * Real.log q)
          < Real.exp (-Real.log (2 * (C + 1))) := Real.exp_lt_exp.mpr hdiv_lt
        _ = (Real.exp (Real.log (2 * (C + 1))))⁻¹ := Real.exp_neg _
        _ = (2 * (C + 1))⁻¹ := by rw [Real.exp_log h2C_pos]
    have hbase_le : q ^ ((j : ℝ) / (2 * (n : ℝ))) * C ≤ 1 / 2 := by
      calc q ^ ((j : ℝ) / (2 * (n : ℝ))) * C
          ≤ (2 * (C + 1))⁻¹ * C := mul_le_mul_of_nonneg_right h_rpow_lt.le hC
        _ ≤ (2 * (C + 1))⁻¹ * (C + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
    have hrew : q ^ (((j : ℝ) ^ 2) / (2 * (n : ℝ))) * C ^ j =
        (q ^ ((j : ℝ) / (2 * (n : ℝ))) * C) ^ j := by
      rw [mul_pow, ← Real.rpow_natCast (q ^ ((j : ℝ) / (2 * (n : ℝ)))) j,
        ← Real.rpow_mul hq0]
      congr 2
      ring
    rw [hrew]
    calc (q ^ ((j : ℝ) / (2 * (n : ℝ))) * C) ^ j
        ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hbase_le j
      _ = ((1 / 2 : ℝ) ^ J0) * (1 / 2 : ℝ) ^ m := by
          dsimp [j]; rw [pow_add, mul_comm]

private lemma summable_ch09ResidueTerm {n : ℕ} (hn : 0 < n) (r : ℕ) {a b : ℂ}
    (hab : ‖a * b‖ < 1) :
    Summable (ch09ResidueTerm n r a b) := by
  have h2n_ne : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  by_cases ha : a = 0
  · subst ha
    refine summable_of_ne_finset_zero (s := ({0, -1} : Finset ℤ)) (fun k hk => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk0 : k ≠ 0 := hk.1
    have hk1 : k + 1 ≠ 0 := by have := hk.2; omega
    have hmul : k * (k + 1) ≠ 0 := mul_ne_zero hk0 hk1
    dsimp [ch09ResidueTerm]
    split_ifs
    · have hexp : (((k * (k + 1) : ℤ) : ℂ) / (2 * (n : ℂ))) ≠ 0 :=
        div_ne_zero (Int.cast_ne_zero.mpr hmul) h2n_ne
      rw [Complex.zero_cpow hexp, zero_mul]
    · rfl
  · by_cases hb : b = 0
    · subst hb
      refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) (fun k hk => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k ≠ 0 := hk.1
      have hk1 : k - 1 ≠ 0 := by have := hk.2; omega
      have hmul : k * (k - 1) ≠ 0 := mul_ne_zero hk0 hk1
      dsimp [ch09ResidueTerm]
      split_ifs
      · have hexp : (((k * (k - 1) : ℤ) : ℂ) / (2 * (n : ℂ))) ≠ 0 :=
          div_ne_zero (Int.cast_ne_zero.mpr hmul) h2n_ne
        rw [Complex.zero_cpow hexp, mul_zero]
      · rfl
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      let f : ℤ → ℂ := ch09ResidueTerm n r a b
      have hbound : ∀ k : ℤ,
          ‖f k‖ ≤ ‖a * b‖ ^ (((k : ℝ) ^ 2) / (2 * (n : ℝ))) *
            (‖a‖ ^ ((k : ℝ) / (2 * (n : ℝ))) * ‖b‖ ^ (-(k : ℝ) / (2 * (n : ℝ)))) := by
        intro k
        dsimp [f, ch09ResidueTerm]
        split_ifs
        · rw [norm_mul]
          have hc1 : (((k * (k + 1) : ℤ) : ℂ) / (2 * (n : ℂ))) =
              ((((k : ℝ) ^ 2) / (2 * (n : ℝ)) + (k : ℝ) / (2 * (n : ℝ)) : ℝ) : ℂ) := by
            push_cast; ring
          have hc2 : (((k * (k - 1) : ℤ) : ℂ) / (2 * (n : ℂ))) =
              ((((k : ℝ) ^ 2) / (2 * (n : ℝ)) + -(k : ℝ) / (2 * (n : ℝ)) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hc1, hc2, norm_cpow_ofReal ha, norm_cpow_ofReal hb,
            Real.rpow_add ha_pos, Real.rpow_add hb_pos, norm_mul,
            Real.mul_rpow ha_pos.le hb_pos.le]
          linarith
        · rw [norm_zero]
          positivity
      rw [← eInt.summable_iff (f := f)]
      have h1 : Summable (fun j : ℕ => (f ∘ eInt) (Sum.inl j)) := by
        set C1 : ℝ := ‖a‖ ^ ((1 : ℝ) / (2 * (n : ℝ))) * ‖b‖ ^ ((-1 : ℝ) / (2 * (n : ℝ)))
        have hC1_nn : 0 ≤ C1 :=
          mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hb_pos.le _)
        have hg1 := summable_gaussian_real (C := C1) (norm_nonneg (a * b)) hab hC1_nn hn
        refine Summable.of_norm_bounded hg1 (fun j => ?_)
        have hb1 := hbound (j : ℤ)
        dsimp [eInt]
        rw [Int.cast_natCast] at hb1
        have hC1 : ‖a‖ ^ ((j : ℝ) / (2 * (n : ℝ))) * ‖b‖ ^ (-(j : ℝ) / (2 * (n : ℝ))) =
            C1 ^ j := by
          dsimp [C1]
          rw [mul_pow, ← Real.rpow_natCast (‖a‖ ^ _) j, ← Real.rpow_natCast (‖b‖ ^ _) j,
            ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hb_pos.le]
          congr 2 <;> ring
        rwa [hC1] at hb1
      have h2 : Summable (fun j : ℕ => (f ∘ eInt) (Sum.inr j)) := by
        set C2 : ℝ := ‖a‖ ^ ((-1 : ℝ) / (2 * (n : ℝ))) * ‖b‖ ^ ((1 : ℝ) / (2 * (n : ℝ)))
        have hC2_nn : 0 ≤ C2 :=
          mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hb_pos.le _)
        have hg2 := (summable_nat_add_iff 1).mpr
          (summable_gaussian_real (C := C2) (norm_nonneg (a * b)) hab hC2_nn hn)
        refine Summable.of_norm_bounded hg2 (fun j => ?_)
        have hb2 := hbound (-((j : ℤ) + 1))
        dsimp [eInt]
        have hcast : ((-((j : ℤ) + 1) : ℤ) : ℝ) = -((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, neg_sq] at hb2
        have hC2 : ‖a‖ ^ (-((j + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) *
            ‖b‖ ^ (- -((j + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) = C2 ^ (j + 1) := by
          dsimp [C2]
          rw [mul_pow, ← Real.rpow_natCast (‖a‖ ^ _) (j + 1),
            ← Real.rpow_natCast (‖b‖ ^ _) (j + 1),
            ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hb_pos.le]
          congr 2 <;> ring
        rwa [hC2] at hb2
      exact (summable_sum_compl h1 h2).1

private lemma residue_one_zero_eq_theta (a b : ℂ) (k : ℤ) :
    ch09ResidueTerm 1 0 a b k =
      a ^ (k * (k + 1) / 2).toNat * b ^ (k * (k - 1) / 2).toNat := by
  dsimp [ch09ResidueTerm]
  have hmod : k % (1 : ℤ) = (0 : ℤ) := Int.emod_one k
  rw [if_pos hmod]
  have he1 : (((k * (k + 1) : ℤ) : ℂ) / (2 * ((1 : ℕ) : ℂ))) = ((triPlus k : ℕ) : ℂ) := by
    have h2 := congrArg (Int.cast (R := ℂ)) (two_mul_triPlus k).symm
    push_cast at h2 ⊢
    linear_combination (1 / 2 : ℂ) * h2
  have he2 : (((k * (k - 1) : ℤ) : ℂ) / (2 * ((1 : ℕ) : ℂ))) = ((triMinus k : ℕ) : ℂ) := by
    have h2 := congrArg (Int.cast (R := ℂ)) (two_mul_triMinus k).symm
    push_cast at h2 ⊢
    linear_combination (1 / 2 : ℂ) * h2
  rw [he1, he2, Complex.cpow_natCast, Complex.cpow_natCast]
  rfl

/-! ### Step 4: `$d$-fold products of `tsum` over `Fin d → ℤ` and finite outer sum -/

private lemma tsum_prod_mul {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1 * g p.2) ∧
      (∑' x, f x) * (∑' y, g y) = ∑' p : ι × κ, f p.1 * g p.2 := by
  have hnorm : Summable (fun p : ι × κ => ‖f p.1 * g p.2‖) := by
    simp_rw [norm_mul]
    exact Summable.mul_of_nonneg hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfg : Summable (fun p : ι × κ => f p.1 * g p.2) := summable_norm_iff.mp hnorm
  exact ⟨hfg, tsum_mul_tsum_of_summable_norm hf.norm hg.norm⟩

private def eFinCons (d : ℕ) : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) where
  toFun p := Fin.cases p.1 p.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv p := by
    rcases p with ⟨x, w⟩
    ext
    · rfl
    · rfl
  right_inv v := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

private lemma tsum_pow_fin (d : ℕ) {g : ℤ → ℂ} (hg : Summable g) :
    Summable (fun v : Fin d → ℤ => ∏ i : Fin d, g (v i)) ∧
      (∑' k : ℤ, g k) ^ d = ∑' v : Fin d → ℤ, ∏ i : Fin d, g (v i) := by
  induction d with
  | zero =>
    have hs := hasSum_fintype (fun v : Fin 0 → ℤ => ∏ i : Fin 0, g (v i))
    refine ⟨hs.summable, ?_⟩
    rw [pow_zero, hs.tsum_eq]
    have huniq : (Finset.univ : Finset (Fin 0 → ℤ)) = {Fin.elim0} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    simp
  | succ d ih =>
    obtain ⟨hsum_d, htsum_d⟩ := ih
    obtain ⟨hprod, hmul_eq⟩ := tsum_prod_mul hg hsum_d
    let F : Fin (d + 1) → ℤ → ℂ := fun _ => g
    let P : (Fin (d + 1) → ℤ) → ℂ := fun v => ∏ i : Fin (d + 1), g (v i)
    have hcomp_eq : P ∘ eFinCons d = fun p : ℤ × (Fin d → ℤ) =>
        g p.1 * ∏ i : Fin d, g (p.2 i) := by
      ext ⟨x, w⟩
      dsimp [P, eFinCons]
      rw [Fin.prod_univ_succ]
      rfl
    have hsum_P : Summable P := by
      rw [← (eFinCons d).summable_iff (f := P), hcomp_eq]
      exact hprod
    refine ⟨hsum_P, ?_⟩
    rw [pow_succ', htsum_d, hmul_eq]
    have hpt_eq : ∀ p : ℤ × (Fin d → ℤ),
        g p.1 * (∏ i : Fin d, g (p.2 i)) = P (eFinCons d p) :=
      fun p => (congrFun hcomp_eq p).symm
    simp_rw [hpt_eq]
    exact (eFinCons d).tsum_eq P

private lemma summable_fintype_prod {α β : Type*} [Fintype α] [DecidableEq α]
    {H : α × β → ℂ} (hH : ∀ a : α, Summable (fun b : β => H (a, b))) :
    Summable H ∧ (∑' ab : α × β, H ab) = ∑ a : α, ∑' b : β, H (a, b) := by
  let Hslice : α → α × β → ℂ := fun a ab => if ab.1 = a then H ab else 0
  have hslice : ∀ a : α, Summable (Hslice a) ∧
      (∑' ab : α × β, Hslice a ab) = ∑' b : β, H (a, b) := by
    intro a
    let ι : β → α × β := fun b => (a, b)
    have hι : Function.Injective ι := fun b1 b2 h => (Prod.mk.inj h).2
    have hcomp : Hslice a ∘ ι = fun b : β => H (a, b) := by
      ext b; dsimp [Hslice, ι]; rw [if_pos rfl]
    have hout : ∀ ab ∉ Set.range ι, Hslice a ab = 0 := by
      intro ab hab
      dsimp [Hslice]
      split_ifs with h
      · exfalso; apply hab; exact ⟨ab.2, Prod.ext h.symm rfl⟩
      · rfl
    have hsupp : Function.support (Hslice a) ⊆ Set.range ι := by
      intro ab hab
      by_contra hnr
      exact hab (hout ab hnr)
    have hsum_a : Summable (Hslice a) := by
      rw [← hι.summable_iff hout, hcomp]
      exact hH a
    have htsum_a : (∑' ab : α × β, Hslice a ab) = ∑' b : β, H (a, b) := by
      rw [← hι.tsum_eq hsupp]
      exact tsum_congr (congrFun hcomp)
    exact ⟨hsum_a, htsum_a⟩
  have hdecomp : H = fun ab : α × β => ∑ a : α, Hslice a ab := by
    ext ⟨a0, b0⟩
    dsimp [Hslice]
    simp
  have hsum_fin : Summable (fun ab : α × β => ∑ a ∈ (Finset.univ : Finset α), Hslice a ab) :=
    summable_sum (fun a _ => (hslice a).1)
  have hsum_tot : Summable H := hdecomp ▸ hsum_fin
  refine ⟨hsum_tot, ?_⟩
  calc (∑' ab : α × β, H ab)
      = ∑' ab : α × β, ∑ a ∈ (Finset.univ : Finset α), Hslice a ab := by rw [hdecomp]
    _ = ∑ a : α, ∑' ab : α × β, Hslice a ab :=
          Summable.tsum_finsetSum (fun a _ => (hslice a).1)
    _ = ∑ a : α, ∑' b : β, H (a, b) :=
          Finset.sum_congr rfl (fun a _ => (hslice a).2)

/-! ### Step 5: The Circular Summation Lattice Injection -/

private abbrev GoodM (n : ℕ) : Type :=
  { m : Fin n → ℤ // 0 ≤ (∑ i : Fin n, m i) ∧ (∑ i : Fin n, m i) < (n : ℤ) }

private def gCirc {n : ℕ} (hn : 0 < n) (km : ℤ × GoodM n) : Fin n × (Fin n → ℤ) :=
  let K : ℤ := km.1
  let m : Fin n → ℤ := km.2.1
  let S : ℤ := ∑ i : Fin n, m i
  let c : ℤ := K - S
  let r_nat : ℕ := (c % (n : ℤ)).toNat
  have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  have hr_nn : 0 ≤ c % (n : ℤ) := Int.emod_nonneg c hn_z.ne'
  have hr_lt_z : c % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos c hn_z
  have hr_lt : r_nat < n := by
    have : ((r_nat : ℕ) : ℤ) < (n : ℤ) := by
      dsimp [r_nat]; rwa [Int.toNat_of_nonneg hr_nn]
    exact_mod_cast this
  (⟨r_nat, hr_lt⟩, fun i => (n : ℤ) * m i + c)

private lemma gCirc_fst_int {n : ℕ} (hn : 0 < n) (km : ℤ × GoodM n) :
    (((gCirc hn km).1 : ℕ) : ℤ) = (km.1 - ∑ i : Fin n, km.2.1 i) % (n : ℤ) := by
  have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  dsimp [gCirc]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hn_z.ne')

private lemma ediv_mul_add_of_bounds {n : ℤ} (hn : 0 < n) (d r : ℤ)
    (hr0 : 0 ≤ r) (hr1 : r < n) :
    (n * d + r) / n = d := by
  have h1 : (r + d * n) / n = r / n + d := Int.add_mul_ediv_right r d hn.ne'
  have h2 : r / n = 0 := Int.ediv_eq_zero_of_lt hr0 hr1
  have h3 : n * d + r = r + d * n := by ring
  rw [h3, h1, h2, zero_add]

private lemma gCirc_recover {n : ℕ} (hn : 0 < n) (km : ℤ × GoodM n) :
    let rv := gCirc hn km
    let Q : ℤ := ∑ i : Fin n, (rv.2 i / (n : ℤ))
    km.1 = Q + ((rv.1 : ℕ) : ℤ) ∧
      ∀ i : Fin n, km.2.1 i = rv.2 i / (n : ℤ) - Q / (n : ℤ) := by
  rcases km with ⟨K, ⟨m, hm0, hm1⟩⟩
  have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  set S : ℤ := ∑ i : Fin n, m i
  set c : ℤ := K - S
  set d : ℤ := c / (n : ℤ)
  set r : ℤ := c % (n : ℤ)
  have hc_div : (n : ℤ) * d + r = c := Int.mul_ediv_add_emod c (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg c hn_z.ne'
  have hr1 : r < (n : ℤ) := Int.emod_lt_of_pos c hn_z
  have hvi : ∀ i : Fin n, ((gCirc hn (K, ⟨m, hm0, hm1⟩)).2 i) / (n : ℤ) = m i + d := by
    intro i
    change ((n : ℤ) * m i + c) / (n : ℤ) = m i + d
    have hrew : (n : ℤ) * m i + c = (n : ℤ) * (m i + d) + r := by linarith
    rw [hrew]
    exact ediv_mul_add_of_bounds hn_z (m i + d) r hr0 hr1
  have hQ : (∑ i : Fin n, ((gCirc hn (K, ⟨m, hm0, hm1⟩)).2 i) / (n : ℤ)) =
      (n : ℤ) * d + S := by
    simp_rw [hvi, Finset.sum_add_distrib]
    have hconst : (∑ _i : Fin n, d) = (n : ℤ) * d := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    dsimp [S]
    ring
  have hr_eq : (((gCirc hn (K, ⟨m, hm0, hm1⟩)).1 : ℕ) : ℤ) = r :=
    gCirc_fst_int hn (K, ⟨m, hm0, hm1⟩)
  refine ⟨?_, fun i => ?_⟩
  · dsimp
    rw [hQ, hr_eq]
    dsimp [c] at hc_div
    linarith
  · dsimp
    rw [hvi i, hQ, ediv_mul_add_of_bounds hn_z d S hm0 hm1]
    ring

private lemma gCirc_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (gCirc hn) := by
  intro km1 km2 h
  have hr1 := gCirc_recover hn km1
  have hr2 := gCirc_recover hn km2
  dsimp at hr1 hr2
  rw [h] at hr1
  rcases km1 with ⟨K1, ⟨m1, hm1⟩⟩
  rcases km2 with ⟨K2, ⟨m2, hm2⟩⟩
  have hK : K1 = K2 := by linarith [hr1.1, hr2.1]
  have hm : m1 = m2 := by
    funext i
    have h1 := hr1.2 i
    have h2 := hr2.2 i
    dsimp at h1 h2
    linarith
  subst hK; subst hm
  rfl

private lemma gCirc_surj_on_good {n : ℕ} (hn : 0 < n) (rv : Fin n × (Fin n → ℤ))
    (hmod : ∀ i : Fin n, (rv.2 i) % (n : ℤ) = ((rv.1 : ℕ) : ℤ)) :
    rv ∈ Set.range (gCirc hn) := by
  rcases rv with ⟨r_fin, v⟩
  dsimp at hmod
  have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  set r : ℤ := ((r_fin : ℕ) : ℤ)
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hr1 : r < (n : ℤ) := Nat.cast_lt.mpr r_fin.2
  let q : Fin n → ℤ := fun i => v i / (n : ℤ)
  set Q : ℤ := ∑ i : Fin n, q i
  let K : ℤ := Q + r
  let m : Fin n → ℤ := fun i => q i - Q / (n : ℤ)
  have hS : (∑ i : Fin n, m i) = Q % (n : ℤ) := by
    dsimp [m]
    rw [Finset.sum_sub_distrib]
    have hconst : (∑ _i : Fin n, Q / (n : ℤ)) = (n : ℤ) * (Q / (n : ℤ)) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    have hdiv := Int.mul_ediv_add_emod Q (n : ℤ)
    dsimp [Q] at hdiv ⊢
    linarith
  have hm_bounds : 0 ≤ (∑ i : Fin n, m i) ∧ (∑ i : Fin n, m i) < (n : ℤ) := by
    rw [hS]
    exact ⟨Int.emod_nonneg Q hn_z.ne', Int.emod_lt_of_pos Q hn_z⟩
  refine ⟨(K, ⟨m, hm_bounds⟩), ?_⟩
  have hc : K - (∑ i : Fin n, m i) = (n : ℤ) * (Q / (n : ℤ)) + r := by
    rw [hS]
    dsimp [K]
    have hdiv := Int.mul_ediv_add_emod Q (n : ℤ)
    linarith
  ext i
  · have hfst := gCirc_fst_int hn (K, ⟨m, hm_bounds⟩)
    dsimp at hfst
    rw [hc] at hfst
    have hmod_r : ((n : ℤ) * (Q / (n : ℤ)) + r) % (n : ℤ) = r := by
      have h1 : (r + (Q / (n : ℤ)) * (n : ℤ)) % (n : ℤ) = r % (n : ℤ) :=
        Int.add_mul_emod_self_right r (Q / (n : ℤ)) (n : ℤ)
      have h2 : r % (n : ℤ) = r := Int.emod_eq_of_lt hr0 hr1
      have h3 : (n : ℤ) * (Q / (n : ℤ)) + r = r + (Q / (n : ℤ)) * (n : ℤ) := by ring
      rw [h3, h1, h2]
    rw [hmod_r] at hfst
    exact Nat.cast_injective (R := ℤ) hfst
  · dsimp [gCirc]
    rw [hc]
    dsimp [m, q]
    have hv_div := Int.mul_ediv_add_emod (v i) (n : ℤ)
    rw [hmod i] at hv_div
    dsimp [r] at hv_div ⊢
    linarith

private lemma prod_residue_on_gCirc {n : ℕ} (hn : 0 < n) (a b : ℂ) (km : ℤ × GoodM n) :
    (∏ i : Fin n, ch09ResidueTerm n ((gCirc hn km).1 : ℕ) a b ((gCirc hn km).2 i)) =
      (a ^ (km.1 * (km.1 + 1) / 2).toNat * b ^ (km.1 * (km.1 - 1) / 2).toNat) *
        ch09FTerm n (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)) km.2.1 := by
  rcases km with ⟨K, ⟨m, hm0, hm1⟩⟩
  set S : ℤ := ∑ i : Fin n, m i
  set c : ℤ := K - S
  set v : Fin n → ℤ := fun i => (n : ℤ) * m i + c
  have hv_mod : ∀ i : Fin n, v i % (n : ℤ) = (((gCirc hn (K, ⟨m, hm0, hm1⟩)).1 : ℕ) : ℤ) := by
    intro i
    rw [gCirc_fst_int hn (K, ⟨m, hm0, hm1⟩)]
    dsimp [v, c, S]
    have h1 : (K - ∑ j : Fin n, m j + m i * (n : ℤ)) % (n : ℤ) =
        (K - ∑ j : Fin n, m j) % (n : ℤ) :=
      Int.add_mul_emod_self_right _ (m i) (n : ℤ)
    have h2 : (n : ℤ) * m i + (K - ∑ j : Fin n, m j) =
        K - ∑ j : Fin n, m j + m i * (n : ℤ) := by ring
    rw [h2, h1]
  have hterm : ∀ i : Fin n,
      ch09ResidueTerm n ((gCirc hn (K, ⟨m, hm0, hm1⟩)).1 : ℕ) a b
          ((gCirc hn (K, ⟨m, hm0, hm1⟩)).2 i) =
        a ^ (((2 * triPlus (v i) : ℕ) : ℂ) / (2 * (n : ℂ))) *
          b ^ (((2 * triMinus (v i) : ℕ) : ℂ) / (2 * (n : ℂ))) := by
    intro i
    change ch09ResidueTerm n ((gCirc hn (K, ⟨m, hm0, hm1⟩)).1 : ℕ) a b (v i) = _
    dsimp [ch09ResidueTerm]
    rw [if_pos (hv_mod i)]
    have hp : ((v i * (v i + 1) : ℤ) : ℂ) = ((2 * triPlus (v i) : ℕ) : ℂ) := by
      have h := congrArg (Int.cast (R := ℂ)) (two_mul_triPlus (v i)).symm
      simpa using h
    have hm_eq : ((v i * (v i - 1) : ℤ) : ℂ) = ((2 * triMinus (v i) : ℕ) : ℂ) := by
      have h := congrArg (Int.cast (R := ℂ)) (two_mul_triMinus (v i)).symm
      simpa using h
    rw [hp, hm_eq]
  simp_rw [hterm]
  have h2n_cast : (2 * (n : ℂ)) = ((2 * n : ℕ) : ℂ) := by push_cast; ring
  simp_rw [h2n_cast]
  rw [Finset.prod_mul_distrib,
    finset_prod_cpow_nonneg_div Finset.univ a (fun i => 2 * triPlus (v i)) (by omega : 0 < 2 * n),
    finset_prod_cpow_nonneg_div Finset.univ b (fun i => 2 * triMinus (v i)) (by omega : 0 < 2 * n)]
  dsimp [ch09FTerm]
  rw [if_pos ⟨hm0, hm1⟩]
  set E_int : ℤ := (n : ℤ) * (∑ i : Fin n, (m i) ^ 2) - S ^ 2
  have hE_nn : 0 ≤ E_int := cauchy_schwarz_int m
  set E : ℕ := E_int.toNat
  have hE_cast : (E : ℤ) = E_int := Int.toNat_of_nonneg hE_nn
  change a ^ (((∑ i : Fin n, 2 * triPlus (v i) : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) *
      b ^ (((∑ i : Fin n, 2 * triMinus (v i) : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) =
    (a ^ (triPlus K) * b ^ (triMinus K)) * ((a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)) ^ E)
  rw [mul_pow, cpow_half_pow_nat a E, cpow_half_pow_nat b E]
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha_nat : a ^ (triPlus K) = a ^ (((2 * n * triPlus K : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) := by
    rw [← Complex.cpow_natCast a (triPlus K)]
    congr 1; push_cast; field_simp [hn_c]
  have hb_nat : b ^ (triMinus K) = b ^ (((2 * n * triMinus K : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) := by
    rw [← Complex.cpow_natCast b (triMinus K)]
    congr 1; push_cast; field_simp [hn_c]
  have ha_E : a ^ ((E : ℂ) / 2) = a ^ (((n * E : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) := by
    congr 1; push_cast; field_simp [hn_c]
  have hb_E : b ^ ((E : ℂ) / 2) = b ^ (((n * E : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) := by
    congr 1; push_cast; field_simp [hn_c]
  have hrew_rhs :
      (a ^ (triPlus K) * b ^ (triMinus K)) * (a ^ ((E : ℂ) / 2) * b ^ ((E : ℂ) / 2)) =
        (a ^ (triPlus K) * a ^ ((E : ℂ) / 2)) * (b ^ (triMinus K) * b ^ ((E : ℂ) / 2)) := by
    ring
  rw [hrew_rhs, ha_nat, ha_E, hb_nat, hb_E,
    cpow_nonneg_div_add a (by omega : 0 < 2 * n),
    cpow_nonneg_div_add b (by omega : 0 < 2 * n)]
  -- Match the natural-number numerators via integer algebra
  have hsum_v : (∑ i : Fin n, v i) = (n : ℤ) * K := by
    dsimp [v]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc_sum : (∑ _i : Fin n, c) = (n : ℤ) * c := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc_sum]
    dsimp [c, S]
    ring
  have hsum_v2 : (∑ i : Fin n, (v i) ^ 2) =
      (n : ℤ) ^ 2 * (∑ i : Fin n, (m i) ^ 2) + (n : ℤ) * K ^ 2 - (n : ℤ) * S ^ 2 := by
    have hexp_sq : ∀ i : Fin n,
        (v i) ^ 2 = (n : ℤ) ^ 2 * (m i) ^ 2 + (2 * (n : ℤ) * c) * m i + c ^ 2 := by
      intro i; dsimp [v]; ring
    simp_rw [hexp_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc2_sum : (∑ _i : Fin n, c ^ 2) = (n : ℤ) * c ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc2_sum]
    dsimp [c, S]
    ring
  have hnum_plus : (∑ i : Fin n, 2 * triPlus (v i)) = 2 * n * triPlus K + n * E := by
    have hz : (((∑ i : Fin n, 2 * triPlus (v i) : ℕ)) : ℤ) =
        ((2 * n * triPlus K + n * E : ℕ) : ℤ) := by
      push_cast
      have h1 : (∑ i : Fin n, (2 : ℤ) * (triPlus (v i) : ℤ)) =
          (∑ i : Fin n, (v i) ^ 2) + (∑ i : Fin n, v i) := by
        simp_rw [two_mul_triPlus]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hK2 := two_mul_triPlus K
      rw [h1, hsum_v2, hsum_v, hE_cast]
      dsimp [E_int]
      linear_combination (n : ℤ) * (by linear_combination -hK2 : K * (K + 1) = 2 * (triPlus K : ℤ))
    exact Int.ofNat.inj hz
  have hnum_minus : (∑ i : Fin n, 2 * triMinus (v i)) = 2 * n * triMinus K + n * E := by
    have hz : (((∑ i : Fin n, 2 * triMinus (v i) : ℕ)) : ℤ) =
        ((2 * n * triMinus K + n * E : ℕ) : ℤ) := by
      push_cast
      have h1 : (∑ i : Fin n, (2 : ℤ) * (triMinus (v i) : ℤ)) =
          (∑ i : Fin n, (v i) ^ 2) - (∑ i : Fin n, v i) := by
        simp_rw [two_mul_triMinus]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hK2 := two_mul_triMinus K
      rw [h1, hsum_v2, hsum_v, hE_cast]
      dsimp [E_int]
      linear_combination (n : ℤ) * (by linear_combination -hK2 : K * (K - 1) = 2 * (triMinus K : ℤ))
    exact Int.ofNat.inj hz
  rw [hnum_plus, hnum_minus]

end Entry911aHelpers

theorem solution (n : ℕ) (hn : 0 < n) (a b : ℂ) (hab : ‖a * b‖ < 1) :
    (∀ r ∈ Finset.range n, Summable (ch09ResidueTerm n r a b)) ∧
    Summable (fun k : ℤ => a ^ (k * (k + 1) / 2).toNat *
      b ^ (k * (k - 1) / 2).toNat) ∧
    HasSum (ch09FTerm n (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)))
      (ch09Factor n (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ))) ∧
    (∑ r ∈ Finset.range n, (∑' k : ℤ, ch09ResidueTerm n r a b k) ^ n) =
      ramanujanTheta a b * ch09Factor n (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)) := by
  have hres_sum : ∀ r : ℕ, Summable (ch09ResidueTerm n r a b) :=
    fun r => summable_ch09ResidueTerm hn r hab
  have htheta_sum : Summable (fun k : ℤ => a ^ (k * (k + 1) / 2).toNat *
      b ^ (k * (k - 1) / 2).toNat) := by
    have h10 := summable_ch09ResidueTerm (by norm_num : 0 < 1) 0 hab
    exact h10.congr (residue_one_zero_eq_theta a b)
  set t : ℂ := a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)
  let H : Fin n × (Fin n → ℤ) → ℂ :=
    fun rv => ∏ i : Fin n, ch09ResidueTerm n (rv.1 : ℕ) a b (rv.2 i)
  have hH_row : ∀ r : Fin n, Summable (fun v : Fin n → ℤ => H (r, v)) :=
    fun r => (tsum_pow_fin n (hres_sum (r : ℕ))).1
  obtain ⟨hH_sum, hH_tsum⟩ := summable_fintype_prod hH_row
  have hH_out : ∀ rv ∉ Set.range (gCirc hn), H rv = 0 := by
    intro rv hnr
    by_cases hmod : ∀ i : Fin n, (rv.2 i) % (n : ℤ) = ((rv.1 : ℕ) : ℤ)
    · exfalso; exact hnr (gCirc_surj_on_good hn rv hmod)
    · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, (rv.2 i0) % (n : ℤ) ≠ ((rv.1 : ℕ) : ℤ) :=
        Classical.not_forall.mp hmod
      dsimp [H]
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      dsimp [ch09ResidueTerm]
      exact if_neg hi0
  have hH_supp : Function.support H ⊆ Set.range (gCirc hn) := by
    intro rv hrv
    by_contra hnr
    exact hrv (hH_out rv hnr)
  have hcomp_sum : Summable (H ∘ gCirc hn) :=
    ((gCirc_injective hn).summable_iff hH_out).mpr hH_sum
  -- Deduce Summable (ch09FTerm n t) from the K = 0 slice of H ∘ gCirc
  let ι0 : GoodM n → ℤ × GoodM n := fun m => (0, m)
  have hι0_inj : Function.Injective ι0 := fun m1 m2 h => (Prod.mk.inj h).2
  have hslice0_sum : Summable ((H ∘ gCirc hn) ∘ ι0) :=
    hcomp_sum.comp_injective (f := H ∘ gCirc hn) hι0_inj
  have hslice0_eq : ((H ∘ gCirc hn) ∘ ι0) = fun m : GoodM n => ch09FTerm n t m.1 := by
    ext m
    dsimp [H, ι0]
    rw [prod_residue_on_gCirc hn a b (0, m)]
    simp [t]
  have hGoodM_sum : Summable (ch09FTerm n t ∘ (Subtype.val : GoodM n → (Fin n → ℤ))) := by
    change Summable (fun m : GoodM n => ch09FTerm n t m.1)
    rwa [← hslice0_eq]
  have hF_out : ∀ m ∉ Set.range (Subtype.val : GoodM n → (Fin n → ℤ)), ch09FTerm n t m = 0 := by
    intro m hnm
    have hcond : ¬ (0 ≤ (∑ i : Fin n, m i) ∧ (∑ i : Fin n, m i) < (n : ℤ)) := by
      intro hc
      exact hnm ⟨⟨m, hc⟩, rfl⟩
    dsimp [ch09FTerm]
    exact if_neg hcond
  have hF_supp : Function.support (ch09FTerm n t) ⊆
      Set.range (Subtype.val : GoodM n → (Fin n → ℤ)) := by
    intro m hm
    by_contra hnm
    exact hm (hF_out m hnm)
  have hF_sum : Summable (ch09FTerm n t) :=
    (Subtype.val_injective.summable_iff hF_out).mp hGoodM_sum
  have hF_hasSum : HasSum (ch09FTerm n t) (ch09Factor n t) := hF_sum.hasSum
  refine ⟨fun r _ => hres_sum r, htheta_sum, hF_hasSum, ?_⟩
  -- Assemble the circular summation identity
  rw [← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (∑' k : ℤ, ch09ResidueTerm n r a b k) ^ n) n]
  have hpow_eq : ∀ r : Fin n,
      (∑' k : ℤ, ch09ResidueTerm n (r : ℕ) a b k) ^ n = ∑' v : Fin n → ℤ, H (r, v) :=
    fun r => (tsum_pow_fin n (hres_sum (r : ℕ))).2
  simp_rw [hpow_eq]
  rw [← hH_tsum, ← (gCirc_injective hn).tsum_eq hH_supp]
  have hpt : ∀ km : ℤ × GoodM n,
      H (gCirc hn km) =
        (a ^ (km.1 * (km.1 + 1) / 2).toNat * b ^ (km.1 * (km.1 - 1) / 2).toNat) *
          (ch09FTerm n t km.2.1) :=
    prod_residue_on_gCirc hn a b
  simp_rw [hpt]
  have hGoodM_sum' : Summable (fun m : GoodM n => ch09FTerm n t m.1) := hGoodM_sum
  rw [← (tsum_prod_mul htheta_sum hGoodM_sum').2]
  have hGoodM_tsum : (∑' m : GoodM n, ch09FTerm n t m.1) = ch09Factor n t := by
    dsimp [ch09Factor]
    exact Subtype.val_injective.tsum_eq hF_supp
  rw [hGoodM_tsum]
  rfl
