-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_core_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T03:55:50.510934+00:00
-- url     : https://prove2.me/submissions/b3782c86-58d4-4a56-b47f-39127078e7dd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_1c.hex_82.Thm_Helfgott_etaTwo_second_case_typeI_II_book
import Theorems.hex_11.hex_7b.Thm_Helfgott_etaTwo_second_case_bridge_book
open MeasureTheory
open Real
open scoped BigOperators Classical
open Helfgott

set_option maxHeartbeats 4000000

-- circle-form approximation predicate (platform statements avoid `Approx2`)
def Approx2c (α x δ : ℝ) (a : ℤ) (q : ℕ) (Q0 : ℝ) : Prop :=
  1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
    α + α = (((a : ℝ) / (q : ℝ) + δ / x : ℝ) : AddCircle (1 : ℝ)) ∧
    |δ / x| ≤ 1 / ((q : ℝ) * Q0) ∧ (q : ℝ) ≤ Q0

lemma exists_approx2c (α : ℝ) {x : ℝ} (hx : 0 < x) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (δ : ℝ) (a : ℤ) (q : ℕ), Approx2c α x δ a q Q := by
  set n := ⌊Q⌋₊ with hn_def
  have hn : 0 < n := Nat.floor_pos.2 hQ
  obtain ⟨r, hr, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le (2 * α) hn
  have hq1 : 1 ≤ r.den := r.den_pos
  have hq0 : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hq1
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  refine ⟨x * (2 * α - (r.num : ℝ) / (r.den : ℝ)), r.num, r.den, hq1, ?_, ?_, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]; exact r.reduced
  · have htwo : α + α = (((2 : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [show (2 : ℝ) * α = α + α by ring, AddCircle.coe_add]
    have hdiv : x * (2 * α - (r.num : ℝ) / (r.den : ℝ)) / x = 2 * α - (r.num : ℝ) / (r.den : ℝ) :=
      mul_div_cancel_left₀ _ (ne_of_gt hx)
    have hsum : (r.num : ℝ) / (r.den : ℝ) + x * (2 * α - (r.num : ℝ) / (r.den : ℝ)) / x = 2 * α := by
      rw [hdiv]; ring
    rw [hsum]; exact htwo
  · have hdiv : x * (2 * α - (r.num : ℝ) / (r.den : ℝ)) / x = 2 * α - (r.num : ℝ) / (r.den : ℝ) :=
      mul_div_cancel_left₀ _ (ne_of_gt hx)
    rw [hdiv, ← hcast]
    refine hr.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm (r.den : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one Q).le hq0.le
  · exact le_trans (by exact_mod_cast hrden) (Nat.floor_le (by linarith))

lemma exc_gap {α x δ δ' Q Q' : ℝ} {a a' : ℤ} {q q' : ℕ} (h : Approx2c α x δ a q Q)
    (h' : Approx2c α x δ' a' q' Q') (hne : q ≠ q') :
    1 / ((q : ℝ) * q') ≤ |δ / x - δ' / x| := by
  obtain ⟨hq, hcop, hk, -, -⟩ := h
  obtain ⟨hq', hcop', hk', -, -⟩ := h'
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hs : (((a : ℝ) / (q : ℝ) + δ / x : ℝ) : AddCircle (1 : ℝ)) =
      (((a' : ℝ) / (q' : ℝ) + δ' / x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← hk, ← hk']
  have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hs
  obtain ⟨k, hk2⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hk2' : (k : ℝ) = (a : ℝ) / (q : ℝ) + δ / x - ((a' : ℝ) / (q' : ℝ) + δ' / x) := by
    simpa using hk2
  set N : ℤ := k * (q : ℤ) * (q' : ℤ) - a * (q' : ℤ) + a' * (q : ℤ) with hN
  have hN0 : N ≠ 0 := by
    intro hNz
    have hz : k * (q : ℤ) * (q' : ℤ) - a * (q' : ℤ) + a' * (q : ℤ) = 0 := by
      simpa [hN] using hNz
    have h1 : (q : ℤ) ∣ (q' : ℤ) := by
      have hd : (q : ℤ) ∣ a * (q' : ℤ) := by
        refine ⟨a' + k * (q' : ℤ), ?_⟩
        linear_combination -hz
      exact hcop.symm.dvd_of_dvd_mul_left hd
    have h2 : (q' : ℤ) ∣ (q : ℤ) := by
      have hd : (q' : ℤ) ∣ a' * (q : ℤ) := by
        refine ⟨a - k * (q : ℤ), ?_⟩
        linear_combination hz
      exact hcop'.symm.dvd_of_dvd_mul_left hd
    have hd1 : q ∣ q' := by exact_mod_cast h1
    have hd2 : q' ∣ q := by exact_mod_cast h2
    exact hne (Nat.dvd_antisymm hd1 hd2)
  have hsub : δ / x - δ' / x = (k : ℝ) - (a : ℝ) / (q : ℝ) + (a' : ℝ) / (q' : ℝ) := by
    linarith [hk2']
  have e2 : (k : ℝ) - (a : ℝ) / (q : ℝ) + (a' : ℝ) / (q' : ℝ) =
      (N : ℝ) / ((q : ℝ) * q') := by
    simp only [hN]; push_cast
    field_simp
    first | ring | skip
  rw [hsub, e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * q')]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.one_le_abs hN0

lemma exc_split {α T δ δ' Q0 : ℝ} {a a' : ℤ} {q q' : ℕ} (hT : 1 ≤ T)
    (h : Approx2c α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hq : T / 6 < (q : ℝ))
    (h' : Approx2c α (T ^ 3) δ' a' q' Q0) :
    T / 6 < (q' : ℝ) ∨
      ((q' : ℝ) ≤ T / 6 ∧ 8 < |δ'| ∧ 8 * (T / 6) < |δ'| * (q' : ℝ)) ∨
      ((q' : ℝ) ≤ T / 6 ∧ Approx2c α (T ^ 3) δ' a' q' (3 / 4 * T ^ 2) ∧
        2 * (T / 6) * (1 - (T / 6) / (3 / 4 * T ^ 2)) ≤ |δ'| * (q' : ℝ) / 4) := by
  rcases lt_or_ge (T / 6) (q' : ℝ) with h1 | h1
  · exact Or.inl h1
  right
  have hT0 : 0 < T := by linarith
  have hx : 0 < T ^ 3 := by positivity
  obtain ⟨hq'1, hcop', hk', hδQ0, hqQ0⟩ := h'
  have hq'0 : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
  rcases lt_or_ge (8 * (T / 6)) (|δ'| * (q' : ℝ)) with h2 | h2
  · left
    refine ⟨h1, ?_, h2⟩
    by_contra h3; push Not at h3
    have h4 : |δ'| * (q' : ℝ) ≤ 8 * (T / 6) := mul_le_mul h3 h1 hq'0.le (by norm_num)
    linarith
  right
  have happ : Approx2c α (T ^ 3) δ' a' q' (3 / 4 * T ^ 2) := by
    refine ⟨hq'1, hcop', hk', ?_, by nlinarith⟩
    rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity)]
    have h5 : |δ'| * (q' : ℝ) * (3 / 4 * T ^ 2) ≤ 8 * (T / 6) * (3 / 4 * T ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have e : 8 * (T / 6) * (3 / 4 * T ^ 2) = 1 * T ^ 3 := by ring
    linarith [show |δ'| * ((q' : ℝ) * (3 / 4 * T ^ 2)) = |δ'| * (q' : ℝ) * (3 / 4 * T ^ 2) by ring]
  refine ⟨h1, happ, ?_⟩
  have hne : q ≠ q' := by
    intro he; rw [he] at hq; linarith
  have hgap := exc_gap h happ hne
  obtain ⟨hq1, -, -, hδQ, hqQ⟩ := h
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set Q := 3 / 4 * T ^ 2 with hQdef
  have hQ0 : 0 < Q := by positivity
  have htri : |δ / T ^ 3 - δ' / T ^ 3| ≤ 1 / ((q : ℝ) * Q) + |δ'| / T ^ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div (δ') _, abs_of_pos hx]; linarith
  have key : 1 / ((q : ℝ) * q') - 1 / ((q : ℝ) * Q) ≤ |δ'| / T ^ 3 := by linarith
  have e1 : 1 / ((q : ℝ) * (q' : ℝ)) - 1 / ((q : ℝ) * Q) = (Q - q') / ((q : ℝ) * q' * Q) := by
    field_simp
  rw [e1] at key
  have hQq' : (q' : ℝ) ≤ Q := by simp only [hQdef]; nlinarith
  have k2 : (Q - q') / (Q * (q' : ℝ) * Q) ≤ (Q - q') / ((q : ℝ) * q' * Q) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqQ hq'0.le) hQ0.le
  have k3 : (Q - q') / (Q * (q' : ℝ) * Q) ≤ |δ'| / T ^ 3 := k2.trans key
  rw [div_le_div_iff₀ (by positivity) hx] at k3
  have hT3 : T ^ 3 = 8 * (T / 6) * Q := by simp only [hQdef]; ring
  rw [hT3] at k3
  have k4 : 8 * (T / 6) * (Q - q') ≤ |δ'| * (q' : ℝ) * Q := by
    have e2 : (Q - q') * (8 * (T / 6) * Q) = 8 * (T / 6) * (Q - q') * Q := by ring
    rw [e2] at k3
    have e3 : |δ'| * (Q * (q' : ℝ) * Q) = |δ'| * (q' : ℝ) * Q * Q := by ring
    rw [e3] at k3
    exact le_of_mul_le_mul_right k3 hQ0
  have k5 : 8 * (T / 6) * (Q - T / 6) ≤ 8 * (T / 6) * (Q - q') :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : 2 * (T / 6) * (1 - T / 6 / Q) = 8 * (T / 6) * (Q - T / 6) / Q / 4 := by
    field_simp; ring
  rw [e4, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma exp_six_tenths_le : rexp 0.6 ≤ 1.8223 := by
  have h := Real.exp_bound' (x := 0.6) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_fifteen_six_le : rexp 15.6 ≤ 6e6 := by
  have h1 : rexp 15.6 = rexp 1 ^ 15 * rexp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have h15 : rexp 1 ^ 15 ≤ 2.7182818286 ^ 15 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 15
  rw [h1]
  calc rexp 1 ^ 15 * rexp 0.6 ≤ 2.7182818286 ^ 15 * 1.8223 :=
        mul_le_mul h15 exp_six_tenths_le (Real.exp_pos _).le (by positivity)
    _ ≤ 6e6 := by norm_num

lemma fifteen_six_le_log {T : ℝ} (hT : 6e6 ≤ T) : 15.6 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_fifteen_six_le.trans hT

lemma sqrt_ge_2449 {T : ℝ} (hT : 6e6 ≤ T) : 2449 ≤ √T := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

lemma sqrt_ge_log_sq {T : ℝ} (hT : 1 ≤ T) : Real.log T ^ 2 / 16 ≤ √T := by
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  have h1 : √T = rexp (Real.log T / 4) ^ 2 := by
    rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT0]; ring_nf
  have h2 := Real.add_one_le_exp (Real.log T / 4)
  rw [h1]
  have : 0 ≤ Real.log T / 4 + 1 := by linarith
  nlinarith

lemma T3_rpow {T : ℝ} (hT : 0 < T) :
    (T ^ 3) ^ (1 / 3 : ℝ) = T ∧ (T ^ 3) ^ (2 / 3 : ℝ) = T ^ 2 ∧
      (T ^ 3) ^ (5 / 6 : ℝ) = T ^ 2 * √T := by
  have h3 : (T ^ 3) ^ (1 / 3 : ℝ) = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  refine ⟨h3, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  · have h23 : (T ^ 3) ^ (2 / 3 : ℝ) = T ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
    have h16 : (T ^ 3) ^ (1 / 6 : ℝ) = √T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow]; norm_num
    rw [show (5 / 6 : ℝ) = 2 / 3 + 1 / 6 by norm_num,
      Real.rpow_add (by positivity : (0 : ℝ) < T ^ 3), h23, h16]

theorem solution (T δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hT : 6e6 ≤ T)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / (T ^ 3) : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2)
    (hδ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqT : T / 6 < (q : ℝ)) :
    ‖coordinatedExpSum etaTwo (T ^ 3) α‖ ≤
      1.4341 * (T ^ 2 * √T) * (Real.log T * √(Real.log T)) + 3702 * Real.log T * T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hz3 : (2.16e20 : ℝ) ≤ T ^ 3 := by
    have h3 : (6e6 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6e6) hT 3
    have h6 : (6e6 : ℝ) ^ 3 = 2.16e20 := by norm_num
    linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hL0 : 0 ≤ L := by linarith
  have hsL : 3.9496 ≤ √L := by rw [Real.le_sqrt (by norm_num) hL0]; linarith
  have hsT := sqrt_ge_2449 hT
  have hsT2 := sqrt_ge_log_sq (show 1 ≤ T by linarith)
  have hP : 0 ≤ T ^ 2 * √T := by positivity
  have hLL : 0 ≤ L * √L := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ((t : ℝ) : AddCircle (1 : ℝ)) = α := by
    simpa using QuotientAddGroup.mk_surjective α
  subst ht
  obtain ⟨δ', a', q', h'⟩ := exists_approx2c t (x := T ^ 3) (by positivity)
    (Q := T ^ 2 / 349) (by nlinarith)
  have hfin : ∀ X : ℝ, X ≤ (0.0717 * L ^ 2 + 3199.9 * L + 8471.0) * T ^ 2 +
      1.413 * (L * √L) * (T ^ 2 * √T) + 3 * (3 * L) →
      X ≤ 1.4341 * (T ^ 2 * √T) * (L * √L) + 3702 * L * T ^ 2 := by
    intro X hX
    refine hX.trans ?_
    have hs : 0.0717 * L ^ 2 + 8471.0 + 9 * L / T ^ 2 ≤ 502.1 * L + 0.0211 * (L * √L) * √T := by
      have h9 : 9 * L / T ^ 2 ≤ 0.8 := by
        have hLT : L ≤ T := by have := Real.log_le_sub_one_of_pos hT0; linarith
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h1 : 0.0211 * (L * √L) * √T ≥ 0.08333 * L * √T := by
        have := mul_le_mul_of_nonneg_left hsL hL0
        nlinarith [Real.sqrt_nonneg T]
      have h2 : 0.08333 * L * √T ≥ 0.08333 * L * (2449 / 2 + L ^ 2 / 32) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      nlinarith [mul_nonneg hL0 (sq_nonneg L), sq_nonneg (L - 27)]
    have hT2 : 0 < T ^ 2 := by positivity
    have e9 : 3 * (3 * L) = 9 * L / T ^ 2 * T ^ 2 := by field_simp; ring
    have e1 : 0.0211 * (L * √L) * √T * T ^ 2 = 0.0211 * (L * √L) * (T ^ 2 * √T) := by ring
    nlinarith [mul_le_mul_of_nonneg_right hs hT2.le]
  have h0 : Approx2c t (T ^ 3) δ a q (3 / 4 * T ^ 2) := ⟨hq1, hcop, happrox, hδ, hqQ⟩
  rcases exc_split (T := T) (δ := δ) (δ' := δ') (Q0 := T ^ 2 / 349) (hT := by linarith) h0 hqT h' with
    ha | hb | hc
  · obtain ⟨r1, r2, r3⟩ := T3_rpow hT0
    have hzQ : (q' : ℝ) ≤ (T ^ 3) ^ (2 / 3 : ℝ) / 349 := by rw [r2]; exact h'.2.2.2.2
    have hzδ : |δ' / (T ^ 3)| ≤ 1 / ((q' : ℝ) * ((T ^ 3) ^ (2 / 3 : ℝ) / 349)) := by
      rw [r2]; exact h'.2.2.2.1
    have hcase : ((T ^ 3) ^ (1 / 3 : ℝ) / 6 < (q' : ℝ)) ∨
        ((q' : ℝ) ≤ (T ^ 3) ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ'| ∧
          8 * ((T ^ 3) ^ (1 / 3 : ℝ) / 6) < |δ'| * (q' : ℝ)) := by
      left; rw [r1]; exact ha
    have hchild := etaTwo_second_case_typeI_II_book (T ^ 3) δ' a' q' (((t : ℝ) : AddCircle (1 : ℝ))) hz3 h'.2.2.1
      h'.1 h'.2.1 hzQ hzδ hcase
    rw [r1] at hchild
    rw [← hLdef] at hchild
    exact hfin _ hchild
  · obtain ⟨r1, r2, r3⟩ := T3_rpow hT0
    have hzQ : (q' : ℝ) ≤ (T ^ 3) ^ (2 / 3 : ℝ) / 349 := by rw [r2]; exact h'.2.2.2.2
    have hzδ : |δ' / (T ^ 3)| ≤ 1 / ((q' : ℝ) * ((T ^ 3) ^ (2 / 3 : ℝ) / 349)) := by
      rw [r2]; exact h'.2.2.2.1
    have hcase : ((T ^ 3) ^ (1 / 3 : ℝ) / 6 < (q' : ℝ)) ∨
        ((q' : ℝ) ≤ (T ^ 3) ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ'| ∧
          8 * ((T ^ 3) ^ (1 / 3 : ℝ) / 6) < |δ'| * (q' : ℝ)) := by
      right; rw [r1]; exact hb
    have hchild := etaTwo_second_case_typeI_II_book (T ^ 3) δ' a' q' (((t : ℝ) : AddCircle (1 : ℝ))) hz3 h'.2.2.1
      h'.1 h'.2.1 hzQ hzδ hcase
    rw [r1] at hchild
    rw [← hLdef] at hchild
    exact hfin _ hchild
  · obtain ⟨hq6, happ3, hlow⟩ := hc
    obtain ⟨hq1', hcop', hk', hδ3, hqQ3⟩ := happ3
    obtain ⟨r1, r2, r3⟩ := T3_rpow hT0
    have hzQ3 : (q' : ℝ) ≤ 3 / 4 * (T ^ 3) ^ (2 / 3 : ℝ) := by rw [r2]; exact hqQ3
    have hzδ3 : |δ' / (T ^ 3)| ≤ 1 / ((q' : ℝ) * (3 / 4 * (T ^ 3) ^ (2 / 3 : ℝ))) := by
      rw [r2]; exact hδ3
    have hq6' : (q' : ℝ) ≤ (T ^ 3) ^ (1 / 3 : ℝ) / 6 := by rw [r1]; exact hq6
    have hlow' : 2 * ((T ^ 3) ^ (1 / 3 : ℝ) / 6) *
        (1 - ((T ^ 3) ^ (1 / 3 : ℝ) / 6) / (3 / 4 * (T ^ 3) ^ (2 / 3 : ℝ))) ≤
        |δ'| * (q' : ℝ) / 4 := by rw [r1, r2]; exact hlow
    have hbr := etaTwo_second_case_bridge_book (T ^ 3) δ' a' q' (((t : ℝ) : AddCircle (1 : ℝ))) hz3 hk' hq1' hcop'
      hzQ3 hzδ3 hq6' hlow'
    rw [r1] at hbr
    rw [← hLdef] at hbr
    refine hbr.trans ?_
    have hcmp : 1.434 * (T ^ 2 * √T) * (L * √L) ≤ 1.4341 * (T ^ 2 * √T) * (L * √L) := by
      have hp : 0 ≤ (T ^ 2 * √T) * (L * √L) := by positivity
      nlinarith
    have h2 : 0 ≤ 3702 * L * T ^ 2 := by positivity
    linarith
