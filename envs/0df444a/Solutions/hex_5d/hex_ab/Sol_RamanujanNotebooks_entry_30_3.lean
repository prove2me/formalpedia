-- Prove2me | solution 1 for RamanujanNotebooks.entry_30_3
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:36:52.298943+00:00
-- url     : https://prove2.me/submissions/5d2eaa51-340f-4d9e-9989-cc823bf35f70

import Mathlib

open Complex Filter

local notation "π" => (Real.pi : ℂ)

private noncomputable abbrev idx (n : ℕ) : ℂ := n + 1

private noncomputable def pairSq (z a : ℂ) : ℂ :=
  1 / (z - a) ^ 2 + 1 / (z + a) ^ 2

private noncomputable def cscSq (z : ℂ) : ℂ := π ^ 2 / sin (π * z) ^ 2

private lemma shift_ne {z : ℂ} (hz : z ∈ integerComplement) (n : ℕ) :
    z - idx n ≠ 0 ∧ z + idx n ≠ 0 := by
  constructor
  · simpa [idx, sub_eq_add_neg] using integerComplement_add_ne_zero hz (-(n + 1))
  · simpa [idx] using integerComplement_add_ne_zero hz (n + 1)

private lemma shifted_summable (z : ℂ) :
    Summable (fun n => 1 / (z - idx n) ^ 2) ∧ Summable (fun n => 1 / (z + idx n) ^ 2) := by
  have h : Summable (fun n : ℤ => 1 / (z + n) ^ 2) := by
    simpa using EisensteinSeries.linear_right_summable z 1 (k := 2) le_rfl
  obtain ⟨hp, hm⟩ := summable_int_iff_summable_nat_and_neg.mp h
  constructor
  · simpa [idx, sub_eq_add_neg] using (summable_nat_add_iff 1).mpr hm
  · simpa [idx] using (summable_nat_add_iff 1).mpr hp

-- On a ball with twice its radius free of poles, each inverse square is
-- bounded by four times its norm at the center.
private lemma shift_bound {z y a : ℂ} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ Metric.ball z (r / 2)) (ha : a ∉ Metric.ball z r) :
    ‖1 / (y - a) ^ 2‖ ≤ 4 * ‖1 / (z - a) ^ 2‖ := by
  have hza : r ≤ dist z a := by simpa [Metric.mem_ball, dist_comm a z] using ha
  have hyz : dist z y < r / 2 := by simpa [Metric.mem_ball, dist_comm y z] using hy
  have h : dist z a ≤ 2 * dist y a := by linarith [dist_triangle z y a]
  have hp : 0 < dist y a := by linarith
  have hq : 0 < dist z a := hr.trans_le hza
  rw [norm_div, norm_one, norm_pow, ← dist_eq_norm, norm_div, norm_one, norm_pow, ← dist_eq_norm]
  field_simp
  nlinarith [pow_le_pow_left₀ hq.le h 2]

private lemma cot_deriv {z : ℂ} (hz : z ∈ integerComplement) :
    HasDerivAt (fun t => π * cot (π * t) - 1 / t) (-(cscSq z - 1 / z ^ 2)) z := by
  have hd := (hasDerivAt_id' z).const_mul π
  have hs := sin_pi_mul_ne_zero hz
  have hc := (hd.ccos.div hd.csin hs).const_mul π
  have hi := (hasDerivAt_id' z).fun_inv (integerComplement.ne_zero hz)
  simp only [one_div, cot, cscSq]
  convert! hc.sub hi using 1
  simp only [mul_one]
  field_simp [integerComplement.ne_zero hz]
  linear_combination π ^ 2 * z ^ 2 * (sin_sq_add_cos_sq (π * z))

private lemma pair_sum {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n => pairSq z (idx n)) (cscSq z - 1 / z ^ 2) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_compl_range_intCast z hz
  have hz' : z ∈ Metric.ball z (r / 2) := Metric.mem_ball_self (by positivity)
  have hsub : Metric.ball z (r / 2) ⊆ integerComplement :=
    (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans hball
  obtain ⟨hm, hp⟩ := shifted_summable z
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n t => cotTerm t n) (g' := fun n t => -pairSq t (idx n))
    ((hm.norm.mul_left 4).add (hp.norm.mul_left 4))
    Metric.isOpen_ball (convex_ball z (r / 2)).isPreconnected
    (by
      intro n y hy
      obtain ⟨h₁, h₂⟩ := shift_ne (hsub hy) n
      simpa [cotTerm, pairSq, idx, one_div, neg_div, neg_add, add_comm] using!
        (((hasDerivAt_id' y).sub_const (idx n)).fun_inv h₁).add
          (((hasDerivAt_id' y).add_const (idx n)).fun_inv h₂))
    (by
      intro n y hy
      have h₁ : idx n ∉ Metric.ball z r := fun h => (shift_ne (hball h) n).1 (sub_self _)
      have h₂ : -idx n ∉ Metric.ball z r := fun h => (shift_ne (hball h) n).2 (neg_add_cancel _)
      rw [norm_neg]
      exact norm_add_le_of_le (shift_bound hr hy h₁)
        (by simpa only [sub_neg_eq_add] using shift_bound hr hy h₂))
    hz' (summable_cotTerm hz) hz'
  have heq : (fun t => π * cot (π * t) - 1 / t) =ᶠ[nhds z] (fun t => ∑' n, cotTerm t n) := by
    filter_upwards [isOpen_compl_range_intCast.mem_nhds hz] with t ht using cot_series_rep' ht
  have he := (hd.congr_of_eventuallyEq heq).unique (cot_deriv hz)
  rw [tsum_neg, neg_inj] at he
  rw [← he]
  exact (hm.add hp).hasSum

private noncomputable def rot (z : ℂ) := z * -I
private noncomputable def realTerm (z a : ℂ) := 2 * z / (z ^ 2 - a ^ 2)
private noncomputable def imagTerm (z a : ℂ) := 2 * z / (z ^ 2 + a ^ 2)
private noncomputable def cothPi (z : ℂ) := π + 2 * π / (exp (2 * π * z) - 1)

private lemma pi_ne : π ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma rot_idx (n : ℕ) : rot (idx n) ∈ integerComplement := by
  rintro ⟨k, hk⟩
  have h := congrArg im hk
  simp [rot, idx] at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma rot_sq (z : ℂ) : rot z ^ 2 = -z ^ 2 := by
  rw [rot, mul_pow, neg_sq, I_sq, mul_neg_one]

private lemma exp_sub_ne {z : ℂ} (hz : rot z ∈ integerComplement) :
    exp (2 * π * z) - 1 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp (sub_eq_zero.mp h)
  apply hz
  refine ⟨k, ?_⟩
  have hz' : z = k * I := by
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by exact mul_ne_zero two_ne_zero pi_ne)
    rw [hk]
    ring
  simp [hz', rot, mul_assoc]

private lemma real_sum {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n => realTerm z (idx n)) (π * cot (π * z) - 1 / z) := by
  rw [cot_series_rep' hz]
  refine (summable_cotTerm hz).hasSum.congr_fun fun n => ?_
  rw [cotTerm_identity hz, realTerm, sq_sub_sq, div_eq_mul_one_div]

private lemma imag_sum {z : ℂ} (hz : rot z ∈ integerComplement) :
    HasSum (fun n => imagTerm z (idx n)) (cothPi z - 1 / z) := by
  have he : 2 * π * I * rot z = 2 * π * z := by
    rw [rot]
    linear_combination -(2 * π * z) * I_sq
  have hz0 : z ≠ 0 := fun h => integerComplement.ne_zero hz (by simp [h, rot])
  have hval : -I * (π * cot (π * rot z) - 1 / rot z) = cothPi z - 1 / z := by
    rw [cot_pi_eq_exp_ratio, he, show I * (1 - exp (2 * π * z)) =
      -I * (exp (2 * π * z) - 1) by ring, cothPi, rot]
    have hn := exp_sub_ne hz
    generalize exp (2 * π * z) = e at hn ⊢
    field_simp
    ring
  rw [← hval]
  refine ((real_sum hz).mul_left (-I)).congr_fun fun n => ?_
  rw [realTerm, rot_sq, ← mul_div_assoc, rot, imagTerm]
  rw [show -I * (2 * (z * -I)) = -(2 * z) by linear_combination 2 * z * I_sq]
  rw [← neg_add', neg_div_neg_eq]

private lemma rotated_pair_sum (n : ℕ) :
    HasSum (fun m => pairSq (rot (idx n)) (idx m))
      (1 / idx n ^ 2 - π ^ 2 / sinh (π * idx n) ^ 2) := by
  have h := pair_sum (rot_idx n)
  rw [cscSq, rot_sq, rot, mul_neg, mul_neg, ← mul_assoc, sin_neg, sin_mul_I, neg_sq,
    mul_pow, I_sq, mul_neg_one, div_neg, div_neg, neg_sub_neg] at h
  simpa only [rot, mul_neg] using h

private lemma basel_sum :
    HasSum (fun n => 1 / idx n ^ 2) (π ^ 2 / 6) := by
  have h : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ 2) (π ^ 2 / 6) := by
    simpa using Complex.hasSum_ofReal.mpr hasSum_zeta_two
  simpa only [idx, Nat.cast_succ] using (hasSum_nat_add_iff (f := fun n : ℕ => 1 / (n : ℂ) ^ 2)
    (g := π ^ 2 / 6) 1).mpr (by simpa using h)

private lemma sub_sq_ne {z : ℂ} (hz : z ∈ integerComplement) (n : ℕ) :
    z ^ 2 - idx n ^ 2 ≠ 0 := by
  rw [sq_sub_sq]
  exact mul_ne_zero (shift_ne hz n).2 (shift_ne hz n).1

private lemma add_sq_ne {z : ℂ} (hz : rot z ∈ integerComplement) (n : ℕ) :
    z ^ 2 + idx n ^ 2 ≠ 0 := by
  have h := sub_sq_ne hz n
  rw [rot_sq, ← neg_add', neg_ne_zero] at h
  exact h

private lemma pair_rat {z : ℂ} (hz : z ∈ integerComplement) (n : ℕ) :
    pairSq z (idx n) = 2 * (z ^ 2 + idx n ^ 2) / (z ^ 2 - idx n ^ 2) ^ 2 := by
  obtain ⟨hm, hp⟩ := shift_ne hz n
  rw [pairSq, sq_sub_sq]
  field_simp
  ring

private lemma kernel_rat (n m : ℕ) :
    pairSq (rot (idx n)) (idx m) =
      2 * (idx m ^ 2 - idx n ^ 2) / (idx n ^ 2 + idx m ^ 2) ^ 2 := by
  rw [pair_rat (rot_idx n), rot_sq, ← neg_add', neg_sq, neg_add_eq_sub]

private lemma split_product {z : ℂ} (hz : z ∈ integerComplement)
    (hi : rot z ∈ integerComplement) (n m : ℕ) :
    pairSq z (idx n) * imagTerm z (idx m) + imagTerm z (idx n) * pairSq (rot (idx n)) (idx m) -
      imagTerm z (idx m) * pairSq (rot (idx m)) (idx n) =
      4 * z * idx n / (z ^ 2 - idx n ^ 2) ^ 2 * imagTerm (idx n) (idx m) +
      (realTerm z (idx n) + imagTerm z (idx n)) * pairSq (rot (idx n)) (idx m) := by
  rw [add_sub_right_comm, add_mul, ← add_assoc, add_left_inj, sub_eq_iff_eq_add]
  rw [pair_rat hz, kernel_rat, kernel_rat, add_comm (idx m ^ 2) (idx n ^ 2)]
  unfold imagTerm realTerm
  field_simp [sub_sq_ne hz n, add_sq_ne hi m, add_sq_ne (rot_idx n) m]
  ring

-- The two terms with a simple pole can be summed in either order.
private lemma kernel_bound (n m : ℕ) :
    ‖pairSq (rot (idx n)) (idx m)‖ ≤ 2 * ‖1 / idx m ^ 2‖ := by
  have hm : 0 < ‖idx m‖ := norm_pos_iff.mpr (Nat.cast_add_one_ne_zero m)
  have he : ‖idx m‖ = (m : ℝ) + 1 := by rw [idx, ← Nat.cast_succ, norm_natCast, Nat.cast_succ]
  have h₁ : ‖idx m‖ ≤ ‖rot (idx n) - idx m‖ := by
    rw [he]
    refine le_trans ?_ (abs_re_le_norm _)
    refine le_trans ?_ (neg_le_abs _)
    simp [rot, idx]
  have h₂ : ‖idx m‖ ≤ ‖rot (idx n) + idx m‖ := by
    rw [he]
    simpa [rot, idx, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)] using
      abs_re_le_norm (rot (idx n) + idx m)
  rw [two_mul]
  apply norm_add_le_of_le
  · simp only [norm_div, norm_one, norm_pow]
    gcongr
  · simp only [norm_div, norm_one, norm_pow]
    gcongr

private lemma kernel_summable {u : ℕ → ℂ} (hu : Summable u) :
    Summable (fun p : ℕ × ℕ => u p.1 * pairSq (rot (idx p.1)) (idx p.2)) := by
  refine Summable.of_norm_bounded
    (hu.norm.mul_of_nonneg (basel_sum.summable.norm.mul_left 2)
      (fun _ => norm_nonneg _) (fun _ => mul_nonneg (by norm_num) (norm_nonneg _))) ?_
  intro p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_bound _ _) (norm_nonneg _)

private noncomputable def rowTerm (z a : ℂ) :=
  4 * z * a / (z ^ 2 - a ^ 2) ^ 2 * (cothPi a - 1 / a) +
  (realTerm z a + imagTerm z a) * (1 / a ^ 2 - π ^ 2 / sinh (π * a) ^ 2)

private lemma series_product {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

-- Transpose the simple-pole contribution without changing the double sum.
private lemma transpose_term {f g : ℕ × ℕ → ℂ} {a : ℂ} (hf : HasSum f a) (hg : Summable g) :
    HasSum (fun p : ℕ × ℕ => f p + g p - g (p.2, p.1)) a := by
  obtain ⟨b, hb⟩ := hg
  have ht : HasSum (fun p : ℕ × ℕ => g (p.2, p.1)) b :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hb
  have h := (hf.add hb).sub ht
  rwa [add_sub_cancel_right] at h

private lemma row_sum {z : ℂ} (hz : z ∈ integerComplement) (hi : rot z ∈ integerComplement) :
    HasSum (fun n => rowTerm z (idx n))
      ((cscSq z - 1 / z ^ 2) * (cothPi z - 1 / z)) := by
  have hq := imag_sum hi
  have hprod := series_product (pair_sum hz) hq
  refine (transpose_term hprod (kernel_summable hq.summable)).prod_fiberwise fun n => ?_
  unfold rowTerm
  exact (((imag_sum (rot_idx n)).mul_left (4 * z * idx n / (z ^ 2 - idx n ^ 2) ^ 2)).add
    ((rotated_pair_sum n).mul_left (realTerm z (idx n) + imagTerm z (idx n)))).congr_fun
      (split_product hz hi n)

private lemma weight_eq {z : ℂ} (hz : z ∈ integerComplement) (hi : rot z ∈ integerComplement)
    (n : ℕ) : realTerm z (idx n) + imagTerm z (idx n) = 4 * z ^ 3 / (z ^ 4 - idx n ^ 4) := by
  rw [realTerm, imagTerm, show z ^ 4 - idx n ^ 4 =
    (z ^ 2 + idx n ^ 2) * (z ^ 2 - idx n ^ 2) by ring]
  field_simp [sub_sq_ne hz n, add_sq_ne hi n]
  ring

private lemma third_summable {z : ℂ} (hz : z ∈ integerComplement)
    (hi : rot z ∈ integerComplement) :
    Summable (fun n => 1 / (sinh (π * idx n) ^ 2 * (z ^ 4 - idx n ^ 4))) := by
  let u (n : ℕ) := realTerm z (idx n) + imagTerm z (idx n)
  have hu : Summable u := (real_sum hz).summable.add (imag_sum hi).summable
  have hk : Summable (fun n => u n * (1 / idx n ^ 2 - π ^ 2 / sinh (π * idx n) ^ 2)) :=
    ((kernel_summable hu).hasSum.prod_fiberwise
      (fun n => (rotated_pair_sum n).mul_left (u n))).summable
  have hd : Summable (fun n => u n * (1 / idx n ^ 2)) :=
    (summable_mul_of_summable_norm hu.norm basel_sum.summable.norm).comp_injective
      (i := fun n => (n, n)) (fun _ _ h => congrArg Prod.fst h)
  have hz0 := integerComplement.ne_zero hz
  have hc : 4 * z ^ 3 * π ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz0)) (pow_ne_zero _ pi_ne)
  apply (summable_mul_left_iff hc).mp
  refine (hd.sub hk).congr fun n => ?_
  dsimp only [u]
  rw [weight_eq hz hi]
  simp only [div_eq_mul_inv, mul_inv]
  ring

-- Restore the zero indices of the two series. Their residual term is 4/(z n²).
private lemma axes_cancel {z : ℂ} (hz : z ∈ integerComplement)
    (hi : rot z ∈ integerComplement) (n : ℕ) :
    -(4 * z * idx n / (z ^ 2 - idx n ^ 2) ^ 2) * (1 / idx n) +
      (realTerm z (idx n) + imagTerm z (idx n)) * (1 / idx n ^ 2) +
      1 / z * pairSq z (idx n) + imagTerm z (idx n) / z ^ 2 -
      4 / z * (1 / idx n ^ 2) = 0 := by
  have hz0 := integerComplement.ne_zero hz
  have hn : idx n ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [pair_rat hz, realTerm, imagTerm]
  field_simp [sub_sq_ne hz n, add_sq_ne hi n]
  ring

private lemma row_collect {z : ℂ} (hz : z ∈ integerComplement)
    (hi : rot z ∈ integerComplement) (n : ℕ) :
    rowTerm z (idx n) + (1 / z - π) * pairSq z (idx n) + imagTerm z (idx n) / z ^ 2 -
      4 / z * (1 / idx n ^ 2) + 2 * π * (1 / (z + idx n) ^ 2) +
      4 * π ^ 2 * z ^ 3 * (1 / (sinh (π * idx n) ^ 2 * (z ^ 4 - idx n ^ 4))) =
    8 * π * z * (idx n / ((exp (2 * π * idx n) - 1) * (z ^ 2 - idx n ^ 2) ^ 2)) := by
  have hdiff : 4 * z * idx n / (z ^ 2 - idx n ^ 2) ^ 2 - pairSq z (idx n) +
      2 * (1 / (z + idx n) ^ 2) = 0 := by
    obtain ⟨hm, hp⟩ := shift_ne hz n
    rw [pairSq, sq_sub_sq]
    field_simp
    ring
  have h := axes_cancel hz hi n
  unfold rowTerm cothPi
  rw [weight_eq hz hi] at h ⊢
  simp only [div_eq_mul_inv, mul_inv] at h hdiff ⊢
  linear_combination h + π * hdiff

theorem solution(z : ℂ)
    (hz : ∀ n : ℤ, z ≠ (n : ℂ))
    (hz' : ∀ n : ℤ, z ≠ (n : ℂ) * Complex.I) :
    ∃ S₁ S₂ S₃ : ℂ,
      HasSum (fun n : ℕ => 1 / (z + ((n : ℂ) + 1)) ^ 2) S₁ ∧
      HasSum (fun n : ℕ => ((n : ℂ) + 1) /
        ((Complex.exp (2 * (Real.pi : ℂ) * ((n : ℂ) + 1)) - 1) *
          (z ^ 2 - ((n : ℂ) + 1) ^ 2) ^ 2)) S₂ ∧
      HasSum (fun n : ℕ => 1 /
        (Complex.sinh ((Real.pi : ℂ) * ((n : ℂ) + 1)) ^ 2 *
          (z ^ 4 - ((n : ℂ) + 1) ^ 4))) S₃ ∧
      (Real.pi : ℂ) ^ 2 /
          (Complex.sin ((Real.pi : ℂ) * z) ^ 2 *
            (Complex.exp (2 * (Real.pi : ℂ) * z) - 1)) =
        1 / (2 * (Real.pi : ℂ) * z ^ 3) - 1 / (2 * z ^ 2) + (Real.pi : ℂ) / (3 * z)
          - S₁ + 4 * z * S₂ - 2 * (Real.pi : ℂ) * z ^ 3 * S₃ := by
  have hr : z ∈ integerComplement := fun ⟨n, h⟩ => hz n h.symm
  have hi : rot z ∈ integerComplement := by
    rintro ⟨n, h⟩
    apply hz' n
    rw [h]
    simp [rot, mul_assoc]
  have hz0 := integerComplement.ne_zero hr
  have hp := pi_ne
  obtain ⟨S₁, h₁⟩ := (shifted_summable z).2
  obtain ⟨S₃, h₃⟩ := third_summable hr hi
  have h := (row_sum hr hi).add ((pair_sum hr).mul_left (1 / z - π))
  have ha := (h.add ((imag_sum hi).div_const (z ^ 2))).sub (basel_sum.mul_left (4 / z))
  have hb := (ha.add (h₁.mul_left (2 * π))).add (h₃.mul_left (4 * π ^ 2 * z ^ 3))
  refine ⟨S₁, _, S₃, h₁, (hb.div_const (8 * π * z)).congr_fun ?_, h₃, ?_⟩
  · intro n
    exact (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num : (8 : ℂ) ≠ 0) hp) hz0)).mpr
      ((mul_comm _ _).trans (row_collect hr hi n).symm)
  · unfold cscSq cothPi
    have hs := sin_pi_mul_ne_zero hr
    have he := exp_sub_ne hi
    field_simp
    ring
