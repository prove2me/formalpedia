-- Prove2me | solution 1 for GaussFlowTest.proposition_D_16
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:15:35.484969+00:00
-- url     : https://prove2.me/submissions/670dfdbf-a466-4ad7-a9da-af9fe2170f2a

import Mathlib
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

/- A binomial Chernoff bound with the actual finite threshold and a common
   exponent for the two errors. The equality case belongs to rejection. -/
open GaussFlowTest
namespace BlockTails

noncomputable def mass (M : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k)

lemma total (M : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.range (M + 1), mass M r k = 1 := by
  calc
    _ = (r + (1 - r)) ^ M := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun k _ => by unfold mass; ring
    _ = 1 := by simp

lemma tilt (M : ℕ) (r τ t : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ k ∈ Finset.range (M + 1), mass M r k * Real.exp (t * (k - M * τ)) ≤
      Real.exp (M * (r * (Real.exp t - 1) - t * τ)) := by
  calc
    _ = (r * Real.exp t + (1 - r)) ^ M * Real.exp (-(M * (t * τ))) := by
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show t * ((k : ℝ) - M * τ) = k * t + -(M * (t * τ)) by ring,
        Real.exp_add, Real.exp_nat_mul, mul_pow]
      unfold mass
      ring
    _ ≤ Real.exp (r * (Real.exp t - 1)) ^ M * Real.exp (-(M * (t * τ))) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ M) (Real.exp_pos _).le
      · exact add_nonneg (by positivity) (sub_nonneg.mpr hr1)
      · linarith [Real.add_one_le_exp (r * (Real.exp t - 1))]
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma upper (M : ℕ) (hM : 0 < (M : ℝ)) (r τ t : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 ≤ t) :
    1 - thresholdAccept M τ r ≤ Real.exp (M * (r * (Real.exp t - 1) - t * τ)) := by
  unfold thresholdAccept
  nth_rw 1 [← total M r]
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum ?_) (tilt M r τ t hr hr1)
  intro k _
  have hm : 0 ≤ mass M r k := by unfold mass; have := sub_nonneg.mpr hr1; positivity
  split_ifs with hk
  · simpa only [mass, sub_self] using mul_nonneg hm (Real.exp_pos (t * (k - M * τ))).le
  · rw [sub_zero]
    apply le_mul_of_one_le_right hm
    apply Real.one_le_exp
    exact mul_nonneg ht (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hM).mp (not_lt.mp hk)))

lemma lower (M : ℕ) (hM : 0 < (M : ℝ)) (r τ t : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : t ≤ 0) :
    thresholdAccept M τ r ≤ Real.exp (M * (r * (Real.exp t - 1) - t * τ)) := by
  unfold thresholdAccept
  refine le_trans (Finset.sum_le_sum ?_) (tilt M r τ t hr hr1)
  intro k _
  have hm : 0 ≤ mass M r k := by unfold mass; have := sub_nonneg.mpr hr1; positivity
  split_ifs with hk
  · apply le_mul_of_one_le_right hm
    apply Real.one_le_exp
    exact mul_nonneg_of_nonpos_of_nonpos ht
      (sub_nonpos.mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hM).mp hk).le))
  · exact mul_nonneg hm (Real.exp_pos _).le

lemma neg_bound (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t^2 / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h : 0 ≤ 1 - t + t^2 / 2 := by nlinarith [sq_nonneg (t-1)]
  nlinarith only [mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg ht) h,
    sq_nonneg (t^2)]

lemma pos_bound (U L t : ℝ) (hu : 0 ≤ U) (hl : 0 ≤ L) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (he : 2 * L * t = L - U) :
    U * (Real.exp t - 1) ≤ U * t + L * t ^ 2 / 2 := by
  have h2 : 0 < 2 - t := by linarith
  apply (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_two_add_div_two_sub ht.le (by linarith)) 1) hu).trans
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z * t ^ 2) he, show 0 ≤ L * t ^ 3 by positivity]


lemma midpoint (U L δ : ℝ) (hu : 0 ≤ U) (hul : U < L) (hl : L ≤ 1)
    (hd : 0 < δ) (hd1 : δ < 1) :
    (∀ r : ℝ, 0 ≤ r → r ≤ U →
      1 - thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2) ∧
    (∀ r : ℝ, L ≤ r → r ≤ 1 →
      thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2) := by
  let M := ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊
  let t := (L - U) / (2 * L)
  have hL := lt_of_le_of_lt hu hul
  have hgap := sub_pos.mpr hul
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have hM : 0 < (M : ℝ) := by
    have : 0 < M := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr (by linarith)
  have he : 2 * L * t = L - U := by unfold t; field_simp
  have finish (z : ℝ) (hz : z ≤ -(L * t^2 / 2)) : Real.exp (M * z) ≤ δ / 2 := by
    rw [← Real.le_log_iff_exp_le (by positivity : 0 < δ / 2),
      show δ / 2 = (2 / δ)⁻¹ by rw [inv_div], Real.log_inv]
    refine (mul_le_mul_of_nonneg_left hz hM.le).trans ?_
    rw [mul_neg, neg_le_neg_iff]
    have hceil : 8 * L / (L - U) ^ 2 * Real.log (2 / δ) ≤ (M : ℝ) := Nat.le_ceil _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hceil
      (show 0 ≤ L * t ^ 2 / 2 by positivity))
    unfold t
    field_simp
    norm_num
  constructor
  · intro r hr hrU
    refine (upper M hM r ((L + U) / 2) t hr (by linarith) ht.le).trans (finish _ ?_)
    have hrt := mul_le_mul_of_nonneg_right hrU (sub_nonneg.mpr (Real.one_le_exp ht.le))
    nlinarith only [hrt.trans (pos_bound U L t hu hL.le ht ht' he),
      congrArg (fun z : ℝ => z * t) he]
  · intro r hr hr1
    refine (lower M hM r ((L + U) / 2) (-t) (by linarith) hr1 (by linarith)).trans (finish _ ?_)
    have hrt := mul_le_mul_of_nonpos_right hr
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
    have haux := mul_le_mul_of_nonneg_left (neg_bound t ht.le) hL.le
    nlinarith only [hrt, haux, congrArg (fun z : ℝ => z * t) he]
end BlockTails


namespace QIPD16

/-- The operator norm controls the change in failure probability on a countable
ensemble of unit vectors. The two series converge even for arbitrary bounded operators. -/
lemma deviation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Eid Eimp : E →L[ℂ] E) (ξ : ℝ) (hnorm : ‖Eimp - Eid‖ ≤ ξ) :
    ∀ (p : ℕ → ℝ) (x : ℕ → E), (∀ i, 0 ≤ p i) → HasSum p 1 → (∀ i, ‖x i‖ = 1) →
      |∑' i, p i * (inner ℂ (x i) ((1 - Eimp) (x i))).re -
        ∑' i, p i * (inner ℂ (x i) ((1 - Eid) (x i))).re| ≤ ξ := by
  intro p x hp hsum hx
  let f (A : E →L[ℂ] E) (i : ℕ) := p i * (inner ℂ (x i) (A (x i))).re
  have bound (A : E →L[ℂ] E) (i : ℕ) : ‖f A i‖ ≤ p i * ‖A‖ := by
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i)]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx i, one_mul]
    simpa only [hx i, mul_one] using A.le_opNorm (x i)
  have summable_f (A : E →L[ℂ] E) : Summable (f A) :=
    Summable.of_norm_bounded (hsum.mul_right ‖A‖).summable (bound A)
  have sub (i : ℕ) : f (1 - Eimp) i - f (1 - Eid) i = f (Eid - Eimp) i := by
    unfold f
    rw [← mul_sub, ← Complex.sub_re, ← inner_sub_right, ← sub_apply,
      sub_sub_sub_cancel_left]
  change |∑' i, f (1 - Eimp) i - ∑' i, f (1 - Eid) i| ≤ ξ
  rw [← (summable_f _).tsum_sub (summable_f _), ← Real.norm_eq_abs]
  simp only [sub]
  have hmajor := hsum.mul_right ‖Eid - Eimp‖
  have habs := (summable_f (Eid - Eimp)).norm
  refine (norm_tsum_le_tsum_norm habs).trans
    ((habs.tsum_le_tsum (bound _) hmajor.summable).trans ?_)
  rw [hmajor.tsum_eq, one_mul, norm_sub_rev]
  exact hnorm

end QIPD16

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Eid Eimp : E →L[ℂ] E) (h1 : Eid.IsPositive) (h2 : (1 - Eid).IsPositive) (h3 : Eimp.IsPositive)
    (h4 : (1 - Eimp).IsPositive) (ξ : ℝ) (hξ : 0 ≤ ξ) (hnorm : ‖Eimp - Eid‖ ≤ ξ) :
    (∀ (p : ℕ → ℝ) (x : ℕ → E), (∀ i, 0 ≤ p i) → HasSum p 1 → (∀ i, ‖x i‖ = 1) →
      |∑' i, p i * (inner ℂ (x i) ((1 - Eimp) (x i))).re -
        ∑' i, p i * (inner ℂ (x i) ((1 - Eid) (x i))).re| ≤ ξ) ∧
    (∀ (U L : ℝ) (p : ℕ → ℝ) (x : ℕ → E), (∀ i, 0 ≤ p i) → HasSum p 1 → (∀ i, ‖x i‖ = 1) →
      (∑' i, p i * (inner ℂ (x i) ((1 - Eid) (x i))).re ≤ U →
        ∑' i, p i * (inner ℂ (x i) ((1 - Eimp) (x i))).re ≤ U + ξ) ∧
      (L ≤ ∑' i, p i * (inner ℂ (x i) ((1 - Eid) (x i))).re →
        L - ξ ≤ ∑' i, p i * (inner ℂ (x i) ((1 - Eimp) (x i))).re)) ∧
    (∀ U L δ : ℝ, 0 ≤ U → U < L → L ≤ 1 → ξ < (L - U) / 2 → 0 < δ → δ < 1 →
      (∀ r : ℝ, 0 ≤ r → r ≤ U + ξ →
        1 - thresholdAccept ⌈8 * (L - ξ) / (L - U - 2 * ξ) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤
          δ / 2) ∧
      (∀ r : ℝ, L - ξ ≤ r → r ≤ 1 →
        thresholdAccept ⌈8 * (L - ξ) / (L - U - 2 * ξ) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤
          δ / 2)) := by
  -- The deviation estimate works even without positivity of the effects.
  have _effects := And.intro h1 (And.intro h2 (And.intro h3 h4))
  have dev := QIPD16.deviation Eid Eimp ξ hnorm
  refine ⟨dev, ?_, ?_⟩
  · intro U L p x hp hs hx
    obtain ⟨lo, hi⟩ := abs_le.mp (dev p x hp hs hx)
    constructor <;> intro h <;> linarith only [lo, hi, h]
  · intro U L δ hu hul hl hgap hd hd1
    have h := BlockTails.midpoint (U + ξ) (L - ξ) δ
      (by linarith) (by linarith) (by linarith) hd hd1
    rw [show L - ξ - (U + ξ) = L - U - 2 * ξ by ring,
        show L - ξ + (U + ξ) = L + U by ring] at h
    exact h
