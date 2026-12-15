-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_core_pf
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T13:31:42.01336+00:00
-- url     : https://prove2.me/submissions/7adec809-4311-4fd8-a4d0-9506b8609f37

import Mathlib

/-
Patience two, product-free core. Statement and prior reductions by Shuze Chen.
Alexander Richard Towell directed this work. Proof by Shannon (OpenAI Codex, GPT-6)
with Codex subagents. Integer coefficient checks use only Lean kernel reduction.
-/

namespace ClipPairs

/-- A truncated iterated antiderivative gives a lower certificate.
In applications W = P₁ + K P₂ + K² P₃ + K³ P₄ and U = K⁴ P₄,
where P₀ = P and each Pᵢ₊₁ is the primitive of Pᵢ vanishing at zero. -/
theorem of_primitive (K : ℝ) (P W U : ℝ → ℝ)
    (hp : Continuous (fun v => Real.exp (-(v*K)) * P v)) (hu : Continuous U)
    (hd : ∀ v, HasDerivAt W (P v - U v + K * W v) v)
    (hz : W 0 = 0) (ho : 0 ≤ W 1) (hn : ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ U v) :
    0 ≤ ∫ v in (0 : ℝ)..1, Real.exp (-(v*K)) * P v := by
  let f (v : ℝ) := Real.exp (-(v*K)) * W v
  let g (v : ℝ) := Real.exp (-(v*K)) * P v - Real.exp (-(v*K)) * U v
  have cg : Continuous g := hp.sub ((by fun_prop : Continuous (fun v : ℝ => Real.exp (-(v*K)))).mul hu)
  have dg (v : ℝ) : HasDerivAt f (g v) v := by
    have e := (((hasDerivAt_id' v).mul_const K).neg).exp
    convert e.mul (hd v) using 1 <;> first | rfl | (simp only [g, Pi.neg_apply]; ring)
  calc
    0 ≤ f 1 - f 0 := by
      unfold f
      rw [hz,mul_zero,sub_zero]
      exact mul_nonneg (Real.exp_pos _).le ho
    _ = ∫ v in (0 : ℝ)..1, g v := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => dg v) (cg.intervalIntegrable _ _)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (cg.intervalIntegrable _ _) (hp.intervalIntegrable _ _)
      intro v hv
      exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le (hn v hv))

/-- The polynomial in the scalar integral, in ascending powers of v. -/
noncomputable def poly (c0 c1 c2 c3 c4 c5 c6 c7 c8 v : ℝ) : ℝ :=
  c0 + c1*v + c2*v^2 + c3*v^3 + c4*v^4 + c5*v^5 + c6*v^6 + c7*v^7 + c8*v^8

/-- W(1) for the sum of the first four primitives, weighted by 1, K, K² and K³. -/
noncomputable def endpoint (c0 c1 c2 c3 c4 c5 c6 c7 c8 K : ℝ) : ℝ :=
  c0 * (1   + K/2  + K^2/6   + K^3/24) +
  c1 * (1/2 + K/6  + K^2/24  + K^3/120) +
  c2 * (1/3 + K/12 + K^2/60  + K^3/360) +
  c3 * (1/4 + K/20 + K^2/120 + K^3/840) +
  c4 * (1/5 + K/30 + K^2/210 + K^3/1680) +
  c5 * (1/6 + K/42 + K^2/336 + K^3/3024) +
  c6 * (1/7 + K/56 + K^2/504 + K^3/5040) +
  c7 * (1/8 + K/72 + K^2/720 + K^3/7920) +
  c8 * (1/9 + K/90 + K^2/990 + K^3/11880)

/-- The polynomial factor in P₄(v) = v⁴ * remainder(v) / 24.
Each coefficient is divided by binomial (j + 4) 4, including at v = 0. -/
noncomputable def remainder (c0 c1 c2 c3 c4 c5 c6 c7 c8 v : ℝ) : ℝ :=
  c0 + c1*v/5 + c2*v^2/15 + c3*v^3/35 + c4*v^4/70 +
  c5*v^5/126 + c6*v^6/210 + c7*v^7/330 + c8*v^8/495

private noncomputable def fourthPower (j : ℕ) (v : ℝ) : ℝ :=
  v^(j+4) / ↑(j+4) / ↑(j+3) / ↑(j+2) / ↑(j+1)

private noncomputable def powerW (j : ℕ) (K v : ℝ) : ℝ :=
  v^(j+1) / ↑(j+1) +
  K * (v^(j+2) / ↑(j+2) / ↑(j+1)) +
  K^2 * (v^(j+3) / ↑(j+3) / ↑(j+2) / ↑(j+1)) +
  K^3 * fourthPower j v

private theorem d_power (j : ℕ) (v : ℝ) :
    HasDerivAt (fun x : ℝ => x^(j+1) / ↑(j+1)) (v^j) v := by
  convert! ((hasDerivAt_id' v).pow (j+1)).div_const (↑(j+1) : ℝ) using 1
  simp only [Nat.add_sub_cancel, mul_one]
  field_simp

private theorem d_powerW (j : ℕ) (K v : ℝ) :
    HasDerivAt (powerW j K) (v^j - K^4 * fourthPower j v + K * powerW j K v) v := by
  have d1 := d_power j v
  have d2 := ((d_power (j+1) v).div_const ↑(j+1)).const_mul K
  have d3 := (((d_power (j+2) v).div_const ↑(j+2)).div_const ↑(j+1)).const_mul (K^2)
  have d4 := ((((d_power (j+3) v).div_const ↑(j+3)).div_const ↑(j+2)).div_const ↑(j+1)).const_mul (K^3)
  have d := ((d1.add d2).add d3).add d4
  change HasDerivAt (powerW j K) _ v at d
  convert! d using 1
  unfold powerW
  ring

private noncomputable def weightedW (c0 c1 c2 c3 c4 c5 c6 c7 c8 K v : ℝ) : ℝ :=
  c0 * powerW 0 K v + c1 * powerW 1 K v + c2 * powerW 2 K v +
  c3 * powerW 3 K v + c4 * powerW 4 K v + c5 * powerW 5 K v +
  c6 * powerW 6 K v + c7 * powerW 7 K v + c8 * powerW 8 K v

set_option maxHeartbeats 900000 in
private theorem d_weightedW (c0 c1 c2 c3 c4 c5 c6 c7 c8 K v : ℝ) :
    HasDerivAt (weightedW c0 c1 c2 c3 c4 c5 c6 c7 c8 K)
      (poly c0 c1 c2 c3 c4 c5 c6 c7 c8 v -
        K^4 * (v^4 * remainder c0 c1 c2 c3 c4 c5 c6 c7 c8 v / 24) +
        K * weightedW c0 c1 c2 c3 c4 c5 c6 c7 c8 K v) v := by
  have d0 := (d_powerW 0 K v).const_mul c0
  have d1 := d0.add ((d_powerW 1 K v).const_mul c1)
  have d2 := d1.add ((d_powerW 2 K v).const_mul c2)
  have d3 := d2.add ((d_powerW 3 K v).const_mul c3)
  have d4 := d3.add ((d_powerW 4 K v).const_mul c4)
  have d5 := d4.add ((d_powerW 5 K v).const_mul c5)
  have d6 := d5.add ((d_powerW 6 K v).const_mul c6)
  have d7 := d6.add ((d_powerW 7 K v).const_mul c7)
  have d8 := d7.add ((d_powerW 8 K v).const_mul c8)
  change HasDerivAt (weightedW c0 c1 c2 c3 c4 c5 c6 c7 c8 K) _ v at d8
  convert! d8 using 1
  norm_num [poly, weightedW, fourthPower, remainder]
  ring

set_option maxHeartbeats 900000 in
private theorem weightedW_one (c0 c1 c2 c3 c4 c5 c6 c7 c8 K : ℝ) :
    weightedW c0 c1 c2 c3 c4 c5 c6 c7 c8 K 1 = endpoint c0 c1 c2 c3 c4 c5 c6 c7 c8 K := by
  norm_num [weightedW, powerW, fourthPower, endpoint]
  ring

/-- Nonnegativity reduces to the endpoint and one polynomial on the closed interval. -/
theorem by_signs (c0 c1 c2 c3 c4 c5 c6 c7 c8 K : ℝ)
    (hW : 0 ≤ endpoint c0 c1 c2 c3 c4 c5 c6 c7 c8 K)
    (hU : ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ remainder c0 c1 c2 c3 c4 c5 c6 c7 c8 v) :
    0 ≤ ∫ v in (0:ℝ)..1, Real.exp (-(v*K)) * poly c0 c1 c2 c3 c4 c5 c6 c7 c8 v := by
  refine of_primitive K (poly c0 c1 c2 c3 c4 c5 c6 c7 c8)
    (weightedW c0 c1 c2 c3 c4 c5 c6 c7 c8 K)
    (fun v => K^4 * (v^4 * remainder c0 c1 c2 c3 c4 c5 c6 c7 c8 v / 24))
    ?_ ?_ (d_weightedW c0 c1 c2 c3 c4 c5 c6 c7 c8 K) ?_ ?_ ?_
  · unfold poly
    fun_prop
  · unfold remainder
    fun_prop
  · norm_num [weightedW, powerW, fourthPower]
  · rw [weightedW_one]
    exact hW
  · intro v hv
    have hr := hU v hv
    positivity

end ClipPairs

namespace ClipPairs

/-- A cubic majorant or minorant on a nonnegative interval. The parameter
    s chooses the direction of the inequality by controlling the sign of the
    derivative after multiplication by exp (-t). -/
private lemma clipExpCubic (x c s : ℝ) (hx : 0 ≤ x)
    (hd : ∀ t : ℝ, 0 ≤ t → t ≤ x → 0 ≤ s * (3*c - 1/2 - t*c)) :
    s * Real.exp x ≤ s * (1 + x + x^2/2 + c*x^3) := by
  let f : ℝ → ℝ := fun t => s * (1 + t + t^2/2 + c*t^3) * Real.exp (-t)
  have d (t : ℝ) :
      HasDerivAt f (s * (3*c - 1/2 - t*c) * t^2 * Real.exp (-t)) t := by
    have di : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id' t
    have dp := (((di.const_add 1).add ((di.pow 2).div_const 2)).add
      ((di.pow 3).const_mul c)).const_mul s
    have df := dp.mul di.neg.exp
    change HasDerivAt f _ t at df
    convert! df using 1
    simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  have mono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hi : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
    rw [(d t).deriv]
    exact mul_nonneg (mul_nonneg (hd t hi.1 hi.2) (sq_nonneg t)) (Real.exp_pos _).le
  have h := mono (show (0 : ℝ) ∈ Set.Icc 0 x from ⟨le_rfl, hx⟩) ⟨hx, le_rfl⟩ hx
  have e := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  dsimp [f] at e
  rw [mul_assoc _ (Real.exp (-x)) (Real.exp x), ← Real.exp_add,
    neg_add_cancel, Real.exp_zero] at e
  simpa using e

/-- The exponential increment, with a continuous choice at a = 0. -/
theorem clipExpLinearBounds (a v : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ L : ℝ, Real.exp (v*a) = 1 + a*L ∧
      v + a*v^2/2 + a^2*v^3/6 ≤ L ∧ L ≤ v + v^2/2 + v^3/4 := by
  rcases ha0.eq_or_lt with h | ha
  · subst a
    refine ⟨v, by simp, by simp, ?_⟩
    linarith only [sq_nonneg v, pow_nonneg hv0 3]
  have hx0 := mul_nonneg hv0 ha.le
  have hx1 : v*a ≤ 1 := mul_le_one₀ hv1 ha.le ha1
  have lower := clipExpCubic (v*a) (1/6) (-1) hx0 (by
    intro t ht _
    linarith)
  have upper := clipExpCubic (v*a) (1/4) 1 hx0 (by
    intro t _ ht
    linarith)
  refine ⟨(Real.exp (v*a) - 1) / a, ?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ ha.ne']
    ring
  · apply (le_div_iff₀ ha).2
    linear_combination lower
  · apply (div_le_iff₀ ha).2
    have h2 : 0 ≤ a * (1-a) * v^2 := by
      exact mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha1)) (sq_nonneg v)
    have h3 : 0 ≤ a * (1-a) * (1+a) * v^3 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha1))
        (by positivity)) (pow_nonneg hv0 3)
    linear_combination upper + h2 / 2 + h3 / 4

/-- A quadratic upper bound on the half interval. -/
theorem clipExpHalf (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    Real.exp x ≤ 1 + x + 3*x^2/5 := by
  have upper := clipExpCubic x (1/5) 1 hx0 (by
    intro t _ ht
    linarith)
  have tail := mul_le_mul_of_nonneg_right hx1 (sq_nonneg x)
  linear_combination upper + tail / 5

end ClipPairs

namespace ClipPairs

/-- Keep the attenuation parameter in the cubic upper bound. -/
theorem clipExpStrong (a v : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ L : ℝ, Real.exp (v*a) = 1 + a*L ∧
      v + a*v^2/2 + a^2*v^3/6 ≤ L ∧ L ≤ v * (1 + v*a/2 + (v*a)^2/4) := by
  rcases ha0.eq_or_lt with h | ha
  · subst a
    exact ⟨v, by simp⟩
  obtain ⟨L, hL, hlo, _⟩ := clipExpLinearBounds a v ha.le ha1 hv0 hv1
  refine ⟨L, hL, hlo, ?_⟩
  have hx1 : v*a ≤ 1 := mul_le_one₀ hv1 ha.le ha1
  have upper := clipExpCubic (v*a) (1/4) 1 (mul_nonneg hv0 ha.le) (by
    intro t _ ht
    linarith)
  apply (mul_le_mul_iff_right₀ ha).mp
  linear_combination upper - hL

/-- An exponential cap dominates the quadratic lower Taylor polynomial. -/
theorem clipExpCap (a p : ℝ) (hp : 0 ≤ p) (ha : a ≤ Real.exp (-(p/2))) :
    a * (1 + p/2 + p^2/8) ≤ 1 := by
  have lower := clipExpCubic (p/2) (1/6) (-1) (by positivity) (by
    intro t ht _
    linarith)
  have hpoly : 1 + p/2 + p^2/8 ≤ Real.exp (p/2) := by
    linear_combination lower + (pow_nonneg hp 3) / 48
  calc
    _ ≤ Real.exp (-(p/2)) * (1 + p/2 + p^2/8) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ Real.exp (-(p/2)) * Real.exp (p/2) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

end ClipPairs

namespace ClipPairs

/-- The one-edge attenuation budget, including the loss compared with k. -/
private lemma clipKLocal (a p k : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ Real.exp (-(p / 2))) (hk : k = a / (1 - p * a / 2)) :
    a ≤ k ∧ k ≤ 1 ∧ k - a ≤ p * k / 2 := by
  have hcap := clipExpCap a p hp.1 ha.2
  have hq : a ≤ 1 - p * a / 2 := by
    linear_combination hcap + (mul_nonneg ha.1 (sq_nonneg p)) / 8
  have ha1 : a ≤ 1 := by linarith only [hq, mul_nonneg hp.1 ha.1]
  have hd : 0 < 1 - p * a / 2 := by linarith only [mul_le_one₀ hp.2 ha.1 ha1]
  have hk0 : 0 ≤ k := by rw [hk]; exact div_nonneg ha.1 hd.le
  have hk1 : k ≤ 1 := by rw [hk]; exact (div_le_one hd).mpr hq
  have hprod : k * (1 - p * a / 2) = a := by rw [hk, div_mul_cancel₀ _ hd.ne']
  have he : k - a = p * k * a / 2 := by linear_combination hprod
  have hpk := mul_nonneg hp.1 hk0
  refine ⟨sub_nonneg.mp ?_, hk1, ?_⟩
  · rw [he]
    exact div_nonneg (mul_nonneg hpk ha.1) (by norm_num)
  · rw [he]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hpk ha1) (by norm_num)

/-- Total and single-edge bounds following from the patience-two constraint. -/
theorem clipAgg {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2)
    (k : ι → ℝ) (hk : ∀ i ∈ D, k i = a i / (1 - p i * a i / 2))
    (B S H : ℝ) (hB : B = ∑ i ∈ D, a i) (hS : S = ∑ i ∈ D, (1 - p i) * a i)
    (hH : H = K - B) :
    0 ≤ R ∧ K ≤ 2 ∧ K - R ≤ 1 ∧ 0 ≤ H ∧ H ≤ (K - R)/2 ∧ R - H ≤ S ∧
      (∀ i ∈ D, 0 ≤ a i ∧ a i ≤ k i ∧ k i ≤ 1 ∧
        (1-p i)*k i ≤ R ∧ p i * k i ≤ K - R ∧ k i - a i ≤ H ∧
        S ≤ R - (1-p i)*(k i-a i) ∧ (1-p i)*a i ≤ S ∧ a i ≤ B) := by
  have edge (i : ι) (hi : i ∈ D) := clipKLocal (a i) (p i) (k i) (hp i hi) (ha i hi) (hk i hi)
  have hkn (i : ι) (hi : i ∈ D) : 0 ≤ k i := (ha i hi).1.trans (edge i hi).1
  have hrn (i : ι) (hi : i ∈ D) : 0 ≤ (1 - p i) * k i :=
    mul_nonneg (sub_nonneg.mpr (hp i hi).2) (hkn i hi)
  have hdn (i : ι) (hi : i ∈ D) : 0 ≤ k i - a i := sub_nonneg.mpr (edge i hi).1
  have hK' : K = ∑ i ∈ D, k i := by
    rw [hK]
    exact Finset.sum_congr rfl fun i hi => (hk i hi).symm
  have hR' : R = ∑ i ∈ D, (1 - p i) * k i := by
    rw [hR]
    exact Finset.sum_congr rfl fun i hi => by rw [hk i hi]
  have hP : K - R = ∑ i ∈ D, p i * k i := by
    rw [hK', hR', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hH' : H = ∑ i ∈ D, (k i - a i) := by
    rw [hH, hK', hB, Finset.sum_sub_distrib]
  have hD : R - S = ∑ i ∈ D, (1 - p i) * (k i - a i) := by
    rw [hR', hS, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_sub]
  have hb : K - R + (1-c)*R ≤ 1 := by
    have hPk : (∑ i ∈ D, p i * k i) = ∑ i ∈ D, p i * (a i / (1 - p i * a i / 2)) :=
      Finset.sum_congr rfl fun i hi => by rw [hk i hi]
    rw [hP, hPk]
    exact hbud
  have ht : Θ ≤ 1 ∧ Θ ≤ R := by
    rw [hΘ, hc]
    split_ifs with hr
    · rw [one_mul]
      exact ⟨hr, le_rfl⟩
    · have hr0 : R ≠ 0 := by linarith only [hr]
      rw [one_div, inv_mul_cancel₀ hr0]
      exact ⟨le_rfl, (lt_of_not_ge hr).le⟩
  have hRI : R ∈ Set.Icc (0 : ℝ) (3/2) := by
    refine ⟨?_, hRlow⟩
    rw [hR']
    exact Finset.sum_nonneg hrn
  have hK2 : K ≤ 2 := by linarith only [hb, hΘ, ht.1]
  have hP1 : K - R ≤ 1 := by linarith only [hb, hΘ, ht.2]
  have hH0 : 0 ≤ H := by rw [hH']; exact Finset.sum_nonneg hdn
  have hHP : H ≤ (K - R) / 2 := by
    rw [hH', hP, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (edge i hi).2.2
  have hDS : R - S ≤ H := by
    rw [hD, hH']
    exact Finset.sum_le_sum fun i hi =>
      mul_le_of_le_one_left (hdn i hi) (sub_le_self _ (hp i hi).1)
  refine ⟨hRI.1, hK2, hP1, hH0, hHP, by linarith only [hDS], ?_⟩
  intro i hi
  refine ⟨(ha i hi).1, (edge i hi).1, (edge i hi).2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR']
    exact Finset.single_le_sum hrn hi
  · rw [hP]
    exact Finset.single_le_sum (f := fun j => p j * k j)
      (fun j hj => mul_nonneg (hp j hj).1 (hkn j hj)) hi
  · rw [hH']
    exact Finset.single_le_sum hdn hi
  · have hs : (1 - p i) * (k i - a i) ≤ R - S := by
      rw [hD]
      exact Finset.single_le_sum (f := fun j => (1 - p j) * (k j - a j))
        (fun j hj => mul_nonneg (sub_nonneg.mpr (hp j hj).2) (hdn j hj)) hi
    linarith only [hs]
  · rw [hS]
    exact Finset.single_le_sum (f := fun j => (1 - p j) * a j)
      (fun j hj => mul_nonneg (sub_nonneg.mpr (hp j hj).2) (ha j hj).1) hi
  · rw [hB]
    exact Finset.single_le_sum (f := a) (fun j hj => (ha j hj).1) hi

end ClipPairs


namespace ClipPairs

/-- Exchange the two indices after subtracting the common diagonal. -/
private theorem swap_erase_sum {ι : Type} [DecidableEq ι] (D : Finset ι)
    (f : ι → ι → ℝ) :
    (∑ i ∈ D, ∑ j ∈ D.erase i, f i j) =
      ∑ j ∈ D, ∑ i ∈ D.erase j, f i j := by
  have off (g : ι → ι → ℝ) :
      (∑ i ∈ D, ∑ j ∈ D.erase i, g i j) =
        (∑ i ∈ D, ∑ j ∈ D, g i j) - ∑ i ∈ D, g i i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact eq_sub_of_add_eq (Finset.sum_erase_add D (g i) hi)
  rw [off f, off (fun i j => f j i), Finset.sum_comm]


/-- Young's inequality with different weights on the two erasures.
The choice of X follows the exponential increment, even on small edges. -/
private lemma young_pair (x y r l X Y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (hX : 0 < X) (hz : 0 ≤ z) (hXY : l * z ≤ X * Y) :
    r * x ^ 2 * l * (y ^ 2 * z) ≤
      x ^ 3 / 2 * (r * l * y * X) + y ^ 3 / 2 * (r * x * Y * z) := by
  apply le_of_mul_le_mul_left _ hX
  have hs := mul_nonneg (show 0 ≤ r * x * y * l / 2 by positivity)
    (sq_nonneg (x * X - y * z))
  have ht := mul_le_mul_of_nonneg_left hXY (show 0 ≤ r * x * y ^ 3 * z / 2 by positivity)
  linarith only [hs, ht]

theorem young_sum {ι : Type} [DecidableEq ι] (D : Finset ι)
    (a r L X Y : ι → ℝ) (v B S : ℝ)
    (ha : ∀ i ∈ D, 0 ≤ a i) (hr : ∀ i ∈ D, 0 ≤ r i)
    (hL : ∀ i ∈ D, 0 ≤ L i) (hX : ∀ i ∈ D, 0 < X i)
    (hXY : ∀ i ∈ D, ∀ j ∈ D, L i * (1 + v * a j) ≤ X i * Y j)
    (hv : 0 ≤ v) (hB : B = ∑ i ∈ D, a i) (hS : S = ∑ i ∈ D, r i * a i) :
    (∑ i ∈ D, r i * (a i) ^ 2 * L i *
      (∑ j ∈ D.erase i, (a j) ^ 2 * (1 + v * a j))) ≤
    ∑ i ∈ D, ((a i) ^ 3 / 2) *
      (r i * L i * (B - a i) * X i +
        (S - r i * a i) * Y i * (1 + v * a i)) := by
  let f (i j : ι) := (a i) ^ 3 / 2 * (r i * L i * a j * X i)
  let g (i j : ι) := (a j) ^ 3 / 2 * (r i * a i * Y j * (1 + v * a j))
  calc
    _ ≤ ∑ i ∈ D, ∑ j ∈ D.erase i, (f i j + g i j) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j hj
      have hjD := (Finset.mem_erase.mp hj).2
      have hj0 := ha j hjD
      exact young_pair (a i) (a j) (r i) (L i) (X i) (Y j) (1 + v * a j)
        (ha i hi) hj0 (hr i hi) (hL i hi) (hX i hi) (by positivity) (hXY i hi j hjD)
    _ = (∑ i ∈ D, ∑ j ∈ D.erase i, f i j) +
        (∑ i ∈ D, ∑ j ∈ D.erase i, g i j) := by
      simp only [Finset.sum_add_distrib]
    _ = ∑ i ∈ D, ((∑ j ∈ D.erase i, f i j) + (∑ j ∈ D.erase i, g j i)) := by
      rw [swap_erase_sum D g, Finset.sum_add_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hDa : (∑ j ∈ D.erase i, a j) = B - a i := by
        rw [hB]
        exact eq_sub_of_add_eq (Finset.sum_erase_add D a hi)
      have hDr : (∑ j ∈ D.erase i, r j * a j) = S - r i * a i := by
        rw [hS]
        exact eq_sub_of_add_eq (Finset.sum_erase_add D (fun j => r j * a j) hi)
      simp only [f, g, ← Finset.mul_sum, ← Finset.sum_mul, hDa, hDr]
      ring

end ClipPairs


namespace ClipPairs

/-- Exchange the two indices after subtracting the common diagonal. -/
private theorem swap_for_survival {ι : Type} [DecidableEq ι] (D : Finset ι)
    (f : ι → ι → ℝ) :
    (∑ i ∈ D, ∑ j ∈ D.erase i, f i j) =
      ∑ j ∈ D, ∑ i ∈ D.erase j, f i j := by
  have off (g : ι → ι → ℝ) :
      (∑ i ∈ D, ∑ j ∈ D.erase i, g i j) =
        (∑ i ∈ D, ∑ j ∈ D, g i j) - ∑ i ∈ D, g i i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact eq_sub_of_add_eq (Finset.sum_erase_add D (g i) hi)
  rw [off f, off (fun i j => f j i), Finset.sum_comm]

/-- Any upper bound of the indicated form on the mixed fourth-power sum
gives a pointwise survival lower bound with the same two coefficient functions. -/
theorem survival_general {ι : Type} [DecidableEq ι] (D : Finset ι)
    (a r L X Y : ι → ℝ) (v B S : ℝ)
    (hB : B = ∑ i ∈ D, a i) (hS : S = ∑ i ∈ D, r i * a i)
    (he : ∀ i ∈ D, Real.exp (v * a i) = 1 + a i * L i)
    (hcross : (∑ i ∈ D, r i * (a i) ^ 2 * L i *
        (∑ j ∈ D.erase i, (a j) ^ 2 * (1 + v * a j))) ≤
      ∑ i ∈ D, ((a i) ^ 3 / 2) *
        (r i * L i * (B - a i) * X i +
          (S - r i * a i) * Y i * (1 + v * a i))) :
    Real.exp (-(v * B)) * (S + ∑ i ∈ D, (a i) ^ 2 *
      (r i * L i * (1 - (a i) * v ^ 2 / 4 * (B - a i) * X i) -
        (S - r i * a i) * v ^ 2 / 2 * (1 + v * a i) * (1 + a i * Y i / 2))) ≤
    ∑ i ∈ D, r i * a i *
      (Real.exp (-(v * ∑ j ∈ D.erase i, a j)) *
        (1 - ∑ j ∈ D.erase i, ((v * a j) ^ 2 / 2 + (v * a j) ^ 3 / 2))) := by
  let q (i : ι) := r i * a i
  let p (i : ι) := r i * (a i) ^ 2 * L i
  let w (i : ι) := (a i) ^ 2 * (1 + v * a i)
  let E (i : ι) := ∑ j ∈ D.erase i, w j
  let c := v ^ 2 / 2
  let A (i : ι) := ((a i) ^ 3 / 2) *
    (r i * L i * (B - a i) * X i +
      (S - r i * a i) * Y i * (1 + v * a i))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hq : S = ∑ i ∈ D, q i := hS
  -- Exchange the two indices in the term that does not contain L.
  have hbase : (∑ i ∈ D, q i * E i) = ∑ i ∈ D, (S - q i) * w i := by
    calc
      _ = ∑ i ∈ D, ∑ j ∈ D.erase i, q i * w j := by
        simp only [E, Finset.mul_sum]
      _ = ∑ i ∈ D, ∑ j ∈ D.erase i, q j * w i :=
        swap_for_survival D (fun i j => q i * w j)
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hqi : (∑ j ∈ D.erase i, q j) = S - q i := by
          rw [hq]
          exact eq_sub_of_add_eq (Finset.sum_erase_add D q hi)
        rw [← Finset.sum_mul, hqi]
  have hmixed : (∑ i ∈ D, p i * E i) ≤ ∑ i ∈ D, A i := hcross
  -- The coefficient of the mixed term is nonpositive for every real v.
  have hgain :
      (∑ i ∈ D, (a i) ^ 2 *
        (r i * L i * (1 - (a i) * v ^ 2 / 4 * (B - a i) * X i) -
          (S - r i * a i) * v ^ 2 / 2 * (1 + v * a i) * (1 + a i * Y i / 2))) ≤
      ∑ i ∈ D, (p i - c * (q i * E i) - c * (p i * E i)) := by
    calc
      _ = ∑ i ∈ D, (p i - c * ((S - q i) * w i) - c * A i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp only [p, c, q, w, A]
        ring
      _ ≤ _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hbase]
        exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hmixed hc)
  have hcost (i : ι) :
      (∑ j ∈ D.erase i, ((v * a j) ^ 2 / 2 + (v * a j) ^ 3 / 2)) = c * E i := by
    dsimp only [E]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp only [c, w]
    ring
  have hexp (i : ι) (hi : i ∈ D) :
      Real.exp (-(v * ∑ j ∈ D.erase i, a j)) =
        Real.exp (-(v * B)) * (1 + a i * L i) := by
    have hai : (∑ j ∈ D.erase i, a j) = B - a i := by
      rw [hB]
      exact eq_sub_of_add_eq (Finset.sum_erase_add D a hi)
    rw [hai, ← he i hi, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (-(v * B)) *
        (S + ∑ i ∈ D, (p i - c * (q i * E i) - c * (p i * E i))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hgain) (Real.exp_pos _).le
    _ = _ := by
      rw [hq, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hexp i hi, hcost i]
      dsimp only [q, p]
      ring

end ClipPairs

namespace ClipPairs

noncomputable def west (a v : ℝ) : ℝ :=
  (6/5) * (1 + v*a/2 + (v*a)^2/4)

noncomputable def east (a v : ℝ) : ℝ :=
  (5/6) * v * (1 + v*a)

noncomputable def edgeFloor (a r K H S v : ℝ) : ℝ :=
  (1 + v*H) * r * (v + a*v^2/2 + a^2*v^3/6) *
      (1 - a*v^2/4 * (K-a) * west a v) -
  (1 + v*H*(1 + 3*v/10)) * (S-r*a) * v^2/2 * (1+v*a) * (1+a*east a v/2)

private theorem edge_floor_le (a r K B H S v L : ℝ) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hr : 0 ≤ r) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hH : 0 ≤ H) (hH1 : H ≤ 1/2) (hK2 : K ≤ 2)
    (hBK : B ≤ K) (hS : r*a ≤ S) (hL : v + a*v^2/2 + a^2*v^3/6 ≤ L) :
    edgeFloor a r K H S v ≤ Real.exp (v*H) *
      (r*L*(1-a*v^2/4*(B-a)*west a v) -
       (S-r*a)*v^2/2*(1+v*a)*(1+a*east a v/2)) := by
  have hl : 0 ≤ L := le_trans (by positivity) hL
  have hx : v*a ≤ 1 := mul_le_one₀ hv1 ha ha1
  have hw : 0 ≤ west a v := by unfold west; positivity
  have he : 0 ≤ east a v := by unfold east; positivity
  have hw1 : west a v ≤ 21/10 := by
    have hsq : (v*a)^2 ≤ 1 := by nlinarith [mul_nonneg hv ha]
    unfold west
    linarith
  have hu : v^2 ≤ 1 := by nlinarith
  have h0 : 0 ≤ 1 - a*v^2/4*(K-a)*west a v := by
    have h1 : a*(K-a) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hK2 ha]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v^2*west a v by positivity)
    have h3 := mul_le_mul_of_nonneg_right hu hw
    linarith
  have hmon : 1-a*v^2/4*(K-a)*west a v ≤ 1-a*v^2/4*(B-a)*west a v := by
    linarith only [mul_le_mul_of_nonneg_left hBK (show 0 ≤ a*v^2*west a v by positivity)]
  have hlo : 1 + v*H ≤ Real.exp (v*H) := by
    simpa only [add_comm] using Real.add_one_le_exp (v*H)
  have hhi : Real.exp (v*H) ≤ 1+v*H*(1+3*v/10) := by
    have hm : v*H ≤ 1/2 := (mul_le_of_le_one_left hH hv1).trans hH1
    have h := clipExpHalf (v*H) (by positivity) hm
    linarith only [h, mul_le_mul_of_nonneg_left hH1 (show 0 ≤ v^2*H by positivity)]
  unfold edgeFloor
  rw [mul_sub (Real.exp (v*H))]
  apply sub_le_sub
  · rw [← mul_assoc (Real.exp (v*H)) (r * L), ← mul_assoc (Real.exp (v*H)) r]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hlo hr) hL
      (by positivity) (by positivity)) hmon h0 (by positivity)
  · have hs : 0 ≤ S-r*a := sub_nonneg.mpr hS
    have t := mul_le_mul_of_nonneg_right hhi
      (show 0 ≤ (S-r*a)*v^2/2*(1+v*a)*(1+a*east a v/2) by positivity)
    linarith only [t]

theorem first_floor {ι : Type} [DecidableEq ι] (D : Finset ι)
    (a r : ι → ℝ) (v B S K H : ℝ)
    (ha : ∀ i ∈ D, 0 ≤ a i) (ha1 : ∀ i ∈ D, a i ≤ 1)
    (hr : ∀ i ∈ D, 0 ≤ r i) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hK2 : K ≤ 2) (hH : H = K-B) (hH0 : 0 ≤ H) (hH1 : H ≤ 1/2)
    (hB : B = ∑ i ∈ D, a i) (hS : S = ∑ i ∈ D, r i * a i) :
    Real.exp (-(v*K)) * (S * (1 + v*H) +
      ∑ i ∈ D, (a i)^2 * edgeFloor (a i) (r i) K H S v) ≤
    ∑ i ∈ D, r i * a i *
      (Real.exp (-(v * ∑ j ∈ D.erase i, a j)) *
        (1 - ∑ j ∈ D.erase i, ((v * a j) ^ 2 / 2 + (v * a j) ^ 3 / 2))) := by
  have hL := fun i hi => clipExpStrong (a i) v (ha i hi) (ha1 i hi) hv hv1
  choose! L he hlo hhi using hL
  let X := fun i => west (a i) v
  let Y := fun i => east (a i) v
  have hL0 : ∀ i ∈ D, 0 ≤ L i := by
    intro i hi
    have hi0 := ha i hi
    exact le_trans (by positivity) (hlo i hi)
  have hX : ∀ i ∈ D, 0 < X i := by
    intro i hi
    have hi0 := ha i hi
    unfold X west
    positivity
  have hXY : ∀ i ∈ D, ∀ j ∈ D, L i * (1+v*a j) ≤ X i * Y j := by
    intro i hi j hj
    have hj0 := ha j hj
    have h := mul_le_mul_of_nonneg_right (hhi i hi) (show 0 ≤ 1+v*a j by positivity)
    unfold X west Y east
    linarith only [h]
  have cross := young_sum D a r L X Y v B S ha hr hL0 hX hXY hv hB hS
  refine le_trans ?_ (survival_general D a r L X Y v B S hB hS he cross)
  rw [show -(v*B) = -(v*K) + v*H by rw [hH]; ring, Real.exp_add, mul_assoc,
      mul_add (Real.exp (v*H)) S, Finset.mul_sum _ _ (Real.exp (v*H))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add
  · have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg (fun i hi => mul_nonneg (hr i hi) (ha i hi))
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (v*H)) hS0
  · refine Finset.sum_le_sum ?_
    intro i hi
    have hsi : r i*a i ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun j => r j*a j)
        (fun j hj => mul_nonneg (hr j hj) (ha j hj)) hi
    rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (edge_floor_le (a i) (r i) K B H S v (L i)
      (ha i hi) (ha1 i hi) (hr i hi) hv hv1 hH0 hH1 hK2 (by linarith) hsi (hlo i hi)) (sq_nonneg _)

end ClipPairs


namespace ClipPairs

noncomputable def account (a p R Θ S v Z : ℝ) : ℝ :=
  let q := 1 - p * a / 2
  let r := 1 - p
  q ^ 2 * Z + p ^ 2 * q / 2 + p * q / 2 * v * (Θ + S) -
    (1 - p / 2) * v * (p + Θ * v) +
    (2 * (R - Θ) / 3) * r * (1 - (1 - p / 2) * v)

/-- Per-edge estimate. The residual splits into a clipping term and
the nonnegative difference between the first and second powers of k. -/
theorem account_le (a p k R c Θ S v Z : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : k = a / (1 - p * a / 2)) (hk1 : k ≤ 1)
    (hR : 0 ≤ R) (hR1 : R ≤ 3 / 2)
    (hc : c = if R ≤ 1 then 1 else 1 / R) (hΘ : Θ = c * R)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    k ^ 2 * account a p R Θ S v Z ≤
      a ^ 2 * Z + (k - a) * (1 + v * Θ) -
      (k - a * (1 - a) / (1 - p * a / 2) ^ 2) * v * (1 + v * Θ - c * (1 - p)) -
      (1 - p) * (k - a) + S * v * (k - a) + (1 - c) * (1 - p) * k := by
  have hq : 0 < 1 - p * a / 2 := by
    linarith only [ha1, mul_le_mul_of_nonneg_right hp1 ha]
  have hk0 : 0 ≤ k := by
    rw [hk]
    exact div_nonneg ha hq.le
  have haq : a = k * (1 - p * a / 2) := ((eq_div_iff hq.ne').mp hk).symm
  have hsq : a ^ 2 = k ^ 2 * (1 - p * a / 2) ^ 2 := by
    rw [← mul_pow, ← haq]
  have hgap : k - a = k ^ 2 * p * (1 - p * a / 2) / 2 := by
    calc
      k - a = k * p * a / 2 := by linarith only [haq]
      _ = k * p * (k * (1 - p * a / 2)) / 2 := by rw [← haq]
      _ = _ := by ring
  have hquad : k - a * (1 - a) / (1 - p * a / 2) ^ 2 = k ^ 2 * (1 - p / 2) := by
    rw [hk]
    field_simp
    ring
  have hclip : 0 ≤ 1 - c := by
    rw [hc]
    split
    · exact sub_nonneg.mpr le_rfl
    · next h =>
        have hpos : 0 < R := lt_of_le_of_ne hR (by
          intro hzero
          apply h
          rw [← hzero]
          exact zero_le_one)
        exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith only [h]))
  have hrem : 0 ≤ 1 - c - 2 * (R - Θ) / 3 := by
    rw [hΘ]
    nlinarith only [mul_nonneg hclip (sub_nonneg.mpr hR1)]
  have htime : 0 ≤ 1 - (1 - p / 2) * v := by
    linarith only [hv1, mul_nonneg hp hv]
  have hdiff : 0 ≤ k - k ^ 2 := by
    nlinarith only [mul_nonneg hk0 (sub_nonneg.mpr hk1)]
  have hr := sub_nonneg.mpr hp1
  rw [hgap, hquad, hsq]
  apply sub_nonneg.mp
  calc
    0 ≤ k ^ 2 * (1 - c - 2 * (R - Θ) / 3) * (1 - p) * (1 - (1 - p / 2) * v) +
        (1 - c) * (1 - p) * (k - k ^ 2) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k) hrem) hr) htime)
        (mul_nonneg (mul_nonneg hclip hr) hdiff)
    _ = _ := by
      dsimp only [account]
      ring

end ClipPairs


namespace ClipPairs

noncomputable def rhs {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (c K Θ v : ℝ) : ℝ :=
  (∑ i ∈ D, (1-p i)*a i*(Real.exp (-(v * ∑ j ∈ D.erase i, a j)) *
    (1 - ∑ j ∈ D.erase i, ((v*a j)^2/2 + (v*a j)^3/2)))) -
  Θ * Real.exp (-(v*K)) +
  Real.exp (-(v*K)) * (∑ i ∈ D, ((a i/(1-p i*a i/2) - a i)*(1+v*Θ) -
    (a i/(1-p i*a i/2) - a i*(1-a i)/(1-p i*a i/2)^2)*v*(1+v*Θ-c*(1-p i))))

theorem rhs_cont {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (c K Θ : ℝ) : Continuous (rhs D a p c K Θ) := by
  unfold rhs
  fun_prop

private lemma clipIntSum {ι : Type} (D : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    (∫ v in (0 : ℝ)..1, ∑ i ∈ D, f i v) =
      ∑ i ∈ D, ∫ v in (0 : ℝ)..1, f i v := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add, ih]
    · exact (hf i).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      fun_prop

private lemma clipIntCorrection (A B C K T : ℝ) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v*K)) *
      (A*(1+v*T) - B*v*(1+v*T-C))) =
    A * (∫ v in (0 : ℝ)..1, Real.exp (-(v*K)) * (1+v*T)) -
    B * ((∫ v in (0 : ℝ)..1, v*Real.exp (-(v*K))*(1+v*T)) -
      C * (∫ v in (0 : ℝ)..1, v*Real.exp (-(v*K)))) := by
  calc
    _ = ∫ v in (0 : ℝ)..1, A * (Real.exp (-(v*K)) * (1+v*T)) -
        B * (v*Real.exp (-(v*K))*(1+v*T) - C * (v*Real.exp (-(v*K)))) := by
      apply intervalIntegral.integral_congr
      intro v _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      all_goals (apply Continuous.intervalIntegrable; fun_prop)

theorem rhs_integral {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (c K Θ : ℝ) :
    (∫ v in (0 : ℝ)..1, rhs D a p c K Θ v) =
    (∑ f ∈ D, (1 - p f) * a f * ∫ v in (0 : ℝ)..1,
            Real.exp (-(v * ∑ g ∈ D.erase f, a g)) *
              (1 - ∑ g ∈ D.erase f, ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  let f : ι → ℝ → ℝ := fun i v => (1-p i)*a i*(Real.exp (-(v * ∑ j ∈ D.erase i, a j)) *
    (1 - ∑ j ∈ D.erase i, ((v*a j)^2/2 + (v*a j)^3/2)))
  let g : ι → ℝ → ℝ := fun i v => (a i/(1-p i*a i/2) - a i)*(1+v*Θ) -
    (a i/(1-p i*a i/2) - a i*(1-a i)/(1-p i*a i/2)^2)*v*(1+v*Θ-c*(1-p i))
  have hf (i : ι) : Continuous (f i) := by unfold f; fun_prop
  have hg (i : ι) : Continuous (g i) := by unfold g; fun_prop
  have he (i : ι) : Continuous (fun v : ℝ => Real.exp (-(v*K)) * g i v) := by fun_prop
  change (∫ v in (0 : ℝ)..1, (∑ i ∈ D, f i v) - Θ * Real.exp (-(v*K)) +
    Real.exp (-(v*K)) * (∑ i ∈ D, g i v)) = _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    clipIntSum D f hf, intervalIntegral.integral_const_mul]
  · congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      rw [intervalIntegral.integral_const_mul]
    · calc
        _ = ∫ v in (0 : ℝ)..1, ∑ i ∈ D, Real.exp (-(v*K)) * g i v := by
          apply intervalIntegral.integral_congr
          intro v _
          simp only [Finset.mul_sum]
        _ = _ := by
          rw [clipIntSum D (fun i v => Real.exp (-(v*K)) * g i v) he]
          apply Finset.sum_congr rfl
          intro i _
          unfold g
          exact clipIntCorrection _ _ _ _ _
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

end ClipPairs

namespace ClipPairs

noncomputable def score (a p K R Θ H S v : ℝ) : ℝ :=
  account a p R Θ S v (edgeFloor a (1-p) K H S v)

/-- Only a scalar exponential integral of a polynomial remains. -/
def ScalarClaim : Prop :=
  ∀ (a p k K R Θ H S : ℝ),
    0 ≤ p → p ≤ 1 → 0 ≤ a → a ≤ Real.exp (-(p/2)) →
    k = a/(1-p*a/2) → a ≤ k → k ≤ 1 →
    0 ≤ R → R ≤ 3/2 → K ≤ 2 → Θ = min R 1 →
    (1-p)*k ≤ R → p*k ≤ K-R → K-R ≤ 1 →
    k-a ≤ H → H ≤ (K-R)/2 →
    R-H ≤ S → S ≤ R-(1-p)*(k-a) → (1-p)*a ≤ S →
      0 ≤ ∫ v in (0 : ℝ)..1, Real.exp (-(v*K)) * score a p K R Θ H S v

theorem score_cont (a p K R Θ H S : ℝ) :
    Continuous (fun v => Real.exp (-(v*K)) * score a p K R Θ H S v) := by
  unfold score account edgeFloor west east
  dsimp only
  fun_prop

private theorem sum_algebra {ι : Type} (D : Finset ι) (r k a F C : ι → ℝ)
    (S H Θ R c v : ℝ)
    (hS : S = ∑ i ∈ D, r i*a i)
    (hR : R = ∑ i ∈ D, r i*k i)
    (hH : H = ∑ i ∈ D, (k i-a i)) (hΘ : Θ = c * R) :
    (∑ i ∈ D, (F i + C i - r i*(k i-a i) + S*v*(k i-a i) + (1-c)*r i*k i)) =
      S * (1+v*H) + (∑ i ∈ D, F i) - Θ + (∑ i ∈ D, C i) := by
  have h1 : (∑ i ∈ D, r i * (k i - a i)) = R - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← hR, ← hS]
  have h2 : (∑ i ∈ D, (1-c)*r i*k i) = (1-c)*R := by
    simp_rw [mul_assoc (1-c)]
    rw [← Finset.mul_sum, hR]
  rw [Finset.sum_add_distrib, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h1, ← Finset.mul_sum, ← hH, hΘ]
  ring

theorem sum_floor {ι : Type} [DecidableEq ι] (D : Finset ι) (a p k : ι → ℝ)
    (v K B R c Θ H S : ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ i ∈ D, 0 ≤ a i ∧ a i ≤ 1)
    (hk : ∀ i ∈ D, k i = a i / (1-p i*a i/2))
    (hk1 : ∀ i ∈ D, k i ≤ 1)
    (hR : R = ∑ i ∈ D, (1-p i)*k i)
    (hK : K = ∑ i ∈ D, k i)
    (hB : B = ∑ i ∈ D, a i)
    (hS : S = ∑ i ∈ D, (1-p i)*a i)
    (hH : H = K-B) (hΘ : Θ = c*R)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 3/2) (hK2 : K ≤ 2)
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1/2) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ i ∈ D, (k i)^2 * (Real.exp (-(v*K)) * score (a i) (p i) K R Θ H S v)) ≤
      rhs D a p c K Θ v := by
  let r i := 1-p i
  let F (i : ι) := (a i)^2 * edgeFloor (a i) (r i) K H S v
  let C (i : ι) := (k i-a i)*(1+v*Θ) -
    (k i - a i*(1-a i)/(1-p i*a i/2)^2)*v*(1+v*Θ-c*r i)
  have heqH : H = ∑ i ∈ D, (k i-a i) := by rw [Finset.sum_sub_distrib, ← hK, ← hB, hH]
  have su : (∑ i ∈ D, (k i)^2 * score (a i) (p i) K R Θ H S v) ≤
      S*(1+v*H)+(∑ i ∈ D, F i)-Θ+(∑ i ∈ D, C i) := by
    rw [← sum_algebra D r k a F C S H Θ R c v hS hR heqH hΘ]
    refine Finset.sum_le_sum ?_
    intro i hi
    have h := account_le (a i) (p i) (k i) R c Θ S v
      (edgeFloor (a i) (r i) K H S v) (ha i hi).1 (ha i hi).2
      (hp i hi).1 (hp i hi).2 (hk i hi) (hk1 i hi) hR0 hR1 hc hΘ hv hv1
    unfold F C score
    unfold r at *
    linarith only [h]
  have sf := first_floor D a r v B S K H (fun i hi => (ha i hi).1)
    (fun i hi => (ha i hi).2) (fun i hi => sub_nonneg.mpr (hp i hi).2)
    hv hv1 hK2 hH hH0 hH1 hB hS
  have hcSum : (∑ i ∈ D, C i) =
      ∑ i ∈ D, ((a i/(1-p i*a i/2) - a i)*(1+v*Θ) -
        (a i/(1-p i*a i/2) - a i*(1-a i)/(1-p i*a i/2)^2)*v*(1+v*Θ-c*(1-p i))) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    unfold C r
    rw [hk i hi]
  calc
    _ = Real.exp (-(v*K)) * (∑ i ∈ D, (k i)^2 * score (a i) (p i) K R Θ H S v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left su (Real.exp_pos _).le
    _ ≤ rhs D a p c K Θ v := by
      rw [hcSum, mul_add (Real.exp _) (_ - Θ), mul_sub (Real.exp _) _ Θ]
      unfold rhs
      rw [mul_comm Θ]
      exact add_le_add (sub_le_sub sf le_rfl) le_rfl

end ClipPairs

open ClipPairs

namespace OfflineStochMatch.Attenuation

theorem from_scalar (hScalar : ClipPairs.ScalarClaim) {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ (∑ f ∈ D, (1 - p f) * a f * ∫ v in (0 : ℝ)..1,
            Real.exp (-(v * ∑ g ∈ D.erase f, a g)) *
              (1 - ∑ g ∈ D.erase f, ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))  := by
  let k i := a i/(1-p i*a i/2)
  let B := ∑ i ∈ D, a i
  let S := ∑ i ∈ D, (1-p i)*a i
  let H := K-B
  have hk : ∀ i ∈ D, k i = a i/(1-p i*a i/2) := fun _ _ => rfl
  obtain ⟨hR0,hK2,hP1,hH0,hHP,hRS,edge⟩ := clipAgg D a p hp ha R c K Θ hR hc hK hΘ hbud hRlow k hk B S H rfl rfl rfl
  have hmin : Θ = min R 1 := by
    rw [hΘ,hc]
    split
    · rename_i hr
      rw [one_mul,min_eq_left hr]
    · rename_i hr
      rw [min_eq_right (le_of_not_ge hr), one_div,inv_mul_cancel₀ (by linarith : R ≠ 0)]
  let g (i : ι) (v : ℝ) := (k i)^2*(Real.exp (-(v*K))*score (a i) (p i) K R Θ H S v)
  have con (i : ι) : Continuous (g i) :=
    continuous_const.mul (score_cont (a i) (p i) K R Θ H S)
  rw [← rhs_integral D a p c K Θ]
  calc
    0 ≤ ∫ v in (0 : ℝ)..1, (∑ i ∈ D, g i v) := by
      rw [ClipPairs.clipIntSum D g con]
      refine Finset.sum_nonneg ?_
      intro i hi
      unfold g
      rw [intervalIntegral.integral_const_mul]
      obtain ⟨ha0,hak,hk1,hr,hpK,hdH,hSD,haS,_⟩ := edge i hi
      exact mul_nonneg (sq_nonneg _) (hScalar (a i) (p i) (k i) K R Θ H S
        (hp i hi).1 (hp i hi).2 ha0 (ha i hi).2 rfl hak hk1 hR0 hRlow hK2
        hmin hr hpK hP1 hdH hHP hRS hSD haS)
    _ ≤ ∫ v in (0 : ℝ)..1, rhs D a p c K Θ v := by
      have cs : Continuous (fun v => ∑ i ∈ D, g i v) := by fun_prop
      apply intervalIntegral.integral_mono_on (by norm_num)
        (cs.intervalIntegrable _ _) ((rhs_cont D a p c K Θ).intervalIntegrable _ _)
      intro v hv
      have hk1 (i : ι) (hi : i ∈ D) := (edge i hi).2.2.1
      have ha1 (i : ι) (hi : i ∈ D) : 0 ≤ a i ∧ a i ≤ 1 :=
        ⟨(ha i hi).1,(edge i hi).2.1.trans (hk1 i hi)⟩
      exact sum_floor D a p k v K B R c Θ H S hp ha1 hk hk1 hR hK rfl rfl rfl
        hΘ hc hR0 hRlow hK2 hH0 (by linarith) hv.1 hv.2


end OfflineStochMatch.Attenuation


namespace ClipPairs

-- Use the same seven scalar parameters in every coefficient.
-- For powers three through seven, x and y are the two products in edgeFloor
-- before applying the weights 1-p and S-(1-p)*a respectively.

noncomputable def c0 (a p K R Θ H S : ℝ) : ℝ :=
  p^2 * (1-p*a/2) / 2 + 2 * (R-Θ) * (1-p) / 3

noncomputable def c1 (a p K R Θ H S : ℝ) : ℝ :=
  (1-p*a/2)^2 * (1-p) + p * (1-p*a/2) * (Θ+S) / 2 -
    (1-p/2) * p - 2 * (R-Θ) * (1-p) * (1-p/2) / 3

noncomputable def c2 (a p K R Θ H S : ℝ) : ℝ :=
  (1-p*a/2)^2 * ((1-p) * (a/2+H) - (S-(1-p)*a) / 2) - (1-p/2) * Θ

noncomputable def c3 (a p K R Θ H S : ℝ) : ℝ :=
  let x := a^2/6 + H*a/2 - 3*a*(K-a)/10
  let y := (17*a/12 + H) / 2
  (1-p*a/2)^2 * ((1-p)*x - (S-(1-p)*a)*y)

noncomputable def c4 (a p K R Θ H S : ℝ) : ℝ :=
  let x := H*a^2/6 - (a/2+H) * (3*a*(K-a)/10) - 3*a^2*(K-a)/20
  let y := (5*a^2/6 + H*(17*a/12) + 3*H/10) / 2
  (1-p*a/2)^2 * ((1-p)*x - (S-(1-p)*a)*y)

noncomputable def c5 (a p K R Θ H S : ℝ) : ℝ :=
  let x := -(a^2/6 + H*a/2) * (3*a*(K-a)/10) -
    (a/2+H) * (3*a^2*(K-a)/20) - 3*a^3*(K-a)/40
  let y := (5*a^3/12 + H*(5*a^2/6) + (3*H/10)*(17*a/12)) / 2
  (1-p*a/2)^2 * ((1-p)*x - (S-(1-p)*a)*y)

noncomputable def c6 (a p K R Θ H S : ℝ) : ℝ :=
  let x := -(H*a^2/6) * (3*a*(K-a)/10) -
    (a^2/6 + H*a/2) * (3*a^2*(K-a)/20) - (a/2+H) * (3*a^3*(K-a)/40)
  let y := (H*(5*a^3/12) + (3*H/10)*(5*a^2/6)) / 2
  (1-p*a/2)^2 * ((1-p)*x - (S-(1-p)*a)*y)

noncomputable def c7 (a p K R Θ H S : ℝ) : ℝ :=
  let x := -(H*a^2/6) * (3*a^2*(K-a)/20) -
    (a^2/6 + H*a/2) * (3*a^3*(K-a)/40)
  let y := (3*H/10)*(5*a^3/12)/2
  (1-p*a/2)^2 * ((1-p)*x - (S-(1-p)*a)*y)

noncomputable def c8 (a p K R Θ H S : ℝ) : ℝ :=
  (1-p*a/2)^2 * (1-p) * (-(H*a^2/6) * (3*a^3*(K-a)/40))

set_option maxHeartbeats 2200000 in
/-- The score has degree at most eight for every choice of the scalar parameters. -/
theorem score_eq_poly (a p K R Θ H S v : ℝ) :
    score a p K R Θ H S v =
      poly (c0 a p K R Θ H S) (c1 a p K R Θ H S) (c2 a p K R Θ H S)
        (c3 a p K R Θ H S) (c4 a p K R Θ H S) (c5 a p K R Θ H S)
        (c6 a p K R Θ H S) (c7 a p K R Θ H S) (c8 a p K R Θ H S) v := by
  unfold score account edgeFloor west east poly c0 c1 c2 c3 c4 c5 c6 c7 c8
  dsimp only
  generalize 1 - p * a / 2 = q
  generalize 1 - p = r
  generalize K - a = d
  generalize S - r*a = t
  ring

end ClipPairs

namespace ClipPairs

def ScalarSigns (a p K R Θ H S : ℝ) : Prop :=
  0 ≤ endpoint (c0 a p K R Θ H S) (c1 a p K R Θ H S) (c2 a p K R Θ H S)
    (c3 a p K R Θ H S) (c4 a p K R Θ H S) (c5 a p K R Θ H S)
    (c6 a p K R Θ H S) (c7 a p K R Θ H S) (c8 a p K R Θ H S) K ∧
  ∀ v ∈ Set.Icc (0 : ℝ) 1,
    0 ≤ remainder (c0 a p K R Θ H S) (c1 a p K R Θ H S) (c2 a p K R Θ H S)
      (c3 a p K R Θ H S) (c4 a p K R Θ H S) (c5 a p K R Θ H S)
      (c6 a p K R Θ H S) (c7 a p K R Θ H S) (c8 a p K R Θ H S) v

def BoxSigns : Prop :=
  ∀ p k t R u z : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → k ∈ Set.Icc (0 : ℝ) 1 →
    t ∈ Set.Icc (0 : ℝ) 1 → R ∈ Set.Icc (0 : ℝ) (3/2) →
    u ∈ Set.Icc (0 : ℝ) 1 → z ∈ Set.Icc (0 : ℝ) 1 →
    let a := 2*k/(2+p*k)
    let P := p*k + (1-p*k)*t
    let H := k-a+(P/2-(k-a))*u
    let S := R-H + z*(H-(1-p)*(k-a))
    ScalarSigns a p (R+P) R (min R 1) H S

/-- Closed interval coordinates, including the singleton case. -/
private theorem box_coordinate {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = l + (r-l)*t := by
  rcases (hl.trans hr).eq_or_lt with h | h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    linarith
  · have hw : 0 < r-l := sub_pos.mpr h
    refine ⟨(x-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr hl) hw.le,
      (div_le_one hw).mpr (sub_le_sub_right hr l)⟩, ?_⟩
    rw [mul_div_cancel₀ _ hw.ne']
    ring

theorem scalar_of_box (h : BoxSigns) : ScalarClaim := by
  intro a p k K R Θ H S hp0 hp1 ha0 _ hk hak hk1 hR0 hR1 _ hΘ _ hpK hK hH0 hH1 hS0 hS1 _
  have hk0 := ha0.trans hak
  have hpa : p*a ≤ 1 := calc
    p*a ≤ 1*a := mul_le_mul_of_nonneg_right hp1 ha0
    _ = a := one_mul _
    _ ≤ 1 := hak.trans hk1
  have hden : 0 < 1-p*a/2 := by linarith
  have ha : a = 2*k/(2+p*k) := by
    apply (eq_div_iff (by positivity : 2+p*k ≠ 0)).mpr
    have he := (eq_div_iff hden.ne').mp hk
    linarith only [he]
  obtain ⟨t, ht, hP⟩ := box_coordinate hpK hK
  obtain ⟨u, hu, hH⟩ := box_coordinate hH0 hH1
  obtain ⟨z, hz, hZ⟩ := box_coordinate hS0 hS1
  have hS : S = R-H + z*(H-(1-p)*(k-a)) := by
    calc
      _ = R-H + (R-(1-p)*(k-a)-(R-H))*z := hZ
      _ = _ := by ring
  have hs := h p k t R u z ⟨hp0, hp1⟩ ⟨hk0, hk1⟩ ht ⟨hR0, hR1⟩ hu hz
  dsimp only at hs
  rw [← ha, ← hP, show R+(K-R) = K by ring, ← hH, ← hS, ← hΘ] at hs
  simp_rw [score_eq_poly]
  exact by_signs _ _ _ _ _ _ _ _ _ K hs.1 hs.2

end ClipPairs


namespace Packed

open Filter Topology

noncomputable def cube {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i / (1 + x i)

/-- Approach each boundary point radially from the image of the nonnegative orthant. -/
theorem extend {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hc : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ x : Fin d → ℝ, 0 ≤ x → 0 ≤ f (cube x))
    (v : Fin d → ℝ) (hv : v ∈ Set.Icc 0 1) : 0 ≤ f v := by
  let g : ℝ → Fin d → ℝ := fun r => r • v
  have hlim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 v) := by
    have hg : Continuous g := continuous_id.smul continuous_const
    have ht : Tendsto g (𝓝 (1 : ℝ)) (𝓝 (g 1)) := hg.tendsto 1
    rw [show g 1 = v by simp [g]] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hr : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have good : ∀ᶠ r in 𝓝[<] (1 : ℝ), g r ∈ Set.Icc 0 1 ∧ 0 ≤ f (g r) := by
    filter_upwards [hr] with r hri
    have bounds (i : Fin d) : 0 ≤ g r i ∧ g r i < 1 := by
      change 0 ≤ r * v i ∧ r * v i < 1
      have vi : 0 ≤ v i ∧ v i ≤ 1 := ⟨hv.1 i, hv.2 i⟩
      exact ⟨mul_nonneg hri.1.le vi.1,
        lt_of_le_of_lt (mul_le_of_le_one_right hri.1.le vi.2) hri.2⟩
    refine ⟨⟨fun i => (bounds i).1, fun i => (bounds i).2.le⟩, ?_⟩
    let x : Fin d → ℝ := fun i => g r i / (1 - g r i)
    have denom (i : Fin d) : 0 < 1 - g r i := sub_pos.mpr (bounds i).2
    have hx : 0 ≤ x := fun i => div_nonneg (bounds i).1 (denom i).le
    have eq : cube x = g r := by
      funext i
      change x i / (1 + x i) = g r i
      have hp : 0 < 1 + x i := add_pos_of_pos_of_nonneg zero_lt_one (hx i)
      rw [div_eq_iff hp.ne']
      unfold x
      field_simp [(denom i).ne']
      ring
    rw [← eq]
    exact h x hx
  have within : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝[Set.Icc 0 1] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, good.mono fun _ hgood => hgood.1⟩
  exact ge_of_tendsto ((hc v hv).tendsto.comp within) (good.mono fun _ hgood => hgood.2)

end Packed

namespace Packed

open ClipPairs

noncomputable def values (y : Fin 7 → ℝ) (l h n : ℕ) (high : Bool) : Fin 10 → ℝ :=
  let p := ((l : ℝ) + ((h : ℝ) - l) * y 0) / n
  let k := y 1
  let R := if high then (2 + y 3) / 2 else y 3
  let Θ := if high then 1 else R
  let a := 2*k / (2+p*k)
  ![p,k,y 2,R,Θ,y 4,y 5,y 6,a,1-p*a/2]

noncomputable def realEnd (env : Fin 10 → ℝ) : ℝ :=
  let p := env 0
  let k := env 1
  let t := env 2
  let R := env 3
  let Θ := env 4
  let u := env 5
  let z := env 6
  let a := env 8
  let P := p*k + (1-p*k)*t
  let H := k-a+(P/2-(k-a))*u
  let S := R-H + z*(H-(1-p)*(k-a))
  let K := R+P
  endpoint (c0 a p K R Θ H S) (c1 a p K R Θ H S) (c2 a p K R Θ H S)
    (c3 a p K R Θ H S) (c4 a p K R Θ H S) (c5 a p K R Θ H S)
    (c6 a p K R Θ H S) (c7 a p K R Θ H S) (c8 a p K R Θ H S) K

noncomputable def realTail (env : Fin 10 → ℝ) : ℝ :=
  let p := env 0
  let k := env 1
  let t := env 2
  let R := env 3
  let Θ := env 4
  let u := env 5
  let z := env 6
  let v := env 7
  let a := env 8
  let P := p*k + (1-p*k)*t
  let H := k-a+(P/2-(k-a))*u
  let S := R-H + z*(H-(1-p)*(k-a))
  let K := R+P
  remainder (c0 a p K R Θ H S) (c1 a p K R Θ H S) (c2 a p K R Θ H S)
    (c3 a p K R Θ H S) (c4 a p K R Θ H S) (c5 a p K R Θ H S)
    (c6 a p K R Θ H S) (c7 a p K R Θ H S) (c8 a p K R Θ H S) v

end Packed

namespace Packed

open ClipPairs

set_option maxHeartbeats 2400000 in
private theorem realEnd_cont : Continuous realEnd := by
  unfold realEnd endpoint c0 c1 c2 c3 c4 c5 c6 c7 c8
  fun_prop

set_option maxHeartbeats 2400000 in
private theorem realTail_cont : Continuous realTail := by
  unfold realTail remainder c0 c1 c2 c3 c4 c5 c6 c7 c8
  fun_prop

private theorem values_cont (l h n : ℕ) (hl : l ≤ h) (high : Bool) :
    ContinuousOn (fun y => values y l h n high) (Set.Icc 0 1) := by
  let p (y : Fin 7 → ℝ) := ((l : ℝ) + ((h : ℝ) - l) * y 0) / n
  have cp : Continuous p := by unfold p; fun_prop
  have ca : ContinuousOn (fun y => 2*y 1/(2+p y*y 1)) (Set.Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro y hy
    have hy0 : 0 ≤ y 0 := hy.1 0
    have hy1 : 0 ≤ y 1 := hy.1 1
    have hlh : 0 ≤ (h : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hl)
    have hp : 0 ≤ p y := by unfold p; positivity
    positivity
  have cR : Continuous (fun y : Fin 7 → ℝ => if high then (2+y 3)/2 else y 3) := by
    cases high <;> simp <;> fun_prop
  have cΘ : Continuous (fun y : Fin 7 → ℝ => if high then (1 : ℝ) else y 3) := by
    cases high <;> simp <;> fun_prop
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact cp.continuousOn
  · exact (continuous_apply (1 : Fin 7)).continuousOn
  · exact (continuous_apply (2 : Fin 7)).continuousOn
  · exact cR.continuousOn
  · cases high <;> exact cΘ.continuousOn
  · exact (continuous_apply (4 : Fin 7)).continuousOn
  · exact (continuous_apply (5 : Fin 7)).continuousOn
  · exact (continuous_apply (6 : Fin 7)).continuousOn
  · exact ca
  · exact continuousOn_const.sub ((cp.continuousOn.mul ca).div_const 2)

def boxCheck (f : (Fin 10 → ℝ) → ℝ) (l h n : ℕ) (high : Bool) : Prop :=
  ∀ x : Fin 7 → ℝ, 0 ≤ x → 0 ≤ f (values (cube x) l h n high)

private noncomputable def actual (p k t R u z v : ℝ) : Fin 10 → ℝ :=
  let a := 2*k/(2+p*k)
  ![p,k,t,R,min R 1,u,z,v,a,1-p*a/2]

private theorem lift_box (f : (Fin 10 → ℝ) → ℝ) (hf : Continuous f)
    (l h n : ℕ) (hl : l ≤ h) (high : Bool) (check : boxCheck f l h n high)
    (p k t R u z v s r : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (ep : ((l : ℝ) + ((h : ℝ) - l) * s) / n = p)
    (eR : (if high then (2+r)/2 else r) = R)
    (eΘ : (if high then (1 : ℝ) else R) = min R 1) :
    0 ≤ f (actual p k t R u z v) := by
  let y : Fin 7 → ℝ := ![s,k,t,r,u,z,v]
  have hy : y ∈ Set.Icc 0 1 := by
    have hb (i : Fin 7) : y i ∈ Set.Icc (0 : ℝ) 1 := by
      fin_cases i
      · exact hs
      · exact hk
      · exact ht
      · exact hr
      · exact hu
      · exact hz
      · exact hv
    exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩
  have eq : values y l h n high = actual p k t R u z v := by
    unfold values actual
    dsimp [y]
    rw [ep, eR, eΘ]
  rw [← eq]
  exact extend (f := fun x => f (values x l h n high))
    (hf.comp_continuousOn (values_cont l h n hl high)) check y hy

end Packed

namespace Packed

open ClipPairs

set_option maxHeartbeats 1200000 in
theorem box_of_checks
    (e00 : boxCheck realEnd 0 1 2 false) (e01 : boxCheck realEnd 0 1 2 true)
    (e10 : boxCheck realEnd 1 2 2 false) (e11 : boxCheck realEnd 1 2 2 true)
    (t0 : boxCheck realTail 0 1 1 false) (t1 : boxCheck realTail 0 1 1 true) :
    BoxSigns := by
  intro p k t R u z hp hk ht hR hu hz
  obtain ⟨b,r,hr,eR,eΘ⟩ : ∃ b : Bool, ∃ r ∈ Set.Icc (0 : ℝ) 1,
      (if b then (2+r)/2 else r) = R ∧ (if b then (1 : ℝ) else R) = min R 1 := by
    rcases le_total R 1 with le | ge
    · exact ⟨false,R,⟨hR.1,le⟩,rfl,(min_eq_left le).symm⟩
    · refine ⟨true,2*R-2,⟨by linarith, by linarith [hR.2]⟩,?_,(min_eq_right ge).symm⟩
      change (2+(2*R-2))/2 = R
      ring
  have low : boxCheck realEnd 0 1 2 b := by cases b <;> assumption
  have high : boxCheck realEnd 1 2 2 b := by cases b <;> assumption
  have tail : boxCheck realTail 0 1 1 b := by cases b <;> assumption
  constructor
  · change 0 ≤ realEnd (actual p k t R u z 0)
    rcases le_total p (1/2) with le | ge
    · refine lift_box realEnd realEnd_cont 0 1 2 (by decide) b low p k t R u z 0 (2*p) r
        ⟨by linarith [hp.1], by linarith⟩ hk ht hr hu hz ⟨le_rfl,zero_le_one⟩ ?_ eR eΘ
      push_cast
      ring
    · refine lift_box realEnd realEnd_cont 1 2 2 (by decide) b high p k t R u z 0 (2*p-1) r
        ⟨by linarith, by linarith [hp.2]⟩ hk ht hr hu hz ⟨le_rfl,zero_le_one⟩ ?_ eR eΘ
      push_cast
      ring
  · intro v hv
    change 0 ≤ realTail (actual p k t R u z v)
    exact lift_box realTail realTail_cont 0 1 1 (by decide) b tail p k t R u z v p r
      hp hk ht hr hu hz hv (by simp) eR eΘ

end Packed



namespace Packed

inductive Expn where
  | atom (i : Fin 10)
  | lit (n : ℕ)
  | add (a b : Expn)
  | sub (a b : Expn)
  | mul (a b : Expn)
  | neg (a : Expn)
  | pow (a : Expn) (n : ℕ)
  | quotN (a : Expn) (n : ℕ)

noncomputable def Expn.ev (v : Fin 10 → ℝ) : Expn → ℝ
  | .atom i => v i
  | .lit n => n
  | .add a b => ev v a + ev v b
  | .sub a b => ev v a - ev v b
  | .mul a b => ev v a * ev v b
  | .neg a => -ev v a
  | .pow a n => ev v a ^ n
  | .quotN a n => ev v a / ((n : ℝ) + 1)

section Formulas
open Expn (lit atom neg)

-- Positive literal denominators use the predecessor encoding of Expn.quotN.
def literalDiv (a : Expn) (n : ℕ) : Expn := Expn.quotN a (n - 1)

local infixl:65 " +ₑ " => Expn.add
local infixl:65 " -ₑ " => Expn.sub
local infixl:70 " *ₑ " => Expn.mul
local infixl:70 " /ₑ " => literalDiv
local infixr:80 " ^ₑ " => Expn.pow

-- The ordered environment is p, k, t, R, Θ, u, z, v, a, q.
local notation "ppₑ" => atom 0
local notation "kkₑ" => atom 1
local notation "ttₑ" => atom 2
local notation "RRₑ" => atom 3
local notation "ΘΘₑ" => atom 4
local notation "uuₑ" => atom 5
local notation "zzₑ" => atom 6
local notation "vvₑ" => atom 7
local notation "aaₑ" => atom 8
local notation "qqₑ" => atom 9

def eP : Expn := ppₑ *ₑ kkₑ +ₑ (lit 1 -ₑ ppₑ *ₑ kkₑ) *ₑ ttₑ
def eK : Expn := RRₑ +ₑ eP
def eH : Expn := kkₑ -ₑ aaₑ +ₑ (eP /ₑ 2 -ₑ (kkₑ -ₑ aaₑ)) *ₑ uuₑ
def eS : Expn := RRₑ -ₑ eH +ₑ zzₑ *ₑ (eH -ₑ (lit 1 -ₑ ppₑ) *ₑ (kkₑ -ₑ aaₑ))

def ec0 : Expn :=
  ppₑ ^ₑ 2 *ₑ qqₑ /ₑ 2 +ₑ lit 2 *ₑ (RRₑ -ₑ ΘΘₑ) *ₑ (lit 1 -ₑ ppₑ) /ₑ 3

def ec1 : Expn :=
  qqₑ ^ₑ 2 *ₑ (lit 1 -ₑ ppₑ) +ₑ ppₑ *ₑ qqₑ *ₑ (ΘΘₑ +ₑ eS) /ₑ 2 -ₑ
    (lit 1 -ₑ ppₑ /ₑ 2) *ₑ ppₑ -ₑ
    lit 2 *ₑ (RRₑ -ₑ ΘΘₑ) *ₑ (lit 1 -ₑ ppₑ) *ₑ (lit 1 -ₑ ppₑ /ₑ 2) /ₑ 3

def ec2 : Expn :=
  qqₑ ^ₑ 2 *ₑ ((lit 1 -ₑ ppₑ) *ₑ (aaₑ /ₑ 2 +ₑ eH) -ₑ
    (eS -ₑ (lit 1 -ₑ ppₑ) *ₑ aaₑ) /ₑ 2) -ₑ (lit 1 -ₑ ppₑ /ₑ 2) *ₑ ΘΘₑ

def ec3 : Expn :=
  let x := aaₑ ^ₑ 2 /ₑ 6 +ₑ eH *ₑ aaₑ /ₑ 2 -ₑ lit 3 *ₑ aaₑ *ₑ (eK -ₑ aaₑ) /ₑ 10
  let y := (lit 17 *ₑ aaₑ /ₑ 12 +ₑ eH) /ₑ 2
  qqₑ ^ₑ 2 *ₑ ((lit 1 -ₑ ppₑ) *ₑ x -ₑ (eS -ₑ (lit 1 -ₑ ppₑ) *ₑ aaₑ) *ₑ y)

def ec4 : Expn :=
  let x := eH *ₑ aaₑ ^ₑ 2 /ₑ 6 -ₑ (aaₑ /ₑ 2 +ₑ eH) *ₑ
    (lit 3 *ₑ aaₑ *ₑ (eK -ₑ aaₑ) /ₑ 10) -ₑ lit 3 *ₑ aaₑ ^ₑ 2 *ₑ (eK -ₑ aaₑ) /ₑ 20
  let y := (lit 5 *ₑ aaₑ ^ₑ 2 /ₑ 6 +ₑ eH *ₑ (lit 17 *ₑ aaₑ /ₑ 12) +ₑ lit 3 *ₑ eH /ₑ 10) /ₑ 2
  qqₑ ^ₑ 2 *ₑ ((lit 1 -ₑ ppₑ) *ₑ x -ₑ (eS -ₑ (lit 1 -ₑ ppₑ) *ₑ aaₑ) *ₑ y)

def ec5 : Expn :=
  let x := neg (aaₑ ^ₑ 2 /ₑ 6 +ₑ eH *ₑ aaₑ /ₑ 2) *ₑ (lit 3 *ₑ aaₑ *ₑ (eK -ₑ aaₑ) /ₑ 10) -ₑ
    (aaₑ /ₑ 2 +ₑ eH) *ₑ (lit 3 *ₑ aaₑ ^ₑ 2 *ₑ (eK -ₑ aaₑ) /ₑ 20) -ₑ
    lit 3 *ₑ aaₑ ^ₑ 3 *ₑ (eK -ₑ aaₑ) /ₑ 40
  let y := (lit 5 *ₑ aaₑ ^ₑ 3 /ₑ 12 +ₑ eH *ₑ (lit 5 *ₑ aaₑ ^ₑ 2 /ₑ 6) +ₑ
    (lit 3 *ₑ eH /ₑ 10) *ₑ (lit 17 *ₑ aaₑ /ₑ 12)) /ₑ 2
  qqₑ ^ₑ 2 *ₑ ((lit 1 -ₑ ppₑ) *ₑ x -ₑ (eS -ₑ (lit 1 -ₑ ppₑ) *ₑ aaₑ) *ₑ y)

def ec6 : Expn :=
  let x := neg (eH *ₑ aaₑ ^ₑ 2 /ₑ 6) *ₑ (lit 3 *ₑ aaₑ *ₑ (eK -ₑ aaₑ) /ₑ 10) -ₑ
    (aaₑ ^ₑ 2 /ₑ 6 +ₑ eH *ₑ aaₑ /ₑ 2) *ₑ (lit 3 *ₑ aaₑ ^ₑ 2 *ₑ (eK -ₑ aaₑ) /ₑ 20) -ₑ
    (aaₑ /ₑ 2 +ₑ eH) *ₑ (lit 3 *ₑ aaₑ ^ₑ 3 *ₑ (eK -ₑ aaₑ) /ₑ 40)
  let y := (eH *ₑ (lit 5 *ₑ aaₑ ^ₑ 3 /ₑ 12) +ₑ
    (lit 3 *ₑ eH /ₑ 10) *ₑ (lit 5 *ₑ aaₑ ^ₑ 2 /ₑ 6)) /ₑ 2
  qqₑ ^ₑ 2 *ₑ ((lit 1 -ₑ ppₑ) *ₑ x -ₑ (eS -ₑ (lit 1 -ₑ ppₑ) *ₑ aaₑ) *ₑ y)

def ec7 : Expn :=
  let x := neg (eH *ₑ aaₑ ^ₑ 2 /ₑ 6) *ₑ (lit 3 *ₑ aaₑ ^ₑ 2 *ₑ (eK -ₑ aaₑ) /ₑ 20) -ₑ
    (aaₑ ^ₑ 2 /ₑ 6 +ₑ eH *ₑ aaₑ /ₑ 2) *ₑ (lit 3 *ₑ aaₑ ^ₑ 3 *ₑ (eK -ₑ aaₑ) /ₑ 40)
  let y := (lit 3 *ₑ eH /ₑ 10) *ₑ (lit 5 *ₑ aaₑ ^ₑ 3 /ₑ 12) /ₑ 2
  qqₑ ^ₑ 2 *ₑ ((lit 1 -ₑ ppₑ) *ₑ x -ₑ (eS -ₑ (lit 1 -ₑ ppₑ) *ₑ aaₑ) *ₑ y)

def ec8 : Expn :=
  qqₑ ^ₑ 2 *ₑ (lit 1 -ₑ ppₑ) *ₑ
    (neg (eH *ₑ aaₑ ^ₑ 2 /ₑ 6) *ₑ (lit 3 *ₑ aaₑ ^ₑ 3 *ₑ (eK -ₑ aaₑ) /ₑ 40))

def eEnd : Expn :=
  ec0 *ₑ (lit 1 +ₑ eK /ₑ 2 +ₑ eK ^ₑ 2 /ₑ 6 +ₑ eK ^ₑ 3 /ₑ 24) +ₑ
  ec1 *ₑ (lit 1 /ₑ 2 +ₑ eK /ₑ 6 +ₑ eK ^ₑ 2 /ₑ 24 +ₑ eK ^ₑ 3 /ₑ 120) +ₑ
  ec2 *ₑ (lit 1 /ₑ 3 +ₑ eK /ₑ 12 +ₑ eK ^ₑ 2 /ₑ 60 +ₑ eK ^ₑ 3 /ₑ 360) +ₑ
  ec3 *ₑ (lit 1 /ₑ 4 +ₑ eK /ₑ 20 +ₑ eK ^ₑ 2 /ₑ 120 +ₑ eK ^ₑ 3 /ₑ 840) +ₑ
  ec4 *ₑ (lit 1 /ₑ 5 +ₑ eK /ₑ 30 +ₑ eK ^ₑ 2 /ₑ 210 +ₑ eK ^ₑ 3 /ₑ 1680) +ₑ
  ec5 *ₑ (lit 1 /ₑ 6 +ₑ eK /ₑ 42 +ₑ eK ^ₑ 2 /ₑ 336 +ₑ eK ^ₑ 3 /ₑ 3024) +ₑ
  ec6 *ₑ (lit 1 /ₑ 7 +ₑ eK /ₑ 56 +ₑ eK ^ₑ 2 /ₑ 504 +ₑ eK ^ₑ 3 /ₑ 5040) +ₑ
  ec7 *ₑ (lit 1 /ₑ 8 +ₑ eK /ₑ 72 +ₑ eK ^ₑ 2 /ₑ 720 +ₑ eK ^ₑ 3 /ₑ 7920) +ₑ
  ec8 *ₑ (lit 1 /ₑ 9 +ₑ eK /ₑ 90 +ₑ eK ^ₑ 2 /ₑ 990 +ₑ eK ^ₑ 3 /ₑ 11880)

def eTail : Expn :=
  ec0 +ₑ ec1 *ₑ vvₑ /ₑ 5 +ₑ ec2 *ₑ vvₑ ^ₑ 2 /ₑ 15 +ₑ ec3 *ₑ vvₑ ^ₑ 3 /ₑ 35 +ₑ
  ec4 *ₑ vvₑ ^ₑ 4 /ₑ 70 +ₑ ec5 *ₑ vvₑ ^ₑ 5 /ₑ 126 +ₑ ec6 *ₑ vvₑ ^ₑ 6 /ₑ 210 +ₑ
  ec7 *ₑ vvₑ ^ₑ 7 /ₑ 330 +ₑ ec8 *ₑ vvₑ ^ₑ 8 /ₑ 495

end Formulas
end Packed


namespace Packed
open ClipPairs

set_option maxHeartbeats 1500000 in
theorem ev_eEnd (env : Fin 10 → ℝ) (hq : env 9 = 1 - env 0 * env 8 / 2) :
    Expn.ev env eEnd = realEnd env := by
  norm_num [Expn.ev, literalDiv, eEnd, ec0, ec1, ec2, ec3, ec4, ec5, ec6, ec7, ec8,
    eS, eH, eP, eK, hq, realEnd, endpoint, c0, c1, c2, c3, c4, c5, c6, c7, c8]

set_option maxHeartbeats 1500000 in
theorem ev_eTail (env : Fin 10 → ℝ) (hq : env 9 = 1 - env 0 * env 8 / 2) :
    Expn.ev env eTail = realTail env := by
  norm_num [Expn.ev, literalDiv, eTail, ec0, ec1, ec2, ec3, ec4, ec5, ec6, ec7, ec8,
    eS, eH, eP, eK, hq, realTail, remainder, c0, c1, c2, c3, c4, c5, c6, c7, c8]

end Packed


namespace Packed

def ix {d : ℕ} (s a : Fin d → ℕ) : ℕ := ∑ i, s i * a i

def Layout {d : ℕ} (D s : Fin d → ℕ) (N : ℕ) : Prop :=
  (∀ a, a ≤ D → ix s a < N) ∧ ∀ a b, a ≤ D → b ≤ D → ix s a = ix s b → a = b

def stride {d : ℕ} (D : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∏ j ∈ Finset.Iio i, (D j + 1)

theorem stride_zero {d : ℕ} (D : Fin (d + 1) → ℕ) : stride D 0 = 1 := by
  have h : Finset.Iio (0 : Fin (d + 1)) = ∅ := by
    ext i
    simp
  simp [stride, h]

theorem stride_succ {d : ℕ} (D : Fin (d + 1) → ℕ) (i : Fin d) :
    stride D i.succ = (D 0 + 1) * stride (fun j : Fin d => D j.succ) i := by
  have hz : (0 : Fin (d + 1)) ∈ Finset.Iio i.succ := by simp
  unfold stride
  rw [← Finset.mul_prod_erase _ _ hz]
  congr 1
  symm
  refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Iio] at hj
    simp [hj]
  · intro j _ k _ he
    exact Fin.succ_injective _ he
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k hk
      exact ⟨k, by simpa using hk, rfl⟩
  · intro j _
    rfl

theorem ix_cons {d : ℕ} (D a : Fin (d + 1) → ℕ) :
    ix (stride D) a = a 0 + (D 0 + 1) *
      ix (stride (fun i : Fin d => D i.succ)) (fun i => a i.succ) := by
  unfold ix
  rw [Fin.sum_univ_succ, stride_zero, one_mul, Finset.mul_sum]
  simp only [stride_succ, mul_assoc]

private theorem recover {r x y z w : ℕ} (hx : x < r) (hz : z < r)
    (he : x + r * y = z + r * w) : x = z ∧ y = w := by
  rcases lt_trichotomy y w with h | h | h
  · have ht := Nat.mul_le_mul_left r (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at ht
    omega
  · subst w
    exact ⟨Nat.add_right_cancel he, rfl⟩
  · have ht := Nat.mul_le_mul_left r (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at ht
    omega

/-- Mixed radices with inclusive digit bounds, least significant digit first.
    Radix one, including a trailing fixed-zero digit, needs no special case. -/
theorem layout {d : ℕ} (D : Fin d → ℕ) :
    Layout D (stride D) (∏ i, (D i + 1)) := by
  induction d with
  | zero =>
    constructor
    · intro a _
      simp [ix]
    · intro a b _ _ _
      funext i
      exact Fin.elim0 i
  | succ d ih =>
    let T : Fin d → ℕ := fun i => D i.succ
    obtain ⟨hb, hu⟩ := ih T
    constructor
    · intro a ha
      rw [ix_cons, Fin.prod_univ_succ]
      have ha0 : a 0 < D 0 + 1 := Nat.lt_succ_of_le (ha 0)
      have ht := hb (fun i => a i.succ) (fun i => ha i.succ)
      have hm := Nat.mul_le_mul_left (D 0 + 1) (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hm
      dsimp [T] at hm
      omega
    · intro a b ha hbb he
      rw [ix_cons, ix_cons] at he
      obtain ⟨h0, ht⟩ := recover (Nat.lt_succ_of_le (ha 0)) (Nat.lt_succ_of_le (hbb 0)) he
      have hs := hu (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hbb i.succ) ht
      funext i
      exact Fin.cases h0 (fun j => congrFun hs j) i

end Packed

namespace Packed

theorem layout_endpoint :
    Layout ![16, 14, 5, 4, 2, 1, 0] ![1, 17, 255, 1530, 7650, 22950, 45900] 45900 := by
  let D : Fin 7 → ℕ := ![16, 14, 5, 4, 2, 1, 0]
  have hs : ∀ i, stride D i = ![1, 17, 255, 1530, 7650, 22950, 45900] i := by
    unfold D
    decide +kernel
  have hN : (∏ i, (D i + 1)) = 45900 := by
    unfold D
    decide +kernel
  simpa only [funext hs, hN] using layout D

theorem layout_remainder :
    Layout ![12, 11, 2, 1, 2, 1, 8] ![1, 13, 156, 468, 936, 2808, 5616] 50544 := by
  let D : Fin 7 → ℕ := ![12, 11, 2, 1, 2, 1, 8]
  have hs : ∀ i, stride D i = ![1, 13, 156, 468, 936, 2808, 5616] i := by
    unfold D
    decide +kernel
  have hN : (∏ i, (D i + 1)) = 50544 := by
    unfold D
    decide +kernel
  simpa only [funext hs, hN] using layout D


end Packed


namespace Packed

def mask (w n : ℕ) : ℕ :=
  ((2 ^ (w * n) - 1) / (2 ^ w - 1)) * 2 ^ (w - 1)

private theorem twiceHigh (w : ℕ) (hw : 0 < w) :
    2 ^ w = 2 ^ (w - 1) * 2 := by
  conv_lhs => rw [← Nat.sub_add_cancel hw]
  rw [pow_succ]

private theorem high_lt (w : ℕ) (hw : 0 < w) :
    2 ^ (w - 1) < 2 ^ w := by
  have hp : 0 < 2 ^ (w - 1) := by positivity
  rw [twiceHigh w hw]
  omega

private theorem telescope (B n : ℕ) (hB : 0 < B) :
    (∑ i ∈ Finset.range n, B ^ i) * (B - 1) + 1 = B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, Nat.add_right_comm, ih, pow_succ]
    calc
      B ^ n + B ^ n * (B - 1) = B ^ n * (1 + (B - 1)) := by ring
      _ = B ^ n * B := by rw [show 1 + (B - 1) = B by omega]

theorem maskSum (w n : ℕ) (hw : 0 < w) :
    mask w n = ∑ i ∈ Finset.range n, 2 ^ (w - 1) * (2 ^ w) ^ i := by
  have hp : 0 < 2 ^ (w - 1) := by positivity
  have hb := high_lt w hw
  have ht := telescope (2 ^ w) n (by positivity)
  have step : (2 ^ w) ^ n - 1 =
      (∑ i ∈ Finset.range n, (2 ^ w) ^ i) * (2 ^ w - 1) := by omega
  unfold mask
  rw [pow_mul, step, Nat.mul_div_cancel _ (by omega), ← Finset.mul_sum, Nat.mul_comm]

private theorem maskSucc (w n : ℕ) (hw : 0 < w) :
    mask w (n + 1) = 2 ^ (w - 1) + 2 ^ w * mask w n := by
  rw [maskSum w (n + 1) hw, maskSum w n hw, Finset.sum_range_succ', Finset.mul_sum]
  rw [pow_zero, mul_one, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem maskDigit (w n i : ℕ) (hw : 0 < w) (hi : i < n) :
    mask w n / (2 ^ w) ^ i % (2 ^ w) = 2 ^ (w - 1) := by
  have hh := high_lt w hw
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero, Nat.div_one, maskSucc w n hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hdiv : mask w (n + 1) / 2 ^ w = mask w n := by
        rw [maskSucc w n hw, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hh, zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih n (by omega)

theorem highDigit (w n Z i : ℕ) (hw : 0 < w) (hi : i < n)
    (h : Z &&& mask w n = mask w n) :
    2 ^ (w - 1) ≤ Z / (2 ^ w) ^ i % (2 ^ w) := by
  have lower : (Z &&& mask w n) / (2 ^ w) ^ i % (2 ^ w) ≤ Z / (2 ^ w) ^ i % (2 ^ w) := by
    rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
    exact Nat.and_le_left
  rw [h, maskDigit w n i hw hi] at lower
  exact lower

end Packed

namespace Packed

private theorem splitDigits (B n : ℕ) (d : ℕ → ℕ) :
    (∑ k ∈ Finset.range (n + 1), d k * B ^ k) =
    d 0 + B * ∑ k ∈ Finset.range n, d (k + 1) * B ^ k := by
  rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

private theorem readDigit (B n i : ℕ) (d : ℕ → ℕ) (hB : 0 < B)
    (bounded : ∀ k < n, d k < B) (hi : i < n) :
    (∑ k ∈ Finset.range n, d k * B ^ k) / B ^ i % B = d i := by
  induction i generalizing n d with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero, Nat.div_one, splitDigits, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (bounded 0 (by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, splitDigits,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (bounded 0 (by omega)), zero_add]
      exact ih n (fun k => d (k + 1)) (fun k hk => bounded (k + 1) (by omega)) (by omega)

/-- Offset the signed coefficients by half a radix. Their strict magnitude
bound prevents carries, so the high bits certify nonnegativity separately. -/
theorem digits_nonneg (w n : ℕ) (hw : 0 < w) (c : ℕ → ℤ)
    (bound : ∀ i < n, (c i).natAbs < 2 ^ (w - 1))
    (h : ((∑ i ∈ Finset.range n, c i * ((2 : ℤ) ^ w) ^ i) +
        (mask w n : ℤ)).toNat &&& mask w n = mask w n) :
    ∀ i < n, 0 ≤ c i := by
  let H : ℕ := 2 ^ (w - 1)
  let B : ℕ := 2 ^ w
  let d : ℕ → ℕ := fun i => (c i + (H : ℤ)).toNat
  have digit_cast (i : ℕ) (hi : i < n) : (d i : ℤ) = c i + (H : ℤ) := by
    have habs : (c i).natAbs < H := bound i hi
    apply Int.toNat_of_nonneg
    omega
  have bounded (i : ℕ) (hi : i < n) : d i < B := by
    have habs : (c i).natAbs < H := bound i hi
    have eq := digit_cast i hi
    have base : B = H * 2 := twiceHigh w hw
    omega
  have padded : (∑ i ∈ Finset.range n, c i * ((2 : ℤ) ^ w) ^ i) + (mask w n : ℤ) =
      ((∑ i ∈ Finset.range n, d i * B ^ i : ℕ) : ℤ) := by
    rw [maskSum w n hw]
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [digit_cast i (Finset.mem_range.mp hi)]
    simp only [B, H, Nat.cast_pow, Nat.cast_ofNat, add_mul]
  rw [padded, Int.toNat_natCast] at h
  intro i hi
  have high := highDigit w n (∑ k ∈ Finset.range n, d k * B ^ k) i hw hi h
  change H ≤ (∑ k ∈ Finset.range n, d k * B ^ k) / B ^ i % B at high
  rw [readDigit B n i d (by unfold B; positivity) bounded hi] at high
  have eq := digit_cast i hi
  omega

end Packed


namespace Packed
variable {d : ℕ}

abbrev V (d : ℕ) := Fin d → ℕ

def mon (x : Fin d → ℝ) (a : V d) : ℝ := ∏ i, x i ^ a i

lemma ix_add (s a b : V d) : ix s (a+b) = ix s a + ix s b := by
  simp only [ix, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma mon_add (x : Fin d → ℝ) (a b : V d) : mon x (a+b) = mon x a * mon x b := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

structure Code (d : ℕ) where
  tag : ℤ
  mass : ℕ
  deg : V d

namespace Code
def const (d n : ℕ) : Code d := ⟨n,n,0⟩
def var (s : V d) (B : ℤ) (i : Fin d) : Code d :=
  ⟨B ^ s i,1,fun j => if j = i then 1 else 0⟩
instance : Add (Code d) := ⟨fun p q => ⟨p.tag + q.tag, p.mass + q.mass, fun i => max (p.deg i) (q.deg i)⟩⟩
instance : Neg (Code d) := ⟨fun p => ⟨-p.tag,p.mass,p.deg⟩⟩
instance : Sub (Code d) := ⟨fun p q => p + -q⟩
instance : Mul (Code d) := ⟨fun p q => ⟨p.tag * q.tag, p.mass * q.mass, p.deg+q.deg⟩⟩
end Code

def Holds (s : V d) (B : ℤ) (x : Fin d → ℝ) (A : Code d) (value : ℝ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (c : ι → ℤ) (a : ι → V d),
    (∀ i ∈ I, a i ≤ A.deg) ∧
    (∑ i ∈ I, (c i).natAbs) = A.mass ∧
    (∑ i ∈ I, c i * B ^ ix s (a i)) = A.tag ∧
    (∑ i ∈ I, (c i : ℝ) * mon x (a i)) = value

namespace Holds
variable {s : V d} {B : ℤ} {x : Fin d → ℝ} {A C : Code d} {a b : ℝ}

theorem const (s : V d) (B : ℤ) (x : Fin d → ℝ) (n : ℕ) :
    Holds s B x (Code.const d n) (n:ℝ) := by
  refine ⟨Unit, {()}, fun _ => n, fun _ => 0, ?_, ?_, ?_, ?_⟩ <;>
    simp [Code.const, ix, mon]

theorem var (s : V d) (B : ℤ) (x : Fin d → ℝ) (i : Fin d) :
    Holds s B x (Code.var s B i) (x i) := by
  refine ⟨Unit, {()}, fun _ => 1, fun _ j => if j = i then 1 else 0, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_rfl
  · simp [Code.var]
  · simp [Code.var, ix, mul_ite]
  · simp [mon]

theorem neg (h : Holds s B x A a) : Holds s B x (-A) (-a) := by
  obtain ⟨ι,I,c,u,hu,hc,hi,hv⟩ := h
  refine ⟨ι,I,fun i => -(c i),u,hu,?_,?_,?_⟩
  · change _ = A.mass
    simpa using hc
  · change _ = -A.tag
    simp only [neg_mul, Finset.sum_neg_distrib, hi]
  · simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, hv]

theorem add (h : Holds s B x A a) (k : Holds s B x C b) : Holds s B x (A+C) (a+b) := by
  obtain ⟨ι,I,c,u,hu,hc,hi,hv⟩ := h
  obtain ⟨κ,J,e,v,hv',he,hj,hw⟩ := k
  refine ⟨ι ⊕ κ,I.disjSum J,Sum.elim c e,Sum.elim u v,?_,?_,?_,?_⟩
  · rintro (i|j) ht t
    · exact (hu i (Finset.inl_mem_disjSum.mp ht) t).trans (le_max_left _ _)
    · exact (hv' j (Finset.inr_mem_disjSum.mp ht) t).trans (le_max_right _ _)
  · rw [Finset.sum_disjSum]
    change (∑ i ∈ I, (c i).natAbs) + (∑ j ∈ J, (e j).natAbs) = A.mass+C.mass
    rw [hc,he]
  · rw [Finset.sum_disjSum]
    exact congrArg₂ (· + ·) hi hj
  · rw [Finset.sum_disjSum]
    exact congrArg₂ (· + ·) hv hw

theorem sub (h : Holds s B x A a) (k : Holds s B x C b) : Holds s B x (A-C) (a-b) :=
  h.add k.neg

theorem mul (h : Holds s B x A a) (k : Holds s B x C b) : Holds s B x (A*C) (a*b) := by
  obtain ⟨ι,I,c,u,hu,hc,hi,hv⟩ := h
  obtain ⟨κ,J,e,v,hv',he,hj,hw⟩ := k
  refine ⟨ι × κ,I ×ˢ J,fun t => c t.1 * e t.2,fun t => u t.1 + v t.2,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨hi',hj'⟩ := Finset.mem_product.mp ht
    exact add_le_add (hu _ hi') (hv' _ hj')
  · change _ = A.mass * C.mass
    rw [← hc,← he,Finset.sum_mul_sum,Finset.sum_product]
    simp only [Int.natAbs_mul]
  · change _ = A.tag * C.tag
    rw [← hi,← hj,Finset.sum_mul_sum,Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [ix_add,pow_add]
    ring
  · rw [← hv,← hw,Finset.sum_mul_sum,Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [Int.cast_mul,mon_add]
    ring
end Holds
end Packed

namespace Packed
variable {d : ℕ}

private theorem fiber_sum {ι 𝕜 : Type} [CommRing 𝕜] (I : Finset ι) (n : ℕ)
    (c : ι → ℤ) (q : ι → ℕ) (h : ∀ i ∈ I, q i < n) (v : ℕ → 𝕜) :
    (∑ j ∈ Finset.range n, ((∑ i ∈ I with q i = j, c i : ℤ) : 𝕜) * v j) =
      ∑ i ∈ I, (c i : 𝕜) * v (q i) := by
  simp only [Int.cast_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp [h i hi]

theorem Holds.nonneg {s D : V d} {n w : ℕ} {x : Fin d → ℝ} {A : Code d} {r : ℝ}
    (h : Holds s ((2:ℤ)^w) x A r) (hl : Layout D s n) (hw : 0 < w)
    (hx : 0 ≤ x) (hd : A.deg ≤ D) (hm : A.mass < 2^(w-1))
    (test : (A.tag + (mask w n : ℤ)).toNat &&& mask w n = mask w n) : 0 ≤ r := by
  classical
  obtain ⟨ι,I,c,u,hu,hc,hi,hv⟩ := h
  let q (i : ι) := ix s (u i)
  have hq : ∀ i ∈ I, q i < n := fun i hi => hl.1 _ ((hu i hi).trans hd)
  let e (j : ℕ) := ∑ i ∈ I with q i = j, c i
  have he (j : ℕ) (_ : j < n) : (e j).natAbs < 2^(w-1) := by
    refine lt_of_le_of_lt ?_ hm
    rw [← hc]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (f := fun i => (c i).natAbs) (Finset.filter_subset (fun i => q i = j) I))
    have h := Finset.abs_sum_le_sum_abs c (I.filter (fun i => q i = j))
    unfold e
    apply (Int.ofNat_le).mp
    simpa only [Nat.cast_sum, Int.natCast_natAbs] using h
  have pt : (∑ j ∈ Finset.range n, e j * ((2:ℤ)^w)^j) = A.tag := by
    rw [← hi]
    simpa only [Int.cast_id] using fiber_sum I n c q hq (fun j => ((2:ℤ)^w)^j)
  have pos := digits_nonneg w n hw e he (by rw [pt]; exact test)
  let b (j : ℕ) := if h : ∃ i ∈ I, q i = j then u h.choose else 0
  have hb (i : ι) (hi : i ∈ I) : b (q i) = u i := by
    have ex : ∃ k ∈ I, q k = q i := ⟨i,hi,rfl⟩
    rw [show b (q i) = u ex.choose by unfold b; rw [dif_pos ex]]
    exact hl.2 _ _ ((hu _ ex.choose_spec.1).trans hd) ((hu i hi).trans hd) ex.choose_spec.2
  calc
    0 ≤ ∑ j ∈ Finset.range n, (e j : ℝ) * mon x (b j) := by
      apply Finset.sum_nonneg
      intro j hj
      refine mul_nonneg (by exact_mod_cast pos j (Finset.mem_range.mp hj)) ?_
      exact Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _
    _ = ∑ i ∈ I, (c i : ℝ) * mon x (b (q i)) :=
      fiber_sum I n c q hq (fun j => mon x (b j))
    _ = r := by
      rw [← hv]
      exact Finset.sum_congr rfl fun i hi => by rw [hb i hi]
end Packed

namespace Packed
variable {d : ℕ}

def Code.pow (A : Code d) : ℕ → Code d
 | 0 => .const d 1
 | n+1 => A.pow n * A

def Code.times : {m : ℕ} → (Fin m → Code d) → Code d
 | 0, _ => .const d 1
 | _+1, f => f 0 * Code.times (Fin.tail f)

namespace Holds
variable {s : V d} {B : ℤ} {x : Fin d → ℝ} {A : Code d} {a : ℝ}
theorem pow (h : Holds s B x A a) (n : ℕ) : Holds s B x (A.pow n) (a^n) := by
  induction n with
  | zero => simpa [Code.pow] using const s B x 1
  | succ n ih => rw [Code.pow, pow_succ]; exact ih.mul h

theorem times {m : ℕ} (f : Fin m → Code d) (v : Fin m → ℝ)
    (h : ∀ i, Holds s B x (f i) (v i)) :
    Holds s B x (Code.times f) (∏ i, v i) := by
  induction m with
  | zero => simpa [Code.times] using const s B x 1
  | succ n ih =>
    rw [Code.times,Fin.prod_univ_succ]
    exact (h 0).mul (ih (Fin.tail f) (Fin.tail v) (fun i => h i.succ))
end Holds

structure Den where
  m : ℕ
  e : V 8

namespace Den
def one : Den := ⟨1,0⟩
def unit (n : ℕ) (i : Fin 8) : Den := ⟨n,fun j => if j = i then 1 else 0⟩
def mul (a b : Den) : Den := ⟨a.m * b.m, a.e + b.e⟩
def join (a b : Den) : Den := ⟨a.m.lcm b.m, fun i => max (a.e i) (b.e i)⟩
def diff (a b : Den) : Den := ⟨a.m/b.m,a.e-b.e⟩
def encode (T : Fin 8 → Code d) (a : Den) : Code d :=
  Code.const d a.m * Code.times (fun i => (T i).pow (a.e i))
noncomputable def ev (t : Fin 8 → ℝ) (a : Den) : ℝ := a.m * mon t a.e

theorem encode_ok {s : V d} {B : ℤ} {x : Fin d → ℝ} {T : Fin 8 → Code d}
    {t : Fin 8 → ℝ} (h : ∀ i, Holds s B x (T i) (t i)) (a : Den) :
    Holds s B x (a.encode T) (a.ev t) :=
  (Holds.const s B x a.m).mul (Holds.times _ _ (fun i => (h i).pow (a.e i)))

theorem ev_one (t : Fin 8 → ℝ) : one.ev t = 1 := by simp [one,ev,mon]
theorem ev_unit (t : Fin 8 → ℝ) (n : ℕ) (i : Fin 8) : (unit n i).ev t = n * t i := by
  simp [ev,unit,mon]
theorem ev_pos {t : Fin 8 → ℝ} (ht : ∀ i, 0 < t i) {a : Den}
    (ha : 0 < a.m) : 0 < a.ev t :=
  mul_pos (by exact_mod_cast ha) (Finset.prod_pos fun i _ => pow_pos (ht i) _)
theorem ev_mul (t : Fin 8 → ℝ) (a b : Den) :
    (a.mul b).ev t = a.ev t * b.ev t := by
  simp only [mul,ev,mon_add,Nat.cast_mul]
  ring
theorem align_left (a b : Den) : a.mul ((a.join b).diff a) = a.join b := by
  unfold mul diff join
  simp only [Nat.mul_div_cancel' (Nat.dvd_lcm_left a.m b.m)]
  congr 1
  funext i
  exact Nat.add_sub_of_le (le_max_left _ _)
theorem align_right (a b : Den) : b.mul ((a.join b).diff b) = a.join b := by
  rw [show a.join b = b.join a by simp [join,Nat.lcm_comm a.m b.m,max_comm], align_left]
end Den

structure QR (d : ℕ) where
  num : Code d
  den : Den

namespace QR
def lit (d n : ℕ) : QR d := ⟨Code.const d n, .one⟩
def add (T : Fin 8 → Code d) (a b : QR d) : QR d :=
  let c := a.den.join b.den
  ⟨a.num * (c.diff a.den).encode T + b.num * (c.diff b.den).encode T,c⟩
def neg (a : QR d) : QR d := ⟨-a.num,a.den⟩
def mul (a b : QR d) : QR d := ⟨a.num*b.num,a.den.mul b.den⟩
def quotN (a : QR d) (n : ℕ) : QR d := ⟨a.num,⟨a.den.m*(n+1),a.den.e⟩⟩
def pow (a : QR d) : ℕ → QR d
  | 0 => .lit d 1
  | n+1 => (a.pow n).mul a
end QR

def Valid (s : V d) (B : ℤ) (x : Fin d → ℝ) (t : Fin 8 → ℝ) (A : QR d) (r : ℝ) : Prop :=
  0 < A.den.m ∧ Holds s B x A.num (r * A.den.ev t)

namespace Valid
variable {s : V d} {B : ℤ} {x : Fin d → ℝ} {T : Fin 8 → Code d} {t : Fin 8 → ℝ}
  {A C : QR d} {a b : ℝ}
theorem lit (s : V d) (B : ℤ) (x : Fin d → ℝ) (t : Fin 8 → ℝ) (n : ℕ) :
    Valid s B x t (QR.lit d n) n := by
  refine ⟨Nat.zero_lt_one,?_⟩
  simp only [QR.lit,Den.ev_one,mul_one]
  exact Holds.const _ _ _ _
theorem neg (h : Valid s B x t A a) : Valid s B x t A.neg (-a) := by
  refine ⟨h.1,?_⟩
  rw [neg_mul]
  exact h.2.neg
theorem mul (h : Valid s B x t A a) (k : Valid s B x t C b) :
    Valid s B x t (A.mul C) (a*b) := by
  refine ⟨Nat.mul_pos h.1 k.1,?_⟩
  simp only [QR.mul,Den.ev_mul,mul_mul_mul_comm a b]
  exact h.2.mul k.2
theorem add (h : Valid s B x t A a) (k : Valid s B x t C b)
    (ht : ∀ i, Holds s B x (T i) (t i)) :
    Valid s B x t (A.add T C) (a+b) := by
  refine ⟨Nat.lcm_pos h.1 k.1,?_⟩
  have p := h.2.mul (Den.encode_ok ht ((A.den.join C.den).diff A.den))
  have q := k.2.mul (Den.encode_ok ht ((A.den.join C.den).diff C.den))
  rw [mul_assoc, ← Den.ev_mul, Den.align_left] at p
  rw [mul_assoc, ← Den.ev_mul, Den.align_right] at q
  rw [add_mul]
  exact p.add q
theorem quotN (h : Valid s B x t A a) (n : ℕ) :
    Valid s B x t (A.quotN n) (a / ((n:ℝ)+1)) := by
  refine ⟨Nat.mul_pos h.1 (Nat.succ_pos _),?_⟩
  rw [show a / ((n:ℝ)+1) * (A.quotN n).den.ev t = a * A.den.ev t by
    simp only [QR.quotN,Den.ev,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp]
  exact h.2
theorem pow (h : Valid s B x t A a) (n : ℕ) : Valid s B x t (A.pow n) (a^n) := by
  induction n with
  | zero => simpa [QR.pow] using lit s B x t 1
  | succ n ih => rw [QR.pow,pow_succ]; exact ih.mul h
end Valid
end Packed

namespace Packed

def clr (s : V 7) (B : ℤ) (l h n : ℕ) : Fin 8 → Code 7 :=
  let X := Code.var s B
  let T := fun i => Code.const 7 1 + X i
  let D := Code.const 7 2 * Code.const 7 n * T 0 * T 1 +
    (Code.const 7 l + Code.const 7 h * X 0) * X 1
  ![T 0,T 1,T 2,T 3,T 4,T 5,T 6,D]

noncomputable def dens (x : Fin 7 → ℝ) (l h n : ℕ) : Fin 8 → ℝ :=
  let T := fun i => 1 + x i
  let D := 2 * n * T 0 * T 1 + (l + h * x 0) * x 1
  ![T 0,T 1,T 2,T 3,T 4,T 5,T 6,D]

def inputs (s : V 7) (B : ℤ) (l h n : ℕ) (high : Bool) : Fin 10 → QR 7 :=
  let X := Code.var s B
  let N := Code.const 7
  let raw := fun (i : Fin 7) => (⟨X i,Den.unit 1 i.castSucc⟩ : QR 7)
  let p : QR 7 := ⟨N l + N h * X 0,Den.unit n 0⟩
  let R : QR 7 := if high then ⟨N 2 + N 3 * X 3,Den.unit 2 3⟩ else raw 3
  let Θ := if high then QR.lit 7 1 else R
  let Y := N 2 * N n * (N 1 + X 0)
  let a : QR 7 := ⟨Y * X 1,Den.unit 1 7⟩
  let q : QR 7 := ⟨Y * (N 1 + X 1),Den.unit 1 7⟩
  ![p,raw 1,raw 2,R,Θ,raw 4,raw 5,raw 6,a,q]

theorem dens_ok (s : V 7) (B : ℤ) (x : Fin 7 → ℝ) (l h n : ℕ) :
    ∀ i, Holds s B x (clr s B l h n i) (dens x l h n i) := by
  have X := Holds.var s B x
  have N := Holds.const s B x
  have T (i : Fin 7) : Holds s B x (Code.const 7 1 + Code.var s B i) (1+x i) := by
    simpa using (N 1).add (X i)
  intro i
  fin_cases i
  · exact T 0
  · exact T 1
  · exact T 2
  · exact T 3
  · exact T 4
  · exact T 5
  · exact T 6
  · have two : Holds s B x (Code.const 7 2) 2 := by simpa using (N 2)
    exact ((((two.mul (N n)).mul (T 0)).mul (T 1))).add
      (((N l).add ((N h).mul (X 0))).mul (X 1))

theorem dens_pos {x : Fin 7 → ℝ} (hx : 0 ≤ x) (l h n : ℕ) (hn : 0 < n) :
    ∀ i, 0 < dens x l h n i := by
  have X (i : Fin 7) : 0 ≤ x i := hx i
  have T (i : Fin 7) : 0 < 1 + x i := by linarith [X i]
  intro i
  fin_cases i
  · exact T 0
  · exact T 1
  · exact T 2
  · exact T 3
  · exact T 4
  · exact T 5
  · exact T 6
  · change 0 < 2 * n * (1+x 0) * (1+x 1) + (l + h * x 0) * x 1
    have h0 := X 0
    have h1 := X 1
    positivity

theorem scaled {s : V 7} {B : ℤ} {x : Fin 7 → ℝ} {t : Fin 8 → ℝ}
    {A : Code 7} {v r : ℝ} {n : ℕ} {i : Fin 8} (hn : 0 < n)
    (ha : Holds s B x A v) (he : v = r * (n * t i)) :
    Valid s B x t ⟨A,Den.unit n i⟩ r := by
  refine ⟨hn,?_⟩
  simp only [Den.ev_unit,← he]
  exact ha
end Packed

namespace Packed
set_option maxHeartbeats 1100000 in
theorem inputs_ok (s : V 7) (B : ℤ) {x : Fin 7 → ℝ} (hx : 0 ≤ x) (l h n : ℕ)
    (hn : 0 < n) (high : Bool) :
    ∀ i, Valid s B x (dens x l h n) (inputs s B l h n high i)
      (values (cube x) l h n high i) := by
  let y := cube x
  let p := ((l:ℝ) + ((h:ℝ)-l)*y 0)/n
  let k := y 1
  let t := dens x l h n
  let X := Code.var s B
  let N := Code.const 7
  let U := N 2 * N n * (N 1 + X 0)
  have hh := Holds.var s B x
  have hc := Holds.const s B x
  have h2 : Holds s B x (N 2) 2 := by simpa [N] using hc 2
  have h3 : Holds s B x (N 3) 3 := by simpa [N] using hc 3
  have hT (i : Fin 7) : Holds s B x (N 1 + X i) (1 + x i) := by
    simpa [N, X] using (hc 1).add (hh i)
  have hpU : Holds s B x U (2 * n * (1 + x 0)) := (h2.mul (hc n)).mul (hT 0)
  have pos (i : Fin 7) : 0 < 1 + x i := add_pos_of_pos_of_nonneg zero_lt_one (hx i)
  have point (i : Fin 7) : y i * (1 + x i) = x i := div_mul_cancel₀ _ (pos i).ne'
  have ep : (l:ℝ) + h * x 0 = p * (n * (1 + x 0)) := by
    unfold p
    rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
    linear_combination ((l:ℝ)-h) * point 0
  have ek : k * (1 + x 1) = x 1 := point 1
  have eqD : t 7 = (2+p*k) * (n*(1+x 0)*(1+x 1)) := by
    change 2 * n * (1+x 0) * (1+x 1) + ((l:ℝ) + h*x 0)*x 1 = _
    rw [ep]
    linear_combination -(p * n * (1 + x 0)) * ek
  have hd : 2+p*k ≠ 0 := by
    have h7 : 0 < t 7 := dens_pos hx l h n hn 7
    rw [eqD] at h7
    exact left_ne_zero_of_mul h7.ne'
  have raw (i : Fin 7) (j : Fin 8) (he : t j = 1 + x i) :
      Valid s B x t ⟨X i, Den.unit 1 j⟩ (y i) := by
    apply scaled Nat.zero_lt_one (hh i)
    rw [he,Nat.cast_one,one_mul,point]
  have R : Valid s B x t (inputs s B l h n high 3) (values y l h n high 3) := by
    cases high
    · exact raw 3 3 rfl
    · change Valid s B x t ⟨N 2 + N 3 * X 3,Den.unit 2 3⟩ ((2+y 3)/2)
      apply scaled (by decide) (h2.add (h3.mul (hh 3)))
      change 2 + 3 * x 3 = (2+y 3)/2 * (((2:ℕ):ℝ)*(1+x 3))
      push_cast
      linear_combination -(point 3)
  intro i
  fin_cases i
  · exact scaled (i:=0) hn ((hc l).add ((hc h).mul (hh 0))) ep
  · exact raw 1 1 rfl
  · exact raw 2 2 rfl
  · exact R
  · cases high
    · exact R
    · have hl : Valid s B x t (QR.lit 7 1) 1 := by simpa using Valid.lit s B x t 1
      exact hl
  · exact raw 4 4 rfl
  · exact raw 5 5 rfl
  · exact raw 6 6 rfl
  · change Valid s B x t ⟨U * X 1,Den.unit 1 7⟩ (2*k/(2+p*k))
    apply scaled Nat.zero_lt_one (hpU.mul (hh 1))
    rw [Nat.cast_one, one_mul, eqD, ← mul_assoc, div_mul_cancel₀ _ hd]
    linear_combination -(2*n*(1+x 0)) * ek
  · change Valid s B x t ⟨U * (N 1 + X 1),Den.unit 1 7⟩ (1-p*(2*k/(2+p*k))/2)
    apply scaled Nat.zero_lt_one (hpU.mul (hT 1))
    rw [Nat.cast_one,one_mul,eqD,← mul_assoc, show (1-p*(2*k/(2+p*k))/2)*(2+p*k) = 2 by field_simp; ring]
    ring
end Packed

namespace Packed

def Expn.translate (T : Fin 8 → Code 7) (v : Fin 10 → QR 7) : Expn → QR 7
  | .atom i => v i
  | .lit n => QR.lit 7 n
  | .add a b => QR.add T (translate T v a) (translate T v b)
  | .sub a b => QR.add T (translate T v a) (translate T v b).neg
  | .mul a b => (translate T v a).mul (translate T v b)
  | .neg a => (translate T v a).neg
  | .pow a n => (translate T v a).pow n
  | .quotN a n => (translate T v a).quotN n

theorem translate_ok {s : V 7} {B : ℤ} {x : Fin 7 → ℝ} {T : Fin 8 → Code 7} {t : Fin 8 → ℝ}
    {v : Fin 10 → QR 7} {u : Fin 10 → ℝ} (ht : ∀ i, Holds s B x (T i) (t i))
    (hv : ∀ i, Valid s B x t (v i) (u i)) (a : Expn) :
    Valid s B x t (a.translate T v) (a.ev u) := by
  induction a with
  | atom i => exact hv i
  | lit n => exact Valid.lit s B x t n
  | add a b ha hb => exact ha.add hb ht
  | sub a b ha hb => exact ha.add hb.neg ht
  | mul a b ha hb => exact ha.mul hb
  | neg a ha => exact ha.neg
  | pow a n ha => exact ha.pow n
  | quotN a n ha => exact ha.quotN n

def coeffTest (s : V 7) (E : Expn) (l h n : ℕ) (high : Bool) (extra : Bool) : Code 7 :=
  let T := clr s (2^128) l h n
  let A := (E.translate T (inputs s (2^128) l h n high)).num
  if extra then A * T 0 else A

def EndCode (l h : ℕ) (high : Bool) : Code 7 :=
  coeffTest ![1,17,255,1530,7650,22950,45900] eEnd l h 2 high true
def TailCode (high : Bool) : Code 7 :=
  coeffTest ![1,13,156,468,936,2808,5616] eTail 0 1 1 high false

def Passed (A : Code 7) (n : ℕ) : Prop :=
  (A.tag + (mask 128 n : ℤ)).toNat &&& mask 128 n = mask 128 n
end Packed

namespace Packed
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem small0 : ∀ i, (EndCode 0 1 false).deg i ≤ ![16,14,5,4,2,1,0] i := by decide +kernel
theorem mass0 : (EndCode 0 1 false).mass < 2^(128-1) := by decide +kernel
theorem test0 : Passed (EndCode 0 1 false) 45900 := by unfold Passed; decide +kernel
theorem small1 : ∀ i, (EndCode 0 1 true).deg i ≤ ![16,14,5,4,2,1,0] i := by decide +kernel
theorem mass1 : (EndCode 0 1 true).mass < 2^(128-1) := by decide +kernel
theorem test1 : Passed (EndCode 0 1 true) 45900 := by unfold Passed; decide +kernel
theorem small2 : ∀ i, (EndCode 1 2 false).deg i ≤ ![16,14,5,4,2,1,0] i := by decide +kernel
theorem mass2 : (EndCode 1 2 false).mass < 2^(128-1) := by decide +kernel
theorem test2 : Passed (EndCode 1 2 false) 45900 := by unfold Passed; decide +kernel
theorem small3 : ∀ i, (EndCode 1 2 true).deg i ≤ ![16,14,5,4,2,1,0] i := by decide +kernel
theorem mass3 : (EndCode 1 2 true).mass < 2^(128-1) := by decide +kernel
theorem test3 : Passed (EndCode 1 2 true) 45900 := by unfold Passed; decide +kernel
theorem small4 : ∀ i, (TailCode false).deg i ≤ ![12,11,2,1,2,1,8] i := by decide +kernel
theorem mass4 : (TailCode false).mass < 2^(128-1) := by decide +kernel
theorem test4 : Passed (TailCode false) 50544 := by unfold Passed; decide +kernel
theorem small5 : ∀ i, (TailCode true).deg i ≤ ![12,11,2,1,2,1,8] i := by decide +kernel
theorem mass5 : (TailCode true).mass < 2^(128-1) := by decide +kernel
theorem test5 : Passed (TailCode true) 50544 := by unfold Passed; decide +kernel
end
end Packed

namespace Packed
set_option maxHeartbeats 1600000 in
theorem cert {s D : V 7} {m : ℕ} (lay : Layout D s m) (E : Expn)
    (l h n : ℕ) (hn : 0 < n) (high extra : Bool)
    (deg : ∀ i, (coeffTest s E l h n high extra).deg i ≤ D i)
    (mass : (coeffTest s E l h n high extra).mass < 2^(128-1))
    (test : Passed (coeffTest s E l h n high extra) m) :
    boxCheck (fun u => E.ev u) l h n high := by
  intro x hx
  have hc := dens_ok s (2^128) x l h n
  have hp := dens_pos hx l h n hn
  have hv := inputs_ok s (2^128) hx l h n hn high
  have hr := translate_ok hc hv E
  have hd := Den.ev_pos hp hr.1
  cases extra
  · have H := hr.2.nonneg lay (by decide) hx deg mass test
    exact nonneg_of_mul_nonneg_left H hd
  · have H := (hr.2.mul (hc 0)).nonneg lay (by decide) hx deg mass test
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left H (hp 0)) hd

theorem certEnd (l h : ℕ) (high : Bool)
    (deg : ∀ i, (EndCode l h high).deg i ≤ ![16,14,5,4,2,1,0] i)
    (mass : (EndCode l h high).mass < 2^(128-1))
    (test : Passed (EndCode l h high) 45900) :
    boxCheck realEnd l h 2 high := by
  intro x hx
  rw [← ev_eEnd _ rfl]
  exact cert layout_endpoint eEnd l h 2 (by decide) high true deg mass test x hx

theorem certTail (high : Bool)
    (deg : ∀ i, (TailCode high).deg i ≤ ![12,11,2,1,2,1,8] i)
    (mass : (TailCode high).mass < 2^(128-1))
    (test : Passed (TailCode high) 50544) :
    boxCheck realTail 0 1 1 high := by
  intro x hx
  rw [← ev_eTail _ rfl]
  exact cert layout_remainder eTail 0 1 1 (by decide) high false deg mass test x hx

theorem signs : ClipPairs.BoxSigns :=
  box_of_checks (certEnd 0 1 false small0 mass0 test0)
    (certEnd 0 1 true small1 mass1 test1) (certEnd 1 2 false small2 mass2 test2)
    (certEnd 1 2 true small3 mass3 test3) (certTail false small4 mass4 test4)
    (certTail true small5 mass5 test5)
end Packed

theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ (∑ f ∈ D, (1 - p f) * a f * ∫ v in (0 : ℝ)..1,
            Real.exp (-(v * ∑ g ∈ D.erase f, a g)) *
              (1 - ∑ g ∈ D.erase f, ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  exact OfflineStochMatch.Attenuation.from_scalar
    (ClipPairs.scalar_of_box Packed.signs) D a p hp ha R c K Θ hR hc hK hΘ hbud hRlow
