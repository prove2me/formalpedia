-- Prove2me | solution 1 for Gaps246.prime_grid_cumulative
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:11:35.986144+00:00
-- url     : https://prove2.me/submissions/83b39ebd-7c0c-4c7a-9c3e-dd506a2a6baf

import Theorems.hex_a4.hex_ce.Thm_Gaps246_primorial_reciprocal_totient_discrepancy
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps
set_option maxHeartbeats 1500000 in
theorem solution (δ θ x : ℝ) (hb : 0 < θ / 2 - δ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 ⌊radius N δ θ ^ x⌋₊ with n.Coprime (W N), 1 / (n.totient : ℝ)) /
        gridScale N δ θ) atTop (𝓝 x) := by
  classical
  let b := θ/2-δ
  have hb0 : 0 < b := hb
  have hlim : Tendsto (fun n : ℕ => D₀ n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      Real.tendsto_log_atTop)).comp tendsto_natCast_atTop_atTop
  have hpoly : ∀ᶠ N : ℕ in atTop, (Real.log (Real.log N))^5 ≤ b * Real.log N := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero
    simp only [one_mul,add_zero] at h
    have he := ((h.comp Real.tendsto_log_atTop).eventually (gt_mem_nhds hb0)).natCast_atTop
    filter_upwards [he,(eventually_gt_atTop (1:ℝ)).natCast_atTop] with n hn hn1
    exact ((div_lt_iff₀ (Real.log_pos hn1)).mp hn).le
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz : Tendsto (fun N : ℕ => (4*x+21) / D₀ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [hlim.eventually_ge_atTop 25,hpoly,lem_W_size,
    (eventually_gt_atTop (1:ℝ)).natCast_atTop,
    (Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ))).natCast_atTop]
    with N hd hpol hw hn hll
  let d := D₀ (N:ℝ)
  let q := ⌊d⌋₊
  let m := W N
  let R := PG246Weights.radius N δ θ
  let L := Real.log R
  let S := (m.totient:ℝ) / m * L
  let E := 25 / d
  have hd25 : 25 ≤ d := hd
  have hd0 : 0 < d := by linarith
  have hq : 2 ≤ q := Nat.le_floor (by norm_num; linarith)
  have hq' : d ≤ 2*(q:ℝ) := by
    have hlt : d < (q:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hq0 : 0 < (q:ℝ) := by linarith
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from PrimeGaps.W_pos)
  have hm0 := lt_of_lt_of_le zero_lt_one hm
  have ht : (1:ℝ) ≤ m.totient := PrimeGaps.one_le_totient_W
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  have hr : L = b * Real.log N := by
    unfold L R PG246Weights.radius
    rw [Real.log_rpow (lt_trans zero_lt_one hn)]
  have hL : 0 < L := hr.symm ▸ mul_pos hb0 (Real.log_pos hn)
  have hR : 0 < R := by unfold R PG246Weights.radius; positivity
  have hS : 0 < S := by unfold S; positivity
  have hmS : (m:ℝ)*d ≤ S := by
    have hdll : d ≤ Real.log (Real.log N) :=
      (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hll)).trans (by linarith)
    have h1 : (m:ℝ)^2 * d ≤ L := by
      rw [hr]
      refine le_trans ?_ hpol
      calc
        _ ≤ ((Real.log (Real.log N))^2)^2 * Real.log (Real.log N) :=
          mul_le_mul (pow_le_pow_left₀ hm0.le hw 2) hdll hd0.le (by positivity)
        _ = _ := by ring
    unfold S
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    exact (by ring : (m:ℝ)*d*m = (m:ℝ)^2*d).le.trans (h1.trans (le_mul_of_one_le_left hL.le ht))
  let A := fun X : ℕ => ∑ n ∈ Icc 1 X with n.Coprime m, 1 / (n.totient : ℝ)
  let u := fun n => A n / S
  let t := fun n : ℕ => Real.log n / L
  let n := ⌊R ^ x⌋₊
  have hR1 : 1 ≤ R := Real.one_le_rpow hn.le hb0.le
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_rpow hR1 hx)
  have hn0 : (0:ℝ) < n := by positivity
  have hn2 : R ^ x ≤ 2*(n:ℝ) := by
    have hh : R ^ x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hup : Real.log n ≤ x*L := by
    rw [show x*L = Real.log (R ^ x) from (Real.log_rpow hR x).symm]
    exact Real.log_le_log hn0 (Nat.floor_le (by positivity))
  have hlo : x*L ≤ 1 + Real.log n := by
    have h := Real.log_le_log (by positivity) hn2
    rw [Real.log_rpow hR,Real.log_mul (by norm_num) hn0.ne'] at h
    unfold L
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let v := (m.totient:ℝ) / m
  have hv : 0 ≤ v := by unfold v; positivity
  have hv1 : v ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast Nat.totient_le m)
  have ha : v * Real.log n ≤ S*x := by
    exact (mul_le_mul_of_nonneg_left hup hv).trans_eq (by change v*(x*L) = v*L*x; ring)
  have hl : S*x ≤ v * Real.log n + 1 := by
    change v*L*x ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hlo hv]
  have herr : |A n - v * Real.log n| ≤ 2 * (v * Real.log n) / q + 20 * (m:ℝ) :=
    Gaps246.primorial_reciprocal_totient_discrepancy q n hq hn1
  have hfirst : 2 * (v * Real.log n) / q ≤ (4*x)/d * S := by
    rw [show 4*x/d*S = (4*x*S)/d by ring, div_le_div_iff₀ hq0 hd0]
    nlinarith [mul_le_mul_of_nonneg_right ha hd0.le, mul_le_mul_of_nonneg_left hq' (mul_nonneg hS.le hx)]
  have hsecond : 20 * (m:ℝ) + 1 ≤ 21/d * S := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd0]
    nlinarith [mul_le_mul_of_nonneg_right hm hd0.le]
  rw [Real.dist_eq]
  change |A n / S - x| ≤ (4*x+21)/d
  rw [div_sub' hS.ne',abs_div,abs_of_pos hS, div_le_iff₀ hS,add_div,add_mul]
  rw [abs_le] at herr ⊢
  constructor <;> linarith
