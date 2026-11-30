-- Prove2me | solution 1 for AvramDividend.BailOut.T1.test_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:18:20.904476+00:00
-- url     : https://prove2.me/submissions/3ac68268-dbef-494f-8af5-4cf3a4f31f00

import Definitions.hex_5f.hex_5e.Def_BailOutT1Iface


/-!
# VF module Approx: construction of the approximant `g = φ y + β + expSum`

Generic, reusable pieces (also intended for the Theorem 1 / double-barrier proof):
* `approx_affine_core`: a `C²` function that is affine (`α y + β`) on a left half-line is
  approximated in `C²` on `(-∞, M]` by `α y + β + expSum a` (sibling lemma
  `AD3.exists_expSum_C2_approx`, platform d0cf3922 `AvramDividend.Classical.expSum_C2_approx_left_support`,
  applied to `F - α y - β`).
* `generator_close`: the generator of a `C²` function with `|D|,|D'|,|D''| ≤ η` on `(-∞, M]` is
  `≤ η · genConst` at points `y ≤ M` (jumps are downward).
* `generator_affExp`: generator of `affExp` = `expSumL + α E[X_1]` (needs `E[X_1] = c + ∫_{y≤-1} y ν(dy)`,
  i.e. `ψ'(0+) = E X_1`; and `e^{ky}` has generator `ψ(k) e^{ky}`).

Bail-out specific: `approx_bailout`. Suggested construction (coordinator): shift `w_r(y)=w(y+r)`,
`A(y) = w 0 + φ (y + r)` (so `w_r = A` on `y ≤ -r`), smooth cutoff `χ` (`0` on `(-∞,-r+δ]`, `1` on
`[-r+2δ,∞)`, `χ' ≥ 0`), `F = χ w_r + (1-χ) A`: `C²` on `ℝ`; `F = w_r` on `[-r+2δ,∞)`;
`F' = χ w_r' + (1-χ)φ + χ'(w_r - A) ≤ φ` (as `w_r ≤ A`); `F = φ y + (w 0 + φ r)` on `y ≤ -r+δ`;
`0 ≤ F - w_r ≤ 2(φ-1)δ` supported in `[-r,-r+2δ]`, so for `y ≥ -r/4`,
`(Γ-q)F(y) ≤ (Γ-q)w(y+r) + 2(φ-1)δ·ν(-∞,-r/2] ≤ 2(φ-1)δ·ν(-∞,-r/2]`.
Then approximate `F` by `affExp φ β a` (`approx_affine_core`, `M = C + 2`), and return `r/4`.
(Alternative with exact comparison: `F(y) = w_r(y₀) + ∫_{y₀}^y (χ w_r' + (1-χ)φ)`, which is `≤ w_r`.)
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

namespace VFA

namespace ApproxAux

lemma deriv_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv F y = 0 := by
  have h : F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using hR z (le_of_lt hz)
  rw [h.deriv_eq]; simp

lemma deriv2_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv (deriv F) y = 0 := by
  have h : deriv F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using deriv_eq_zero_of_lt hR hz
  rw [h.deriv_eq]; simp

lemma hasDerivAt_G0 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v))
      (if u ≤ 0 then 0 else deriv F (Real.log u) / u) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        exact hR _ (le_of_lt ((Real.log_lt_iff_lt_exp h).2 hv))
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u]
        fun v => F (Real.log v) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hd : HasDerivAt (fun v => F (Real.log v)) (deriv F (Real.log u) * u⁻¹) u :=
      ((hF.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp u
        (Real.hasDerivAt_log hu.ne')
    rw [div_eq_mul_inv]
    exact hd.congr_of_eventuallyEq hE

lemma hasDerivAt_G1 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v)
      (if u ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        rw [deriv_eq_zero_of_lt hR ((Real.log_lt_iff_lt_exp h).2 hv), zero_div]
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun v => deriv F (Real.log v) / v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hdiff : Differentiable ℝ (deriv F) := by
      have := hF.differentiable_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hd : HasDerivAt (fun v => deriv F (Real.log v)) (deriv (deriv F) (Real.log u) * u⁻¹) u :=
      (hdiff.differentiableAt.hasDerivAt).comp u (Real.hasDerivAt_log hu.ne')
    have hq := hd.div (hasDerivAt_id' u) hu.ne'
    have hval : (deriv (deriv F) (Real.log u) * u⁻¹ * u - deriv F (Real.log u) * 1) / u ^ 2 =
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      congr 1
      field_simp
    rw [hval] at hq
    exact hq.congr_of_eventuallyEq hE

lemma continuous_G2 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) :
    Continuous (fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u ≤ 0
  · have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        have hl : Real.log v < R := (Real.log_lt_iff_lt_exp h).2 hv
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv2_eq_zero_of_lt hR hl,
          deriv_eq_zero_of_lt hR hl]
        simp
    exact continuousAt_const.congr hE.symm
  · push Not at hu
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hc2 : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
    have hc1 : Continuous (deriv F) := by
      have := hF.continuous_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hlog : ContinuousAt Real.log u := Real.continuousAt_log hu.ne'
    have hc : ContinuousAt
        (fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) u :=
      ((hc2.continuousAt.comp hlog).sub (hc1.continuousAt.comp hlog)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hu.ne')
    exact hc.congr hE.symm

end ApproxAux

/-- `C²` approximation on `(-∞, M]` of a `C²` function vanishing near `-∞` by exponential sums -/
theorem exists_expSum_C2_approx (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (R : ℝ)
    (hR : ∀ y ≤ R, F y = 0) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y ≤ M,
      |F y - expSum a y| ≤ η ∧ |deriv F y - deriv (expSum a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (expSum a) y| ≤ η := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp M := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ Real.exp_pos M
  obtain ⟨G0, hG0⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v) :=
    ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G : ℝ → ℝ,
      G = fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := ⟨_, rfl⟩
  have hd0 : ∀ u, HasDerivAt G0 (G1 u) u := by
    intro u; rw [hG0, hG1]; exact ApproxAux.hasDerivAt_G0 hF hR u
  have hd1 : ∀ u, HasDerivAt G1 (G2 u) u := by
    intro u; rw [hG1, hG2]; exact ApproxAux.hasDerivAt_G1 hF hR u
  have hc2 : Continuous G2 := by rw [hG2]; exact ApproxAux.continuous_G2 hF hR
  have hG0z : G0 0 = 0 := by rw [hG0]; simp
  have hG1z : G1 0 = 0 := by rw [hG1]; simp
  -- identities for `F` in terms of `G`
  have hFid0 : ∀ y, F y = G0 (Real.exp y) := by
    intro y; rw [hG0]; simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
  have hFid1 : ∀ y, deriv F y = G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
  have hFid2 : ∀ y, iteratedDeriv 2 F y =
      G2 (Real.exp y) * Real.exp y ^ 2 + G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1, hG2]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
    ring
  -- polynomial approximation of `G2`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = η / (2 * E ^ 2 + 1) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hεeq : ε * (2 * E ^ 2 + 1) = η := by rw [hε]; field_simp
  let G2map : C(Icc (0:ℝ) E, ℝ) := ⟨fun t => G2 t.1, hc2.comp continuous_subtype_val⟩
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_continuousMap 0 E G2map ε hεpos
  have hQ_pt : ∀ t ∈ Icc (0 : ℝ) E, |Q.eval t - G2 t| ≤ ε := by
    intro t ht
    have hle := ContinuousMap.norm_coe_le_norm (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩
    have hval : (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩ = Q.eval t - G2 t := by
      simp [G2map, Polynomial.toContinuousMapOn]
    rw [hval, Real.norm_eq_abs] at hle
    exact le_of_lt (lt_of_le_of_lt hle hQ)
  -- antiderivatives
  set n := Q.natDegree with hn
  obtain ⟨P1, hP1def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨P0, hP0def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * Polynomial.X ^ (k + 2) :=
    ⟨_, rfl⟩
  have hP1 : Polynomial.derivative P1 = Q := by
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [hP1def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    congr 2
    push_cast
    field_simp
  have hP0 : Polynomial.derivative P0 = P1 := by
    rw [hP1def, hP0def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, show k + 2 - 1 = k + 1 by omega]
    congr 2
    push_cast
    field_simp
  have hP1z : P1.eval 0 = 0 := by
    rw [hP1def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp
  have hP0z : P0.eval 0 = 0 := by
    rw [hP0def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp
  -- error bounds on `[0, E]`
  have hD1 : ∀ u ∈ Icc (0:ℝ) E, |G1 u - P1.eval u| ≤ ε * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G1 v - P1.eval v)
      (f' := fun v => G2 v - Q.eval v) (C := ε)
      (fun x _ => ((hd1 x).sub (by simpa [hP1] using P1.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hQ_pt x (Ico_subset_Icc_self hx)) u hu
    simpa [hP1z, hG1z, Real.norm_eq_abs] using h
  have hD0 : ∀ u ∈ Icc (0:ℝ) E, |G0 u - P0.eval u| ≤ ε * E * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G0 v - P0.eval v)
      (f' := fun v => G1 v - P1.eval v) (C := ε * E)
      (fun x _ => ((hd0 x).sub (by simpa [hP0] using P0.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        have hx' := Ico_subset_Icc_self hx
        exact (hD1 x hx').trans
          (mul_le_mul_of_nonneg_left hx'.2 hεpos.le)) u hu
    simpa [hP0z, hG0z, Real.norm_eq_abs] using h
  -- the exponential sum
  set N := P0.natDegree with hN
  refine ⟨N, fun k => P0.coeff k, ?_⟩
  have hexp : expSum (fun k : Fin (N + 1) => P0.coeff k) = fun y => P0.eval (Real.exp y) := by
    funext y
    unfold expSum
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.exp_nat_mul]
  have hg1 : ∀ y, HasDerivAt (fun y => P0.eval (Real.exp y))
      (P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h := (P0.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP0] at h
    exact h
  have hderiv_g : deriv (fun y => P0.eval (Real.exp y)) =
      fun y => P1.eval (Real.exp y) * Real.exp y := funext fun y => (hg1 y).deriv
  have hg2 : ∀ y, HasDerivAt (fun y => P1.eval (Real.exp y) * Real.exp y)
      (Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h1 := (P1.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP1] at h1
    exact h1.mul (Real.hasDerivAt_exp y)
  have hiter_g : ∀ y, iteratedDeriv 2 (fun y => P0.eval (Real.exp y)) y =
      Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y := by
    intro y
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g]
    exact (hg2 y).deriv
  intro y hy
  rw [hexp]
  have hu0 : 0 < Real.exp y := Real.exp_pos y
  have huE : Real.exp y ≤ E := hE ▸ Real.exp_le_exp.2 hy
  have huI : Real.exp y ∈ Icc (0:ℝ) E := ⟨hu0.le, huE⟩
  set u := Real.exp y with hu
  have b0 := hD0 u huI
  have b1 := hD1 u huI
  have b2 : |Q.eval u - G2 u| ≤ ε := hQ_pt u huI
  have hE2 : 0 ≤ ε * E ^ 2 := by positivity
  have hεE : ε * E ^ 2 ≤ η := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hFid0]
    calc |G0 u - P0.eval u| ≤ ε * E * u := b0
      _ ≤ ε * E * E := mul_le_mul_of_nonneg_left huE (by positivity)
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid1, hderiv_g]
    simp only
    rw [← hu]
    calc |G1 u * u - P1.eval u * u| = |G1 u - P1.eval u| * u := by
          rw [← sub_mul, abs_mul, abs_of_pos hu0]
      _ ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
      _ ≤ ε * E * E := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid2, hiter_g]
    rw [← hu]
    have hrw : G2 u * u ^ 2 + G1 u * u - (Q.eval u * u * u + P1.eval u * u) =
        (G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u := by ring
    rw [hrw]
    have hA : |(G2 u - Q.eval u) * u ^ 2| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 2)]
      have : u ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hu0.le huE 2
      calc |Q.eval u - G2 u| * u ^ 2 ≤ ε * u ^ 2 :=
            mul_le_mul_of_nonneg_right b2 (by positivity)
        _ ≤ ε * E ^ 2 := mul_le_mul_of_nonneg_left this hεpos.le
    have hB : |(G1 u - P1.eval u) * u| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_of_pos hu0]
      calc |G1 u - P1.eval u| * u ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
        _ ≤ ε * E ^ 2 := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
    calc |(G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u|
        ≤ |(G2 u - Q.eval u) * u ^ 2| + |(G1 u - P1.eval u) * u| := abs_add_le _ _
      _ ≤ ε * E ^ 2 + ε * E ^ 2 := add_le_add hA hB
      _ ≤ η := by nlinarith



open AvramDividend.BailOut

section MLsec

lemma ae_neg (T : LevyTriplet) : ∀ᵐ z ∂T.ν, z < 0 := by
  rw [ae_iff]
  have : {a : ℝ | ¬ a < 0} = Ici 0 := by ext a; simp
  rw [this]; exact T.ν_nonneg_support

lemma minInt (T : LevyTriplet) : Integrable (fun z : ℝ => min 1 (z ^ 2)) T.ν := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => le_min zero_le_one (sq_nonneg z))]
  exact T.ν_levy

lemma minInt_eq (T : LevyTriplet) :
    ∫ z, min 1 (z ^ 2) ∂T.ν = (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => le_min zero_le_one (sq_nonneg z))
    (by fun_prop)]

/-- integrability and size of a function dominated by `K min(1,z²)` -/
lemma int_of_le_min (T : LevyTriplet) (f : ℝ → ℝ) (hf : AEStronglyMeasurable f T.ν) (K : ℝ)
    (hb : ∀ᵐ z ∂T.ν, |f z| ≤ K * min 1 (z ^ 2)) :
    Integrable f T.ν ∧ |∫ z, f z ∂T.ν| ≤ K * (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal := by
  have hi : Integrable f T.ν :=
    Integrable.mono' ((minInt T).const_mul K) hf (by simpa [Real.norm_eq_abs] using hb)
  refine ⟨hi, ?_⟩
  rw [← minInt_eq, ← integral_const_mul]
  calc |∫ z, f z ∂T.ν| ≤ ∫ z, |f z| ∂T.ν := abs_integral_le_integral_abs
    _ ≤ ∫ z, K * min 1 (z ^ 2) ∂T.ν := integral_mono_ae hi.abs ((minInt T).const_mul K) hb

lemma nu_Iic_lt_top (T : LevyTriplet) {s : ℝ} (hs : 0 < s) : T.ν (Iic (-s)) < ⊤ := by
  have hm : 0 < min 1 (s ^ 2) := lt_min one_pos (by positivity)
  have hle : ENNReal.ofReal (min 1 (s ^ 2)) * T.ν (Iic (-s)) ≤
      ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν := by
    calc ENNReal.ofReal (min 1 (s ^ 2)) * T.ν (Iic (-s))
        = ∫⁻ _ in Iic (-s), ENNReal.ofReal (min 1 (s ^ 2)) ∂T.ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Iic (-s), ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν := by
            apply setLIntegral_mono' measurableSet_Iic
            intro y hy
            apply ENNReal.ofReal_le_ofReal
            apply min_le_min_left
            have h1 : s ≤ -y := by linarith [Set.mem_Iic.mp hy]
            nlinarith
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hpos : ENNReal.ofReal (min 1 (s ^ 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h, ENNReal.mul_top hpos] at hle
  exact absurd (lt_of_le_of_lt hle T.ν_levy) (lt_irrefl _)

lemma exp_slope_bound (x θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    |(Real.exp (θ * x) - 1) / θ| ≤ |x| * (2 + Real.exp x) := by
  have h1 : θ * x ≤ Real.exp (θ * x) - 1 := by linarith [Real.add_one_le_exp (θ * x)]
  have he := Real.exp_pos (θ * x)
  have h2 : Real.exp (θ * x) - 1 ≤ θ * x * Real.exp (θ * x) := by
    have h := Real.add_one_le_exp (-(θ * x))
    have hm : Real.exp (-(θ * x)) * Real.exp (θ * x) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hex := Real.exp_pos x
  rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ]
  rcases le_or_gt 0 x with hx | hx
  · have h3 : Real.exp (θ * x) ≤ Real.exp x := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonneg (by nlinarith), abs_of_nonneg hx]
    nlinarith [mul_nonneg hθ.le hx]
  · have h3 : Real.exp (θ * x) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_neg hx]
    nlinarith

lemma tendsto_exp_slope (x : ℝ) :
    Tendsto (fun θ : ℝ => (Real.exp (θ * x) - 1) / θ) (𝓝[>] 0) (𝓝 x) := by
  have hd : HasDerivAt (fun θ : ℝ => Real.exp (θ * x)) x 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const x).exp
    simpa using this
  have ht := hd.tendsto_slope_zero_right
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  simp [div_eq_inv_mul]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma mean_formula (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) :
    Integrable (fun z : ℝ => if |z| < 1 then 0 else z) Lv.triplet.ν ∧
      Lv.psiDerivZero = Lv.triplet.c + ∫ z, (if |z| < 1 then 0 else z) ∂Lv.triplet.ν := by
  set T := Lv.triplet with hT
  set m := Lv.psiDerivZero with hm
  have hXm : Measurable (Lv.X 1) := (Lv.adapted 1).mono (𝓕.le 1) le_rfl
  have hX1 : Integrable (Lv.X 1) P := hL.2.2
  have hlap : ∀ θ : ℝ, 0 ≤ θ → ∫ ω, Real.exp (θ * Lv.X 1 ω) ∂P = Real.exp (T.laplaceExponent θ) := by
    intro θ hθ; have := Lv.laplace 1 θ hθ; simpa using this
  have hexpint : ∀ θ : ℝ, 0 ≤ θ → Integrable (fun ω => Real.exp (θ * Lv.X 1 ω)) P := by
    intro θ hθ
    by_contra h
    have := integral_undef h
    rw [hlap θ hθ] at this
    exact (Real.exp_pos _).ne' this
  -- step a
  have ha : Tendsto (fun θ => (Real.exp (T.laplaceExponent θ) - 1) / θ) (𝓝[>] 0) (𝓝 m) := by
    have hbd : Integrable (fun ω => |Lv.X 1 ω| * (2 + Real.exp (Lv.X 1 ω))) P := by
      refine Integrable.mono' ((hX1.abs.const_mul 2).add ((hexpint 2 (by norm_num)).add
        (integrable_const (1:ℝ)))) (by fun_prop) (Eventually.of_forall fun ω => ?_)
      set x := Lv.X 1 ω
      have hex := Real.exp_pos x
      have hk : |x| * Real.exp x ≤ Real.exp (2 * x) + 1 := by
        rw [show 2 * x = x + x by ring, Real.exp_add]
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx]; nlinarith [Real.add_one_le_exp x]
        · rw [abs_of_neg hx]
          have h := Real.add_one_le_exp (-x)
          have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (-x)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [abs_nonneg x]
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (fun ω => |Lv.X 1 ω| * (2 + Real.exp (Lv.X 1 ω)))
      (F := fun θ ω => (Real.exp (θ * Lv.X 1 ω) - 1) / θ) (f := fun ω => Lv.X 1 ω)
      (l := 𝓝[>] (0:ℝ)) (Eventually.of_forall fun θ => by fun_prop)
      (by
        filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
        exact Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact exp_slope_bound _ θ hθ.1 hθ.2)
      hbd (Eventually.of_forall fun ω => tendsto_exp_slope _)
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [integral_div, integral_sub (hexpint θ (le_of_lt hθ)) (integrable_const 1), hlap θ (le_of_lt hθ)]
    simp
  -- step b
  have hb : Tendsto (fun θ => T.laplaceExponent θ / θ) (𝓝[>] 0) (𝓝 m) := by
    have hu : Tendsto (fun θ => Real.exp (T.laplaceExponent θ)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have := (h0.mul ha).const_add 1
      rw [zero_mul, add_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have : θ ≠ 0 := ne_of_gt hθ
      field_simp; ring
    have hlow : Tendsto (fun θ => (Real.exp (T.laplaceExponent θ) - 1) / θ /
        Real.exp (T.laplaceExponent θ)) (𝓝[>] 0) (𝓝 m) := by
      have := ha.div hu one_ne_zero; rwa [div_one] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ha ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : (0:ℝ) < θ := hθ
      set p := T.laplaceExponent θ
      have hep := Real.exp_pos p
      have h := Real.add_one_le_exp (-p)
      have hmul : Real.exp (-p) * Real.exp p = 1 := by rw [← Real.exp_add]; simp
      have key : Real.exp p - 1 ≤ p * Real.exp p := by
        nlinarith [mul_le_mul_of_nonneg_right h hep.le]
      rw [div_div, div_le_div_iff₀ (by positivity) hθ']
      nlinarith [mul_le_mul_of_nonneg_left key hθ'.le]
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : (0:ℝ) < θ := hθ
      exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (T.laplaceExponent θ)]) hθ'.le
  -- step c: decomposition
  set I := (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal with hI
  have hIn : 0 ≤ I := ENNReal.toReal_nonneg
  let A : ℝ → ℝ → ℝ := fun θ z => if |z| < 1 then Real.exp (θ * z) - 1 - θ * z else 0
  let B : ℝ → ℝ → ℝ := fun θ z => if |z| < 1 then 0 else Real.exp (θ * z) - 1
  have hAm : ∀ θ, AEStronglyMeasurable (A θ) T.ν := fun θ =>
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
      measurable_const).aestronglyMeasurable
  have hBm : ∀ θ, Measurable (B θ) := fun θ =>
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const (by fun_prop)
  have hAb : ∀ θ, 0 < θ → θ ≤ 1 → Integrable (A θ) T.ν ∧ |∫ z, A θ z ∂T.ν| ≤ θ ^ 2 * I := by
    intro θ hθ hθ1
    refine int_of_le_min T _ (hAm θ) _ (Eventually.of_forall fun z => ?_)
    simp only [A]
    split_ifs with hz
    · have hz2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
      rw [min_eq_right hz2.le]
      have hθz : |θ * z| ≤ 1 := by
        rw [abs_mul, abs_of_pos hθ]; nlinarith [abs_nonneg z]
      calc |Real.exp (θ * z) - 1 - θ * z| ≤ (θ * z) ^ 2 := Real.abs_exp_sub_one_sub_id_le hθz
        _ = θ ^ 2 * z ^ 2 := by ring
    · simp; positivity
  have hBb : ∀ θ, 0 < θ → Integrable (B θ) T.ν := by
    intro θ hθ
    refine (int_of_le_min T _ (hBm θ).aestronglyMeasurable 1 ?_).1
    filter_upwards [ae_neg T] with z hz
    simp only [B]
    split_ifs with h1
    · simp; positivity
    · have h1' : 1 ≤ z ^ 2 := by
        push Not at h1; nlinarith [sq_abs z, abs_nonneg z]
      rw [min_eq_left h1', one_mul]
      have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      rw [abs_of_nonpos (by linarith)]; linarith [Real.exp_pos (θ * z)]
  have hψ : ∀ θ, 0 < θ → θ ≤ 1 → T.laplaceExponent θ / θ =
      T.c + T.σ ^ 2 * θ / 2 + (∫ z, A θ z ∂T.ν) / θ + (∫ z, B θ z ∂T.ν) / θ := by
    intro θ hθ hθ1
    have hsplit : (fun z => Real.exp (θ * z) - 1 - (if |z| < 1 then θ * z else 0)) =
        fun z => A θ z + B θ z := by
      funext z; simp only [A, B]; split_ifs <;> ring
    unfold LevyTriplet.laplaceExponent
    rw [hsplit, integral_add (hAb θ hθ hθ1).1 (hBb θ hθ)]
    field_simp
    ring
  have hBlim : Tendsto (fun θ => (∫ z, B θ z ∂T.ν) / θ) (𝓝[>] 0) (𝓝 (m - T.c)) := by
    have hAlim : Tendsto (fun θ => (∫ z, A θ z ∂T.ν) / θ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun θ : ℝ => θ * I) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
        simpa using this.mul_const I
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hθ.1, div_le_iff₀ hθ.1]
      nlinarith [(hAb θ hθ.1 hθ.2).2]
    have hσ : Tendsto (fun θ : ℝ => T.σ ^ 2 * θ / 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (this.const_mul (T.σ ^ 2)).div_const 2
    have := ((hb.sub_const T.c).sub hσ).sub hAlim
    rw [sub_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
    rw [hψ θ hθ.1 hθ.2]; ring
  -- step d
  set b : ℝ → ℝ := fun z => if |z| < 1 then 0 else z with hbdef
  have hbm : Measurable b := Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const measurable_id
  have hptw : ∀ z, Tendsto (fun θ => B θ z / θ) (𝓝[>] 0) (𝓝 (b z)) := by
    intro z
    simp only [B, b]
    split_ifs
    · simp
    · exact tendsto_exp_slope z
  have hBbd : ∀ θ, 0 < θ → ∀ᵐ z ∂T.ν, |B θ z / θ| ≤ |b z| := by
    intro θ hθ
    filter_upwards [ae_neg T] with z hz
    simp only [B, b]
    split_ifs
    · simp
    · have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      have h1 := Real.add_one_le_exp (θ * z)
      rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ, abs_of_nonpos (by linarith), abs_of_neg hz]
      nlinarith
  have hbneg : ∀ᵐ z ∂T.ν, b z ≤ 0 := by
    filter_upwards [ae_neg T] with z hz
    simp only [b]; split_ifs <;> linarith
  have hbint : Integrable b T.ν := by
    refine ⟨hbm.aestronglyMeasurable, ?_⟩
    -- Fatou along θ_n = 1/(n+1)
    set θs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hθs
    have hθpos : ∀ n, 0 < θs n := fun n => by simp only [θs]; positivity
    have hθt : Tendsto θs atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hθpos)
    set f : ℕ → ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (-(B (θs n) z / θs n)) with hf
    have hfm : ∀ n, Measurable (f n) := fun n => ((hBm _).div_const _).neg.ennreal_ofReal
    have hfat := lintegral_liminf_le (μ := T.ν) (u := atTop) hfm
    have hlim1 : ∀ᵐ z ∂T.ν, liminf (fun n => f n z) atTop = ENNReal.ofReal (-(b z)) :=
      Eventually.of_forall fun z =>
        (ENNReal.continuous_ofReal.tendsto _ |>.comp ((hptw z).comp hθt).neg).liminf_eq
    have hBnonpos : ∀ θ, 0 < θ → ∀ᵐ z ∂T.ν, B θ z / θ ≤ 0 := by
      intro θ hθ
      filter_upwards [ae_neg T] with z hz
      simp only [B]
      split_ifs
      · simp
      · have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le
    have hint_eq : ∀ n, ∫⁻ z, f n z ∂T.ν = ENNReal.ofReal (-((∫ z, B (θs n) z ∂T.ν) / θs n)) := by
      intro n
      rw [← integral_div, ← integral_neg]
      have key := ofReal_integral_eq_lintegral_ofReal (μ := T.ν)
        (f := fun z => -(B (θs n) z / θs n)) ((hBb _ (hθpos n)).div_const _).neg ?_
      · rw [key]; try simp only [hf]
      · filter_upwards [hBnonpos _ (hθpos n)] with z hz
        simp only [Pi.zero_apply]; linarith
    have hlim2 : Tendsto (fun n => ∫⁻ z, f n z ∂T.ν) atTop (𝓝 (ENNReal.ofReal (-(m - T.c)))) := by
      simp_rw [hint_eq]
      exact ENNReal.continuous_ofReal.tendsto _ |>.comp ((hBlim.comp hθt).neg)
    rw [lintegral_congr_ae hlim1, hlim2.liminf_eq] at hfat
    have hfin : ∫⁻ z, ‖b z‖ₑ ∂T.ν < ⊤ := by
      rw [lintegral_congr_ae (g := fun z => ENNReal.ofReal (-(b z)))]
      · exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
      · filter_upwards [hbneg] with z hz
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos hz]
    exact hfin
  have hbd2 : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂T.ν, ‖B θ z / θ‖ ≤ |b z| := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    filter_upwards [hBbd θ hθ] with z hz
    rwa [Real.norm_eq_abs]
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun z => |b z|)
    (F := fun θ z => B θ z / θ) (f := b) (l := 𝓝[>] (0:ℝ))
    (Eventually.of_forall fun θ => ((hBm θ).div_const θ).aestronglyMeasurable)
    hbd2 hbint.abs (Eventually.of_forall hptw)
  have heq : (fun θ => (∫ z, B θ z ∂T.ν) / θ) = fun θ => ∫ z, B θ z / θ ∂T.ν := by
    funext θ; rw [integral_div]
  rw [heq] at hBlim
  have := tendsto_nhds_unique hBlim hdct
  exact ⟨hbint, by linarith⟩


lemma taylor_bound (D : ℝ → ℝ) (hD : ContDiff ℝ 2 D) (y z η : ℝ) (hz : z ≤ 0)
    (hb : ∀ t ∈ Icc (y + z) y, |iteratedDeriv 2 D t| ≤ η) :
    |D (y + z) - D y - deriv D y * z| ≤ η * z ^ 2 := by
  have hD1 : Differentiable ℝ D := hD.differentiable (by norm_num)
  have hD2 : Differentiable ℝ (deriv D) := by
    have := hD.differentiable_iteratedDeriv 1 (by norm_num); rwa [iteratedDeriv_one] at this
  have hdd : ∀ t, deriv (deriv D) t = iteratedDeriv 2 D t := by
    intro t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hs : Convex ℝ (Icc (y + z) y) := convex_Icc _ _
  have hyz : y + z ≤ y := by linarith
  have hmem : y ∈ Icc (y + z) y := ⟨hyz, le_rfl⟩
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hb y hmem)
  have step1 : ∀ t ∈ Icc (y + z) y, ‖deriv D t - deriv D y‖ ≤ η * |z| := by
    intro t ht
    have h := hs.norm_image_sub_le_of_norm_deriv_le (f := deriv D) (C := η)
      (fun x _ => hD2 x) (fun x hx => by rw [hdd, Real.norm_eq_abs]; exact hb x hx) hmem ht
    have h2 : ‖t - y‖ ≤ |z| := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos hz]; linarith [ht.1]
    exact h.trans (mul_le_mul_of_nonneg_left h2 hη)
  have hh : ∀ t, HasDerivAt (fun t => D t - deriv D y * t) (deriv D t - deriv D y) t := by
    intro t
    have h2 : HasDerivAt (fun x => D x - deriv D y * x) (deriv D t - deriv D y * 1) t :=
      (hD1 t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul (deriv D y))
    simpa only [mul_one] using h2
  have h := hs.norm_image_sub_le_of_norm_deriv_le (f := fun t => D t - deriv D y * t)
    (C := η * |z|) (fun x _ => (hh x).differentiableAt)
    (fun x hx => by rw [(hh x).deriv]; exact step1 x hx) hmem ⟨le_rfl, hyz⟩
  simp only [Real.norm_eq_abs] at h
  have e1 : D (y + z) - deriv D y * (y + z) - (D y - deriv D y * y) =
      D (y + z) - D y - deriv D y * z := by ring
  rw [e1, show y + z - y = z by ring] at h
  have e2 : |z| * |z| = z ^ 2 := by rw [abs_mul_abs_self]; ring
  calc _ ≤ η * |z| * |z| := h
    _ = η * z ^ 2 := by rw [mul_assoc, e2]

theorem generator_close_core (T : LevyTriplet) (D : ℝ → ℝ) (hD : ContDiff ℝ 2 D) (M η : ℝ)
    (hb : ∀ y : ℝ, y ≤ M → |D y| ≤ η ∧ |deriv D y| ≤ η ∧ |iteratedDeriv 2 D y| ≤ η)
    (y : ℝ) (hy : y ≤ M) :
    Integrable (fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) T.ν ∧
      |generator T D y| ≤ η * genConst T := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hb y hy).1
  set f : ℝ → ℝ := fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0) with hf
  have hc : Continuous D := hD.continuous
  have hfm : AEStronglyMeasurable f T.ν :=
    (Measurable.sub (Measurable.sub (hc.measurable.comp (measurable_const.add measurable_id))
      measurable_const) (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (by fun_prop) measurable_const)).aestronglyMeasurable
  have hbnd : ∀ᵐ z ∂T.ν, |f z| ≤ (2 * η) * min 1 (z ^ 2) := by
    filter_upwards [ae_neg T] with z hz
    simp only [f]
    split_ifs with h1
    · have hz2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
      rw [min_eq_right hz2.le]
      have := taylor_bound D hD y z η hz.le (fun t ht => (hb t (by linarith [ht.2])).2.2)
      nlinarith [sq_nonneg z]
    · have h1' : 1 ≤ z ^ 2 := by push Not at h1; nlinarith [sq_abs z, abs_nonneg z]
      rw [min_eq_left h1', sub_zero, mul_one]
      obtain ⟨a1, a2⟩ := abs_le.mp (hb (y + z) (by linarith)).1
      obtain ⟨b1, b2⟩ := abs_le.mp (hb y hy).1
      rw [abs_le]; constructor <;> linarith
  obtain ⟨hint, habs⟩ := int_of_le_min T f hfm (2 * η) hbnd
  refine ⟨hint, ?_⟩
  have t1 : |T.σ ^ 2 / 2 * iteratedDeriv 2 D y| ≤ T.σ ^ 2 / 2 * η := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb y hy).2.2 (by positivity)
  have t2 : |T.c * deriv D y| ≤ |T.c| * η := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y hy).2.1 (abs_nonneg _)
  have hIn : 0 ≤ (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal := ENNReal.toReal_nonneg
  unfold generator genConst
  have h3 := abs_add_three (T.σ ^ 2 / 2 * iteratedDeriv 2 D y) (T.c * deriv D y) (∫ z, f z ∂T.ν)
  nlinarith

lemma hasDerivAt_expk (k t : ℝ) :
    HasDerivAt (fun t => Real.exp (k * t)) (k * Real.exp (k * t)) t := by
  have := ((hasDerivAt_id t).const_mul k).exp
  simpa [mul_comm] using this

lemma deriv_expk (k : ℝ) : deriv (fun t => Real.exp (k * t)) = fun t => k * Real.exp (k * t) := by
  funext t; exact (hasDerivAt_expk k t).deriv

lemma iter2_expk (k t : ℝ) :
    iteratedDeriv 2 (fun t => Real.exp (k * t)) t = k ^ 2 * Real.exp (k * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_expk]
  rw [((hasDerivAt_expk k t).const_mul k).deriv]; ring

lemma lapInt (T : LevyTriplet) (θ : ℝ) (hθ : 0 ≤ θ) :
    Integrable (fun z => Real.exp (θ * z) - 1 - (if |z| < 1 then θ * z else 0)) T.ν := by
  have hcd : ContDiff ℝ 2 (fun t => Real.exp (θ * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  refine (int_of_le_min T (fun z => Real.exp (θ * z) - 1 - (if |z| < 1 then θ * z else 0))
    (Measurable.sub (by fun_prop)
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
      measurable_const)).aestronglyMeasurable (θ ^ 2 + 1) ?_).1
  filter_upwards [ae_neg T] with z hz
  split_ifs with h1
  · have hz2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
    rw [min_eq_right hz2.le]
    have := taylor_bound (fun t => Real.exp (θ * t)) hcd 0 z (θ ^ 2) hz.le (fun t ht => by
      rw [iter2_expk, abs_of_nonneg (by positivity)]
      have : Real.exp (θ * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := ht.2; nlinarith
      nlinarith [sq_nonneg θ])
    simp only [zero_add, mul_zero, Real.exp_zero, deriv_expk, mul_one] at this
    nlinarith [sq_nonneg z]
  · have h1' : 1 ≤ z ^ 2 := by push Not at h1; nlinarith [sq_abs z, abs_nonneg z]
    rw [min_eq_left h1', sub_zero, mul_one]
    have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [abs_of_nonpos (by linarith)]; nlinarith [Real.exp_pos (θ * z), sq_nonneg θ]


lemma expSum_contDiff {N : ℕ} (a : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (expSum a) := by
  unfold expSum
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

lemma affExp_contDiff (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (affExp α β a) := by
  have : affExp α β a = fun y => α * y + β + expSum a y := rfl
  rw [this]
  exact ((contDiff_const.mul contDiff_id).add contDiff_const).add (expSum_contDiff a)

lemma hasDerivAt_expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    HasDerivAt (expSum a)
      (∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t))) t := by
  have h1 : HasDerivAt (∑ k ∈ Finset.univ, fun z => a k * Real.exp (((k : ℕ) : ℝ) * z))
      (∑ k ∈ Finset.univ, a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t))) t :=
    HasDerivAt.sum (fun k _ => (hasDerivAt_expk _ t).const_mul (a k))
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  show expSum a z = (∑ k ∈ Finset.univ, fun z => a k * Real.exp (((k : ℕ) : ℝ) * z)) z
  rw [Finset.sum_apply]; rfl

lemma deriv_expSum {N : ℕ} (a : Fin (N + 1) → ℝ) :
    deriv (expSum a) = fun t =>
      ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t)) := by
  funext t; exact (hasDerivAt_expSum a t).deriv

lemma iter2_expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    iteratedDeriv 2 (expSum a) t =
      ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) ^ 2 * Real.exp (((k : ℕ) : ℝ) * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_expSum]
  have h1 : HasDerivAt (∑ k ∈ Finset.univ,
      fun z => (a k * ((k : ℕ) : ℝ)) * Real.exp (((k : ℕ) : ℝ) * z))
      (∑ k ∈ Finset.univ, (a k * ((k : ℕ) : ℝ)) * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t))) t :=
    HasDerivAt.sum (fun k _ => (hasDerivAt_expk _ t).const_mul (a k * ((k : ℕ) : ℝ)))
  have h2 := h1.congr_of_eventuallyEq (f₁ := fun t =>
      ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t)))
    (Eventually.of_forall fun z => by
      rw [Finset.sum_apply]; apply Finset.sum_congr rfl; intro k _; ring)
  rw [h2.deriv]
  apply Finset.sum_congr rfl; intro k _; ring

lemma deriv_affExp (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) :
    deriv (affExp α β a) = fun t => α + deriv (expSum a) t := by
  funext t
  have h : HasDerivAt (fun y => α * y + β + expSum a y) (α * 1 + deriv (expSum a) t) t :=
    (((hasDerivAt_id' t).const_mul α).add_const β).add
      (hasDerivAt_expSum a t).differentiableAt.hasDerivAt
  show deriv (fun y => α * y + β + expSum a y) t = _
  rw [h.deriv]; ring

lemma iter2_affExp (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    iteratedDeriv 2 (affExp α β a) t = iteratedDeriv 2 (expSum a) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, deriv_affExp]
  exact deriv_const_add α

theorem generator_affExp_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    (q α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) :
    Integrable (fun z => affExp α β a (y + z) - affExp α β a y -
        (if |z| < 1 then deriv (affExp α β a) y * z else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (affExp α β a) y - q * affExp α β a y =
        expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) := by
  obtain ⟨hbint, hmean⟩ := mean_formula Lv hL
  have hlapI : ∀ k : Fin (N + 1), Integrable (fun z => Real.exp (((k : ℕ) : ℝ) * z) - 1 -
      (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0)) Lv.triplet.ν :=
    fun k => lapInt _ _ (Nat.cast_nonneg _)
  have hI : ∀ z, affExp α β a (y + z) - affExp α β a y -
      (if |z| < 1 then deriv (affExp α β a) y * z else 0) =
      α * (if |z| < 1 then 0 else z) + ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
        (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0)) := by
    intro z
    have hs1 : ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * (y + z)) =
        ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) * Real.exp (((k : ℕ) : ℝ) * z) := by
      apply Finset.sum_congr rfl; intro k _; rw [mul_add, Real.exp_add]; ring
    rw [deriv_affExp, deriv_expSum]
    simp only [affExp, expSum]
    split_ifs with h
    · have hR : ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          (Real.exp (((k : ℕ) : ℝ) * z) - 1 - ((k : ℕ) : ℝ) * z) =
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) * Real.exp (((k : ℕ) : ℝ) * z) -
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) -
          z * ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * y)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hs1, hR]; ring
    · have hR : ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          (Real.exp (((k : ℕ) : ℝ) * z) - 1 - 0) =
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) * Real.exp (((k : ℕ) : ℝ) * z) -
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hs1, hR]; ring
  have hsumI : Integrable (fun z => ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
      (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0)))
      Lv.triplet.ν :=
    integrable_finsetSum _ (fun k _ => (hlapI k).const_mul _)
  have hfun := funext hI
  refine ⟨by rw [hfun]; exact (hbint.const_mul α).add hsumI, ?_⟩
  have hgenI : ∫ z, (affExp α β a (y + z) - affExp α β a y -
      (if |z| < 1 then deriv (affExp α β a) y * z else 0)) ∂Lv.triplet.ν =
      α * ∫ z, (if |z| < 1 then 0 else z) ∂Lv.triplet.ν +
        ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          ∫ z, (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0))
            ∂Lv.triplet.ν := by
    rw [hfun, integral_add (hbint.const_mul α) hsumI, integral_const_mul,
      integral_finsetSum _ (fun k _ => (hlapI k).const_mul _)]
    simp only [integral_const_mul]
  have hexpL : expSumL Lv.triplet q a y =
      Lv.triplet.σ ^ 2 / 2 * (∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) ^ 2 *
        Real.exp (((k : ℕ) : ℝ) * y))) +
      Lv.triplet.c * (∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * y))) +
      (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          ∫ z, (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0))
            ∂Lv.triplet.ν) -
      q * (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y)) := by
    unfold expSumL LevyTriplet.laplaceExponent
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [generator, hgenI, iter2_affExp, iter2_expSum, deriv_affExp, deriv_expSum, hexpL, hmean]
  simp only [affExp, expSum]
  ring

end MLsec

theorem approx_affine_core_core (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (α β R₀ : ℝ)
    (hR : ∀ y : ℝ, y ≤ R₀ → F y = α * y + β) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y : ℝ, y ≤ M →
      |F y - affExp α β a y| ≤ η ∧ |deriv F y - deriv (affExp α β a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (affExp α β a) y| ≤ η := by
  set G : ℝ → ℝ := fun y => F y - (α * y + β) with hG
  have hGc : ContDiff ℝ 2 G := hF.sub ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdG : deriv G = fun t => deriv F t - α := by
    funext t
    have h : HasDerivAt (fun y => F y - (α * y + β)) (deriv F t - α * 1) t :=
      ((hFd t).hasDerivAt.sub (((hasDerivAt_id' t).const_mul α).add_const β))
    show deriv (fun y => F y - (α * y + β)) t = _
    rw [h.deriv]; ring
  have hd2G : ∀ t, iteratedDeriv 2 G t = iteratedDeriv 2 F t := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hdG]
    exact deriv_sub_const α
  obtain ⟨N, a, ha⟩ := exists_expSum_C2_approx G hGc R₀ (fun y hy => by simp [hG, hR y hy]) M η hη
  refine ⟨N, a, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ha y hy
  refine ⟨?_, ?_, ?_⟩
  · have e : F y - affExp α β a y = G y - expSum a y := by simp only [hG, affExp]; ring
    rw [e]; exact h1
  · simp only [hdG] at h2
    simp only [deriv_affExp]
    have e : deriv F y - (α + deriv (expSum a) y) = deriv F y - α - deriv (expSum a) y := by ring
    rw [e]; exact h2
  · rw [iter2_affExp, ← hd2G]; exact h3

/-- additivity of the generator on `C²` functions with integrable jump integrands -/
lemma gen_add (T : LevyTriplet) (f D : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hD : ContDiff ℝ 2 D) (y : ℝ)
    (hfi : Integrable (fun z => f (y + z) - f y - (if |z| < 1 then deriv f y * z else 0)) T.ν)
    (hDi : Integrable (fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) T.ν) :
    generator T (f + D) y = generator T f y + generator T D y := by
  have hd : deriv (f + D) y = deriv f y + deriv D y :=
    deriv_add (hf.differentiable (by norm_num) y) (hD.differentiable (by norm_num) y)
  have h2 : iteratedDeriv 2 (f + D) y = iteratedDeriv 2 f y + iteratedDeriv 2 D y :=
    iteratedDeriv_add hf.contDiffAt hD.contDiffAt
  have hint : ∫ z, ((f + D) (y + z) - (f + D) y - (if |z| < 1 then deriv (f + D) y * z else 0)) ∂T.ν =
      (∫ z, (f (y + z) - f y - (if |z| < 1 then deriv f y * z else 0)) ∂T.ν) +
      ∫ z, (D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) ∂T.ν := by
    rw [← integral_add hfi hDi]
    congr 1; funext z; rw [hd]; split_ifs <;> simp only [Pi.add_apply] <;> ring
  rw [generator, generator, generator, hint, hd, h2]; ring

/-- smooth cutoff: `0` on `(-∞, -r+δ]`, `1` on `[-r+2δ, ∞)` -/
noncomputable def cut (r δ t : ℝ) : ℝ := Real.smoothTransition ((t + r - δ) / δ)

lemma cut_contDiff (r δ : ℝ) : ContDiff ℝ 2 (cut r δ) := by
  unfold cut
  exact (Real.smoothTransition.contDiff (n := 2)).comp
    (((contDiff_id.add contDiff_const).sub contDiff_const).div_const _)

lemma cut_zero {r δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -r + δ) : cut r δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

lemma cut_one {r δ t : ℝ} (hδ : 0 < δ) (ht : -r + 2 * δ ≤ t) : cut r δ t = 1 := by
  unfold cut
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hδ]; linarith

lemma cut_mono {r δ : ℝ} (hδ : 0 < δ) : Monotone (cut r δ) := fun u v huv =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)

lemma cut_nonneg (r δ t : ℝ) : 0 ≤ cut r δ t := Real.smoothTransition.nonneg _

lemma cut_le_one (r δ t : ℝ) : cut r δ t ≤ 1 := Real.smoothTransition.le_one _

lemma w_facts (φ : ℝ) (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ) :
    (∀ u v : ℝ, u ≤ v → w v - φ * v ≤ w u - φ * u) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v - u ≤ w v - w u) := by
  have hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ w x := fun x hx =>
    (hC2.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)
  have hA : AntitoneOn (fun s => w s - φ * s) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (hcont.sub (continuous_const.mul continuous_id)).continuousOn
    · intro x hx; rw [interior_Ici] at hx
      exact ((hdiff x hx).sub ((hasDerivAt_id' x).differentiableAt.const_mul φ)).differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      have h : HasDerivAt (fun s => w s - φ * s) (deriv w x - φ * 1) x :=
        (hdiff x hx).hasDerivAt.sub ((hasDerivAt_id' x).const_mul φ)
      show deriv (fun s => w s - φ * s) x ≤ 0
      rw [h.deriv]; linarith [(hslope x hx).2]
  have hM : MonotoneOn (fun s => w s - s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcont.sub continuous_id).continuousOn
    · intro x hx; rw [interior_Ici] at hx
      exact ((hdiff x hx).sub (hasDerivAt_id' x).differentiableAt).differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      have h : HasDerivAt (fun s => w s - s) (deriv w x - 1) x :=
        (hdiff x hx).hasDerivAt.sub (hasDerivAt_id' x)
      show 0 ≤ deriv (fun s => w s - s) x
      rw [h.deriv]; linarith [(hslope x hx).1]
  refine ⟨fun u v huv => ?_, fun u v hu huv => ?_⟩
  · rcases le_total v 0 with hv | hv
    · rw [hext v hv, hext u (huv.trans hv)]; linarith
    · rcases le_total u 0 with hu | hu
      · have h1 : w v - φ * v ≤ w 0 - φ * 0 := hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
        rw [hext u hu]; linarith
      · exact hA (mem_Ici.mpr hu) (mem_Ici.mpr hv) huv
  · have h1 : w u - u ≤ w v - v := hM (mem_Ici.mpr hu) (mem_Ici.mpr (hu.trans huv)) huv
    linarith

theorem approx_bailout_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ) (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x → Integrable (fun y => w (x + y) - w x -
      (if |y| < 1 then deriv w x * y else 0)) Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → generator Lv.triplet w x - q * w x ≤ 0)
    (C : ℝ) (hC : 0 < C) (x : ℝ) (hx : 0 ≤ x) (hxC : x ≤ C) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (r β : ℝ) (N : ℕ) (a : Fin (N + 1) → ℝ), 0 < r ∧ r ≤ 1 ∧
      affExp φ β a x ≤ w x + ε ∧
      |affExp φ β a 0| ≤ |w 0| + φ + 1 ∧
      (∀ u v : ℝ, u ≤ v → v ≤ C + 1 →
        affExp φ β a v - affExp φ β a u ≤ (φ + ε) * (v - u)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ C + 1 →
        (1 - ε) * (v - u) ≤ affExp φ β a v - affExp φ β a u) ∧
      (∀ y : ℝ, -r ≤ y → y ≤ C + r →
        expSumL Lv.triplet q a y + φ * Lv.psiDerivZero - q * (φ * y + β) ≤ ε) := by
  obtain ⟨hAnti, hMono⟩ := w_facts φ w hcont hext hC2 hslope
  have hφ0 : 0 < φ := by linarith
  -- constants
  set r : ℝ := min 1 (ε / (4 * φ)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrφ : φ * r ≤ ε / 4 := by
    have h1 : r ≤ ε / (4 * φ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  set K₁ : ℝ := (Lv.triplet.ν (Iic (-(r / 2)))).toReal with hK₁
  have hK₁0 : 0 ≤ K₁ := ENNReal.toReal_nonneg
  set δ : ℝ := min (r / 8) (ε / (8 * φ * (K₁ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 8 := min_le_left _ _
  have hδK : 2 * (φ - 1) * δ * K₁ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (8 * φ * (K₁ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hδ0.le hK₁0, mul_pos hδ0 hφ0]
  have hgc0 : 0 ≤ genConst Lv.triplet := by
    unfold genConst
    have := ENNReal.toReal_nonneg (a := ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂Lv.triplet.ν)
    have := abs_nonneg Lv.triplet.c
    have := sq_nonneg Lv.triplet.σ
    linarith
  set η : ℝ := min (ε / 4) (ε / (4 * (genConst Lv.triplet + q + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (div_pos hε (by linarith))
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηg : η * (genConst Lv.triplet + q) ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (genConst Lv.triplet + q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have hφδ : 0 ≤ 2 * (φ - 1) * δ := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hδ0.le
  -- the smoothed candidate
  set β : ℝ := w 0 + φ * r with hβ
  set F : ℝ → ℝ := fun t => cut r δ t * w (t + r) + (1 - cut r δ t) * (φ * t + β) with hF
  have hFleft : ∀ t : ℝ, t ≤ -r + δ → F t = φ * t + β := by
    intro t ht; simp only [hF, cut_zero hδ0 ht]; ring
  have hFright : ∀ t : ℝ, -r + 2 * δ ≤ t → F t = w (t + r) := by
    intro t ht; simp only [hF, cut_one hδ0 ht]; ring
  have hFc : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro t0
    by_cases h : -r < t0
    · have hwr : ContDiffAt ℝ 2 (fun t => w (t + r)) t0 :=
        (hC2.contDiffAt (Ioi_mem_nhds (by linarith : (0:ℝ) < t0 + r))).comp t0
          (contDiffAt_id.add contDiffAt_const)
      have hχc : ContDiffAt ℝ 2 (cut r δ) t0 := (cut_contDiff r δ).contDiffAt
      exact (hχc.mul hwr).add ((contDiffAt_const.sub hχc).mul
        ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const))
    · push Not at h
      apply ((contDiff_const.mul contDiff_id).add contDiff_const :
        ContDiff ℝ 2 (fun t : ℝ => φ * t + β)).contDiffAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show t0 < -r + δ by linarith)] with z hz
      exact hFleft z hz.le
  have hFd : Differentiable ℝ F := hFc.differentiable (by norm_num)
  have hFcont : Continuous F := hFc.continuous
  have hFeq : ∀ y : ℝ, -r + 2 * δ < y → F =ᶠ[𝓝 y] fun t => w (t + r) := by
    intro y hy
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact hFright z (le_of_lt hz)
  have hdF : ∀ y : ℝ, -r + 2 * δ < y → deriv F y = deriv w (y + r) := fun y hy =>
    (hFeq y hy).deriv_eq.trans (deriv_comp_add_const w r y)
  -- `D(t) = w(t+r) - (φ t + β) ≤ 0` and is antitone
  have hDle : ∀ t : ℝ, w (t + r) - (φ * t + β) ≤ 0 := by
    intro t
    rcases le_total (t + r) 0 with h | h
    · rw [hext _ h, hβ]; linarith
    · have := hAnti 0 (t + r) h
      rw [hβ]; linarith
  have hDanti : ∀ u v : ℝ, u ≤ v → w (v + r) - (φ * v + β) ≤ w (u + r) - (φ * u + β) := by
    intro u v huv
    have := hAnti (u + r) (v + r) (by linarith)
    linarith
  have hEanti : Antitone (fun t => F t - (φ * t + β)) := by
    intro u v huv
    show F v - (φ * v + β) ≤ F u - (φ * u + β)
    have hu : F u - (φ * u + β) = cut r δ u * (w (u + r) - (φ * u + β)) := by simp only [hF]; ring
    have hv : F v - (φ * v + β) = cut r δ v * (w (v + r) - (φ * v + β)) := by simp only [hF]; ring
    rw [hu, hv]
    have h1 : cut r δ u ≤ cut r δ v := cut_mono hδ0 huv
    have h0 : 0 ≤ cut r δ u := cut_nonneg r δ u
    have hDv := hDle v
    have hDu := hDanti u v huv
    nlinarith [mul_le_mul_of_nonpos_right h1 hDv, mul_le_mul_of_nonneg_left hDu h0]
  have hdFle : ∀ z : ℝ, deriv F z ≤ φ := by
    intro z
    have h1 := hEanti.deriv_nonpos (x := z)
    have h2 : deriv (fun t => F t - (φ * t + β)) z = deriv F z - φ := by
      have h : HasDerivAt (fun t => F t - (φ * t + β)) (deriv F z - φ * 1) z :=
        (hFd z).hasDerivAt.sub (((hasDerivAt_id' z).const_mul φ).add_const β)
      rw [h.deriv]; ring
    linarith
  -- `0 ≤ F t - w(t+r) ≤ 2(φ-1)δ`
  have hFw : ∀ t : ℝ, 0 ≤ F t - w (t + r) ∧ F t - w (t + r) ≤ 2 * (φ - 1) * δ := by
    intro t
    have hexp : F t - w (t + r) = (1 - cut r δ t) * -(w (t + r) - (φ * t + β)) := by
      simp only [hF]; ring
    have hc0 := cut_nonneg r δ t
    have hc1 := cut_le_one r δ t
    have hD0 := hDle t
    rw [hexp]
    have hnD : 0 ≤ -(w (t + r) - (φ * t + β)) := by linarith
    refine ⟨mul_nonneg (by linarith) hnD, ?_⟩
    rcases le_total (-r + 2 * δ) t with h' | h'
    · rw [cut_one hδ0 h']; linarith
    · have hle : (1 - cut r δ t) * -(w (t + r) - (φ * t + β)) ≤ -(w (t + r) - (φ * t + β)) := by
        nlinarith
      have hb2 : -(w (t + r) - (φ * t + β)) ≤ 2 * (φ - 1) * δ := by
        rcases le_total (t + r) 0 with h | h
        · rw [hext _ h, hβ]; linarith
        · have := hMono 0 (t + r) le_rfl h
          rw [hβ]
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ φ - 1) (by linarith : (0:ℝ) ≤ 2 * δ - (t + r))]
      linarith
  -- the exponential-sum approximation
  obtain ⟨N, a, ha⟩ := approx_affine_core_core F hFc φ β (-r + δ) hFleft (C + 2) η hη0
  have hgc : ContDiff ℝ 2 (affExp φ β a) := affExp_contDiff φ β a
  have hgd : Differentiable ℝ (affExp φ β a) := hgc.differentiable (by norm_num)
  refine ⟨r / 4, β, N, a, by positivity, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · -- value at `x`
    have h1 := (ha x (by linarith)).1
    rw [hFright x (by linarith)] at h1
    have h2 := hAnti x (x + r) (by linarith)
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    linarith
  · -- value at `0`
    have h1 := (ha 0 (by linarith)).1
    rw [hFright 0 (by linarith), zero_add] at h1
    have h2 := hAnti 0 r hr0.le
    have h3 := hMono 0 r le_rfl hr0.le
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    have h4 := neg_abs_le (w 0)
    have h5 := le_abs_self (w 0)
    have h6 : φ * r ≤ φ * 1 := mul_le_mul_of_nonneg_left hr1 hφ0.le
    rw [abs_le]; constructor <;> linarith
  · -- upper slope
    intro u v huv hv
    have hder : ∀ z ∈ interior (Iic (C + 1)), deriv (affExp φ β a) z ≤ φ + ε := by
      intro z hz
      rw [interior_Iic] at hz
      have hz' : z < C + 1 := hz
      have h1 := (ha z (by linarith)).2.1
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      linarith [hdFle z]
    exact (convex_Iic (C + 1)).image_sub_le_mul_sub_of_deriv_le hgd.continuous.continuousOn
      hgd.differentiableOn hder u (mem_Iic.mpr (huv.trans hv)) v (mem_Iic.mpr hv) huv
  · -- lower slope
    intro u v hu huv hv
    have hder : ∀ z ∈ interior (Icc 0 (C + 1)), 1 - ε ≤ deriv (affExp φ β a) z := by
      intro z hz
      rw [interior_Icc] at hz
      have h1 := (ha z (by linarith [hz.2])).2.1
      rw [hdF z (by linarith [hz.1])] at h1
      have h3 := (hslope (z + r) (by linarith [hz.1])).1
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      linarith
    exact (convex_Icc (0 : ℝ) (C + 1)).mul_sub_le_image_sub_of_le_deriv
      hgd.continuous.continuousOn hgd.differentiableOn hder u ⟨hu, by linarith⟩ v
      ⟨by linarith, hv⟩ huv
  · -- generator bound
    intro y hy1 hy2
    have hyF : -r + 2 * δ < y := by linarith
    have hyM : y ≤ C + 2 := by linarith
    have hyr : 0 < y + r := by linarith
    obtain ⟨hgi, hgeq⟩ := generator_affExp_core Lv hL q φ β a y
    set D : ℝ → ℝ := affExp φ β a - F with hD
    have hDc : ContDiff ℝ 2 D := hgc.sub hFc
    have hDb : ∀ z : ℝ, z ≤ C + 2 → |D z| ≤ η ∧ |deriv D z| ≤ η ∧ |iteratedDeriv 2 D z| ≤ η := by
      intro z hz
      obtain ⟨b1, b2, b3⟩ := ha z hz
      refine ⟨?_, ?_, ?_⟩
      · simp only [hD, Pi.sub_apply]; rw [abs_sub_comm]; exact b1
      · have hd : deriv D z = deriv (affExp φ β a) z - deriv F z := deriv_sub (hgd z) (hFd z)
        rw [hd, abs_sub_comm]; exact b2
      · have hd : iteratedDeriv 2 D z = iteratedDeriv 2 (affExp φ β a) z - iteratedDeriv 2 F z :=
          iteratedDeriv_sub hgc.contDiffAt hFc.contDiffAt
        rw [hd, abs_sub_comm]; exact b3
    obtain ⟨hDi, hDgen⟩ := generator_close_core Lv.triplet D hDc (C + 2) η hDb y hyM
    have hwi := hdom (y + r) hyr
    have hFy : F y = w (y + r) := hFright y hyF.le
    have hdFy : deriv F y = deriv w (y + r) := hdF y hyF
    have h2Fy : iteratedDeriv 2 F y = iteratedDeriv 2 w (y + r) := by
      rw [(hFeq y hyF).iteratedDeriv_eq 2, iteratedDeriv_comp_add_const]
    set e : ℝ → ℝ := fun z => F (y + z) - w (y + z + r) with he
    have hecont : Continuous e :=
      (hFcont.comp (continuous_const_add y)).sub
        (hcont.comp ((continuous_const_add y).add continuous_const))
    have hebd : ∀ z : ℝ, e z ≤ (Iic (-(r / 2))).indicator (fun _ => 2 * (φ - 1) * δ) z := by
      intro z
      by_cases hz : z ≤ -(r / 2)
      · rw [indicator_of_mem (show z ∈ Iic (-(r / 2)) from hz)]; exact (hFw (y + z)).2
      · rw [indicator_of_notMem (show z ∉ Iic (-(r / 2)) from fun h => hz h)]
        push Not at hz
        have : F (y + z) = w (y + z + r) := hFright (y + z) (by linarith)
        simp only [he]; linarith
    have hindI : Integrable ((Iic (-(r / 2))).indicator (fun _ => 2 * (φ - 1) * δ)) Lv.triplet.ν :=
      (integrableOn_const (nu_Iic_lt_top Lv.triplet (half_pos hr0)).ne).integrable_indicator
        measurableSet_Iic
    have hei : Integrable e Lv.triplet.ν :=
      Integrable.mono' hindI hecont.aestronglyMeasurable (ae_of_all _ fun z => by
        have h0 : 0 ≤ e z := (hFw (y + z)).1
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hebd z)
    have heint : ∫ z, e z ∂Lv.triplet.ν ≤ 2 * (φ - 1) * δ * K₁ := by
      calc ∫ z, e z ∂Lv.triplet.ν
          ≤ ∫ z, (Iic (-(r / 2))).indicator (fun _ => 2 * (φ - 1) * δ) z ∂Lv.triplet.ν :=
            integral_mono hei hindI hebd
        _ = Lv.triplet.ν.real (Iic (-(r / 2))) • (2 * (φ - 1) * δ) :=
            integral_indicator_const _ measurableSet_Iic
        _ = 2 * (φ - 1) * δ * K₁ := by
            rw [smul_eq_mul, show Lv.triplet.ν.real (Iic (-(r / 2))) = K₁ from rfl]; ring
    have hIF : (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0)) =
        fun z => (w (y + r + z) - w (y + r) - (if |z| < 1 then deriv w (y + r) * z else 0)) + e z := by
      funext z; rw [hFy, hdFy]; simp only [he]
      have : y + r + z = y + z + r := by ring
      rw [this]; ring
    have hFi : Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0))
        Lv.triplet.ν := by
      rw [hIF]; exact hwi.add hei
    have hgenF : generator Lv.triplet F y = generator Lv.triplet w (y + r) + ∫ z, e z ∂Lv.triplet.ν := by
      rw [generator, generator, hIF, integral_add hwi hei, h2Fy, hdFy]; ring
    have hadd := gen_add Lv.triplet F D hFc hDc y hFi hDi
    have hFD : F + D = affExp φ β a := by
      funext t; simp only [hD, Pi.add_apply, Pi.sub_apply]; ring
    rw [hFD] at hadd
    have hval : affExp φ β a y = F y + D y := by simp only [hD, Pi.sub_apply]; ring
    have hgw := hgen (y + r) hyr
    obtain ⟨d1, d2⟩ := abs_le.mp (hDb y hyM).1
    have hqD : q * (-η) ≤ q * D y := mul_le_mul_of_nonneg_left d1 hq.le
    have hgD := le_abs_self (generator Lv.triplet D y)
    have hqF : q * F y = q * w (y + r) := by rw [hFy]
    have hqv : q * affExp φ β a y = q * F y + q * D y := by rw [hval]; ring
    linarith

end VFA


open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem approx_affine_core (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (α β R₀ : ℝ)
    (hR : ∀ y : ℝ, y ≤ R₀ → F y = α * y + β) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y : ℝ, y ≤ M →
      |F y - affExp α β a y| ≤ η ∧ |deriv F y - deriv (affExp α β a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (affExp α β a) y| ≤ η :=
  VFA.approx_affine_core_core F hF α β R₀ hR M η hη

theorem generator_close (T : LevyTriplet) (D : ℝ → ℝ) (hD : ContDiff ℝ 2 D) (M η : ℝ)
    (hb : ∀ y : ℝ, y ≤ M → |D y| ≤ η ∧ |deriv D y| ≤ η ∧ |iteratedDeriv 2 D y| ≤ η)
    (y : ℝ) (hy : y ≤ M) :
    Integrable (fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) T.ν ∧
      |generator T D y| ≤ η * genConst T :=
  VFA.generator_close_core T D hD M η hb y hy

theorem generator_affExp (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    (q α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) :
    Integrable (fun z => affExp α β a (y + z) - affExp α β a y -
        (if |z| < 1 then deriv (affExp α β a) y * z else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (affExp α β a) y - q * affExp α β a y =
        expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) :=
  VFA.generator_affExp_core Lv hL q α β a y

theorem approx_bailout (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x →
      Integrable (fun y => w (x + y) - w x - (if |y| < 1 then deriv w x * y else 0))
        Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → generator Lv.triplet w x - q * w x ≤ 0)
    (C : ℝ) (hC : 0 < C) (x : ℝ) (hx : 0 ≤ x) (hxC : x ≤ C) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (r β : ℝ) (N : ℕ) (a : Fin (N + 1) → ℝ), 0 < r ∧ r ≤ 1 ∧
      affExp φ β a x ≤ w x + ε ∧
      |affExp φ β a 0| ≤ |w 0| + φ + 1 ∧
      (∀ u v : ℝ, u ≤ v → v ≤ C + 1 → affExp φ β a v - affExp φ β a u ≤ (φ + ε) * (v - u)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ C + 1 →
        (1 - ε) * (v - u) ≤ affExp φ β a v - affExp φ β a u) ∧
      (∀ y : ℝ, -r ≤ y → y ≤ C + r →
        expSumL Lv.triplet q a y + φ * Lv.psiDerivZero - q * (φ * y + β) ≤ ε) :=
  VFA.approx_bailout_core Lv hL hq hφ w hcont hext hC2 hslope hdom hgen C hC x hx hxC ε hε hε1

end AvramDividend.BailOut.VF



/-!
# T1 module Test: test functions `affine + exponential sum` for a harmonic `F`

Let `F` be continuous, affine with slope `c_R` on `(-∞, 0]`, `C²` on `(0, ∞)` with
`F'(0+) = d₀`, and `(Γ - q) F = 0` on `(0, ∞)`. For every `ε > 0` there is
`g = affExp c_R β c` and `r > 0` with
1. `|expSumL c y + c_R ψ'(0+) - q (c_R y + β)| ≤ ε` on `[-r, a + r]` (i.e. `|(Γ - q) g| ≤ ε`);
2. `|g - F| ≤ ε` on `[0, a]`, `|g'(a) - F'(a)| ≤ ε`;
3. `|ρ_g(z) - c_R| ≤ ε + (|d₀ - c_R| + ε) min(1, ε/z)` for `z > 0` and
   `|g'(0) - c_R| ≤ |d₀ - c_R| + 2ε` (`ρ_g = jumpRatio g`).

Construction. Choose `δ ∈ (0, ε/2]` with `|F'(w) - d₀| ≤ ε/2` on `(0, δ]` and
`|F(y + δ) - F(y)|, |F'(a + δ) - F'(a)|` small. `h₀(y) = F(y + δ)` satisfies `(Γ - q) h₀ = 0` on
`(-δ, ∞)` (translation invariance). Mollify the corner of `h₀` at `-δ` inside `(-∞, -δ/2]`
(convolution, glued by a partition of unity): `h ∈ C²(ℝ)`, affine with slope `c_R` far left,
`h = h₀` on `[-δ/2, ∞)`, `sup |h - h₀| ≤ η`, `h'` between `c_R` and `d₀ ± ε/2` on
`[-2δ, 0]`, `h' = c_R` below `-2δ`. For `y ∈ [-r, a + r]`, `r < δ/4`:
`|(Γ - q) h (y)| ≤ η ν((-∞, -δ/4))`. Approximate `h` in `C²` on `(-∞, a + 1]` by
`affExp c_R β c` (`VF.approx_affine_core`) with error `η`; `VF.generator_close` and
`VF.generator_affExp` give 1 for `η` small. Items 2-3 follow from
`|g' - c_R| ≤ η + (|d₀ - c_R| + ε/2) 1_{[-2δ, ∞)}` on `(-∞, 0]` and the choice of `δ`.
Imports for phase 2: `Solutions.VF_Approx`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1.TestAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

lemma diff_of_C2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable (by norm_num)

lemma diff_deriv_of_C2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) := by
  have h := (contDiff_succ_iff_deriv (n := 1)).mp
    (by rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact hf)
  exact h.2.2.differentiable (by norm_num)

lemma iter2 (f : ℝ → ℝ) (y : ℝ) : iteratedDeriv 2 f y = deriv (deriv f) y := by
  rw [iteratedDeriv_eq_iterate]; rfl

lemma deriv_add_fun {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun u => f u + g u) = fun u => deriv f u + deriv g u := by
  funext u; exact deriv_add (hf u) (hg u)

lemma deriv_sub_fun {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun u => f u - g u) = fun u => deriv f u - deriv g u := by
  funext u; exact deriv_sub (hf u) (hg u)

lemma iter2_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y : ℝ) :
    iteratedDeriv 2 (fun u => f u - g u) y = iteratedDeriv 2 f y - iteratedDeriv 2 g y := by
  rw [iter2, iter2, iter2, deriv_sub_fun (diff_of_C2 hf) (diff_of_C2 hg)]
  exact deriv_sub (diff_deriv_of_C2 hf y) (diff_deriv_of_C2 hg y)

lemma gen_add (T : LevyTriplet) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y : ℝ)
    (hfi : Integrable (fun z => f (y + z) - f y - (if |z| < 1 then deriv f y * z else 0)) T.ν)
    (hgi : Integrable (fun z => g (y + z) - g y - (if |z| < 1 then deriv g y * z else 0)) T.ν) :
    generator T (fun u => f u + g u) y = generator T f y + generator T g y := by
  have hd : deriv (fun u => f u + g u) y = deriv f y + deriv g y :=
    deriv_add (diff_of_C2 hf y) (diff_of_C2 hg y)
  have h2 : iteratedDeriv 2 (fun u => f u + g u) y = iteratedDeriv 2 f y + iteratedDeriv 2 g y := by
    rw [iter2, iter2, iter2, deriv_add_fun (diff_of_C2 hf) (diff_of_C2 hg)]
    exact deriv_add (diff_deriv_of_C2 hf y) (diff_deriv_of_C2 hg y)
  unfold generator
  rw [hd, h2]
  have hI : (fun z => f (y + z) + g (y + z) - (f y + g y) -
      (if |z| < 1 then (deriv f y + deriv g y) * z else 0)) =
      fun z => (f (y + z) - f y - (if |z| < 1 then deriv f y * z else 0)) +
        (g (y + z) - g y - (if |z| < 1 then deriv g y * z else 0)) := by
    funext z; split_ifs <;> ring
  rw [hI, integral_add hfi hgi]; ring

lemma gen_shift (T : LevyTriplet) (F : ℝ → ℝ) (δ y : ℝ) :
    generator T (fun u => F (u + δ)) y = generator T F (y + δ) ∧
      deriv (fun u => F (u + δ)) y = deriv F (y + δ) ∧
      (fun z => F (y + z + δ) - F (y + δ) -
          (if |z| < 1 then deriv (fun u => F (u + δ)) y * z else 0)) =
        fun z => F (y + δ + z) - F (y + δ) - (if |z| < 1 then deriv F (y + δ) * z else 0) := by
  have hd : deriv (fun u => F (u + δ)) = fun u => deriv F (u + δ) := by
    funext u; exact deriv_comp_add_const _ _ _
  have h2 : iteratedDeriv 2 (fun u => F (u + δ)) y = iteratedDeriv 2 F (y + δ) := by
    rw [iter2, iter2, hd]; exact deriv_comp_add_const _ _ _
  have hd' : deriv (fun u => F (u + δ)) y = deriv F (y + δ) := by rw [hd]
  refine ⟨?_, hd', ?_⟩
  · unfold generator
    rw [h2, hd']
    congr 2
    funext z; rw [add_right_comm]
  · funext z; rw [hd', add_right_comm]

lemma gen_congr (T : LevyTriplet) (H h : ℝ → ℝ) (y : ℝ) (hev : H =ᶠ[𝓝 y] h)
    (hi : Integrable (fun z => h (y + z) - h y - (if |z| < 1 then deriv h y * z else 0)) T.ν)
    (hj : Integrable (fun z => H (y + z) - h (y + z)) T.ν) :
    Integrable (fun z => H (y + z) - H y - (if |z| < 1 then deriv H y * z else 0)) T.ν ∧
      generator T H y = generator T h y + ∫ z, (H (y + z) - h (y + z)) ∂T.ν := by
  have h0 : H y = h y := hev.eq_of_nhds
  have hd : deriv H y = deriv h y := hev.deriv_eq
  have h2 : iteratedDeriv 2 H y = iteratedDeriv 2 h y := by
    rw [iter2, iter2]; exact hev.deriv.deriv_eq
  have hI : (fun z => H (y + z) - H y - (if |z| < 1 then deriv H y * z else 0)) =
      fun z => (h (y + z) - h y - (if |z| < 1 then deriv h y * z else 0)) +
        (H (y + z) - h (y + z)) := by
    funext z; rw [h0, hd]; ring
  refine ⟨by rw [hI]; exact hi.add hj, ?_⟩
  have hint := integral_add hi hj
  rw [← hI] at hint
  unfold generator
  rw [h2, hint, hd]; ring

lemma nu_tail_lt_top (T : LevyTriplet) {ρ : ℝ} (hρ : 0 < ρ) : T.ν (Iic (-ρ)) < ⊤ := by
  set k : ℝ := min 1 (ρ ^ 2) with hk
  have hk0 : 0 < k := lt_min one_pos (by positivity)
  have hsub : Iic (-ρ) ⊆ {y : ℝ | ENNReal.ofReal k ≤ ENNReal.ofReal (min 1 (y ^ 2))} := by
    intro y hy
    simp only [mem_Iic] at hy
    show ENNReal.ofReal k ≤ ENNReal.ofReal (min 1 (y ^ 2))
    apply ENNReal.ofReal_le_ofReal
    apply min_le_min le_rfl
    nlinarith
  have hm := mul_meas_ge_le_lintegral₀ (μ := T.ν)
    (f := fun y : ℝ => ENNReal.ofReal (min 1 (y ^ 2)))
    (by fun_prop) (ENNReal.ofReal k)
  have h1 : ENNReal.ofReal k * T.ν (Iic (-ρ)) < ⊤ :=
    lt_of_le_of_lt ((mul_le_mul_right (measure_mono hsub) _).trans hm) T.ν_levy
  rcases ENNReal.mul_lt_top_iff.mp h1 with h | h | h
  · exact h.2
  · exact absurd h (by simp [hk0])
  · rw [h]; exact ENNReal.zero_lt_top

lemma expSum_contDiff' {N : ℕ} (c : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (expSum c) := by
  unfold expSum
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

lemma affExp_contDiff' (α β : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (affExp α β c) := by
  have : affExp α β c = fun y => α * y + β + expSum c y := rfl
  rw [this]
  exact ((contDiff_const.mul contDiff_id).add contDiff_const).add (expSum_contDiff' c)

/-- mean value estimate for `F` near `0` -/
lemma F_mvt {F : ℝ → ℝ} (hcont : Continuous F) {d₀ cR ε δ' : ℝ}
    (hdiff : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ F u)
    (hd : ∀ u : ℝ, 0 < u → u < δ' → |deriv F u - d₀| < ε / 2)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s < δ') :
    |F s - F t - cR * (s - t)| ≤ (s - t) * (|d₀ - cR| + ε / 2) := by
  rcases eq_or_lt_of_le hts with h | h
  · subst h; simp
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope F (deriv F) h hcont.continuousOn
    (fun x hx => (hdiff x (by linarith [hx.1])).hasDerivAt)
  have hst : 0 < s - t := by linarith
  have hF : F s - F t = deriv F ξ * (s - t) := by
    rw [hξe]; field_simp
  rw [hF, show deriv F ξ * (s - t) - cR * (s - t) = (deriv F ξ - cR) * (s - t) by ring,
    abs_mul, abs_of_pos hst, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hst.le
  have h1 := hd ξ (by linarith [hξ.1]) (by linarith [hξ.2])
  calc |deriv F ξ - cR| = |(deriv F ξ - d₀) + (d₀ - cR)| := by ring_nf
    _ ≤ |deriv F ξ - d₀| + |d₀ - cR| := abs_add_le _ _
    _ ≤ |d₀ - cR| + ε / 2 := by linarith

end AvramDividend.BailOut.T1.TestAux

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem test_function_core (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) (cR d₀ : ℝ)
    (hlin : ∀ y : ℝ, y ≤ 0 → F y = F 0 + cR * y) (hcont : Continuous F)
    (hC2 : ContDiffOn ℝ 2 F (Ioi 0)) (hd₀ : Tendsto (deriv F) (𝓝[>] 0) (𝓝 d₀))
    (hgen : ∀ y : ℝ, 0 < y →
      Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0))
        Lv.triplet.ν ∧
      generator Lv.triplet F y - q * F y = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (β r : ℝ) (N : ℕ) (c : Fin (N + 1) → ℝ), 0 < r ∧
      (∀ y : ℝ, -r ≤ y → y ≤ a + r →
        |expSumL Lv.triplet q c y + cR * Lv.psiDerivZero - q * (cR * y + β)| ≤ ε) ∧
      (∀ y ∈ Icc 0 a, |affExp cR β c y - F y| ≤ ε) ∧
      |deriv (affExp cR β c) a - deriv F a| ≤ ε ∧
      (∀ z : ℝ, 0 < z →
        |jumpRatio (affExp cR β c) z - cR| ≤ ε + (|d₀ - cR| + ε) * min 1 (ε / z)) ∧
      |deriv (affExp cR β c) 0 - cR| ≤ |d₀ - cR| + 2 * ε := by
  -- basic facts about `F`
  have hdiff : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ F u := fun u hu =>
    (hC2.contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by norm_num)
  set m₁ : ℝ := |d₀ - cR| + ε / 2 with hm₁
  have hm₁0 : 0 < m₁ := by rw [hm₁]; positivity
  obtain ⟨δ', hδ'0, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd₀ (ε / 2) (by positivity)
  have hd : ∀ u : ℝ, 0 < u → u < δ' → |deriv F u - d₀| < ε / 2 := by
    intro u hu hu'
    have := hδ' (x := u) (mem_Ioi.mpr hu)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact hu')
    rwa [Real.dist_eq] at this
  obtain ⟨δu, hδu0, hδu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := a + 1)).uniformContinuousOn_of_continuous
      hcont.continuousOn) (ε / 2) (by positivity)
  have hdc : ContinuousAt (deriv F) a :=
    (hC2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt (Ioi_mem_nhds ha)
  obtain ⟨δa, hδa0, hδa⟩ := Metric.continuousAt_iff.mp hdc (ε / 2) (by positivity)
  -- the shift `s`
  set s : ℝ := min (min (ε / 2) (δ' / 2)) (min (δu / 2) (min (δa / 2) (1 / 2))) with hs
  have hs0 : 0 < s := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hsε : s ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hsδ' : s < δ' := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hsu : s < δu := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hsa : s < δa := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have hs1 : s ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- `G(t) = F t - F 0 - cR t`
  have hG0 : ∀ t : ℝ, t ≤ 0 → F t - F 0 - cR * t = 0 := fun t ht => by rw [hlin t ht]; ring
  have hG1 : ∀ t : ℝ, 0 ≤ t → t < δ' → |F t - F 0 - cR * t| ≤ t * m₁ := by
    intro t ht ht'
    have h := TestAux.F_mvt (cR := cR) hcont hdiff hd le_rfl ht ht'
    rw [sub_zero, ← hm₁] at h; exact h
  -- the cutoff width `δ₁`
  set K₁ : ℝ := (Lv.triplet.ν (Iic (-(s / 2)))).toReal with hK₁
  have hK₁0 : 0 ≤ K₁ := ENNReal.toReal_nonneg
  set δ₁ : ℝ := min (s / 8) (min (s * ε / (16 * (m₁ + 1))) (ε / (8 * (m₁ + 1) * (K₁ + 1))))
    with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ₁s : δ₁ ≤ s / 8 := min_le_left _ _
  have hδ₁m : 16 * (m₁ + 1) * δ₁ ≤ s * ε := by
    have h1 : δ₁ ≤ s * ε / (16 * (m₁ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδ₁K : 8 * (m₁ + 1) * (K₁ + 1) * δ₁ ≤ ε := by
    have h1 : δ₁ ≤ ε / (8 * (m₁ + 1) * (K₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδ₁K' : 2 * δ₁ * m₁ * K₁ ≤ ε / 4 := by
    linarith [mul_nonneg hδ₁0.le hK₁0, mul_nonneg hδ₁0.le hm₁0.le]
  -- the approximation accuracy `η`
  have hgc0 : 0 ≤ genConst Lv.triplet := by
    unfold genConst
    have := ENNReal.toReal_nonneg (a := ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂Lv.triplet.ν)
    have := abs_nonneg Lv.triplet.c
    have := sq_nonneg Lv.triplet.σ
    linarith
  set η : ℝ := min (ε / 4) (ε / (4 * (genConst Lv.triplet + q + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (div_pos hε (by linarith))
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηg : η * (genConst Lv.triplet + q) ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (genConst Lv.triplet + q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  -- the smoothed shifted function
  set β : ℝ := F 0 + cR * s with hβ
  set Hf : ℝ → ℝ := fun t => VFA.cut s δ₁ t * F (t + s) + (1 - VFA.cut s δ₁ t) * (cR * t + β)
    with hHf
  have hHleft : ∀ t : ℝ, t ≤ -s + δ₁ → Hf t = cR * t + β := by
    intro t ht; simp only [hHf, VFA.cut_zero hδ₁0 ht]; ring
  have hHright : ∀ t : ℝ, -s + 2 * δ₁ ≤ t → Hf t = F (t + s) := by
    intro t ht; simp only [hHf, VFA.cut_one hδ₁0 ht]; ring
  have hHc : ContDiff ℝ 2 Hf := by
    rw [contDiff_iff_contDiffAt]
    intro t0
    by_cases h : -s < t0
    · have hws : ContDiffAt ℝ 2 (fun t => F (t + s)) t0 :=
        (hC2.contDiffAt (Ioi_mem_nhds (by linarith : (0:ℝ) < t0 + s))).comp t0
          (contDiffAt_id.add contDiffAt_const)
      have hχc : ContDiffAt ℝ 2 (VFA.cut s δ₁) t0 := (VFA.cut_contDiff s δ₁).contDiffAt
      exact (hχc.mul hws).add ((contDiffAt_const.sub hχc).mul
        ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const))
    · push Not at h
      apply ((contDiff_const.mul contDiff_id).add contDiff_const :
        ContDiff ℝ 2 (fun t : ℝ => cR * t + β)).contDiffAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show t0 < -s + δ₁ by linarith)] with z hz
      exact hHleft z hz.le
  have hHd : Differentiable ℝ Hf := hHc.differentiable (by norm_num)
  have hHcont : Continuous Hf := hHc.continuous
  have hHeq : ∀ y : ℝ, -s + 2 * δ₁ < y → Hf =ᶠ[𝓝 y] fun t => F (t + s) := by
    intro y hy
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact hHright z (le_of_lt hz)
  have hdH : ∀ y : ℝ, -s + 2 * δ₁ < y → deriv Hf y = deriv F (y + s) := fun y hy =>
    (hHeq y hy).deriv_eq.trans (deriv_comp_add_const F s y)
  have hHw : ∀ t : ℝ, |Hf t - F (t + s)| ≤ 2 * δ₁ * m₁ := by
    intro t
    have hexp : Hf t - F (t + s) =
        -((1 - VFA.cut s δ₁ t) * (F (t + s) - F 0 - cR * (t + s))) := by
      simp only [hHf, hβ]; ring
    rw [hexp, abs_neg]
    have hc0 := VFA.cut_nonneg s δ₁ t
    have hc1 := VFA.cut_le_one s δ₁ t
    rcases le_total (t + s) 0 with h | h
    · rw [hG0 _ h, mul_zero, abs_zero]; positivity
    rcases le_total (-s + 2 * δ₁) t with h' | h'
    · rw [VFA.cut_one hδ₁0 h', sub_self, zero_mul, abs_zero]; positivity
    · rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - VFA.cut s δ₁ t)]
      have hb := hG1 (t + s) h (by linarith)
      have h3 : (t + s) * m₁ ≤ 2 * δ₁ * m₁ := mul_le_mul_of_nonneg_right (by linarith) hm₁0.le
      calc (1 - VFA.cut s δ₁ t) * |F (t + s) - F 0 - cR * (t + s)|
          ≤ 1 * |F (t + s) - F 0 - cR * (t + s)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ 2 * δ₁ * m₁ := by linarith
  -- the exponential-sum approximation
  obtain ⟨N, c, hc⟩ := approx_affine_core Hf hHc cR β (-s + δ₁) hHleft (a + 1) η hη0
  have hgc : ContDiff ℝ 2 (affExp cR β c) := TestAux.affExp_contDiff' cR β c
  have hgd : Differentiable ℝ (affExp cR β c) := hgc.differentiable (by norm_num)
  set D : ℝ → ℝ := affExp cR β c - Hf with hD
  have hDc : ContDiff ℝ 2 D := hgc.sub hHc
  have hDb : ∀ z : ℝ, z ≤ a + 1 →
      |D z| ≤ η ∧ |deriv D z| ≤ η ∧ |iteratedDeriv 2 D z| ≤ η := by
    intro z hz
    obtain ⟨b1, b2, b3⟩ := hc z hz
    refine ⟨?_, ?_, ?_⟩
    · simp only [hD, Pi.sub_apply]; rw [abs_sub_comm]; exact b1
    · have hd' : deriv D z = deriv (affExp cR β c) z - deriv Hf z := deriv_sub (hgd z) (hHd z)
      rw [hd', abs_sub_comm]; exact b2
    · have hd' : iteratedDeriv 2 D z = iteratedDeriv 2 (affExp cR β c) z - iteratedDeriv 2 Hf z :=
        iteratedDeriv_sub hgc.contDiffAt hHc.contDiffAt
      rw [hd', abs_sub_comm]; exact b3
  refine ⟨β, s / 4, N, c, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · -- generator bound
    intro y hy1 hy2
    have hyF : -s + 2 * δ₁ < y := by linarith
    have hyM : y ≤ a + 1 := by linarith
    have hys : 0 < y + s := by linarith
    obtain ⟨_, hgeq⟩ := generator_affExp Lv hL q cR β c y
    obtain ⟨hDi, hDgen⟩ := generator_close Lv.triplet D hDc (a + 1) η hDb y hyM
    obtain ⟨hwi, hgw⟩ := hgen (y + s) hys
    have hFy : Hf y = F (y + s) := hHright y hyF.le
    have hdFy : deriv Hf y = deriv F (y + s) := hdH y hyF
    have h2Fy : iteratedDeriv 2 Hf y = iteratedDeriv 2 F (y + s) := by
      rw [(hHeq y hyF).iteratedDeriv_eq 2, iteratedDeriv_comp_add_const]
    set e : ℝ → ℝ := fun z => Hf (y + z) - F (y + z + s) with he
    have hecont : Continuous e :=
      (hHcont.comp (continuous_const_add y)).sub
        (hcont.comp ((continuous_const_add y).add continuous_const))
    have hebd : ∀ z : ℝ, ‖e z‖ ≤ (Iic (-(s / 2))).indicator (fun _ => 2 * δ₁ * m₁) z := by
      intro z
      rw [Real.norm_eq_abs]
      by_cases hz : z ≤ -(s / 2)
      · rw [indicator_of_mem (show z ∈ Iic (-(s / 2)) from hz)]; exact hHw (y + z)
      · rw [indicator_of_notMem (show z ∉ Iic (-(s / 2)) from fun h => hz h)]
        push Not at hz
        have h' : Hf (y + z) = F (y + z + s) := hHright (y + z) (by linarith)
        show |Hf (y + z) - F (y + z + s)| ≤ 0
        rw [h', sub_self, abs_zero]
    have hindI : Integrable ((Iic (-(s / 2))).indicator (fun _ => 2 * δ₁ * m₁)) Lv.triplet.ν :=
      (integrableOn_const (C := 2 * δ₁ * m₁) (VFA.nu_Iic_lt_top Lv.triplet (half_pos hs0)).ne
        enorm_ne_top).integrable_indicator
        measurableSet_Iic
    have hei : Integrable e Lv.triplet.ν :=
      Integrable.mono' hindI hecont.aestronglyMeasurable (ae_of_all _ hebd)
    have heint : |∫ z, e z ∂Lv.triplet.ν| ≤ 2 * δ₁ * m₁ * K₁ := by
      have h1 := norm_integral_le_of_norm_le hindI (ae_of_all _ hebd)
      rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, Real.norm_eq_abs,
        show Lv.triplet.ν.real (Iic (-(s / 2))) = K₁ from rfl] at h1
      linarith
    have hIF : (fun z => Hf (y + z) - Hf y - (if |z| < 1 then deriv Hf y * z else 0)) =
        fun z => (F (y + s + z) - F (y + s) - (if |z| < 1 then deriv F (y + s) * z else 0)) +
          e z := by
      funext z; rw [hFy, hdFy]; simp only [he]
      have : y + s + z = y + z + s := by ring
      rw [this]; ring
    have hFi : Integrable (fun z => Hf (y + z) - Hf y - (if |z| < 1 then deriv Hf y * z else 0))
        Lv.triplet.ν := by
      rw [hIF]; exact hwi.add hei
    have hgenF : generator Lv.triplet Hf y =
        generator Lv.triplet F (y + s) + ∫ z, e z ∂Lv.triplet.ν := by
      rw [generator, generator, hIF, integral_add hwi hei, h2Fy, hdFy]; ring
    have hadd := VFA.gen_add Lv.triplet Hf D hHc hDc y hFi hDi
    have hFD : Hf + D = affExp cR β c := by
      funext t; simp only [hD, Pi.add_apply, Pi.sub_apply]; ring
    rw [hFD] at hadd
    have hqv : q * affExp cR β c y = q * F (y + s) + q * D y := by
      rw [← hFy]; simp only [hD, Pi.sub_apply]; ring
    obtain ⟨d1, d2⟩ := abs_le.mp (hDb y hyM).1
    obtain ⟨g1, g2⟩ := abs_le.mp hDgen
    obtain ⟨e1, e2⟩ := abs_le.mp heint
    have hqD1 : q * (-η) ≤ q * D y := mul_le_mul_of_nonneg_left d1 hq.le
    have hqD2 : q * D y ≤ q * η := mul_le_mul_of_nonneg_left d2 hq.le
    have hηg' : η * genConst Lv.triplet + q * η ≤ ε / 4 := by
      linarith [hηg, show η * (genConst Lv.triplet + q) = η * genConst Lv.triplet + q * η by ring]
    rw [← hgeq, abs_le]
    constructor <;> linarith
  · -- values on `[0, a]`
    intro y hy
    obtain ⟨hy0, hya⟩ := hy
    have h1 := (hc y (by linarith)).1
    rw [hHright y (by linarith), abs_sub_comm] at h1
    have h2 := hδu (y + s) ⟨by linarith, by linarith⟩ y ⟨hy0, by linarith⟩
      (by rw [Real.dist_eq, show y + s - y = s by ring, abs_of_pos hs0]; exact hsu)
    rw [Real.dist_eq] at h2
    calc |affExp cR β c y - F y| = |(affExp cR β c y - F (y + s)) + (F (y + s) - F y)| := by
          congr 1; ring
      _ ≤ |affExp cR β c y - F (y + s)| + |F (y + s) - F y| := abs_add_le _ _
      _ ≤ ε := by linarith
  · -- slope at `a`
    have h1 := (hc a (by linarith)).2.1
    rw [hdH a (by linarith), abs_sub_comm] at h1
    have h2 := hδa (x := a + s)
      (by rw [Real.dist_eq, show a + s - a = s by ring, abs_of_pos hs0]; exact hsa)
    rw [Real.dist_eq] at h2
    calc |deriv (affExp cR β c) a - deriv F a|
        = |(deriv (affExp cR β c) a - deriv F (a + s)) + (deriv F (a + s) - deriv F a)| := by
          congr 1; ring
      _ ≤ |deriv (affExp cR β c) a - deriv F (a + s)| + |deriv F (a + s) - deriv F a| :=
          abs_add_le _ _
      _ ≤ ε := by linarith
  · -- jump ratio
    intro z hz
    unfold jumpRatio
    rw [if_neg hz.ne']
    have hY : |D 0 - D (-z)| ≤ η * z := by
      have h := (convex_Iic (a + 1)).norm_image_sub_le_of_norm_deriv_le
        (f := D) (C := η) (fun x _ => hDc.differentiable (by norm_num) x)
        (fun x hx => by rw [Real.norm_eq_abs]; exact (hDb x hx).2.1)
        (show -z ∈ Iic (a + 1) by rw [mem_Iic]; linarith)
        (show (0:ℝ) ∈ Iic (a + 1) by rw [mem_Iic]; linarith)
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, show (0:ℝ) - -z = z by ring, abs_of_pos hz] at h
    have hH0 : Hf 0 = F s := by rw [hHright 0 (by linarith), zero_add]
    have hHz : Hf (-z) = VFA.cut s δ₁ (-z) * F (s - z) + (1 - VFA.cut s δ₁ (-z)) * (cR * (-z) + β) := by
      simp only [hHf]; rw [show -z + s = s - z by ring]
    have hX : Hf 0 - Hf (-z) - cR * z = (F s - F 0 - cR * s) -
        VFA.cut s δ₁ (-z) * (F (s - z) - F 0 - cR * (s - z)) := by
      rw [hH0, hHz, hβ]; ring
    have hgg : affExp cR β c 0 - affExp cR β c (-z) =
        (Hf 0 - Hf (-z)) + (D 0 - D (-z)) := by
      simp only [hD, Pi.sub_apply]; ring
    have hηz : η * z ≤ ε / 4 * z := mul_le_mul_of_nonneg_right hηε hz.le
    have key : |(Hf 0 - Hf (-z) - cR * z) + (D 0 - D (-z))| ≤
        z * (ε + (|d₀ - cR| + ε) * min 1 (ε / z)) := by
      rcases le_or_gt z s with hzs | hzs
      · have hmin : min 1 (ε / z) = 1 := min_eq_left (by rw [le_div_iff₀ hz]; linarith)
        rw [hmin, mul_one]
        have hA := TestAux.F_mvt (cR := cR) hcont hdiff hd (t := s - z) (s := s) (by linarith)
          (by linarith) hsδ'
        rw [show s - (s - z) = z by ring, ← hm₁] at hA
        have hB : |(1 - VFA.cut s δ₁ (-z)) * (F (s - z) - F 0 - cR * (s - z))| ≤ z * (ε / 4) := by
          rcases le_total z (s - 2 * δ₁) with h' | h'
          · rw [VFA.cut_one hδ₁0 (by linarith), sub_self, zero_mul, abs_zero]; positivity
          · have hb := hG1 (s - z) (by linarith) (by linarith)
            have hc0 := VFA.cut_nonneg s δ₁ (-z)
            have hc1 := VFA.cut_le_one s δ₁ (-z)
            rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - VFA.cut s δ₁ (-z))]
            have h3 : (s - z) * m₁ ≤ 2 * δ₁ * m₁ :=
              mul_le_mul_of_nonneg_right (by linarith) hm₁0.le
            have h4 : 2 * δ₁ * m₁ ≤ z * (ε / 4) := by
              have := mul_le_mul_of_nonneg_right h' hε.le
              have := mul_le_mul_of_nonneg_right hδ₁s hε.le
              have := mul_pos hs0 hε
              linarith
            calc (1 - VFA.cut s δ₁ (-z)) * |F (s - z) - F 0 - cR * (s - z)|
                ≤ 1 * |F (s - z) - F 0 - cR * (s - z)| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ ≤ z * (ε / 4) := by linarith
        have hXe : Hf 0 - Hf (-z) - cR * z = (F s - F (s - z) - cR * z) +
            (1 - VFA.cut s δ₁ (-z)) * (F (s - z) - F 0 - cR * (s - z)) := by rw [hX]; ring
        rw [hXe]
        have t1 := abs_add_le (F s - F (s - z) - cR * z)
          ((1 - VFA.cut s δ₁ (-z)) * (F (s - z) - F 0 - cR * (s - z)))
        have t2 := abs_add_le (F s - F (s - z) - cR * z +
          (1 - VFA.cut s δ₁ (-z)) * (F (s - z) - F 0 - cR * (s - z))) (D 0 - D (-z))
        have hzm : z * m₁ = z * (|d₀ - cR| + ε / 2) := by rw [hm₁]
        have hfin : z * m₁ + z * (ε / 4) + η * z ≤ z * (ε + (|d₀ - cR| + ε)) := by
          rw [hzm]; linarith [mul_pos hz hε]
        exact t2.trans (by linarith)
      · have hGz : F (s - z) - F 0 - cR * (s - z) = 0 := hG0 _ (by linarith)
        rw [hX, hGz, mul_zero, sub_zero]
        have hb := hG1 s hs0.le hsδ'
        have hmin : s ≤ z * min 1 (ε / z) := by
          rw [mul_min_of_nonneg _ _ hz.le, mul_one, mul_div_cancel₀ _ hz.ne']
          exact le_min hzs.le (by linarith)
        have h5 : s * m₁ ≤ z * min 1 (ε / z) * (|d₀ - cR| + ε) := by
          have hm : m₁ ≤ |d₀ - cR| + ε := by rw [hm₁]; linarith
          calc s * m₁ ≤ s * (|d₀ - cR| + ε) := mul_le_mul_of_nonneg_left hm hs0.le
            _ ≤ _ := mul_le_mul_of_nonneg_right hmin (by positivity)
        have t1 := abs_add_le (F s - F 0 - cR * s) (D 0 - D (-z))
        have hfin : s * m₁ + η * z ≤ z * (ε + (|d₀ - cR| + ε) * min 1 (ε / z)) := by
          have h6 : z * (ε + (|d₀ - cR| + ε) * min 1 (ε / z)) =
              z * ε + z * min 1 (ε / z) * (|d₀ - cR| + ε) := by ring
          rw [h6]
          have h7 : η * z ≤ z * ε := by linarith [mul_pos hz hε]
          linarith
        exact t1.trans (by linarith)
    have e : (Hf 0 - Hf (-z) + (D 0 - D (-z))) / z - cR =
        ((Hf 0 - Hf (-z) - cR * z) + (D 0 - D (-z))) / z := by
      field_simp; ring
    rw [hgg, e, abs_div, abs_of_pos hz, div_le_iff₀ hz]
    linarith [key, mul_comm z (ε + (|d₀ - cR| + ε) * min 1 (ε / z))]
  · -- slope at `0`
    have h1 := (hc 0 (by linarith)).2.1
    rw [hdH 0 (by linarith), zero_add, abs_sub_comm] at h1
    have h2 := hd s hs0 hsδ'
    have t1 := abs_add_le (deriv (affExp cR β c) 0 - deriv F s) (deriv F s - d₀)
    have t2 := abs_add_le (deriv (affExp cR β c) 0 - deriv F s + (deriv F s - d₀)) (d₀ - cR)
    calc |deriv (affExp cR β c) 0 - cR|
        = |(deriv (affExp cR β c) 0 - deriv F s + (deriv F s - d₀)) + (d₀ - cR)| := by
          congr 1; ring
      _ ≤ |d₀ - cR| + 2 * ε := by linarith

end AvramDividend.BailOut.T1



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

open AvramDividend.BailOut AvramDividend.BailOut.VF AvramDividend.BailOut.T1 in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) (cR d₀ : ℝ)
    (hlin : ∀ y : ℝ, y ≤ 0 → F y = F 0 + cR * y) (hcont : Continuous F)
    (hC2 : ContDiffOn ℝ 2 F (Ioi 0)) (hd₀ : Tendsto (deriv F) (𝓝[>] 0) (𝓝 d₀))
    (hgen : ∀ y : ℝ, 0 < y →
      Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0))
        Lv.triplet.ν ∧
      generator Lv.triplet F y - q * F y = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (β r : ℝ) (N : ℕ) (c : Fin (N + 1) → ℝ), 0 < r ∧
      (∀ y : ℝ, -r ≤ y → y ≤ a + r →
        |expSumL Lv.triplet q c y + cR * Lv.psiDerivZero - q * (cR * y + β)| ≤ ε) ∧
      (∀ y ∈ Icc 0 a, |affExp cR β c y - F y| ≤ ε) ∧
      |deriv (affExp cR β c) a - deriv F a| ≤ ε ∧
      (∀ z : ℝ, 0 < z →
        |jumpRatio (affExp cR β c) z - cR| ≤ ε + (|d₀ - cR| + ε) * min 1 (ε / z)) ∧
      |deriv (affExp cR β c) 0 - cR| ≤ |d₀ - cR| + 2 * ε := by
  apply AvramDividend.BailOut.T1.test_function_core <;> assumption

