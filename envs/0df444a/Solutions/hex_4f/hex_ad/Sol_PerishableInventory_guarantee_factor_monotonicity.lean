-- Prove2me | solution 1 for PerishableInventory.guarantee_factor_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:52.537778+00:00
-- url     : https://prove2.me/submissions/11d589c5-0502-4346-bc4f-f7211a624db0

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Prove2Me item `PerishableInventory.guarantee_factor_monotonicity`.
`ψ(x) = e (1 - x) x^(x/(1-x)) = exp (rb_f x)` on `(0,1)`, and `rb_f` has derivative
`log x / (1 - x)^2 < 0`, so `ψ` is strictly decreasing there. Since `(L - m + 1)/L` increases
in `L` and stays at most one, the roots `x_L` decrease and stay at least `x⋆`, and they tend to
`x⋆` because `ψ(b) < 1` for every `b > x⋆`. The last two claims are elementary. -/

noncomputable def rb_f (x : ℝ) : ℝ := 1 + Real.log (1 - x) + x / (1 - x) * Real.log x

lemma rb_hasDerivAt (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt rb_f (Real.log x / (1 - x) ^ 2) x := by
  have hx0 : x ≠ 0 := h0.ne'
  have hx1 : (1 - x) ≠ 0 := by
    have : 0 < 1 - x := by linarith
    exact this.ne'
  have d1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id' (x := x)).const_sub 1
  have d2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x := d1.log hx1
  have d3 : HasDerivAt (fun y : ℝ => y / (1 - y)) ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
    (hasDerivAt_id' (x := x)).div d1 hx1
  have d4 : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0
  have h := (d2.const_add 1).fun_add (d3.fun_mul d4)
  have hv : -1 / (1 - x) + ((1 * (1 - x) - x * -1) / (1 - x) ^ 2 * Real.log x + x / (1 - x) * x⁻¹)
      = Real.log x / (1 - x) ^ 2 := by
    field_simp
    ring
  rw [hv] at h
  exact h

lemma rb_strictAntiOn : StrictAntiOn rb_f (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro x hx
    exact (rb_hasDerivAt x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(rb_hasDerivAt x hx.1 hx.2).deriv]
    apply div_neg_of_neg_of_pos (Real.log_neg hx.1 hx.2)
    have : 0 < 1 - x := by linarith [hx.2]
    positivity

lemma rb_psi_eq (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = Real.exp (rb_f x) := by
  have h1' : 0 < 1 - x := by linarith
  rw [Real.rpow_def_of_pos h0, rb_f, Real.exp_add, Real.exp_add, Real.exp_log h1',
    mul_comm (Real.log x)]

/-- `ψ` is strictly decreasing on `(0,1)`. -/
lemma rb_psi_lt (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Real.exp 1 * (1 - b) * b ^ (b / (1 - b)) < Real.exp 1 * (1 - a) * a ^ (a / (1 - a)) := by
  rw [rb_psi_eq a ha (by linarith), rb_psi_eq b (by linarith) hb, Real.exp_lt_exp]
  exact rb_strictAntiOn ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab

/-- Comparison of roots: a smaller value of `ψ` means a larger argument. -/
lemma rb_root_le (a b : ℝ) (ha0 : 0 < a) (_ha1 : a < 1) (_hb0 : 0 < b) (hb1 : b < 1)
    (hψ : Real.exp 1 * (1 - a) * a ^ (a / (1 - a)) ≤ Real.exp 1 * (1 - b) * b ^ (b / (1 - b))) :
    b ≤ a := by
  by_contra hcon
  push Not at hcon
  have := rb_psi_lt a b ha0 hcon hb1
  linarith

lemma rb_ratio (m L : ℕ) (hmL : m ≤ L) (hm : 1 ≤ m) :
    ((L - m + 1 : ℕ) : ℝ) / L = 1 - ((m : ℝ) - 1) / L := by
  have hL : (0 : ℝ) < L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hm.trans hmL
    linarith
  rw [Nat.cast_add, Nat.cast_sub hmL, Nat.cast_one]
  field_simp
  ring

lemma rb_ratio_le_one (m L : ℕ) (hmL : m ≤ L) (hm : 1 ≤ m) :
    ((L - m + 1 : ℕ) : ℝ) / L ≤ 1 := by
  rw [rb_ratio m L hmL hm]
  have hL : (0 : ℝ) < L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hm.trans hmL
    linarith
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := div_nonneg hm1 hL.le
  linarith

lemma rb_ratio_mono (m L L' : ℕ) (hm : 1 ≤ m) (hmL : m ≤ L) (hLL : L ≤ L') :
    ((L - m + 1 : ℕ) : ℝ) / L ≤ ((L' - m + 1 : ℕ) : ℝ) / L' := by
  rw [rb_ratio m L hmL hm, rb_ratio m L' (hmL.trans hLL) hm]
  have hL : (0 : ℝ) < L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hm.trans hmL
    linarith
  have hLL' : (L : ℝ) ≤ L' := by exact_mod_cast hLL
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := div_le_div_of_nonneg_left hm1 hL hLL'
  linarith

/-- For `m ≥ 2` the ratio `(L - m + 1)/L` is strictly increasing in `L`. -/
lemma e6x_ratio_strict (m L L' : ℕ) (hm : 2 ≤ m) (hmL : m ≤ L) (hLL : L < L') :
    ((L - m + 1 : ℕ) : ℝ) / L < ((L' - m + 1 : ℕ) : ℝ) / L' := by
  have hm1' : 1 ≤ m := le_trans (by norm_num) hm
  rw [rb_ratio m L hmL hm1', rb_ratio m L' (hmL.trans hLL.le) hm1']
  have hL : (0 : ℝ) < L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hm1'.trans hmL
    linarith
  have hLL' : (L : ℝ) < L' := by exact_mod_cast hLL
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := div_lt_div_of_pos_left hm1 hL hLL'
  linarith

lemma rb_ratio_tendsto (m : ℕ) :
    Tendsto (fun L : ℕ => 1 - ((m : ℝ) - 1) / L) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((m : ℝ) - 1)).const_sub 1
  simpa using h

theorem solution (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ)
    (hx : ∀ L, m ≤ L → 0 < x L ∧ x L < 1 ∧
      Real.exp 1 * (1 - x L) * x L ^ (x L / (1 - x L)) = ((L - m + 1 : ℕ) : ℝ) / L)
    (xs : ℝ) (hxs0 : 0 < xs) (hxs1 : xs < 1)
    (hψ : Real.exp 1 * (1 - xs) * xs ^ (xs / (1 - xs)) = 1) :
    (∀ L L', m ≤ L → L ≤ L' → 1 / (1 - x L') ≤ 1 / (1 - x L)) ∧
    (2 ≤ m → ∀ L L', m ≤ L → L < L' → 1 / (1 - x L') < 1 / (1 - x L)) ∧
    Tendsto (fun L => 1 / (1 - x L)) atTop (𝓝 (1 / (1 - xs))) ∧
    StrictMonoOn (fun a : ℝ => (1 + a) / (1 + (1 - xs) * a)) (Set.Ici 0) ∧
    Tendsto (fun a : ℝ => (1 + a) / (1 + (1 - xs) * a)) atTop (𝓝 (1 / (1 - xs))) := by
  -- the roots decrease in `L`
  have hdec : ∀ L L', m ≤ L → L ≤ L' → x L' ≤ x L := by
    intro L L' hL hLL
    obtain ⟨a0, a1, aψ⟩ := hx L hL
    obtain ⟨b0, b1, bψ⟩ := hx L' (hL.trans hLL)
    refine rb_root_le (x L) (x L') a0 a1 b0 b1 ?_
    rw [aψ, bψ]
    exact rb_ratio_mono m L L' hm hL hLL
  -- the roots stay at least `x⋆`
  have hge : ∀ L, m ≤ L → xs ≤ x L := by
    intro L hL
    obtain ⟨a0, a1, aψ⟩ := hx L hL
    refine rb_root_le (x L) xs a0 a1 hxs0 hxs1 ?_
    rw [aψ, hψ]
    exact rb_ratio_le_one m L hL hm
  -- the roots tend to `x⋆`
  have hlim : Tendsto x atTop (𝓝 xs) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_ge_atTop m] with L hL
      exact lt_of_lt_of_le ha (hge L hL)
    · set b' := min b ((xs + 1) / 2) with hb'
      have hb'1 : xs < b' := lt_min hb (by linarith)
      have hb'2 : b' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hψb : Real.exp 1 * (1 - b') * b' ^ (b' / (1 - b')) < 1 := by
        have := rb_psi_lt xs b' hxs0 hb'1 hb'2
        linarith
      have hev := (rb_ratio_tendsto m).eventually
        (lt_mem_nhds (a := Real.exp 1 * (1 - b') * b' ^ (b' / (1 - b'))) hψb)
      filter_upwards [hev, eventually_ge_atTop m] with L hL1 hL2
      obtain ⟨a0, a1, aψ⟩ := hx L hL2
      have hlt : x L < b' := by
        by_contra hcon
        push Not at hcon
        have hle : Real.exp 1 * (1 - x L) * x L ^ (x L / (1 - x L)) ≤
            Real.exp 1 * (1 - b') * b' ^ (b' / (1 - b')) := by
          rcases hcon.lt_or_eq with h | h
          · exact (rb_psi_lt b' (x L) (by linarith) h a1).le
          · rw [h]
        rw [aψ, rb_ratio m L hL2 hm] at hle
        linarith
      exact lt_of_lt_of_le hlt (min_le_left _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L L' hL hLL
    have h1 := hdec L L' hL hLL
    obtain ⟨a0, a1, -⟩ := hx L hL
    have hpos : 0 < 1 - x L := by linarith
    exact one_div_le_one_div_of_le hpos (by linarith)
  · -- strict decrease for `m ≥ 2`
    intro hm2 L L' hL hLL
    obtain ⟨a0, a1, aψ⟩ := hx L hL
    obtain ⟨b0, b1, bψ⟩ := hx L' (hL.trans hLL.le)
    have hsdec : x L' < x L := by
      by_contra hcon
      push Not at hcon
      have hle : Real.exp 1 * (1 - x L') * x L' ^ (x L' / (1 - x L')) ≤
          Real.exp 1 * (1 - x L) * x L ^ (x L / (1 - x L)) := by
        rcases hcon.lt_or_eq with h | h
        · exact (rb_psi_lt (x L) (x L') a0 h b1).le
        · rw [h]
      rw [aψ, bψ] at hle
      have := e6x_ratio_strict m L L' hm2 hL hLL
      linarith
    have hpos : 0 < 1 - x L := by linarith
    exact one_div_lt_one_div_of_lt hpos (by linarith)
  · have hne : (1 : ℝ) - xs ≠ 0 := by
      have : 0 < 1 - xs := by linarith
      exact this.ne'
    have h1 := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      hlim).inv₀ hne
    simpa [one_div] using h1
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    have hc : 0 < 1 - xs := by linarith
    have hda : 0 < 1 + (1 - xs) * a := by nlinarith
    have hdb : 0 < 1 + (1 - xs) * b := by nlinarith
    simp only
    rw [div_lt_div_iff₀ hda hdb]
    nlinarith
  · have hc : 0 < 1 - xs := by linarith
    have hlim2 : Tendsto (fun a : ℝ => (a⁻¹ + 1) / (a⁻¹ + (1 - xs))) atTop
        (𝓝 ((0 + 1) / (0 + (1 - xs)))) :=
      (tendsto_inv_atTop_zero.add tendsto_const_nhds).div
        (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by simp; linarith)
    rw [zero_add, zero_add] at hlim2
    refine hlim2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    field_simp
