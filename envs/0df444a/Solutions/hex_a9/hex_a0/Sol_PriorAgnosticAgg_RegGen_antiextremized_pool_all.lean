-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_antiextremized_pool_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:35:28.468721+00:00
-- url     : https://prove2.me/submissions/a2fb4c7e-81e0-4db6-8d2b-ffcfaf7d0d01

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_1e.hex_d7.Thm_PriorAgnosticAgg_RegGen_average_profile_convex

universe u

namespace PriorAgnosticAgg

namespace ExtSmall

/-- The extremized linear pool `t_k(A) = A^k / (A^k + (1-A)^k)`. -/
noncomputable def T (k A : ℝ) : ℝ := A ^ k / (A ^ k + (1 - A) ^ k)

lemma den_pos {k A : ℝ} (hk : 0 ≤ k) (hA : A ∈ Set.Icc (0:ℝ) 1) : 0 < A ^ k + (1 - A) ^ k := by
  rcases eq_or_lt_of_le hk with h0 | hk
  · rw [← h0, Real.rpow_zero, Real.rpow_zero]; norm_num
  rcases eq_or_lt_of_le hA.1 with h | h
  · rw [← h, Real.zero_rpow hk.ne', sub_zero, Real.one_rpow]; norm_num
  · have := Real.rpow_pos_of_pos h k
    have := Real.rpow_nonneg (by linarith [hA.2] : (0:ℝ) ≤ 1 - A) k
    linarith

lemma T_mem {k A : ℝ} (hk : 0 ≤ k) (hA : A ∈ Set.Icc (0:ℝ) 1) : T k A ∈ Set.Icc (0:ℝ) 1 := by
  have hd := den_pos hk hA
  have h1 := Real.rpow_nonneg hA.1 k
  have h2 := Real.rpow_nonneg (by linarith [hA.2] : (0:ℝ) ≤ 1 - A) k
  unfold T
  exact ⟨div_nonneg h1 hd.le, (div_le_one hd).2 (by linarith)⟩

lemma T_compl {k A : ℝ} (hk : 0 ≤ k) (hA : A ∈ Set.Icc (0:ℝ) 1) : T k (1 - A) = 1 - T k A := by
  have hd := den_pos hk hA
  unfold T
  rw [show 1 - (1 - A) = A by ring, eq_sub_iff_add_eq, add_comm ((1 - A) ^ k) (A ^ k), ← add_div,
    add_comm ((1 - A) ^ k) (A ^ k), div_self hd.ne']

/-- Upper half of the band: for `x ≥ 1/2`, `1/2 ≤ t_k(x) ≤ x` when `0 ≤ k ≤ 1`. -/
lemma band_hi {k x : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) :
    1 / 2 ≤ T k x ∧ T k x ≤ x := by
  have hA : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, hx2⟩
  have hd := den_pos k0 hA
  have h1x : (0:ℝ) ≤ 1 - x := by linarith
  have hu := Real.rpow_le_rpow h1x (by linarith : 1 - x ≤ x) k0
  have hv := Real.rpow_le_rpow h1x (by linarith : 1 - x ≤ x) (by linarith : (0:ℝ) ≤ 1 - k)
  have ex : x = x ^ k * x ^ (1 - k) := by
    rw [← Real.rpow_add (by linarith : (0:ℝ) < x)]; simp
  have e1 : 1 - x = (1 - x) ^ k * (1 - x) ^ (1 - k) := by
    rw [← Real.rpow_add' h1x (by norm_num : k + (1 - k) ≠ 0)]; simp
  have hxk := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) k
  have h1k := Real.rpow_nonneg h1x k
  unfold T
  constructor
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_le_iff₀ hd]
    -- x^k ≤ x (x^k + (1-x)^k)  ⟺  x^k (1-x) ≤ x (1-x)^k
    have key : x ^ k * (1 - x) ≤ x * (1 - x) ^ k := by
      calc x ^ k * (1 - x) = x ^ k * (1 - x) ^ k * (1 - x) ^ (1 - k) := by rw [mul_assoc, ← e1]
        _ ≤ x ^ k * (1 - x) ^ k * x ^ (1 - k) :=
          mul_le_mul_of_nonneg_left hv (mul_nonneg hxk h1k)
        _ = x * (1 - x) ^ k := by
          rw [show x ^ k * (1 - x) ^ k * x ^ (1 - k) = (x ^ k * x ^ (1 - k)) * (1 - x) ^ k by ring,
            ← ex]
    nlinarith

lemma band {k x : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (T k x - x) ^ 2 ≤ (x - 1 / 2) ^ 2 := by
  rcases le_total (1 / 2) x with h | h
  · obtain ⟨a, b⟩ := band_hi k0 k1 h hx.2
    nlinarith
  · have hx' : 1 - x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨a, b⟩ := band_hi k0 k1 (by linarith : 1 / 2 ≤ 1 - x) (by linarith [hx.1])
    rw [T_compl k0 hx] at a b
    nlinarith

lemma hasDerivAt_T {k x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k0 : 0 ≤ k) :
    HasDerivAt (T k) (k * T k x * (1 - T k x) / (x * (1 - x))) x := by
  have hA : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hd := den_pos k0 hA
  have h1x : (0:ℝ) < 1 - x := by linarith
  have hu : HasDerivAt (fun y : ℝ => y ^ k) (k * x ^ (k - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hw0 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hw : HasDerivAt (fun y : ℝ => (1 - y) ^ k) ((-1) * k * (1 - x) ^ (k - 1)) x :=
    hw0.rpow_const (Or.inl h1x.ne')
  have hq : HasDerivAt (T k) ((k * x ^ (k - 1) * (x ^ k + (1 - x) ^ k)
      - x ^ k * (k * x ^ (k - 1) + (-1) * k * (1 - x) ^ (k - 1))) / (x ^ k + (1 - x) ^ k) ^ 2) x :=
    hu.div (hu.add hw) hd.ne'
  convert hq using 1
  rw [Real.rpow_sub_one hx0.ne', Real.rpow_sub_one h1x.ne']
  unfold T
  have hxk := Real.rpow_nonneg hx0.le k
  generalize hU : x ^ k = U at hd ⊢
  generalize hW : (1 - x) ^ k = W at hd ⊢
  have hx0' := hx0.ne'; have h1x' := h1x.ne'
  field_simp
  ring

/-- `x ↦ x t_k(x)` is convex on `[0,1]` for `0 ≤ k ≤ 1`. -/
lemma convex_xT {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => x * T k x) := by
  have hint : interior (Set.Icc (0:ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun x => T k x + k * T k x * (1 - T k x) / (1 - x))
    (f'' := fun x => k * T k x * (1 - T k x) * (1 + k * (1 - 2 * T k x)) / (x * (1 - x) ^ 2))
    ?_ ?_ ?_ ?_
  · apply ContinuousOn.mul continuousOn_id
    unfold T
    apply ContinuousOn.div
    · exact (Real.continuous_rpow_const k0).continuousOn
    · exact ((Real.continuous_rpow_const k0).add
        ((Real.continuous_rpow_const k0).comp (continuous_const.sub continuous_id))).continuousOn
    · intro x hx; exact (den_pos k0 hx).ne'
  · intro x hx
    rw [hint] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hT := hasDerivAt_T hx0 hx1 k0
    have h : HasDerivAt (fun y => y * T k y) _ x := (hasDerivAt_id' x).mul hT
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have hx0' := hx0.ne'; have h1x' : 1 - x ≠ 0 := by linarith
    generalize T k x = t
    field_simp
  · intro x hx
    rw [hint] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hT := hasDerivAt_T hx0 hx1 k0
    have hw0 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h1x : (1 - x) ≠ 0 := by linarith
    have h : HasDerivAt (fun y => T k y + k * T k y * (1 - T k y) / (1 - y)) _ x :=
      hT.add (((hT.const_mul k).mul (hT.const_sub 1)).div hw0 h1x)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have hx0' := hx0.ne'
    simp only [Pi.mul_apply]
    generalize T k x = t
    field_simp
    ring
  · intro x hx
    rw [hint] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hm := T_mem k0 (⟨hx0.le, hx1.le⟩ : x ∈ Set.Icc (0:ℝ) 1)
    obtain ⟨t0, t1⟩ := hm
    have h1 : 0 ≤ 1 + k * (1 - 2 * T k x) := by nlinarith
    have h2 : 0 ≤ k * T k x * (1 - T k x) := mul_nonneg (mul_nonneg k0 t0) (by linarith)
    have h3 : 0 < x * (1 - x) ^ 2 := mul_pos hx0 (by nlinarith)
    exact div_nonneg (mul_nonneg h2 h1) h3.le

lemma convex_compl {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * (1 - T k x)) := by
  have hc := convex_xT k0 k1
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 1 - x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hxy : a • x + b • y ∈ Set.Icc (0:ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  have h := hc.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h hxy ⊢
  have e : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    rw [show a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) by ring, hab]
  rw [e, T_compl k0 hxy, T_compl k0 hx, T_compl k0 hy] at h
  exact h

end ExtSmall

/-- **Shrunk pools are minimax.** For every `0 ≤ k ≤ 1`, the aggregator
`A^k / (A^k + (1-A)^k)` with `A = (x₁+x₂)/2` is general-minimax. -/
theorem RegGen_antiextremized_pool_all_aux :
    ∀ k : ℝ, 0 ≤ k → k ≤ 1 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) := by
  intro k k0 k1
  have h := RegGen_average_profile_convex.{u} (ExtSmall.T k) (by unfold ExtSmall.T; fun_prop)
    (fun x hx => ExtSmall.T_mem k0 hx) (fun x hx => ExtSmall.band k0 k1 hx)
    (ExtSmall.convex_xT k0 k1) (ExtSmall.convex_compl k0 k1)
  exact h

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ k : ℝ, 0 ≤ k → k ≤ 1 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) :=
  RegGen_antiextremized_pool_all_aux.{u}
