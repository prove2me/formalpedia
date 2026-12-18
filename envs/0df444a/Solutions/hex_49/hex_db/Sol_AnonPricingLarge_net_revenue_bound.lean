-- Prove2me | solution 1 for AnonPricingLarge.net_revenue_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:18.810989+00:00
-- url     : https://prove2.me/submissions/3ef23a97-805e-4dfb-ad2c-b223f0c330a5

import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
open AnonPricingLarge MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section

private lemma allocation_mono (X P : ℝ → ℝ)
    (hic : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r-P r ≤ t*X t-P t) :
    MonotoneOn X (Ici 0) := by
  intro x hx y hy hxy
  obtain rfl | h := hxy.eq_or_lt
  · rfl
  have h₁ := hic x y hx hy
  have h₂ := hic y x hy hx
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]

private def coeff (X : ℝ → ℝ) (a h : ℝ) (j : ℕ) :=
  max 0 (((j:ℝ)+1)*h-a) * (X (((j:ℝ)+1)*h)-X ((j:ℝ)*h))

private lemma grid_bound (X P : ℝ → ℝ) (a h t : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hx : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hic : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r-P r ≤ t*X t-P t) (hir : P 0 ≤ 0) (N : ℕ) :
    P (min t (N*h)) - a*X (min t (N*h)) ≤
      ∑ j ∈ Finset.range N, (Ici ((j:ℝ)*h)).indicator (fun _ => coeff X a h j) t := by
  have hm := allocation_mono X P hic
  induction N with
  | zero =>
    simp [min_eq_right ht]; nlinarith [mul_nonneg ha (hx 0 le_rfl).1]
  | succ j ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have hj : 0 ≤ (j:ℝ)*h := by positivity
    have hs : (j:ℝ)*h ≤ ((j:ℝ)+1)*h := by linarith
    by_cases hjt : (j:ℝ)*h ≤ t
    · rw [indicator_of_mem (show t ∈ Ici ((j:ℝ)*h) from hjt)]
      rw [min_eq_right hjt] at ih
      let u := min t (((j:ℝ)+1)*h)
      have hu : 0 ≤ u := le_min ht (hj.trans hs)
      have h₁ : X ((j:ℝ)*h) ≤ X u := hm hj hu (le_min hjt hs)
      have h₂ : X u ≤ X (((j:ℝ)+1)*h) := hm hu (hj.trans hs) (min_le_right _ _)
      have hv := hic u ((j:ℝ)*h) hu hj
      have hc : u-a ≤ max 0 (((j:ℝ)+1)*h-a) := (sub_le_sub_right (min_le_right _ _) _).trans (le_max_right _ _)
      have hb := mul_le_mul hc (sub_le_sub_right h₂ (X ((j:ℝ)*h))) (sub_nonneg.mpr h₁) (le_max_left _ _)
      unfold coeff at ih ⊢; change P u-a*X u ≤ _
      linarith only [ih,hv,hb]
    · have hts := (le_of_not_ge hjt).trans hs
      simp only [indicator_of_notMem (show t ∉ Ici ((j:ℝ)*h) from hjt),add_zero,min_eq_left hts,min_eq_left (le_of_not_ge hjt)] at *
      exact ih

private lemma grid_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℝ → ℝ) (a B h : ℝ)
    (hh : 0 ≤ h) (hB : 0 ≤ B) (hm : MonotoneOn X (Ici 0))
    (hx : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1) (hb : ∀ t, 0 ≤ t → (t-a)*μ.real (Ici t) ≤ B) (N : ℕ) :
    (∫ t, ∑ j ∈ Finset.range N, (Ici ((j:ℝ)*h)).indicator (fun _ => coeff X a h j) t ∂μ) ≤ B+h := by
  rw [integral_finsetSum _ (fun _ _ => (integrable_const _).indicator measurableSet_Ici)]
  simp_rw [integral_indicator_const _ measurableSet_Ici,smul_eq_mul]
  have inc (j : ℕ) : 0 ≤ X (((j:ℝ)+1)*h)-X ((j:ℝ)*h) := sub_nonneg.mpr
    (hm (by exact mul_nonneg j.cast_nonneg hh) (by exact mul_nonneg (by positivity) hh) (by linarith))
  calc
    _ ≤ ∑ j ∈ Finset.range N, (B+h)*(X (((j:ℝ)+1)*h)-X ((j:ℝ)*h)) := by
      apply Finset.sum_le_sum; intro j _
      rw [coeff,← mul_assoc]; apply mul_le_mul_of_nonneg_right _ (inc j)
      by_cases hy : 0 ≤ ((j:ℝ)+1)*h-a
      · rw [max_eq_right hy]
        have hq := measureReal_le_one (μ:=μ) (s:=Ici ((j:ℝ)*h))
        nlinarith [hb ((j:ℝ)*h) (by positivity),mul_le_mul_of_nonneg_right hq hh]
      · rw [max_eq_left (le_of_not_ge hy),mul_zero]; positivity
    _ = (B+h)*(X ((N:ℝ)*h)-X 0) := by
      rw [← Finset.mul_sum]; congr 1
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih,Nat.cast_succ]; ring
    _ ≤ B+h := by nlinarith [mul_nonneg (add_nonneg hB hh) (sub_nonneg.mpr (hx ((N:ℝ)*h) (by positivity)).2),mul_nonneg (add_nonneg hB hh) (hx 0 le_rfl).1]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : IsValueLaw μ) (X P : ℝ → ℝ)
    (a B : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B) (hXi : Integrable X μ) (hPi : Integrable P μ)
    (hx : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hic : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r-P r ≤ t*X t-P t) (hir : P 0 ≤ 0)
    (hb : ∀ t, 0 ≤ t → (t-a)*μ.real (Ici t) ≤ B) :
    (∫ t, max 0 (P t-a*X t) ∂μ) ≤ B := by
  let f := fun t => max 0 (P t-a*X t)
  have hf : Integrable f μ := (integrable_zero _ _ _).sup (hPi.sub (hXi.const_mul a))
  have ht : ∀ᵐ t ∂μ, 0 ≤ t := by simpa [ae_iff,not_le,IsValueLaw,Iio] using hv
  let g := fun (m : ℕ) => (Iic ((m:ℝ)+1)).indicator f
  have hg : Tendsto (fun m => ∫ t, g m t ∂μ) atTop (𝓝 (∫ t, f t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
    · intro m; exact (hf.indicator measurableSet_Iic).aestronglyMeasurable
    · exact hf.norm
    · intro m; exact .of_forall (fun t => by by_cases h : t ≤ (m:ℝ)+1 <;> simp [g,Set.indicator,h])
    · apply Filter.Eventually.of_forall; intro t
      apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop ⌈t⌉₊] with m hm
      have h : t ≤ (m:ℝ)+1 := by linarith [Nat.le_ceil t,show (⌈t⌉₊:ℝ) ≤ m from by exact_mod_cast hm]
      simp [g,Set.indicator,h]
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  apply le_of_tendsto_of_tendsto' hg (show Tendsto (fun m : ℕ => B+1/((m:ℝ)+1)) atTop (𝓝 B) by simpa using tendsto_const_nhds.add lim)
  intro m
  let h := 1/((m:ℝ)+1)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  let N := (m+1)^2
  have he : (N:ℝ)*h = (m:ℝ)+1 := by dsimp [h,N]; push_cast; field_simp
  have hm := allocation_mono X P hic
  apply le_trans _ (grid_int μ X a B h hh hB hm hx hb N)
  apply integral_mono_ae (hf.indicator measurableSet_Iic)
    (integrable_finsetSum _ (fun _ _ => (integrable_const _).indicator measurableSet_Ici))
  filter_upwards [ht] with t ht
  have hn : 0 ≤ ∑ j ∈ Finset.range N, (Ici ((j:ℝ)*h)).indicator (fun _ => coeff X a h j) t := by
    apply Finset.sum_nonneg; intro j _
    apply indicator_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (hm (by exact mul_nonneg j.cast_nonneg hh) (by exact mul_nonneg (by positivity) hh) (by linarith))))
  by_cases htc : t ≤ (m:ℝ)+1
  · rw [indicator_of_mem (show t ∈ Iic ((m:ℝ)+1) from htc)]; apply max_le hn
    simpa only [he,min_eq_left htc] using grid_bound X P a h t ha hh ht hx hic hir N
  · rwa [indicator_of_notMem (show t ∉ Iic ((m:ℝ)+1) from htc)]
