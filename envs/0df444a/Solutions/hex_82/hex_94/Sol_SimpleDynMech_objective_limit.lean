-- Prove2me | solution 1 for SimpleDynMech.objective_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:19:47.227775+00:00
-- url     : https://prove2.me/submissions/2d55ec4d-1657-4737-8fa2-83944ff1ef3c

import Definitions.hex_4c.hex_f6.Def_SimpleDynMech_AllocationTotals

open MeasureTheory SimpleDynMech Set Filter
open scoped Topology
private abbrev D := Icc (0:ℝ) 1
private abbrev Arr := ℕ → ℝ → ℝ
private abbrev good (m : Market) (r : Arr) := ∀ t < m.T, MonotoneOn (r t) D ∧ MapsTo (r t) D D

private theorem wval {m : Market} {r : Arr} (hr : good m r) {d : ℕ → ℝ} (hd : ∀ t < m.T, d t ∈ D)
    (t : ℕ) {v : ℝ} (hv : v ∈ D) : serviceWeight m d r t v ∈ D := by
  rw [serviceWeight]
  split
  next ht =>
    have h := wval hr hd (t+1) hv
    have hb := (hr t ht).2 hv
    have hh := sub_nonneg.mpr hb.2
    exact ⟨add_nonneg (mul_nonneg (hd _ ht).1 hb.1) (mul_nonneg hh h.1),
      by nlinarith only [mul_le_mul_of_nonneg_right (hd _ ht).2 hb.1,mul_le_mul_of_nonneg_left h.2 hh]⟩
  next => simp [D]
termination_by m.T-t

private theorem wmeas {m : Market} {r : Arr} (hr : good m r) (d : ℕ → ℝ) (t : ℕ) (μ : Measure ℝ) :
    AEMeasurable (serviceWeight m d r t) (μ.restrict D) := by
  by_cases ht : t < m.T
  · have h := aemeasurable_restrict_of_monotoneOn (μ := μ) measurableSet_Icc (hr t ht).1
    have e : serviceWeight m d r t = fun v => d t * r t v + (1-r t v) * serviceWeight m d r (t+1) v :=
      funext fun v => by rw [serviceWeight,dif_pos ht]
    rw [e]
    exact (aemeasurable_const.mul h).add ((aemeasurable_const.sub h).mul (wmeas hr d (t+1) μ))
  · have e : serviceWeight m d r t = fun _ => 0 := funext fun v => by rw [serviceWeight,dif_neg ht]
    rw [e]; exact aemeasurable_const
termination_by m.T-t

private theorem wconv {m : Market} {R : ℕ → Arr} {r : Arr} (d : ℕ → ℝ) (v : ℝ)
    (hr : ∀ t < m.T, Tendsto (fun n => R n t v) atTop (𝓝 (r t v))) (t : ℕ) :
    Tendsto (fun n => serviceWeight m d (R n) t v) atTop (𝓝 (serviceWeight m d r t v)) := by
  by_cases ht : t < m.T
  · simp only [serviceWeight.eq_def m d _ t v,dif_pos ht]
    exact (tendsto_const_nhds.mul (hr t ht)).add ((tendsto_const_nhds.sub (hr t ht)).mul (wconv d v hr (t+1)))
  · simp [serviceWeight.eq_def m d _ t v,ht]
termination_by m.T-t

private theorem δbound (m : Market) : ∀ t < m.T, m.δ t ∈ D := fun t ht => ⟨(m.δ_pos t ht).le,m.δ_le_one t ht⟩

private theorem uint {m : Market} {r : Arr} (hr : good m r) (t : ℕ) :
    IntervalIntegrable (serviceWeight m m.δ r t) volume 0 1 := by
  apply IntegrableOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  apply (integrable_const (μ := volume.restrict D) (1:ℝ)).mono' (wmeas hr _ t volume).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with v hv
  have h := wval hr (δbound m) t hv
  simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

private theorem umeas {m : Market} {r : Arr} (hr : good m r) (t : ℕ) :
    AEMeasurable (allocationUtility m r t) (m.μ.restrict D) := by
  apply ContinuousOn.aemeasurable _ measurableSet_Icc
  change ContinuousOn (fun v => ∫ u in (0:ℝ)..v, serviceWeight m m.δ r t u) D
  simpa [uIcc_of_le zero_le_one,D] using intervalIntegral.continuousOn_primitive_interval' (uint hr t) left_mem_uIcc

private theorem uval {m : Market} {r : Arr} (hr : good m r) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    allocationUtility m r t v ∈ D := by
  have hsub : Icc 0 v ⊆ D := Icc_subset_Icc_right hv.2
  have hint := (uint hr t).mono_set (show uIcc 0 v ⊆ uIcc (0:ℝ) 1 by simpa [uIcc_of_le hv.1,uIcc_of_le zero_le_one] using hsub)
  refine ⟨intervalIntegral.integral_nonneg hv.1 (fun u hu => (wval hr (δbound m) t (hsub hu)).1),?_⟩
  have h := intervalIntegral.integral_mono_on hv.1 hint (intervalIntegrable_const (c := (1:ℝ))) (fun u hu => (wval hr (δbound m) t (hsub hu)).2)
  exact (by simpa [allocationUtility] using h : allocationUtility m r t v ≤ v).trans hv.2

private theorem uconv {m : Market} {R : ℕ → Arr} {r : Arr} (hR : ∀ n, good m (R n))
    (hr : ∀ t < m.T, ∀ v ∈ D, Tendsto (fun n => R n t v) atTop (𝓝 (r t v)))
    (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    Tendsto (fun n => allocationUtility m (R n) t v) atTop (𝓝 (allocationUtility m r t v)) := by
  simp only [allocationUtility,intervalIntegral.integral_of_le hv.1]
  have hsub : Ioc 0 v ⊆ D := fun u hu => ⟨hu.1.le,hu.2.trans hv.2⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => ((wmeas (hR n) _ t volume).mono_measure (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have h := wval (hR n) (δbound m) t (hsub hu)
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    exact wconv _ u (fun j hj => hr j hj u (hsub hu)) t

private theorem termBound {m : Market} {r : Arr} (hr : good m r) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    ‖v * serviceWeight m m.δ r t v - allocationUtility m r t v‖ ≤ 1 := by
  have h := wval hr (δbound m) t hv
  have hu := uval hr t hv
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [mul_nonneg hv.1 h.1,mul_le_mul_of_nonneg_left h.2 hv.1,hv.2,hu.1,hu.2]

theorem solution (m : Market) (R : ℕ → ℕ → ℝ → ℝ) (r : ℕ → ℝ → ℝ)
    (hR : ∀ n t, t < m.T → MonotoneOn (R n t) (Icc (0:ℝ) 1) ∧ MapsTo (R n t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1))
    (hr : ∀ t < m.T, ∀ v ∈ Icc (0:ℝ) 1, Tendsto (fun n => R n t v) atTop (𝓝 (r t v))) :
    Tendsto (fun n => allocationSold m (R n)) atTop (𝓝 (allocationSold m r)) ∧
    Tendsto (fun n => allocationRevenue m (R n)) atTop (𝓝 (allocationRevenue m r)) := by
  constructor
  · unfold allocationSold
    apply tendsto_finsetSum
    intro t ht
    have ht' := Finset.mem_range.mp ht
    apply tendsto_integral_of_dominated_convergence (m.f t)
    · exact fun n => ((wmeas (hR n) _ t m.μ).mul (m.f_integrable t ht').aemeasurable).aestronglyMeasurable
    · exact m.f_integrable t ht'
    · intro n
      filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
      have h := wval (hR n) (d := fun _ => 1) (by simp [D]) t hv
      have hf := m.f_nonneg t ht' v hv
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hf,abs_of_nonneg h.1]
      exact mul_le_of_le_one_left hf h.2
    · filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
      exact (wconv _ v (fun j hj => hr j hj v hv) t).mul_const _
  · unfold allocationRevenue
    apply tendsto_finsetSum
    intro t ht
    have ht' := Finset.mem_range.mp ht
    apply tendsto_integral_of_dominated_convergence (m.f t)
    · exact fun n => (((aemeasurable_id.mul (wmeas (hR n) _ t m.μ)).sub (umeas (hR n) t)).mul (m.f_integrable t ht').aemeasurable).aestronglyMeasurable
    · exact m.f_integrable t ht'
    · intro n
      filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
      have hf := m.f_nonneg t ht' v hv
      rw [norm_mul,Real.norm_eq_abs (m.f t v),abs_of_nonneg hf]
      exact mul_le_of_le_one_left hf (termBound (hR n) t hv)
    · filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
      exact ((tendsto_const_nhds.mul (wconv _ v (fun j hj => hr j hj v hv) t)).sub (uconv hR hr t hv)).mul_const _
