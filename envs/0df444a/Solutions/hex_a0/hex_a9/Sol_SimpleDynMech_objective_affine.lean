-- Prove2me | solution 1 for SimpleDynMech.objective_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:20:51.443665+00:00
-- url     : https://prove2.me/submissions/4cfb47de-6d3d-4546-bc90-f3032d0541da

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

private theorem termBound {m : Market} {r : Arr} (hr : good m r) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    ‖v * serviceWeight m m.δ r t v - allocationUtility m r t v‖ ≤ 1 := by
  have h := wval hr (δbound m) t hv
  have hu := uval hr t hv
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [mul_nonneg hv.1 h.1,mul_le_mul_of_nonneg_left h.2 hv.1,hv.2,hu.1,hu.2]


private theorem wcongr {m : Market} (d : ℕ → ℝ) (r R : Arr) (v : ℝ) (t : ℕ)
    (he : ∀ j, t ≤ j → j < m.T → R j v = r j v) :
    serviceWeight m d R t v = serviceWeight m d r t v := by
  by_cases ht : t < m.T
  · simp only [serviceWeight.eq_def m d _ t v,dif_pos ht,he t le_rfl ht,
      wcongr d r R v (t+1) (fun j hj h => he j (by omega) h)]
  · simp [serviceWeight.eq_def m d _ t v,ht]
termination_by m.T-t

private theorem wmix {m : Market} {r : Arr} {n : ℕ} {R : Fin n → Arr} (d : ℕ → ℝ)
    (w : Fin n → ℝ) (hs : ∑ i, w i = 1) (s : ℕ) (v : ℝ)
    (he : ∀ i j, j < m.T → j ≠ s → R i j v = r j v)
    (hm : r s v = ∑ i, w i * R i s v) (t : ℕ) :
    serviceWeight m d r t v = ∑ i, w i * serviceWeight m d (R i) t v := by
  by_cases ht : t < m.T
  · simp only [serviceWeight.eq_def m d _ t v,dif_pos ht]
    by_cases h : s = t
    · subst t
      have eq (i) := wcongr (m := m) d r (R i) v (s+1) (fun j hj h => he i j h (by omega))
      simp only [eq]
      rw [hm]
      calc
        _ = d s * (∑ i, w i * R i s v) + (∑ i, (w i - w i * R i s v)) * serviceWeight m d r (s+1) v := by rw [Finset.sum_sub_distrib,hs]
        _ = _ := by
          rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    · simp only [fun i => he i t ht (Ne.symm h)]
      rw [wmix d w hs s v he hm (t+1)]
      calc
        _ = (∑ i, w i) * (d t * r t v) + (1-r t v) * ∑ i, w i * serviceWeight m d (R i) (t+1) v := by rw [hs,one_mul]
        _ = _ := by
          rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
  · simp [serviceWeight.eq_def m d _ t v,ht]
termination_by m.T-t

theorem solution (m : Market) (s n : ℕ) (r : ℕ → ℝ → ℝ) (R : Fin n → ℕ → ℝ → ℝ)
    (w : Fin n → ℝ) (hs : ∑ i, w i = 1)
    (hR : ∀ i t, t < m.T → MonotoneOn (R i t) (Icc (0:ℝ) 1) ∧ MapsTo (R i t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1))
    (he : ∀ i j, j < m.T → j ≠ s → ∀ v ∈ Icc (0:ℝ) 1, R i j v = r j v)
    (hm : ∀ v ∈ Icc (0:ℝ) 1, r s v = ∑ i, w i * R i s v) :
    allocationSold m r = ∑ i, w i * allocationSold m (R i) ∧
    allocationRevenue m r = ∑ i, w i * allocationRevenue m (R i) := by
  have hW d t v (hv : v ∈ D) := wmix (m := m) d w hs s v (fun i j hj h => he i j hj h v hv) (hm v hv) t
  have hU t v (hv : v ∈ D) : allocationUtility m r t v = ∑ i, w i * allocationUtility m (R i) t v := by
    have hn (i) : IntervalIntegrable (serviceWeight m m.δ (R i) t) volume 0 v :=
      (uint (hR i) t).mono_set (uIcc_subset_uIcc (by simp) (by simpa [uIcc_of_le zero_le_one] using hv))
    unfold allocationUtility
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun i _ => (hn i).const_mul _)]
    apply intervalIntegral.integral_congr
    intro u hu
    apply hW
    rw [uIcc_of_le hv.1] at hu
    exact ⟨hu.1,hu.2.trans hv.2⟩
  have comb (g : ℕ → ℝ → ℝ) (G : Fin n → ℕ → ℝ → ℝ)
      (hI : ∀ i t, t < m.T → Integrable (fun v => G i t v * m.f t v) (m.μ.restrict D))
      (hE : ∀ t, t < m.T → ∀ v ∈ D, g t v = ∑ i, w i * G i t v) :
      (∑ t ∈ Finset.range m.T, ∫ v in D, g t v * m.f t v ∂m.μ) =
        ∑ i, w i * ∑ t ∈ Finset.range m.T, ∫ v in D, G i t v * m.f t v ∂m.μ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => (hI i t ht').const_mul (w i))]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    simp only [hE t ht' v hv,Finset.sum_mul,mul_assoc]
  constructor
  · apply comb _ _ _ (fun t _ => hW (fun _ => 1) t)
    intro i t ht
    apply (m.f_integrable t ht).bdd_mul (wmeas (hR i) _ t m.μ).aestronglyMeasurable (c := 1)
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
    have h := wval (hR i) (d := fun _ => 1) (by simp [D]) t hv
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · apply comb
    · intro i t ht
      apply (m.f_integrable t ht).bdd_mul ((aemeasurable_id.mul (wmeas (hR i) _ t m.μ)).sub (umeas (hR i) t)).aestronglyMeasurable (c := 1)
      filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv using termBound (hR i) t hv
    · intro t ht v hv
      simp only [hW m.δ t v hv,hU t v hv,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
