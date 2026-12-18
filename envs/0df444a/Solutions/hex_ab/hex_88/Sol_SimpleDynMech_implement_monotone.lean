-- Prove2me | solution 1 for SimpleDynMech.implement_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:06:41.390237+00:00
-- url     : https://prove2.me/submissions/e6392893-4ecc-4db1-9870-aed1b408daee

import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue

open MeasureTheory SimpleDynMech Set
private abbrev D := Icc (0:ℝ) 1
private abbrev Admissible (m : Market) (r : ℕ → ℝ → ℝ) :=
  ∀ t < m.T, MonotoneOn (r t) D ∧ MapsTo (r t) D D
private noncomputable def q (m : Market) (r : ℕ → ℝ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  if ht : t < m.T then m.δ t * r t x + (1-r t x) * q m r (t+1) x else 0
termination_by m.T-t

private theorem qbound {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    (t : ℕ) {x : ℝ} (hx : x ∈ D) : 0 ≤ q m r t x ∧
      ∀ s, s ≤ t → s < m.T → q m r t x ≤ m.δ s := by
  rw [q]
  split
  next ht =>
    obtain ⟨hlo,hhi⟩ := qbound hr (t+1) hx
    have h := (hr t ht).2 hx
    have hδ := m.δ_pos t ht
    constructor
    · exact add_nonneg (mul_nonneg hδ.le h.1) (mul_nonneg (sub_nonneg.mpr h.2) hlo)
    · intro s hs hst
      exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left (hhi t (by omega) ht) (sub_nonneg.mpr h.2)] : _ ≤ m.δ t) (m.δ_antitone s t hs ht)
  next => exact ⟨le_rfl, fun s _ h => (m.δ_pos s h).le⟩
termination_by m.T-t

private theorem qmono {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    (t : ℕ) : MonotoneOn (q m r t) D := by
  intro x hx y hy hxy
  rw [q, q.eq_def m r t y]
  by_cases ht : t < m.T
  · simp only [dif_pos ht]
    have h₁ := (hr t ht).1 hx hy hxy
    have h₂ := qmono hr (t+1) hx hy hxy
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁)
      (sub_nonneg.mpr ((qbound hr (t+1) hx).2 t (by omega) ht)),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ((hr t ht).2 hy).2)]
  · simp [ht]
termination_by m.T-t

private noncomputable def U (m : Market) (r : ℕ → ℝ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..x, q m r t u

private theorem qi {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    (t : ℕ) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    IntervalIntegrable (q m r t) volume a b :=
  ((qmono hr t).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem udiff {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    (t : ℕ) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    U m r t b - U m r t a = ∫ u in a..b, q m r t u := by
  have h := intervalIntegral.integral_add_adjacent_intervals (qi hr t (by simp [D] : (0:ℝ) ∈ D) ha) (qi hr t ha hb)
  unfold U
  linarith

private theorem support {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    {t : ℕ} (ht : t < m.T) {v b : ℝ} (hv : v ∈ D) (hb : b ∈ D) :
    m.δ t * r t b * (v-b) + (1-r t b)*(U m r (t+1) v - U m r (t+1) b) ≤
      U m r t v - U m r t b := by
  rw [udiff hr _ hb hv, udiff hr _ hb hv]
  let g := fun u => m.δ t * r t b + (1-r t b) * q m r (t+1) u
  have gi : ∀ a ∈ D, ∀ c ∈ D, IntervalIntegrable g volume a c := fun a ha c hc =>
    intervalIntegrable_const.add ((qi hr (t+1) ha hc).const_mul _)
  have ge : ∫ u in b..v, g u = m.δ t * r t b * (v-b) + (1-r t b) * ∫ u in b..v, q m r (t+1) u := by
    unfold g
    rw [intervalIntegral.integral_add intervalIntegrable_const ((qi hr _ hb hv).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,mul_comm]
  rw [← ge]
  rcases le_total b v with h|h
  · apply intervalIntegral.integral_mono_on h (gi _ hb _ hv) (qi hr _ hb hv)
    intro u hu
    have hu' : u ∈ D := ⟨hb.1.trans hu.1,hu.2.trans hv.2⟩
    rw [q, dif_pos ht]
    dsimp [g]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ((hr t ht).1 hb hu' hu.1))
      (sub_nonneg.mpr ((qbound hr (t+1) hu').2 t (by omega) ht))]
  · rw [intervalIntegral.integral_symm v b,intervalIntegral.integral_symm v b,neg_le_neg_iff]
    apply intervalIntegral.integral_mono_on h (qi hr _ hv hb) (gi _ hv _ hb)
    intro u hu
    have hu' : u ∈ D := ⟨hv.1.trans hu.1,hu.2.trans hb.2⟩
    rw [q, dif_pos ht]
    dsimp [g]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ((hr t ht).1 hu' hb hu.2))
      (sub_nonneg.mpr ((qbound hr (t+1) hu').2 t (by omega) ht))]

private theorem Ubound {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    (t : ℕ) {x : ℝ} (hx : x ∈ D) : 0 ≤ U m r t x ∧ U m r t x ≤ x := by
  have h0 : (0:ℝ) ∈ D := by simp [D]
  have inc : Icc 0 x ⊆ D := Icc_subset_Icc_right hx.2
  have hqi := qi hr t h0 hx
  constructor
  · exact intervalIntegral.integral_nonneg hx.1 (fun u hu => (qbound hr t (inc hu)).1)
  · have h := intervalIntegral.integral_mono_on hx.1 hqi (intervalIntegrable_const (c := (1:ℝ))) (fun u hu => by
        by_cases ht : t < m.T
        · exact ((qbound hr t (inc hu)).2 t le_rfl ht).trans (m.δ_le_one t ht)
        · rw [q, dif_neg ht]; norm_num)
    simpa [U] using h

private noncomputable def pay (m : Market) (r : ℕ → ℝ → ℝ) (t : ℕ) (v : ℝ) :=
  m.δ t * v * r t v + (1-r t v) * U m r (t+1) v - U m r t v

private theorem pay_bounds {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) : pay m r t v ∈ D := by
  have h := support hr ht (by simp [D] : (0:ℝ) ∈ D) hv
  have hz (i : ℕ) : U m r i 0 = 0 := by simp [U]
  rw [hz,hz] at h
  have hr' := (hr t ht).2 hv
  constructor
  · unfold pay
    linarith only [h]
  · unfold pay
    have h₁ := (Ubound hr t hv).1
    have h₂ := (Ubound hr (t+1) hv).2
    nlinarith only [h₁,hv.2,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr'.2),
      mul_nonneg (sub_nonneg.mpr (m.δ_le_one t ht)) (mul_nonneg hv.1 hr'.1)]

private noncomputable def direct {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r) : Mechanism m :=
  ⟨r, pay m r, fun t ht _ hx => (hr t ht).2 hx, fun _ ht _ hv => pay_bounds hr ht hv⟩

private theorem utility_eq_U {m : Market} {r : ℕ → ℝ → ℝ} (hr : Admissible m r)
    (t : ℕ) {v : ℝ} (hv : v ∈ D) : utility (direct hr) t v = U m r t v := by
  by_cases ht : t < m.T
  · unfold utility
    rw [show m.T-t = (m.T-(t+1))+1 by omega, utilityAux, show m.T-(m.T-(t+1)+1) = t by omega]
    change sSup ((fun b => bidPayoff (direct hr) t v b (utility (direct hr) (t+1) v)) '' D) = _
    rw [utility_eq_U hr (t+1) hv]
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨v,hv,?_⟩
      dsimp [bidPayoff,direct,pay]
      ring
    · rintro _ ⟨b,hb,rfl⟩
      have h := support hr ht hv hb
      dsimp [bidPayoff,direct,pay]
      linarith only [h]
  · have he : ∀ u, q m r t u = 0 := fun u => by rw [q,dif_neg ht]
    simp [utility,Nat.sub_eq_zero_of_le (by omega : m.T ≤ t),utilityAux,U,he]
termination_by m.T-t

theorem solution (m : Market) (r : ℕ → ℝ → ℝ)
    (hr : ∀ t < m.T, MonotoneOn (r t) (Icc (0:ℝ) 1) ∧ MapsTo (r t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)) :
    ∃ M : Mechanism m, IsAEMeasurableMech M ∧ IsIC M ∧ IsVP M ∧
      ∀ t < m.T, ∀ v ∈ Icc (0:ℝ) 1, M.r t v = r t v := by
  refine ⟨direct hr, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
  · intro t ht
    have ha : AEMeasurable (r t) (m.μ.restrict D) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Icc (hr t ht).1
    have hu (k : ℕ) : AEMeasurable (U m r k) (m.μ.restrict D) := by
      apply ContinuousOn.aemeasurable _ measurableSet_Icc
      have h := intervalIntegral.continuousOn_primitive_interval' (qi hr k (by simp [D] : (0:ℝ) ∈ D) (by simp [D] : (1:ℝ) ∈ D)) left_mem_uIcc
      change ContinuousOn (fun b => ∫ x in (0:ℝ)..b, q m r k x) D
      simpa [uIcc_of_le zero_le_one,D] using h
    exact ⟨ha, (((aemeasurable_const.mul aemeasurable_id).mul ha).add ((aemeasurable_const.sub ha).mul (hu (t+1)))).sub (hu t)⟩
  · intro t ht v hv b hb
    rw [utility_eq_U hr (t+1) hv]
    have h := support hr ht hv hb
    dsimp [bidPayoff,direct,pay]
    linarith only [h]
  · intro t ht
    simp [direct,pay,U]
