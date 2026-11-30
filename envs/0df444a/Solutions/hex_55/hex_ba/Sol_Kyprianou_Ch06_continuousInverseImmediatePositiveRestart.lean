-- Prove2me | solution 1 for Kyprianou.Ch06.continuousInverseImmediatePositiveRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:24:33.172132+00:00
-- url     : https://prove2.me/submissions/31086ff5-d0e6-4c2f-96d2-1c609b099bc9

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- At every fixed finite inverse-clock epoch, the regular restarted process exceeds its value immediately. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hreg : IsRegularFor P X 0 (Ici 0))
    (hOpen : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi (0:ℝ)) w = 0)
    (hpath : ∀ᵐ w ∂P, (∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) ∧
      ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (s : NNReal) :
    ∀ᵐ w ∂P, inverseLocalTime L s w ≠ ⊤ →
      let t := (inverseLocalTime L s w).untopD 0
      X t w = runningMaximum X t w ∧
        ∀ eps : NNReal, 0 < eps → ∃ r : NNReal, r < eps ∧ X t w < X (t+r) w := by
  let T := inverseLocalTime L s
  have hT : IsStopTime F T := (inverseLocalTimeStoppingTimesComplete P F X L hL hComplete s).1
  have hcontact : ∀ᵐ w ∂P, T w ≠ ⊤ → X ((T w).untopD 0) w =
      runningMaximum X ((T w).untopD 0) w := by
    filter_upwards [hL.2.2.2.1,hL.2.2.2.2.2.2.1 hreg,hpath] with w hw hc hp
    intro ht
    let u := (T w).untopD 0
    have hu : T w = (u : WithTop NNReal) := by
      cases he : T w with
      | top => exact (ht he).elim
      | coe t => change (t : WithTop NNReal) = (((T w).untopD (0:NNReal):NNReal):WithTop NNReal); rw [he]; rfl
    have hLu := (WorkerC.continuousInverseRestart L w hw.2.1 hc.1 hc.2 s u hu).1
    exact WorkerC.continuousInverseContact X L w hp.1 hp.2 hw.2.1 hw.2.2 s u hu hLu
  have hnull : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0 := by
    have h : ∀ᵐ w ∂P, ¬ (T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠ runningMaximum X ((T w).untopD 0) w) := by
      filter_upwards [hcontact] with w hw
      exact fun h => h.2 (hw h.1)
    simpa only [not_not] using ae_iff.mp h
  let B : Set (NNReal → ℝ × ℝ × NNReal) := {f | ∃ e : ℚ, 0 < (e:ℝ) ∧
    ∀ q : ℚ, (0 < (q:ℝ) ∧ (q:ℝ) < (e:ℝ)) →
      (f (Real.toNNReal (q:ℝ))).1 ≤ 0}
  have hBm : MeasurableSet B := by
    have hB : B = ⋃ e : ℚ, {f : NNReal → ℝ × ℝ × NNReal | 0 < (e:ℝ) ∧
      ∀ q : ℚ, (0 < (q:ℝ) ∧ (q:ℝ) < (e:ℝ)) → (f (Real.toNNReal (q:ℝ))).1 ≤ 0} := by
      ext f; simp [B]
    rw [hB]
    apply MeasurableSet.iUnion
    intro e
    by_cases he : 0 < (e:ℝ)
    · simp only [he,true_and]
      rw [show {f : NNReal → ℝ × ℝ × NNReal | ∀ q : ℚ, (0 < (q:ℝ) ∧ (q:ℝ) < (e:ℝ)) → (f (Real.toNNReal (q:ℝ))).1 ≤ 0} = ⋂ q : ℚ, {f : NNReal → ℝ × ℝ × NNReal | (0 < (q:ℝ) ∧ (q:ℝ) < (e:ℝ)) → (f (Real.toNNReal (q:ℝ))).1 ≤ 0} by ext f; simp]
      apply MeasurableSet.iInter
      intro q
      by_cases hq : 0 < (q:ℝ) ∧ (q:ℝ) < (e:ℝ)
      · rw [show {f : NNReal → ℝ × ℝ × NNReal | (0 < (q:ℝ) ∧ (q:ℝ) < (e:ℝ)) → (f (Real.toNNReal (q:ℝ))).1 ≤ 0} =
          {f | (f (Real.toNNReal (q:ℝ))).1 ≤ 0} by ext f; exact ⟨fun h => h hq,fun h _ => h⟩]
        exact measurableSet_le (show Measurable (fun f : NNReal → ℝ × ℝ × NNReal =>
          (f (Real.toNNReal (q:ℝ))).1) from measurable_fst.comp (measurable_pi_apply _)) measurable_const
      · rw [show {f : NNReal → ℝ × ℝ × NNReal | (0 < (q:ℝ) ∧ (q:ℝ) < (e:ℝ)) → (f (Real.toNNReal (q:ℝ))).1 ≤ 0} = univ by
          ext f; exact ⟨fun _ => mem_univ _,fun _ h => (hq h).elim⟩]
        exact MeasurableSet.univ
    · simp [he]
  have hOrig : P {w | OriginalLocalTimeTriple X L w ∈ B} = 0 := by
    suffices h : ∀ᵐ w ∂P, OriginalLocalTimeTriple X L w ∉ B by
      simpa only [not_not] using ae_iff.mp h
    filter_upwards [hOpen,hpath] with w hw hp
    intro hbad
    obtain ⟨e,he,hall⟩ := hbad
    let eps := Real.toNNReal (e:ℝ)
    have heps : 0 < eps := by exact_mod_cast (show 0 < (eps:ℝ) by
      rw [Real.coe_toNNReal _ he.le]; exact he)
    have ht : ∃ t : NNReal, 0 < t ∧ t < eps ∧ 0 < X t w := by
      have hh : firstEntranceTime X 0 (Ioi (0:ℝ)) w < (eps:WithTop NNReal) := by
        rw [hw]; exact_mod_cast heps
      unfold firstEntranceTime at hh
      obtain ⟨_,⟨t,ht,rfl⟩,hLt⟩ := sInf_lt_iff.mp hh
      exact ⟨t,ht.1,WithTop.coe_lt_coe.mp hLt,by simpa using ht.2⟩
    obtain ⟨t,ht,hte,htx⟩ := ht
    have hEv := (hp.1 t).tendsto (eventually_gt_nhds htx)
    obtain ⟨delta,hd,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hEv
    have htE : (t:ℝ) < (e:ℝ) := by
      rw [← Real.coe_toNNReal _ he.le]; exact_mod_cast hte
    obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn (show (t:ℝ) < min ((t:ℝ)+delta) (e:ℝ) from
      lt_min (by linarith) htE)
    have hqpos : 0 < (q:ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg _) hqt
    let r := Real.toNNReal (q:ℝ)
    have hr : (r:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hqpos.le
    have hrt : t ≤ r := by exact_mod_cast (show (t:ℝ) ≤ (r:ℝ) by rw [hr]; exact hqt.le)
    have hdist : dist r t < delta := by
      rw [NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
      linarith [hqb.trans_le (min_le_left _ _)]
    have hpos := hsub ⟨hdist,hrt⟩
    exact (not_le_of_gt hpos) (hall q ⟨hqpos,hqb.trans_le (min_le_right _ _)⟩)
  have hR := hL.2.2.2.2.2.1 T hT hnull univ MeasurableSet.univ B hBm
  have hBad : P {w | T w ≠ ⊤ ∧ w ∈ (univ:Set Omega) ∧
      ShiftedLocalTimeTriple X L T w ∈ B} = 0 := by rw [hR,hOrig,mul_zero]
  have hGood : ∀ᵐ w ∂P, ¬ (T w ≠ ⊤ ∧ w ∈ (univ:Set Omega) ∧
      ShiftedLocalTimeTriple X L T w ∈ B) := ae_iff.mpr (by simpa only [not_not] using hBad)
  filter_upwards [hGood,hcontact] with w hg hc
  intro ht
  change T w ≠ ⊤ at ht
  refine ⟨hc ht,?_⟩
  intro eps heps
  obtain ⟨e,he,hee⟩ := exists_rat_btwn (show (0:ℝ) < (eps:ℝ) by exact_mod_cast heps)
  by_contra! hn
  apply hg
  refine ⟨ht,mem_univ _,e,he,?_⟩
  intro q hq
  let r := Real.toNNReal (q:ℝ)
  have hr : r < eps := by
    exact_mod_cast (show (r:ℝ) < (eps:ℝ) by
      rw [Real.coe_toNNReal _ hq.1.le]; exact hq.2.trans hee)
  have hle := hn r hr
  simp only [ShiftedLocalTimeTriple,ht,if_false]
  change X ((T w).untopD 0 + r) w - X ((T w).untopD 0) w ≤ 0
  exact sub_nonpos.mpr hle
