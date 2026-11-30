-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.countableGridResidualMaximalBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:06:48.414984+00:00
-- url     : https://prove2.me/submissions/170679c6-314e-4fd4-b30a-4f39d151099d

import Mathlib
import Theorems.hex_20.hex_95.Thm_Kyprianou_Ch06_WorkerC1_finiteGridResidualMaximalBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega)
    (hF : Monotone F) (hLe : ∀ t, F t ≤ (inferInstance : MeasurableSpace Omega))
    (Z : NNReal → Omega → Real) (V : Omega → Real)
    (hZ : ∀ t, Measurable[F t] (Z t)) (hZi : ∀ t, Integrable (Z t) P)
    (hVi : Integrable V P) (a e : Real) (ha : 0 ≤ a) (he : a < e)
    (hEst : ∀ t E, MeasurableSet[F t] E →
      |∫ w in E, Z t w ∂P| ≤ (∫ w in E, |V w| ∂P) + a * P.real E)
    (samples : Nat → NNReal) :
    (e-a) * P.real {w | ∃ i : Nat, e < Z (samples i) w} ≤
      ∫ w, |V w| ∂P := by
  classical
  let S (n : Nat) := (Finset.range n).image samples
  let A (n : Nat) : Set Omega := {w | ∃ t ∈ S n, e < Z t w}
  have hAm : Monotone A := by
    intro n m hnm w hw
    obtain ⟨t,ht,hwt⟩ := hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨samples i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le hnm),rfl⟩,hwt⟩
  have hUnion : (⋃ n : Nat, A n) = {w | ∃ i : Nat, e < Z (samples i) w} := by
    ext w
    simp only [mem_iUnion,mem_setOf_eq]
    constructor
    · rintro ⟨n,t,ht,hw⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i,hw⟩
    · rintro ⟨i,hi⟩
      exact ⟨i+1,samples i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self i),rfl⟩,hi⟩
  have hbound (n : Nat) : (e-a) * P.real (A n) ≤ ∫ w, |V w| ∂P := by
    let B := S n
    let q (i : Nat) : NNReal := if hi : i < B.card then B.orderEmbOfFin rfl ⟨i,hi⟩ else B.sup id
    have hq : Monotone q := by
      intro i j hij
      by_cases hj : j < B.card
      · have hi := hij.trans_lt hj
        simp only [q, dif_pos hi, dif_pos hj]
        exact (B.orderEmbOfFin rfl).monotone (show (⟨i,hi⟩ : Fin B.card) ≤ ⟨j,hj⟩ from hij)
      · rw [show q j = B.sup id by simp [q,hj]]
        by_cases hi : i < B.card
        · simp only [q,dif_pos hi]
          exact Finset.le_sup (f := id) (B.orderEmbOfFin_mem rfl ⟨i,hi⟩)
        · simp [q,hi]
    have hEq : A n = {w | ∃ i ∈ Finset.range B.card, e < Z (q i) w} := by
      ext w
      change (∃ t ∈ B, e < Z t w) ↔ _
      constructor
      · rintro ⟨t,ht,hwt⟩
        obtain ⟨i,hi⟩ : t ∈ Set.range (B.orderEmbOfFin rfl) := by rwa [B.range_orderEmbOfFin rfl]
        exact ⟨i.val,Finset.mem_range.mpr i.isLt,by simpa [q,i.isLt,hi] using hwt⟩
      · rintro ⟨i,hi,hwi⟩
        have hi' := Finset.mem_range.mp hi
        exact ⟨q i,by simpa [q,hi'] using B.orderEmbOfFin_mem rfl ⟨i,hi'⟩,hwi⟩
    rw [hEq]
    exact Kyprianou.Ch06.WorkerC1.finiteGridResidualMaximalBound P (F ∘ q) (hF.comp hq)
      (fun i => hLe (q i)) (Z ∘ q) V (fun i => hZ (q i)) (fun i => hZi (q i))
      hVi a e ha he (fun i => hEst (q i)) B.card
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hAm
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top P (⋃ n, A n))).tendsto.comp hlim
  have hr' : Tendsto (fun n => (e-a)*P.real (A n)) atTop (nhds ((e-a)*P.real (⋃ n,A n))) :=
    tendsto_const_nhds.mul hr
  have hb := le_of_tendsto' hr' hbound
  rwa [hUnion] at hb
