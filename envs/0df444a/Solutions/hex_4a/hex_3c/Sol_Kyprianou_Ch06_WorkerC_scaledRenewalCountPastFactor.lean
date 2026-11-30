-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.scaledRenewalCountPastFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:47:41.005402+00:00
-- url     : https://prove2.me/submissions/478465cf-19d8-4a91-a3d7-1c74ac8f5cd4

import Theorems.hex_2d.hex_69.Thm_Kyprianou_Ch06_WorkerC_exponentialMarksUnitScaling
import Theorems.hex_db.hex_7c.Thm_AvramDividend_Classical_avram_a06_positive_future_count_factor_from_ae_history
import Theorems.hex_51.hex_83.Thm_AvramDividend_Classical_avram_a06_zero_future_factor_from_ae_history
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Future renewal-count increments factor from every event in the whole
past count history, for arbitrary positive exponential rate. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (hM : ∀ i, Measurable (M i))
    (hI : iIndepFun M P) (a : NNReal) (ha : 0 < a)
    (hExp : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(a : Real) * (t : Real))))
    (N : NNReal → Omega → Nat) (hN : ∀ t, Measurable (N t))
    (hTh : ∀ᵐ w ∂P, ∀ t n, n < N t w ↔
      (∑ i ∈ Finset.range (n+1), M i w) ≤ t)
    (s t : NNReal) (H : Set Omega)
    (hH : @MeasurableSet Omega
      (MeasurableSpace.comap (fun w (u : Iic s) => N u.1 w) inferInstance) H)
    (k : Nat) :
    P (H ∩ {w | N (s+t) w - N s w = k}) =
      P H * P {w | N (s+t) w - N s w = k} := by
  classical
  let W : Nat → Omega → Real := fun i w => ((a*M i w : NNReal) : Real)
  obtain ⟨hW,hWI,hWL⟩ := Kyprianou.Ch06.WorkerC.exponentialMarksUnitScaling P M hM hI a ha hExp
  change (∀ i, Measurable (W i)) at hW
  change iIndepFun W P at hWI
  change ∀ i, HasLaw (W i) (expMeasure 1) P at hWL
  let R (w : Omega) (u : Real) := if 0 ≤ u then N (u.toNNReal/a) w else 0
  have hR (u : Real) : Measurable (fun w => R w u) := by
    by_cases hu : 0 ≤ u
    · simpa [R,hu] using hN (u.toNNReal/a)
    · simpa [R,hu] using (measurable_const : Measurable (fun _ : Omega => (0 : Nat)))
  have hThR : ∀ᵐ w ∂P, ∀ u : Real, ∀ k, k < R w u ↔
      (∑ i ∈ Finset.range (k+1), W i w) ≤ u := by
    filter_upwards [hTh] with w hw
    intro u k
    by_cases hu : 0 ≤ u
    · simp only [R,if_pos hu]
      rw [hw,le_div_iff₀ ha]
      change (∑ i ∈ Finset.range (k+1), M i w)*a ≤ u.toNNReal ↔ _
      rw [mul_comm,Finset.mul_sum]
      rw [← NNReal.coe_le_coe,NNReal.coe_sum,Real.coe_toNNReal _ hu]
    · simp only [R,if_neg hu,Nat.not_lt_zero,false_iff]
      have hsum : 0 ≤ ∑ i ∈ Finset.range (k+1), W i w := by
        apply Finset.sum_nonneg
        intro i _
        exact NNReal.coe_nonneg _
      exact fun h => hu (hsum.trans h)
  have he (v : NNReal) (w : Omega) : R w ((a*v : NNReal) : Real) = N v w := by
    simp only [R,NNReal.coe_nonneg,if_pos,Real.toNNReal_coe]
    rw [mul_comm,mul_div_cancel_right₀ _ (ne_of_gt ha)]
  let clock : Real := ((a*s : NNReal) : Real)
  let dt : Real := ((a*t : NNReal) : Real)
  have hsum : clock+dt = ((a*(s+t) : NNReal) : Real) := by simp [clock,dt,mul_add]
  let f : (Iic clock → Nat) → (Iic s → Nat) := fun z u =>
    z ⟨((a*u.1 : NNReal) : Real),by
      exact_mod_cast (mul_le_mul_iff_right₀ ha).2 u.2⟩
  have hf : Measurable f := measurable_pi_lambda _ (fun u => measurable_pi_apply _)
  have hHist : (fun w (u : Iic s) => N u.1 w) =
      f ∘ (fun w (r : Iic clock) => R w r.1) := by
    funext w u
    exact (he u.1 w).symm
  have hHistR : @MeasurableSet Omega
      (MeasurableSpace.comap (fun w (r : Iic clock) => R w r.1) inferInstance) H := by
    obtain ⟨A,hA,rfl⟩ := hH
    rw [hHist]
    exact ⟨f ⁻¹' A,hf hA,rfl⟩
  have hHm : MeasurableSet H := by
    obtain ⟨A,hA,rfl⟩ := hH
    exact (measurable_pi_lambda _ (fun u : Iic s => hN u.1)) hA
  have hE : {w | R w (clock+dt)-R w clock = k} =
      {w | N (s+t) w-N s w = k} := by
    ext w
    simp only [mem_setOf_eq,hsum,clock,he]
  by_cases hk : 0 < k
  · have h := AvramDividend.Classical.avram_a06_positive_future_count_factor_from_ae_history
      W hW hWI hWL R hThR clock (NNReal.coe_nonneg _) (hR clock)
      H hHm hHistR dt (NNReal.coe_nonneg _) k hk
    change P (H ∩ {w | R w (clock+dt)-R w clock = k}) =
      P H * P {w | R w (clock+dt)-R w clock = k} at h
    rw [hE] at h
    exact h
  · have hk0 : k = 0 := by omega
    subst k
    have h := AvramDividend.Classical.avram_a06_zero_future_factor_from_ae_history
      W hW hWI hWL R hThR clock (NNReal.coe_nonneg _) (hR clock)
      H hHm hHistR dt (NNReal.coe_nonneg _)
    have hU := AvramDividend.Classical.avram_a06_zero_future_factor_from_ae_history
      W hW hWI hWL R hThR clock (NNReal.coe_nonneg _) (hR clock)
      univ MeasurableSet.univ MeasurableSet.univ dt (NNReal.coe_nonneg _)
    change P (H ∩ {w | R w (clock+dt)-R w clock = 0}) = _ at h
    have hMass : P {w | R w (clock+dt)-R w clock = 0} =
        ENNReal.ofReal (Real.exp (-dt)) := by
      simpa only [mem_univ,true_and,measure_univ,one_mul] using hU
    rw [← hMass,hE] at h
    exact h
