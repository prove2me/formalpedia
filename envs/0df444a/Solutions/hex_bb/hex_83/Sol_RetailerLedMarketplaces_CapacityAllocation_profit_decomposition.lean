-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.profit_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:07:08.200006+00:00
-- url     : https://prove2.me/submissions/731796fa-2f23-4ec7-ae59-f1ec0310c204

import Theorems.hex_86.hex_e2.Thm_RetailerLedMarketplaces_CapacityAllocation_pricing_continuation

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section
attribute [local instance] Classical.propDecidable

namespace RLMDecompAux
open RetailerLedMarketplaces.CapacityAllocation

/-- Explicit fee revenue of `M` when only `T` enters. -/
def E01 (p : Parameters) (v : ℝ) : ℝ := if p.c ≤ (1 - p.f) * v then p.f * v else 0

/-- Explicit duopoly profit of `M`. -/
def E11 (p : Parameters) (v : ℝ) : ℝ :=
  if p.c ≤ (1 - p.f) * v then p.lam * (v - p.c) + (1 - p.lam) * p.f * safePrice p v
  else v - p.c

lemma safePrice_measurable (p : Parameters) : Measurable (safePrice p) := by
  unfold safePrice
  by_cases h : 1 - p.f * (1 - p.lam) = 0
  · simp only [h, if_true]; exact measurable_id
  · simp only [h, if_false, pbarT]; fun_prop

lemma E01_measurable (p : Parameters) : Measurable (E01 p) := by
  unfold E01
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id))
    (by fun_prop) measurable_const

lemma E11_measurable (p : Parameters) : Measurable (E11 p) := by
  unfold E11
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id))
    (by have := safePrice_measurable p; fun_prop) (by fun_prop)

lemma om00 (p : Parameters) (v : ℝ) : outcomeM p v false false = 0 := by simp [outcomeM]

lemma om10 (p : Parameters) (v : ℝ) (hv : p.c ≤ v) : outcomeM p v true false = v - p.c :=
  (RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p v hv).2.2.1

lemma om01 (p : Parameters) (v : ℝ) (hv : p.c ≤ v) : outcomeM p v false true = E01 p v := by
  have hr := RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p v hv
  unfold E01
  by_cases hV : Viable p v
  · rw [if_pos (show p.c ≤ (1 - p.f) * v from hV)]; exact (hr.2.2.2.2.1 hV).2.2.2.1
  · rw [if_neg (show ¬ p.c ≤ (1 - p.f) * v from hV)]; exact (hr.2.2.2.2.2.1 hV).2.2.2.2.1

lemma om11 (p : Parameters) (v : ℝ) (hv : p.c ≤ v) : outcomeM p v true true = E11 p v := by
  have hr := RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p v hv
  unfold E11
  by_cases hV : Viable p v
  · rw [if_pos (show p.c ≤ (1 - p.f) * v from hV)]; exact (hr.2.2.2.2.1 hV).2.2.2.2.2.2.2.1
  · rw [if_neg (show ¬ p.c ≤ (1 - p.f) * v from hV)]; exact (hr.2.2.2.2.2.1 hV).2.2.2.2.2

lemma gain_nonneg (p : Parameters) (hsteer : 1 / 2 ≤ p.lam) (v : ℝ) (hv : p.c ≤ v) :
    0 ≤ E11 p v - E01 p v := by
  have l1 : p.lam ≤ 1 := p.steering_range.2
  have f0 : 0 ≤ p.f := p.fee_range.1
  have f1 : p.f ≤ 1 := p.fee_range.2
  have c0 : 0 ≤ p.c := p.cost_nonneg
  unfold E11 E01
  by_cases hV : p.c ≤ (1 - p.f) * v
  · rw [if_pos hV, if_pos hV]
    have hD : 0 < 1 - p.f * (1 - p.lam) := by nlinarith
    have hs : safePrice p v = pbarT p.c p.f p.lam v := by
      unfold safePrice; rw [if_neg hD.ne']
    have e : safePrice p v * (1 - p.f * (1 - p.lam)) = p.lam * v + p.c * (1 - p.lam) := by
      rw [hs, pbarT, div_mul_cancel₀ _ hD.ne']
    have key : (p.lam * (v - p.c) + (1 - p.lam) * p.f * safePrice p v - p.f * v) *
        (1 - p.f * (1 - p.lam)) = ((1 - p.f) * v - p.c) * (p.lam - p.f * (1 - p.lam)) := by
      linear_combination (1 - p.lam) * p.f * e
    have h2 : 0 ≤ ((1 - p.f) * v - p.c) * (p.lam - p.f * (1 - p.lam)) :=
      mul_nonneg (by linarith) (by nlinarith)
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_neg_of_pos hcon hD
    linarith
  · rw [if_neg hV, if_neg hV]; linarith

end RLMDecompAux

open RLMDecompAux RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) (hsteer : 1 / 2 ≤ p.lam) (d : ProductLaw p.c)
    (e : Set ℝ) (he : MeasurableSet e) (hec : e ⊆ Ici p.c) :
    Measurable (fun v => if v ∈ e then entryGain p v else piSBM p.c v) ∧
    (∀ v ∈ Ici p.c, 0 ≤ (if v ∈ e then entryGain p v else piSBM p.c v)) ∧
    ∀ a : Set ℝ, MeasurableSet a → a ⊆ Ici p.c →
      Measurable (fun v => outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) ∧
      (∀ v ∈ Ici p.c, 0 ≤ outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) ∧
      totalProfit p d e a = totalProfit p d e ∅ +
        ∫⁻ v in a, ENNReal.ofReal (if v ∈ e then entryGain p v else piSBM p.c v) ∂d.measure := by
  have hgainF : (fun v => if v ∈ e then entryGain p v else piSBM p.c v) =
      fun v => if v ∈ e then E11 p v - E01 p v else v - p.c := by
    funext v
    by_cases hv : v ∈ e
    · have hc : p.c ≤ v := hec hv
      simp only [hv, if_true, entryGain, om11 p v hc, om01 p v hc]
    · simp [hv, piSBM]
  have hgain_nn : ∀ v ∈ Ici p.c, 0 ≤ (if v ∈ e then entryGain p v else piSBM p.c v) := by
    intro v hv
    have hc : p.c ≤ v := hv
    have := congrFun hgainF v
    rw [this]
    split_ifs
    · exact gain_nonneg p hsteer v hc
    · linarith
  have hout : ∀ a : Set ℝ, a ⊆ Ici p.c →
      (fun v => outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) =
        fun v => if v ∈ a then (if v ∈ e then E11 p v else v - p.c)
          else (if v ∈ e then E01 p v else 0) := by
    intro a hac
    funext v
    by_cases ha : v ∈ a <;> by_cases hv : v ∈ e <;> simp only [ha, hv, decide_true, decide_false,
      if_true, if_false]
    · exact om11 p v (hac ha)
    · exact om10 p v (hac ha)
    · exact om01 p v (hec hv)
    · exact om00 p v
  have hmeas_out : ∀ a : Set ℝ, MeasurableSet a → a ⊆ Ici p.c →
      Measurable (fun v => outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) := by
    intro a ha hac
    rw [hout a hac]
    exact Measurable.ite ha (Measurable.ite he (E11_measurable p) (by fun_prop))
      (Measurable.ite he (E01_measurable p) measurable_const)
  refine ⟨?_, hgain_nn, ?_⟩
  · rw [hgainF]
    exact Measurable.ite he ((E11_measurable p).sub (E01_measurable p)) (by fun_prop)
  intro a ha hac
  have hnn : ∀ v ∈ Ici p.c, ∀ m t : Bool, 0 ≤ outcomeM p v m t := fun v hv m t =>
    ((RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p v hv).2.2.2.2.2.2 m t).1
  refine ⟨hmeas_out a ha hac, fun v hv => hnn v hv _ _, ?_⟩
  -- pointwise decomposition
  have hpt : ∀ v, ENNReal.ofReal (outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) =
      ENNReal.ofReal (outcomeM p v false (decide (v ∈ e))) +
        a.indicator (fun v => ENNReal.ofReal
          (if v ∈ e then entryGain p v else piSBM p.c v)) v := by
    intro v
    by_cases hva : v ∈ a
    · have hc : p.c ≤ v := hac hva
      rw [indicator_of_mem hva]
      simp only [hva, decide_true]
      rw [← ENNReal.ofReal_add (hnn v hc _ _) (hgain_nn v hc)]
      congr 1
      by_cases hv : v ∈ e
      · simp only [hv, decide_true, if_true, entryGain]; ring
      · simp only [hv, decide_false, if_false, piSBM, om00, om10 p v hc]; ring
    · rw [indicator_of_notMem hva, add_zero]
      simp [hva]
  have h0 : totalProfit p d e ∅ =
      ∫⁻ v, ENNReal.ofReal (outcomeM p v false (decide (v ∈ e))) ∂d.measure := by
    unfold totalProfit
    congr 1
    funext v
    simp
  have H : Measurable (fun v => ENNReal.ofReal (outcomeM p v false (decide (v ∈ e)))) := by
    have := (hmeas_out ∅ MeasurableSet.empty (empty_subset _)).ennreal_ofReal
    simpa using this
  rw [h0]
  unfold totalProfit
  simp_rw [hpt]
  rw [← lintegral_indicator ha]
  exact lintegral_add_left H _
