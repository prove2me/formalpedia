-- Prove2me | solution 1 for Noba2018.Periodic.periodic_classical_domination
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:23:53.222061+00:00
-- url     : https://prove2.me/submissions/749b5273-a163-475f-b655-369efb219db6

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_6a.hex_98.Thm_Noba2018_Periodic_paid_jump_at_epoch
import Theorems.hex_20.hex_ce.Thm_Noba2018_Periodic_scaled_paid_preserves_funded_endpoint
import Theorems.hex_1a.hex_6c.Thm_Noba2018_Periodic_classical_scaled_periodic_admissible
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_2b.hex_42.Thm_Noba2018_Periodic_policy_paid_adapted
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

/-- Countable disjoint payment atoms give a lower bound for the full
Stieltjes integral. No exact full atomic reconstruction is required. -/
private theorem atom_payment_integral_lower
    (μ : Measure ℝ) (S : Set ℝ) (v : ℝ → ℝ≥0∞)
    (u : ℕ → ℝ) (hu : Function.Injective u) :
    (∑' n, if u n ∈ S then v (u n) * μ {u n} else 0) ≤ ∫⁻ y in S, v y ∂μ := by
  let μ' := μ.restrict S
  have hd : Pairwise (fun i j => Disjoint ({u i} : Set ℝ) {u j}) := by
    intro i j hij
    exact disjoint_singleton.mpr (fun h => hij (hu h))
  have he (n : ℕ) :
      ∫⁻ y in {u n}, v y ∂μ' = if u n ∈ S then v (u n) * μ {u n} else 0 := by
    rw [lintegral_singleton]
    unfold μ'
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    by_cases h : u n ∈ S
    · simp [h,Set.singleton_inter_of_mem]
    · simp [h]
  rw [← tsum_congr he, ← lintegral_iUnion (fun _ => measurableSet_singleton _) hd]
  exact setLIntegral_le_lintegral _ _

/-- Scaled classical strategy values dominate the same fixed fraction of
periodic value, retaining funded ruin-endpoint payments by strict preservation. -/
private theorem scaled_periodic_policy_value_lower
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r q x c : ℝ) (hx : 0 ≤ x) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ha : IsPolicy L x T a) (hPaid : Adapted 𝓕 (paid T a)) :
    ENNReal.ofReal c * policyValue L q x T a ≤ valueFunction L q x := by
  obtain ⟨D,hD,hDeq⟩ :=
    classical_scaled_periodic_admissible L hL r x c hx hc0 hc1.le T hT a ha hPaid
  refine le_trans ?_ (le_iSup_of_le D (le_iSup_of_le hD le_rfl))
  unfold policyValue dividendValue
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hDeq,ha.2.1] with ω hω hA
  let S := paymentTimes (ruinTime L x D ω)
  let μ := dividendMeasure D ω
  let u := fun n => ((T n ω : ℝ≥0) : ℝ)
  let v := fun y : ℝ => ENNReal.ofReal (Real.exp (-(q*y)))
  have hc : Function.Injective u := fun i j h => (hT.2.2.1 ω).2.1.injective (NNReal.coe_injective h)
  have hruin : ruinTime L x D ω = ruinTime L x (fun t w => c * paidBefore T a t w) ω := by
    unfold ruinTime
    refine iInf_congr fun t => ?_
    have he : riskProcess L x D t ω =
        riskProcess L x (fun t w => c * paidBefore T a t w) t ω := by
      unfold riskProcess
      rw [(hω t).1]
    simp only [he]
  refine le_trans ?_ (atom_payment_integral_lower μ S v u hc)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : (T n ω : ℝ≥0∞) ≤ ruin L x T a ω
  · rw [if_pos hn]
    by_cases hp : 0 < a n ω
    · have hlt : (T n ω : ℝ≥0∞) < ruinTime L x D ω := by
        rw [hruin]
        exact scaled_paid_preserves_funded_endpoint L r x c hc0 hc1 T hT
          a ω n (fun n => (hA n).1) hp (hA n).2 hn
      have hmem : u n ∈ S := by
        refine ⟨(T n ω).2,Or.inr ?_⟩
        simpa [u] using hlt
      have hAtom : μ {u n} = ENNReal.ofReal (c*a n ω) := by
        unfold u μ
        rw [dividendMeasure_singleton_eq_rightLimit_sub D hD.1,
          (hω _).1,(hω _).2,paid_jump_at_epoch T a ω (hT.2.2.1 ω).2.1 n]
        congr 1
        ring
      rw [if_pos hmem,hAtom]
      unfold v u
      rw [← ENNReal.ofReal_mul hc0,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring_nf
      exact le_rfl
    · have hz : a n ω = 0 := le_antisymm (le_of_not_gt hp) (hA n).1
      simp [hz]
  · simp [hn]

private theorem periodic_classical_domination_of_paid_adapted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) (q : ℝ)
    (hPaid : ∀ x a, IsPolicy L x T a → Adapted 𝓕 (paid T a)) :
    ∀ x ≥ 0, optimalValue L q x T ≤ valueFunction L q x := by
  intro x hx
  unfold optimalValue
  refine iSup_le fun a => iSup_le fun ha => ?_
  apply ENNReal.le_of_forall_lt_one_mul_le
  intro c hc
  have hn : c ≠ ⊤ := ne_of_lt (hc.trans ENNReal.one_lt_top)
  have hlt : c.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hn ENNReal.one_ne_top).2 hc
  rw [← ENNReal.ofReal_toReal hn]
  exact scaled_periodic_policy_value_lower L hL r q x c.toReal hx
    ENNReal.toReal_nonneg hlt T hT a ha (hPaid x a ha)

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (q : ℝ) (hq : 0 < q) :
    ∀ x ≥ 0, optimalValue L q x T ≤ valueFunction L q x := by
  apply periodic_classical_domination_of_paid_adapted L hL r T hT q
  exact fun x a ha => policy_paid_adapted L hL x T a ha (observation_measurability L hL r T hT).2.1
