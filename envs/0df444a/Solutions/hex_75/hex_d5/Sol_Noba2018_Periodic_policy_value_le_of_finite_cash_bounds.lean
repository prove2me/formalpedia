-- Prove2me | solution 1 for Noba2018.Periodic.policy_value_le_of_finite_cash_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:04:31.224858+00:00
-- url     : https://prove2.me/submissions/b2f97869-8d1d-4adc-910d-c4429ce5b802

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Monotone convergence of the discounted cash sums. The ruin tie stays in both
the finite-horizon and full-horizon expressions. No condition on the terminal
value at a large time is required for verification by a nonnegative test. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (C : ℝ≥0∞)
    (hT : ∀ n, Measurable (T n)) (ha : ∀ n, Measurable (a n))
    (hR : Measurable (ruin L x T a))
    (hbound : ∀ t : ℝ≥0,
      (∫⁻ ω, (∑' n, if T n ω ≤ t ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) ∂P) ≤ C) :
    policyValue L q x T a ≤ C := by
  let G := fun n ω =>
    if (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0
  let H := fun (k n : ℕ) ω => if T n ω ≤ (k : ℝ≥0) then G n ω else 0
  have hmG (n : ℕ) : Measurable (G n) := by
    refine Measurable.ite (measurableSet_le ?_ hR) ?_ measurable_const
    · exact measurable_coe_nnreal_ennreal.comp (hT n)
    · exact ((Real.measurable_exp.comp
        (measurable_const.mul (measurable_subtype_coe.comp (hT n)))).mul (ha n)).ennreal_ofReal
  have hmH (k n : ℕ) : Measurable (H k n) :=
    Measurable.ite (measurableSet_le (hT n) measurable_const) (hmG n) measurable_const
  have hmono (n : ℕ) : Monotone (fun k => H k n) := by
    intro i j hij ω
    dsimp [H]
    by_cases h : T n ω ≤ (i : ℝ≥0)
    · rw [if_pos h, if_pos (h.trans (Nat.cast_le.mpr hij))]
    · rw [if_neg h]
      exact zero_le
  have hm (k : ℕ) : Measurable (fun ω => ∑' n, H k n ω) :=
    Measurable.tsum (fun n => hmH k n)
  have he (ω : Ω) : (∑' n, G n ω) = ⨆ k : ℕ, ∑' n, H k n ω := by
    refine le_antisymm ?_ (iSup_le fun k => ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have he (s : Finset ℕ) : ∃ k : ℕ, ∀ n ∈ s, T n ω ≤ (k : ℝ≥0) := by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert i s hi ih =>
          obtain ⟨ki,hki⟩ := exists_nat_ge (T i ω)
          obtain ⟨ks,hks⟩ := ih
          refine ⟨max ki ks,fun n hn => ?_⟩
          rcases Finset.mem_insert.1 hn with rfl | hn
          · exact hki.trans (Nat.cast_le.mpr (le_max_left _ _))
          · exact (hks n hn).trans (Nat.cast_le.mpr (le_max_right _ _))
      obtain ⟨k,hk⟩ := he s
      refine le_iSup_of_le k ?_
      have heq : (∑ n ∈ s, G n ω) = ∑ n ∈ s, H k n ω :=
        Finset.sum_congr rfl fun n hn => by simp [H, hk n hn]
      rw [heq]
      exact ENNReal.sum_le_tsum s
    · dsimp [H]
      split
      · exact le_rfl
      · exact zero_le
  calc
    policyValue L q x T a = ∫⁻ ω, ∑' n, G n ω ∂P := rfl
    _ = ∫⁻ ω, ⨆ k : ℕ, ∑' n, H k n ω ∂P := lintegral_congr he
    _ = ⨆ k : ℕ, ∫⁻ ω, ∑' n, H k n ω ∂P :=
      lintegral_iSup hm (fun i j hij ω => ENNReal.tsum_le_tsum fun n => hmono n hij ω)
    _ ≤ C := by
      refine iSup_le fun k => ?_
      simpa only [H,G, ite_and] using hbound (k : ℝ≥0)


