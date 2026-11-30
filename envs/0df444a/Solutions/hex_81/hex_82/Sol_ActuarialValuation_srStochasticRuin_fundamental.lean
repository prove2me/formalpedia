-- Prove2me | solution 1 for ActuarialValuation.srStochasticRuin_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-12T20:56:52.990351+00:00
-- url     : https://prove2.me/submissions/814fb377-15ca-4cdb-ae7e-f1498625d839

import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_83.hex_e9.Def_actuarial_srRuinProbability
import Definitions.hex_4a.hex_79.Def_actuarial_srRuinProbabilityBy
import Definitions.hex_00.hex_e8.Def_actuarial_srLundbergBound
import Definitions.hex_de.hex_b4.Def_actuarial_srStoppedExp
import Definitions.hex_70.hex_0e.Def_actuarial_srStoppedMoment
import Definitions.hex_bd.hex_ce.Def_actuarial_srAdjustment

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open ActuarialValuation

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (lambda beta R u c : ℝ) (W Y : ℕ → Ω → ℝ)
    (hl : 0 < lambda) (hb : 0 < beta) (hc : 0 < c) (hn : lambda < c * beta) (hR : R = srAdjustment lambda c beta)
    (hW : ∀ j, Measurable (W j)) (hY : ∀ j, Measurable (Y j))
    (hint : ∀ N : ℕ, MeasureTheory.Integrable (srStoppedExp R u c W Y N) μ) (hstop : ∀ N, srStoppedMoment μ R u c W Y N ≤ 1) :
    (0 < srAdjustment lambda c beta) ∧ (∀ N, srRuinProbabilityBy μ u c W Y N ≤ srRuinProbability μ u c W Y) ∧
    (srRuinProbability μ u c W Y ≤ srLundbergBound R u) := by
  classical
  have hadj : 0 < srAdjustment lambda c beta := by
    unfold srAdjustment
    exact sub_pos.mpr ((div_lt_iff₀ hc).2 (by nlinarith [hn]))
  have hRpos : 0 < R := by rw [hR]; exact hadj
  have hle (N : ℕ) : srRuinProbabilityBy μ u c W Y N ≤ srRuinProbability μ u c W Y := by
    have hsub : {ω | srRuinBy u c W Y N ω} ⊆ {ω | srEverRuin u c W Y ω} := by
      rintro ω ⟨n, _, hn⟩; exact ⟨n, hn⟩
    have hfin : μ {ω | srEverRuin u c W Y ω} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ _)) (by simp))
    unfold srRuinProbabilityBy srRuinProbability
    exact ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)
  refine ⟨hadj, hle, ?_⟩
  have hfinite_bound (N : ℕ) :
      (μ {ω | srRuinBy u c W Y N ω}).toReal ≤ srLundbergBound R u := by
    have hpoint (ω : Ω) (hr : srRuinBy u c W Y N ω) :
        Real.exp (R * u) ≤ srStoppedExp R u c W Y N ω := by
      have hruin : srRuinBy u c W Y N ω := hr
      rcases hr with ⟨n, hnN, hn⟩
      let hex : ∃ j : ℕ, srRuinAt u c W Y j ω := ⟨n, hn⟩
      have hk_le_n : Nat.find hex ≤ n := by
        by_contra hnot; exact Nat.find_min hex (lt_of_not_ge hnot) hn
      let k : ℕ := Nat.find hex
      have hkN : k ≤ N := le_trans hk_le_n hnN
      have hkFirst : srFirstHit u c W Y k ω :=
        ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
      have hnet : u < srNetLoss c W Y k ω := by
        have hneg : srRuinAt u c W Y k ω := hkFirst.1
        change srSurplus u c W Y k ω < 0 at hneg
        unfold srSurplus at hneg; linarith
      have hExp : Real.exp (R * u) ≤ srExpLoss R c W Y k ω := by
        unfold srExpLoss
        exact le_of_lt ((Real.exp_lt_exp).2 (mul_lt_mul_of_pos_left hnet hRpos))
      have hnonneg (j : ℕ) :
          0 ≤ (if srFirstHit u c W Y j ω then srExpLoss R c W Y j ω else 0) := by
        dsimp [srExpLoss]; positivity
      have hsum :
          (if srFirstHit u c W Y k ω then srExpLoss R c W Y k ω else 0) ≤
            ∑ j ∈ Finset.range (N + 1),
              if srFirstHit u c W Y j ω then srExpLoss R c W Y j ω else 0 := by
        exact Finset.single_le_sum
          (s := Finset.range (N + 1))
          (f := fun j => if srFirstHit u c W Y j ω then srExpLoss R c W Y j ω else 0)
          (a := k) (fun j _ => hnonneg j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))
      have hterm : Real.exp (R * u) ≤
          (if srFirstHit u c W Y k ω then srExpLoss R c W Y k ω else 0) := by
        simpa only [if_pos hkFirst] using hExp
      calc
        Real.exp (R * u) ≤ _ := hterm
        _ ≤ _ := hsum
        _ = srStoppedExp R u c W Y N ω := by simp [srStoppedExp, hruin]
    have hnonneg (ω : Ω) : 0 ≤ srStoppedExp R u c W Y N ω := by
      dsimp [srStoppedExp, srExpLoss]; positivity
    have hf_nonneg : 0 ≤ᵐ[μ] srStoppedExp R u c W Y N :=
      Filter.Eventually.of_forall hnonneg
    have hmarkov :
        Real.exp (R * u) *
            (μ {ω | Real.exp (R * u) ≤ srStoppedExp R u c W Y N ω}).toReal ≤
        srStoppedMoment μ R u c W Y N := by
      have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (μ := μ) (f := srStoppedExp R u c W Y N)
        hf_nonneg (hint N) (Real.exp (R * u))
      simpa only [srStoppedMoment, MeasureTheory.Measure.real] using hm
    have hsubset : {ω | srRuinBy u c W Y N ω} ⊆
        {ω | Real.exp (R * u) ≤ srStoppedExp R u c W Y N ω} := by
      intro ω h; exact hpoint ω h
    have hreal :
        (μ {ω | srRuinBy u c W Y N ω}).toReal ≤
        (μ {ω | Real.exp (R * u) ≤ srStoppedExp R u c W Y N ω}).toReal := by
      simpa only [MeasureTheory.Measure.real] using
        MeasureTheory.measureReal_mono hsubset
    have hεpos : 0 < Real.exp (R * u) := Real.exp_pos _
    have hmul :
        Real.exp (R * u) * (μ {ω | srRuinBy u c W Y N ω}).toReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hreal hεpos.le).trans
        (hmarkov.trans (hstop N))
    have hdiv : (μ {ω | srRuinBy u c W Y N ω}).toReal ≤
        1 / Real.exp (R * u) :=
      (le_div_iff₀ hεpos).2 (by simpa [mul_comm] using hmul)
    unfold srLundbergBound
    calc
      (μ {ω | srRuinBy u c W Y N ω}).toReal
          ≤ 1 / Real.exp (R * u) := hdiv
      _ = Real.exp (-(R * u)) := by simp [Real.exp_neg, one_div]
      _ = Real.exp (-R * u) := by congr 1; ring
  let A : ℕ → Set Ω := fun N => {ω | srRuinBy u c W Y N ω}
  have hmono : Monotone A := by
    intro N M hNM ω hby
    rcases hby with ⟨n, hnN, hn⟩; exact ⟨n, hnN.trans hNM, hn⟩
  have hunion : (⋃ N : ℕ, A N) = {ω | srEverRuin u c W Y ω} := by
    ext ω
    constructor
    · intro hw; obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hw
      rcases hN with ⟨n, hnN, hn⟩
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨n, le_refl n, hn⟩⟩
  have hfinite (N : ℕ) : μ (A N) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt
      (MeasureTheory.measure_mono (Set.subset_univ (A N))) (by simp))
  have hENN (N : ℕ) : μ (A N) ≤ ENNReal.ofReal (srLundbergBound R u) := by
    calc
      μ (A N) = ENNReal.ofReal (μ (A N)).toReal :=
        (ENNReal.ofReal_toReal (hfinite N)).symm
      _ ≤ ENNReal.ofReal (srLundbergBound R u) :=
        ENNReal.ofReal_le_ofReal (hfinite_bound N)
  have hSup : μ {ω | srEverRuin u c W Y ω} ≤
      ENNReal.ofReal (srLundbergBound R u) := by
    rw [← hunion, hmono.measure_iUnion]
    exact iSup_le hENN
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSup
  unfold srRuinProbability
  have hpos : 0 ≤ srLundbergBound R u := by
    unfold srLundbergBound; exact (Real.exp_pos _).le
  simpa only [ENNReal.toReal_ofReal hpos] using hreal
