-- Prove2me | solution 1 for Mata2024.Bridges.realExponentialEpisodeCounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:14:52.29754+00:00
-- url     : https://prove2.me/submissions/b1608624-0dea-4a9b-a7c2-4fbc151ae6ee

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_15.hex_7b.Thm_Mata2024_Bridges_realExpectationFromNonnegativeSeries
import Theorems.hex_17.hex_38.Thm_Mata2024_Bridges_exponentialClockCumulativeEpisodeCount
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
open scoped Classical
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0<q) (A : ℕ→Ω→WithTop ℝ≥0)
    (hmA : ∀ n,Measurable (fun ω => (A n ω:ℝ≥0∞)))
    (hs : Summable (fun n => ∫ ω,disc q (A n ω) ∂P)) :
    let G (z : Ω×ℝ) := ∑' n,@ite ℝ≥0∞ ((A n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
      (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (A n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
    let μ := P.prod (expMeasure q)
    Measurable G ∧ (∀ᵐ z ∂μ,G z≠⊤) ∧ Integrable (fun z => (G z).toReal) μ ∧
      (∫ z,(G z).toReal ∂μ)=∑' n,∫ ω,disc q (A n ω) ∂P := by
  dsimp only
  have hh (t : WithTop ℝ≥0) : 0≤disc q t ∧ disc q t≤1 := by
    cases t using WithTop.recTopCoe with
    | top => simp [disc]
    | coe s =>
      rw [disc,if_neg (WithTop.coe_ne_top (a:=s)),WithTop.untopD_coe]
      exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) s.coe_nonneg)⟩
  have hm (n : ℕ) : Measurable (fun ω => disc q (A n ω)) :=
    (Noba2021.Bridges.discountContinuous q hq).measurable.comp (hmA n)
  have hI (n : ℕ) : Integrable (fun ω => disc q (A n ω)) P :=
    Integrable.of_bound (hm n).aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
      rw [Real.norm_of_nonneg (hh (A n ω)).1]; exact (hh (A n ω)).2))
  obtain ⟨hmg,hg⟩ := Mata2024.Bridges.exponentialClockCumulativeEpisodeCount P q hq
    (fun n ω => (A n ω : ℝ≥0∞)) hmA
  exact ⟨hmg,Mata2024.Bridges.realExpectationFromNonnegativeSeries _ P _
    hmg.aemeasurable (fun n ω => disc q (A n ω)) hI
    (fun n => ae_of_all _ (fun ω => (hh (A n ω)).1)) hs hg⟩
