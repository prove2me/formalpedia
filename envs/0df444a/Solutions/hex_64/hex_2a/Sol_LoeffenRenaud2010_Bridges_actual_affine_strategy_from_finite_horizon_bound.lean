-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_strategy_from_finite_horizon_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:21:21.785404+00:00
-- url     : https://prove2.me/submissions/fe792940-c502-486a-94e8-771202c5c538

import Theorems.hex_ea.hex_e7.Thm_LoeffenRenaud2010_Bridges_discounted_terminal_surrogate_limit
import Theorems.hex_00.hex_01.Thm_AvramDividend_Classical_avram_limit2_original_strict_positive_integer_horizon_exhaustion
import Theorems.hex_f1.hex_4b.Thm_LoeffenRenaud2010_Bridges_actual_finite_terminal_value_split
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hq : 0 < q) (hx : 0 ≤ x)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D) (v : ℝ)
    (hZ : Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P)
    (hBudget : ∀ n : ℕ,
      ((∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (((n+1 : ℕ) : ℝ)),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω) ∂P) : EReal) +
      (fun r : ℝ => (r : EReal))
        ((∫ ω, ({w | ruinTime X x D w ≤ ((n+1 : ℕ) : ℝ≥0∞)} : Set Ω).indicator
            (LoeffenRenaud2010.discountedTerminal X q x S K D) ω ∂P) -
          |S| * Real.exp (-(q*((n+1 : ℕ):ℝ)))) ≤ (v : EReal)) :
    LoeffenRenaud2010.strategyValue X q x S K D ≤ (v : EReal) := by
  let Z := LoeffenRenaud2010.discountedTerminal X q x S K D
  let A (n : ℕ) := {w | ruinTime X x D w ≤ ((n+1 : ℕ) : ℝ≥0∞)}
  let C (n : ℕ) := ∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (((n+1 : ℕ) : ℝ)),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω) ∂P
  let r (n : ℕ) := |S| *Real.exp (-(q*((n+1 : ℕ):ℝ)))
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le (AvramDividend.Classical.ruinTime_measurable X x D hD.1) measurable_const
  have hm : Monotone A := by
    intro i j hij w hwi
    change ruinTime X x D w ≤ ((i+1 : ℕ) : ℝ≥0∞) at hwi
    exact hwi.trans (Nat.cast_le.mpr (Nat.add_le_add_right hij 1))
  have hz0 : ∀ w ∉ ⋃ n, A n, Z w = 0 := by
    intro w hw
    have H : ruinTime X x D w = ⊤ := by
      by_contra ht
      obtain ⟨n,hn⟩ := exists_nat_ge ((ruinTime X x D w).toNNReal)
      have hh : ruinTime X x D w ≤ (n : ℝ≥0∞) := by
        simpa [ENNReal.coe_toNNReal ht] using (ENNReal.coe_le_coe.mpr hn)
      exact hw (mem_iUnion.mpr ⟨n,hh.trans (Nat.cast_le.mpr (Nat.le_succ n))⟩)
    simp [Z,LoeffenRenaud2010.discountedTerminal,H]
  have hCm : Monotone C := by
    intro i j hij
    apply lintegral_mono
    intro w
    exact lintegral_mono_set (inter_subset_inter_right _ (Iio_subset_Iio (by exact_mod_cast Nat.add_le_add_right hij 1)))
  have hCL : Tendsto C atTop (𝓝 (dividendValue X q x D)) := by
    rw [AvramDividend.Classical.avram_limit2_original_strict_positive_integer_horizon_exhaustion X q x D hD]
    exact tendsto_atTop_iSup hCm
  have hNat : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))) atTop atTop := by
    have H : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp H
  have hN : Tendsto (fun n : ℕ => -(q*(((n+1 : ℕ):ℝ)))) atTop atBot := by
    exact tendsto_neg_atTop_atBot.comp (hNat.const_mul_atTop hq)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (Real.tendsto_exp_atBot.comp hN).const_mul |S|
  rw [LoeffenRenaud2010.Bridges.actual_finite_terminal_value_split X q x S K hx D hZ]
  exact LoeffenRenaud2010.Bridges.discounted_terminal_surrogate_limit P Z hZ A hA hm hz0
    C (dividendValue X q x D) hCL r hr v hBudget
