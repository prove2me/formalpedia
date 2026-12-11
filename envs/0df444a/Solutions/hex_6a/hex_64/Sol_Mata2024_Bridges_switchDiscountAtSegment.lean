-- Prove2me | solution 1 for Mata2024.Bridges.switchDiscountAtSegment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:46:32.081876+00:00
-- url     : https://prove2.me/submissions/c73a31a2-7953-4e2b-ae5c-3739f7fb4ff5

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Theorems.hex_c1.hex_46.Thm_Mata2024_Bridges_hazardDiscountAtSplit
import Theorems.hex_3e.hex_ff.Thm_Mata2024_Bridges_constantRateThroughEndpoint
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ (n : ℕ) (u : ℝ≥0), u ≤ S.hold n ω →
      discount S (epoch S n ω+u) ω = discount S (epoch S n ω) ω *
        Real.exp (-(S.q (S.state n ω))*(u:ℝ)) := by
  obtain ⟨a,b,ha,hb,hD⟩ := Mata2024.Bridges.switchDiscountBound S hS
  filter_upwards [hD i,hS.2.2.2.2.2.2.1 i,
    Mata2024.Bridges.switchEpochBracket S hS i] with ω hd hP hE
  intro n u hu
  let k (t : ℝ) := S.q (S.H t.toNNReal ω)
  let t : ℝ := epoch S n ω
  let r := S.q (S.state n ω)
  have hk : Measurable k := hd.1
  have hkb (s : ℝ) : a ≤ k s ∧ k s ≤ b := hb _
  have hloc : LocallyIntegrable k volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    exact Integrable.of_bound hk.aestronglyMeasurable b (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hkb s).1)]
      exact (hkb s).2)
  have hsplit (s : ℝ) (hs : s ∈ Ico (0:ℝ) (u:ℝ)) : k (t+s) = r := by
    have hsR : (t+s).toNNReal = epoch S n ω+s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add,Real.coe_toNNReal _ (add_nonneg (epoch S n ω).coe_nonneg hs.1),
        Real.coe_toNNReal _ hs.1]
    have hs' : s.toNNReal < u := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1]
      exact hs.2
    have hBr : segmentIndex S (t+s).toNNReal ω = n := by
      apply (hE.2.2.2.2 _ n).mpr
      rw [hsR]
      have hnext : epoch S (n+1) ω = epoch S n ω+S.hold n ω := by simp [epoch,Finset.sum_range_succ]
      rw [hnext]
      exact ⟨le_self_add,add_lt_add_right (hs'.trans_le hu) _⟩
    change S.q (S.H (t+s).toNNReal ω) = r
    rw [(hP.2.2.2 _).1,hBr]
  have H := Mata2024.Bridges.hazardDiscountAtSplit k hloc t (u:ℝ)
  rw [Mata2024.Bridges.constantRateThroughEndpoint (fun s => k (t+s)) r (u:ℝ) u.coe_nonneg hsplit] at H
  simpa only [discount,NNReal.coe_add,neg_mul] using H
