-- Prove2me | solution 1 for Mata2024.Bridges.switchDiscountEpochProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:51.380525+00:00
-- url     : https://prove2.me/submissions/4773d13c-68f2-4edc-801d-ad708cddc367

import Theorems.hex_6a.hex_64.Thm_Mata2024_Bridges_switchDiscountAtSegment
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ n : ℕ, discount S (epoch S n ω) ω =
      Real.exp (-(∑ k ∈ Finset.range n,S.q (S.state k ω)*(S.hold k ω:ℝ))) := by
  filter_upwards [Mata2024.Bridges.switchDiscountAtSegment S hS i] with ω ho
  intro n
  induction n with
  | zero => simp [epoch,discount]
  | succ n ih =>
    have H := ho n (S.hold n ω) le_rfl
    have he : epoch S (n+1) ω = epoch S n ω+S.hold n ω := by simp [epoch,Finset.sum_range_succ]
    rw [he,H,ih,Finset.sum_range_succ,neg_add,Real.exp_add]
    simp only [neg_mul]
