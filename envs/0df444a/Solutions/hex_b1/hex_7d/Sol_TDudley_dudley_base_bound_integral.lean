-- Prove2me | solution 1 for TDudley.dudley_base_bound_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:50.828042+00:00
-- url     : https://prove2.me/submissions/e08e1360-f2df-4630-bce0-3b9aef98c0c7

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_4b.hex_a8.Thm_TDudley_subsetENetCard_antitoneOn_Ioc
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {T : Set α}
  {D : ℝ} (hD : 0 < D)
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε) :
  2 * D * Real.sqrt (Real.log (subsetENetCard T (D / 2))) ≤
  8 * ∫ x in Set.Icc (D / 4) (D / 2), Real.sqrt (Real.log (subsetENetCard T x)) := by
    
    set f : ℝ → ℝ := fun x => Real.sqrt (Real.log (subsetENetCard T x))
    have hf_nonneg : ∀ x ∈ Set.Ioc 0 D, 0 ≤ f x := by
      exact fun x hx => Real.sqrt_nonneg _
    have hf_antitone : AntitoneOn f (Set.Ioc 0 D) := by
      have hf_antitone : AntitoneOn (fun δ => subsetENetCard T δ) (Set.Ioc 0 D) := by
        apply_rules [ subsetENetCard_antitoneOn_Ioc ];
      intro x hx y hy hxy;
      simp +zetaDelta at *;
      by_cases h : subsetENetCard T y = 0 <;> by_cases h' : subsetENetCard T x = 0 <;> simp_all +decide;
      · exact False.elim <| by
          simpa [h, h'] using hf_antitone ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩ hxy
      · exact Real.sqrt_le_sqrt ( Real.log_le_log ( Nat.cast_pos.mpr ( Nat.pos_of_ne_zero h ) ) ( Nat.cast_le.mpr ( hf_antitone ⟨ hx.1, hx.2 ⟩ ⟨ hy.1, hy.2 ⟩ hxy ) ) );
    
    have h_integral_bound : ∫ x in Set.Icc (D / 4) (D / 2), f x ≥ ∫ x in Set.Icc (D / 4) (D / 2), f (D / 2) := by
      refine' MeasureTheory.setIntegral_mono_on _ _ _ _ <;> norm_num;
      · 
        have hf_antitone_on : AntitoneOn f (Set.Icc (D / 4) (D / 2)) := by
          exact hf_antitone.mono ( fun x hx => ⟨ by linarith [ hx.1 ], by linarith [ hx.2 ] ⟩ );
        exact ( hf_antitone_on.integrableOn_isCompact ( CompactIccSpace.isCompact_Icc ) );
      · intro x hx₁ hx₂; exact hf_antitone ⟨ by linarith, by linarith ⟩ ⟨ by linarith, by linarith ⟩ ( by linarith ) ;
    have hlen : max (D / 2 - D / 4) 0 = D / 4 := by
      rw [max_eq_left]
      · ring_nf
      · nlinarith [hD]
    have h_const :
        ∫ x in Set.Icc (D / 4) (D / 2), f (D / 2) = (D / 4) * f (D / 2) := by
      rw [MeasureTheory.integral_const]
      simp [hlen]
    rw [h_const] at h_integral_bound
    have h_main : 2 * D * f (D / 2) ≤ 8 * ∫ x in Set.Icc (D / 4) (D / 2), f x := by
      nlinarith
    simpa [f, mul_comm, mul_left_comm, mul_assoc] using h_main
end TDudley
