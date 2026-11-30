-- Prove2me | solution 1 for TDudley.dudleyEntropyIntegral_le_sqrtEntropyIntegral_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:31.677176+00:00
-- url     : https://prove2.me/submissions/9ebfa682-d4b6-4be1-894a-1dc0f1527de6

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_bb.hex_79.Thm_TDudley_IsSubsetENet_of_exists_dist
import Theorems.hex_4b.hex_a8.Thm_TDudley_subsetENetCard_antitoneOn_Ioc
import Theorems.hex_db.hex_fc.Thm_TDudley_sqrt_log_subsetENetCard_le_sqrtEntropy_half
import Theorems.hex_d2.hex_ff.Thm_exists_enet_subset_from_half
import Theorems.hex_6a.hex_d9.Thm_sqrtEntropy_anti_eps_of_totallyBounded


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α] {T : Set α}
  (hT_totallyBounded : TotallyBounded T) (h_T_nonempty : T.Nonempty)
  {δ D : ℝ} (hδ : 0 < δ) :
  TDudley.dudleyEntropyIntegral T δ D ≤
    ∫ ε in Set.Icc δ D, sqrtEntropy (ε / 2) T := by
  let f : ℝ → ℝ := fun ε => Real.sqrt (Real.log (TDudley.subsetENetCard T ε))
  let g : ℝ → ℝ := fun ε => sqrtEntropy (ε / 2) T
  have h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ TDudley.IsSubsetENet T u ε := by
    intro ε hε
    obtain ⟨u, hu_net, hu_subset, _⟩ :=
      exists_enet_subset_from_half hε hT_totallyBounded h_T_nonempty
    refine ⟨u, u.finite_toSet, ?_⟩
    exact TDudley.IsSubsetENet.of_exists_dist u.finite_toSet hu_subset
      (fun x hx => by
        have hx_cover := hu_net hx
        rw [mem_iUnion₂] at hx_cover
        obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
        exact ⟨y, hy_mem, mem_closedBall.mp hy_ball⟩)
  have hf_antitone : AntitoneOn f (Set.Icc δ D) := by
    intro x hx y hy hxy
    simp only [f]
    by_cases hy_zero : TDudley.subsetENetCard T y = 0 <;>
      by_cases hx_zero : TDudley.subsetENetCard T x = 0 <;> simp_all +decide
    · exact False.elim <| by
        simpa [hy_zero, hx_zero] using
          TDudley.subsetENetCard_antitoneOn_Ioc h_finite_cov
            ⟨lt_of_lt_of_le hδ hx.1, hx.2⟩
            ⟨lt_of_lt_of_le hδ hy.1, hy.2⟩
            hxy
    · exact Real.sqrt_le_sqrt (Real.log_le_log
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy_zero))
        (Nat.cast_le.mpr
          (TDudley.subsetENetCard_antitoneOn_Ioc h_finite_cov
            ⟨lt_of_lt_of_le hδ hx.1, hx.2⟩
            ⟨lt_of_lt_of_le hδ hy.1, hy.2⟩
            hxy)))
  have hg_antitone : AntitoneOn g (Set.Icc δ D) := by
    intro x hx y hy hxy
    simp only [g]
    exact sqrtEntropy_anti_eps_of_totallyBounded
      (by
        have hx_pos : 0 < x := lt_of_lt_of_le hδ hx.1
        linarith)
      (by linarith : x / 2 ≤ y / 2)
      hT_totallyBounded
  have hf_int : IntegrableOn f (Set.Icc δ D) :=
    hf_antitone.integrableOn_isCompact isCompact_Icc
  have hg_int : IntegrableOn g (Set.Icc δ D) :=
    hg_antitone.integrableOn_isCompact isCompact_Icc
  unfold TDudley.dudleyEntropyIntegral
  change ∫ ε in Set.Icc δ D, f ε ≤ ∫ ε in Set.Icc δ D, g ε
  exact MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Icc
    (fun ε hε_mem =>
      TDudley.sqrt_log_subsetENetCard_le_sqrtEntropy_half
        hT_totallyBounded h_T_nonempty (lt_of_lt_of_le hδ hε_mem.1))
end TDudley
