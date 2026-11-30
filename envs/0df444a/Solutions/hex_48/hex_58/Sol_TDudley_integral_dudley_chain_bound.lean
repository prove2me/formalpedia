-- Prove2me | solution 1 for TDudley.integral_dudley_chain_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:25.423133+00:00
-- url     : https://prove2.me/submissions/d1ea6623-c3fe-47ec-8918-11c3f0b19b1c

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_2b.hex_df.Thm_TDudley_dudley_chain_bound_pointwise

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
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → α → ℝ}
  {L : ℕ} (hL : 1 ≤ L)
  {U_seq : ℕ → Set α}
  {pi_map : ℕ → α → α}
  (hU_finite : ∀ m, (U_seq m).Finite)
  (h_chain : ∀ m < L, ∀ u ∈ U_seq (m + 1), pi_map m u ∈ U_seq m)
  (h_integrable_1 : Integrable (fun ω => ⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X ω x - X ω y|) P)
  (h_integrable_2 : ∀ k < L - 1, Integrable (fun ω => ⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) P)
  :
  ∫ ω, (⨆ u ∈ U_seq L, ⨆ v ∈ U_seq L, |X ω u - X ω v|) ∂P ≤
  ∫ ω, (⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X ω x - X ω y|) ∂P +
  2 * ∑ k ∈ Finset.range (L - 1), ∫ ω, (⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) ∂P := by
    rw [ ← MeasureTheory.integral_finsetSum ];
    · rw [ ← MeasureTheory.integral_const_mul ];
      rw [ ← MeasureTheory.integral_add ];
      · by_contra h_contra;
        refine' h_contra ( MeasureTheory.integral_mono _ _ fun ω => _ );
        · exact ( by by_contra h; rw [ MeasureTheory.integral_undef h ] at h_contra; exact h_contra <| by exact le_trans ( by norm_num ) <| MeasureTheory.integral_nonneg fun _ => add_nonneg ( by exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ ) <| mul_nonneg zero_le_two <| Finset.sum_nonneg fun _ _ => by exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ );
        · exact MeasureTheory.Integrable.add h_integrable_1 ( MeasureTheory.Integrable.const_mul ( MeasureTheory.integrable_finsetSum _ fun i hi => h_integrable_2 i ( Finset.mem_range.mp hi ) ) _ );
        · 
          have h_pointwise : ∀ u ∈ U_seq L, ∀ v ∈ U_seq L, |X ω u - X ω v| ≤ (⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X ω x - X ω y|) + 2 * ∑ k ∈ Finset.range (L - 1), (⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) := by
            exact fun u a v a_1 => dudley_chain_bound_pointwise hL hU_finite h_chain u a v a_1;
          by_cases hL_empty : U_seq L = ∅;
          · simp [hL_empty];
            exact add_nonneg ( Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ ) ( mul_nonneg zero_le_two ( Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ ) );
          · obtain ⟨u, hu⟩ : ∃ u, u ∈ U_seq L := by
              exact Set.nonempty_iff_ne_empty.2 hL_empty;
            convert ciSup_le fun v => ?_;
            · exact Nonempty.intro (pi_map L (pi_map L u));
            · rw [ @ciSup_eq_ite ];
              split_ifs with hv;
              · convert ciSup_le fun w => ?_;
                · exact Nonempty.intro (pi_map L (pi_map L u));
                · rw [ @ciSup_eq_ite ];
                  split_ifs with hw <;> [ exact h_pointwise _ hv _ hw; exact le_trans ( by norm_num ) ( add_nonneg ( Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ ) ( mul_nonneg zero_le_two ( Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ ) ) ) ];
              · simp +decide [ Real.sSup_empty ];
                exact add_nonneg ( Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ ) ( mul_nonneg zero_le_two ( Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _ ) );
      · exact h_integrable_1;
      · exact MeasureTheory.Integrable.const_mul ( MeasureTheory.integrable_finsetSum _ fun i hi => h_integrable_2 i ( Finset.mem_range.mp hi ) ) _;
    · exact fun k hk => h_integrable_2 k ( Finset.mem_range.mp hk )
end TDudley
