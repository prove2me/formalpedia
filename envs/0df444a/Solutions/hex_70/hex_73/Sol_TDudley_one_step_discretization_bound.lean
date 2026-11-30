-- Prove2me | solution 1 for TDudley.one_step_discretization_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:38.078092+00:00
-- url     : https://prove2.me/submissions/1e10ec9a-24c5-4ba5-9295-67bec4c6e577

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_4a.hex_b8.Thm_TDudley_IsSubsetENet_exists_near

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
  {X : α → ℝ} {T : Set α} {δ : ℝ}
  {U : Set α} (hU_fin : U.Finite) (hU_subset : U ⊆ T)
  (hU_cover : IsSubsetENet T U δ)
  (u₀ : α) (hu₀ : u₀ ∈ U) :
  globalOsc X T ≤ 2 * localOsc X T δ + 2 * (⨆ u ∈ U, |X u - X u₀|) := by
  by_contra h_contra;
  
  obtain ⟨θ, θ', hθθ', h_ineq⟩ : ∃ θ θ', θ ∈ T ∧ θ' ∈ T ∧ X θ - X θ' > 2 * localOsc X T δ + 2 * ⨆ u ∈ U, |X u - X u₀| := by
    simp +zetaDelta at *;
    convert exists_lt_of_lt_csSup _ h_contra using 1;
    · exact ⟨ fun ⟨ θ, hθ, x, hx, h ⟩ => ⟨ _, ⟨ θ, hθ, x, hx, rfl ⟩, h ⟩, by rintro ⟨ a, ⟨ θ, hθ, x, hx, rfl ⟩, h ⟩ ; exact ⟨ θ, hθ, x, hx, h ⟩ ⟩;
    · exact ⟨ _, ⟨ u₀, hU_subset hu₀, u₀, hU_subset hu₀, rfl ⟩ ⟩;
  
  obtain ⟨πθ, hπθ⟩ : ∃ πθ ∈ U, dist θ πθ ≤ δ := by
    exact IsSubsetENet.exists_near hU_cover hθθ'
  obtain ⟨πθ', hπθ'⟩ : ∃ πθ' ∈ U, dist θ' πθ' ≤ δ := by
    exact IsSubsetENet.exists_near hU_cover h_ineq.1;
  
  have h_triangle : X θ - X θ' ≤ (X θ - X πθ) + (X πθ - X πθ') + (X πθ' - X θ') := by
    linarith
  have h_local_osc : X θ - X πθ ≤ localOsc X T δ ∧ X πθ' - X θ' ≤ localOsc X T δ := by
    refine' ⟨ le_csSup _ _, le_csSup _ _ ⟩;
    · by_cases h_bdd : BddAbove (Set.image (fun p : α × α => X p.1 - X p.2) {p : α × α | p.1 ∈ T ∧ p.2 ∈ T ∧ dist p.1 p.2 ≤ δ});
      · exact ⟨ h_bdd.choose, by rintro x ⟨ y, hy, z, hz, h, rfl ⟩ ; exact h_bdd.choose_spec ⟨ ( y, z ), ⟨ hy, hz, h ⟩, rfl ⟩ ⟩;
      · unfold globalOsc localOsc at h_contra;
        rw [ Real.sSup_of_not_bddAbove ] at h_contra;
        · rw [ Real.sSup_of_not_bddAbove ] at h_contra;
          · exact False.elim <| h_contra <| add_nonneg ( mul_nonneg zero_le_two <| by norm_num ) <| mul_nonneg zero_le_two <| Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _;
          · exact fun ⟨ M, hM ⟩ => h_bdd ⟨ M, Set.forall_mem_image.2 fun p hp => hM ⟨ p.1, hp.1, p.2, hp.2.1, hp.2.2, rfl ⟩ ⟩;
        · rintro ⟨M, hM⟩
          exact h_bdd ⟨M, Set.forall_mem_image.2 fun p hp => hM ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩⟩
    · exact ⟨ θ, hθθ', πθ, hU_subset hπθ.1, hπθ.2, rfl ⟩;
    · by_cases h_bdd : BddAbove (Set.image (fun p : α × α => X p.1 - X p.2) {p : α × α | p.1 ∈ T ∧ p.2 ∈ T ∧ dist p.1 p.2 ≤ δ});
      · exact ⟨ h_bdd.choose, by rintro x ⟨ y, hy, z, hz, h, rfl ⟩ ; exact h_bdd.choose_spec ⟨ ( y, z ), ⟨ hy, hz, h ⟩, rfl ⟩ ⟩;
      · unfold globalOsc localOsc at h_contra;
        rw [ Real.sSup_of_not_bddAbove ] at h_contra;
        · rw [ Real.sSup_of_not_bddAbove ] at h_contra;
          · exact False.elim <| h_contra <| add_nonneg ( mul_nonneg zero_le_two <| by norm_num ) <| mul_nonneg zero_le_two <| Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _;
          · exact fun ⟨ M, hM ⟩ => h_bdd ⟨ M, Set.forall_mem_image.2 fun p hp => hM ⟨ p.1, hp.1, p.2, hp.2.1, hp.2.2, rfl ⟩ ⟩;
        · rintro ⟨M, hM⟩
          exact h_bdd ⟨M, Set.forall_mem_image.2 fun p hp => hM ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩⟩
    · exact ⟨ πθ', hU_subset hπθ'.1, θ', h_ineq.1, by simpa [ dist_comm ] using hπθ'.2, rfl ⟩
  have h_max_abs : X πθ - X πθ' ≤ 2 * ⨆ u ∈ U, |X u - X u₀| := by
    have h_max_abs : |X πθ - X u₀| ≤ ⨆ u ∈ U, |X u - X u₀| ∧ |X πθ' - X u₀| ≤ ⨆ u ∈ U, |X u - X u₀| := by
      have h_bdd_abs : BddAbove (Set.range fun u : α => ⨆ (_ : u ∈ U), |X u - X u₀|) := by
        refine ⟨∑ u ∈ hU_fin.toFinset, |X u - X u₀|, Set.forall_mem_range.2 fun u => ?_⟩
        rw [@ciSup_eq_ite]
        split_ifs with hu
        · exact Finset.single_le_sum (fun u _ => abs_nonneg (X u - X u₀)) (hU_fin.mem_toFinset.mpr hu)
        · exact le_trans (by norm_num) (Finset.sum_nonneg fun u _ => abs_nonneg (X u - X u₀))
      have h_mem_sup (u : α) (hu : u ∈ U) : |X u - X u₀| ≤ ⨆ (_ : u ∈ U), |X u - X u₀| := by
        exact le_ciSup ⟨|X u - X u₀|, Set.forall_mem_range.2 fun _ => le_rfl⟩ hu
      exact ⟨le_trans (h_mem_sup πθ hπθ.1) (le_ciSup h_bdd_abs πθ),
        le_trans (h_mem_sup πθ' hπθ'.1) (le_ciSup h_bdd_abs πθ')⟩
    linarith [ abs_le.mp h_max_abs.1, abs_le.mp h_max_abs.2 ];
  linarith
end TDudley
