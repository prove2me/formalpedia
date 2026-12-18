-- Prove2me | solution 1 for ScreeningFrontiers.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:34.383481+00:00
-- url     : https://prove2.me/submissions/19ecd5ef-f2e1-4274-93de-f06d8fc273ec

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Theorems.hex_8e.hex_1c.Thm_ScreeningFrontiers_downward_approx
import Theorems.hex_88.hex_b8.Thm_ScreeningFrontiers_chain_optimum_exists

open MeasureTheory Set ScreeningFrontiers

theorem solution (A T : Set ℝ) (hA : IsCompact A) (hT : IsCompact T) (v : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (A ×ˢ T))
    (hmono : ∀ a ∈ A, MonotoneOn (v a) T)
    (hsid : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v a' t - v a t < v a' t' - v a t')
    (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive T μ lam)
    (m : Mech ℝ) (hreg : Regular v μ m) (hran : RangeIn T A m)
    (hdic : DownwardIC v T m) (hir : IR v T m) :
    ∃ m' : Mech ℝ, Feasible v T A μ m' ∧ objective v μ lam m ≤ objective v μ lam m' := by
  have hTne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := hμ.2
    rw [h, Set.compl_empty] at h1
    have := hμ.1
    simp at h1
  obtain ⟨t0, ht0⟩ := hTne
  have hAne : A.Nonempty := ⟨m.alloc t0, hran t0 ht0⟩
  obtain ⟨ms, hms, hopt⟩ := chain_optimum_exists T hT μ hμ lam hlam v A hA hAne hcont hmono id
    continuous_id.continuousOn (injOn_id A) (fun y hy y' hy' h t ht t' ht' htt' => hsid y hy y' hy' h t ht t' ht' htt')
  refine ⟨ms, hms, ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m', hm', hle⟩ := downward_approx A T hA hT v hcont hmono hsid μ hμ lam hlam m hreg hran
    hdic hir (ε / 2) (by linarith)
  have := hopt m' hm'
  linarith
