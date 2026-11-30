-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exp_apply_mem_topologicalClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:50:00.603365+00:00
-- url     : https://prove2.me/submissions/9be65554-13a6-4055-babf-e24c035d55d0

import Definitions.hex_b8.hex_e4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Analytic
import Definitions.hex_1e.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ClosureK
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_97.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ExistsExpEqOfMemKset
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Theorems.hex_c3.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_closure_actM_pow_mem_genSub
import Theorems.hex_7e.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_orbit_hasSum_taylor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V) {c : ℝ}
    (hc : ∀ v ∈ V, casimir E v = (c : ℂ) • v) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : inP ε X) {v : D} (hv : v ∈ genSub E V) :
    σ (NormedSpace.exp X) (v : H) ∈ ((genSub E V).map D.subtype).topologicalClosure := by
  have hSc : IsClosed ((((genSub E V).map D.subtype).topologicalClosure : Submodule ℂ H) : Set H) :=
    ((genSub E V).map D.subtype).isClosed_topologicalClosure
  have hsub : ∀ w : D, w ∈ genSub E V →
      (w : H) ∈ ((genSub E V).map D.subtype).topologicalClosure := fun w hw =>
    ((genSub E V).map D.subtype).le_topologicalClosure ⟨w, hw, rfl⟩
  have hc0 : (0 : ℝ) ≤ √2 * √(∑ a, ∑ b, ‖X a b‖ ^ 2) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (√2 * √(∑ a, ∑ b, ‖X a b‖ ^ 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt hc0 hN
  have hstep : ∀ j : ℕ, ∀ w : D, w ∈ genSub E V →
      σ (NormedSpace.exp ((((j : ℝ) / N : ℝ) : ℂ) • X)) (w : H) ∈
        ((genSub E V).map D.subtype).topologicalClosure := by
    intro j
    induction j with
    | zero =>
      intro w hw
      simp only [Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
      rw [hσ.1.1, ContinuousLinearMap.one_apply]
      exact hsub w hw
    | succ j ih =>
      intro w hw
      have hdiff : (((j + 1 : ℕ) : ℝ) / N) - ((j : ℝ) / N) = 1 / N := by
        rw [Nat.cast_succ, add_div, add_sub_cancel_left]
      have ht : |(((j + 1 : ℕ) : ℝ) / N) - ((j : ℝ) / N)| * (√2 * √(∑ a, ∑ b, ‖X a b‖ ^ 2)) < 1 := by
        rw [hdiff, abs_of_pos (div_pos one_pos hN0), one_div, inv_mul_lt_iff₀ hN0, mul_one]
        exact hN
      have hs := orbit_hasSum_taylor hσ hD hVf hVK hc hX hw ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) ht
      refine hSc.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun M => ?_)
      refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
      exact ih _ (closure_actM_pow_mem_genSub X m hw)
  have h := hstep N v hv
  rwa [div_self hN0.ne', Complex.ofReal_one, one_smul] at h
end ReciprocityTheory.ChartRestriction.DS
