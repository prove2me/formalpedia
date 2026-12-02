-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.poly_coeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:12:57.172401+00:00
-- url     : https://prove2.me/submissions/ee44576f-d623-402b-95f5-7eacbba9f5e1

import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
theorem _root_.solution {N : ℕ} (v : ℕ → X) (h : ∀ x : ℂ, ∑ k ∈ range N, x ^ k • v k = 0) (k : ℕ)
    (hk : k < N) : v k = 0  := by
  classical
  have key : ∀ φ : Module.Dual ℂ X, φ (v k) = 0 := by
    intro φ
    have hp : (∑ j ∈ range N, Polynomial.C (φ (v j)) * Polynomial.X ^ j : Polynomial ℂ) = 0 := by
      apply Polynomial.funext
      intro x
      have h1 := congrArg φ (h x)
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h1
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_zero]
      simpa [mul_comm] using h1
    have h2 := congrArg (fun q => q.coeff k) hp
    simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using h2
  exact (Module.forall_dual_apply_eq_zero_iff ℂ (v k)).mp key

