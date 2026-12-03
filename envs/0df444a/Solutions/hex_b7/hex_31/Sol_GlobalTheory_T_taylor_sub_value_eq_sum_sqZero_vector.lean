-- Prove2me | solution 1 for GlobalTheory.T.taylor_sub_value_eq_sum_sqZero_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:46:36.368296+00:00
-- url     : https://prove2.me/submissions/8867d093-a997-4889-bf3b-019f129416be

import Mathlib
import Definitions.hex_18.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorSubValueEqSumSqZeroVector
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorSubValueEqSumSqZeroVectorStatement
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_PeriodFamily_taylor_sub_value_eq_sum_sqZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] [DecidableEq I] {g : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] (J : Ideal R) (N : ℕ), (∀ s : Fin (N + 1) → R, (∀ a, s a ∈ J) → ∏ a, s a = 0) → ∀ (r : ℕ) (m : Fin r → I → R), (∀ j i, m j i ∈ J) → (∀ j i i', m j i * m j i' = 0) → ∀ τ : (I → ℂ) → Fin g → ℂ, AnalyticAt ℂ τ 0 → ∃ n : Fin r → Fin g → R, (∀ j a, n j a ∈ J) ∧ (∀ j a b, n j a * n j b = 0) ∧ ∀ a, _root_.GlobalTheory.PeriodFamily.taylor N (fun i ↦ ∑ j, m j i) (fun z ↦ τ z a) - algebraMap ℂ R (τ 0 a) = ∑ j, n j a := by
  first | exact @GlobalTheory.PeriodFamily.taylor_sub_value_eq_sum_sqZero | exact GlobalTheory.PeriodFamily.taylor_sub_value_eq_sum_sqZero | (intros; apply GlobalTheory.PeriodFamily.taylor_sub_value_eq_sum_sqZero <;> assumption)
end _root_.GlobalTheory.T
