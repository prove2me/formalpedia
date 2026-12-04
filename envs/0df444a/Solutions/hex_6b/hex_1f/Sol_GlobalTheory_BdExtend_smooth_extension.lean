-- Prove2me | solution 1 for GlobalTheory.BdExtend.smooth_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:55:18.361073+00:00
-- url     : https://prove2.me/submissions/c3c0af04-d64d-4a14-9391-5509f1a031b2

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
import Theorems.hex_af.hex_66.Thm_GlobalTheory_BdExtend_dense_compl
import Theorems.hex_97.hex_41.Thm_GlobalTheory_BdExtend_glue
import Theorems.hex_22.hex_e3.Thm_GlobalTheory_BdExtend_local_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BdExtend
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.BdExtend
theorem _root_.solution : ∀ (e : ℕ) (M : Man e), M.FromSec → ∀ (σ : Fin (M.n + 1)) (Θ : LocPot (M.X σ))
    (u : M.X σ → ℝ) (C : ℝ), IsPotential (M.A σ) Θ → (M.A σ).SmoothOn (M.Z σ)ᶜ u →
    (∀ j, ∀ y ∈ ((M.A σ).chart j).target, ((M.A σ).chart j).symm y ∉ M.Z σ → ∀ w,
      GlobalTheory.Mean4O.leviAt (M.A σ) (Θ + LocPot.ofFun u) j y w = 0) →
    (∀ x, x ∉ M.Z σ → |u x| ≤ C * Real.log (M.r σ x)) →
    ∃ g : M.X σ → ℝ, (M.A σ).Smooth g ∧ ∀ x, x ∉ M.Z σ → g x = u x := by
  intro e M hM σ Θ u C hΘ hu hL hC
  obtain ⟨-, L, s, hs, n, W, hW⟩ := hM σ
  exact glue (dense_compl (M.bd σ).2.1) (local_ext (M.bd σ).1 hs hW hΘ hu hL hC)
end GlobalTheory.BdExtend
