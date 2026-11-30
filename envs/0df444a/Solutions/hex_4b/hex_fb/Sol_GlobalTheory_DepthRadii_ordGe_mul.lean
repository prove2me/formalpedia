-- Prove2me | solution 1 for GlobalTheory.DepthRadii.ordGe_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:48:10.680077+00:00
-- url     : https://prove2.me/submissions/4847f1e1-0541-4e2a-a44f-ab1201d2941e

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {M : ℕ} {ρ : Fin M → ℝ}
namespace GlobalTheory.DepthRadii
theorem _root_.solution {g h : MvPowerSeries (Fin M) C} {r s : ℝ} (hg : OrdGe v ρ g r)
    (hh : OrdGe v ρ h s) : OrdGe v ρ (g * h) (r + s) := by
  intro α
  rw [MvPowerSeries.coeff_mul]
  apply AddValuation.map_le_sum
  rintro ⟨β, γ⟩ hβγ
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hβγ
  rw [AddValuation.map_mul]
  have e : r + s - ∑ m, ρ m * ((α m : ℕ) : ℝ) =
      (r - ∑ m, ρ m * ((β m : ℕ) : ℝ)) + (s - ∑ m, ρ m * ((γ m : ℕ) : ℝ)) := by
    rw [← hβγ]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    ring
  rw [e, WithTop.coe_add]
  exact add_le_add (hg β) (hh γ)
end GlobalTheory.DepthRadii
