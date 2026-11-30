-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhModel.lower_bound_of_base_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:56:03.81314+00:00
-- url     : https://prove2.me/submissions/87769f83-4dee-4624-bd51-253fba28859b

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhModel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.HhModel
theorem _root_.solution (hL : LowerBoundComponent.Statement) (II : IntersectionSystem) (hII : IsIntersectionSystem II)
    (T : RootTower Ψ N) (Ch Cu rd Lval : ℝ) (B : ℕ) (c : T.Comp) (h3 : 3 * (N - T.j) + 1 ≤ N)
    (hB : 4 * Fintype.card Ψ + 2 ≤ B) (hB' : 4 * Fintype.card Ψ * N ^ 2 ≤ B)
    (hv : 0 ≤ T.vol c * testDeg Ψ N T.j) (h : T.HasBaseDegreeSetting II Ch Cu rd Lval B c) :
    -((Ch + Cu / 2) * Fintype.card Ψ * (N - T.j : ℕ) * bigLam B rd Lval) *
      (((dimX Ψ N T.j : ℝ) + 1) * (T.vol c * testDeg Ψ N T.j)) ≤ T.PPc II B c (testPoly T.j) := by
  obtain ⟨K, _, ι, _, Ω, _, _, E, _, _, D, O, Lt, _, _, _, X, hN, hj, hrd, hLv, h1, h2, h4, h5, h6, h7, h8, h9⟩ := h
  have hj' : D.j' = N - T.j := by rw [ComponentData.j', hN, hj]
  have := hL II Ψ K ι Ω E D O Lt X Ch Cu hII h1 h2 h4 h5 h6 h7 (by rw [hj', hN]; exact h3) B hB
    (by rw [hN]; exact hB') h8
  rw [hj', ComponentSetting.La, hrd, hLv] at this
  rw [h9]
  exact mul_le_mul_of_nonneg_right this (mul_nonneg (by positivity) hv)
end GlobalTheory.CompanionTheory.Ar.Top.HhModel
