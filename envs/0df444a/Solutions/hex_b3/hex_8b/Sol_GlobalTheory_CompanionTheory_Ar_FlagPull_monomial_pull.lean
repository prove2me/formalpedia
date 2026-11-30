-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.monomial_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:27:04.820805+00:00
-- url     : https://prove2.me/submissions/0b8f0194-ab74-4f0e-905f-0b339847a061

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'} {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (hv : AI.I1.IsBlockMap κ v) (hy : ∀ q, y' (v q) = i (y q)) (a : K → ℤ) {c' : ∀ k', J' k'}
    {d : ∀ k, J k} (hd : ∀ k, v ⟨k, d k⟩ = ⟨κ k, c' (κ k)⟩) :
    ∏ k', y' ⟨k', c' k'⟩ ^ AI.I1.pullDeg κ a k' = i (∏ k, y ⟨k, d k⟩ ^ a k) := by
  rw [map_prod]
  refine (Fintype.prod_of_injective κ hv.1 _ _ ?_ ?_).symm
  · intro k' hk
    have : AI.I1.pullDeg κ a k' = 0 := by
      unfold AI.I1.pullDeg
      rw [Function.extend_apply' _ _ _ fun ⟨k, h⟩ => hk ⟨k, h⟩]
      rfl
    rw [this, zpow_zero]
  · intro k
    have : AI.I1.pullDeg κ a (κ k) = a k := by
      unfold AI.I1.pullDeg
      exact hv.1.extend_apply _ _ _
    rw [this, map_zpow₀, ← hy, hd k]
end GlobalTheory.CompanionTheory.Ar.FlagPull
