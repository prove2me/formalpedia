-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ExtraBlocks.deg_blockCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:26:40.532109+00:00
-- url     : https://prove2.me/submissions/50539d9e-650e-43ca-b837-60a4b51d7bf8

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_cd.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeChartSpanStatement
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_14.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundles
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExtraBlocks
variable {K A : Type} (J : K → Type) (κ : Type) (n : A → ℕ)
variable {J κ n} {Ω : Type} [Field Ω] [Fintype K] [Fintype A]
namespace GlobalTheory.CompanionTheory.Ar.ExtraBlocks
theorem _root_.solution [DecidableEq A] (y : (Σ k, J k) → Ω) (x : κ → Ω) (z : ∀ a, Fin (n a) → Ω) (d : A → ℕ) (a : A)
    (c : (k : K ⊕ Option A) → BJ J κ n k) :
    ∏ k, blockCo J κ n y x z ⟨k, c k⟩ ^ blockDeg d a k =
      (x (c (.inr none)) ^ d a)⁻¹ * z a (c (.inr (some a))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_option]
  have h1 : ∏ k : K, blockCo J κ n y x z ⟨.inl k, c (.inl k)⟩ ^ blockDeg (K := K) d a (.inl k) = 1 :=
    Finset.prod_eq_one fun k _ => zpow_zero _
  have h2 : ∏ a' : A, blockCo J κ n y x z ⟨.inr (some a'), c (.inr (some a'))⟩ ^ blockDeg (K := K) d a (.inr (some a')) =
      z a (c (.inr (some a))) := by
    rw [Finset.prod_eq_single a]
    · show z a _ ^ (if a = a then (1 : ℤ) else 0) = _
      simp
    · intro b _ hb
      show z b _ ^ (if b = a then (1 : ℤ) else 0) = 1
      simp [hb]
    · simp
  rw [h1, h2, _root_.one_mul]
  show x _ ^ (-(d a : ℤ)) * _ = _
  rw [zpow_neg, zpow_natCast]
end GlobalTheory.CompanionTheory.Ar.ExtraBlocks
