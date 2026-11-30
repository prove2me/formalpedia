-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.inChart_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:43:40.343718+00:00
-- url     : https://prove2.me/submissions/ee89191b-5a35-4580-9952-55a290e3257a

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution {κ κ' : Type} {x : κ → Ω} {s : κ' → Ω} {c : κ} {i : κ'} {p : Cpt ξ}
    (hx : ∃ c, InChart ξ x c p) (hs : ∃ i, InChart ξ s i p) (hxc : x c ≠ 0) (hsi : s i ≠ 0)
    (h : ∀ c' i', x c' / x c * (s i' / s i) ∈ regAt ξ p) :
    InChart ξ x c p ∧ InChart ξ s i p := by
  obtain ⟨c₀, hc₀, hx₀⟩ := hx
  obtain ⟨i₀, hi₀, hs₀⟩ := hs
  have hw := h c₀ i₀
  have hu : (x c₀ / x c) = (x c₀ / x c * (s i₀ / s i)) * (s i / s i₀) := by field_simp
  have hv : (s i₀ / s i) = (x c₀ / x c * (s i₀ / s i)) * (x c / x c₀) := by field_simp
  have hu' : x c₀ / x c ∈ regAt ξ p := hu ▸ mul_mem hw (hs₀ i)
  have hv' : s i₀ / s i ∈ regAt ξ p := hv ▸ mul_mem hw (hx₀ c)
  refine ⟨⟨hxc, fun c' => ?_⟩, ⟨hsi, fun i' => ?_⟩⟩
  · have : x c' / x c = (x c' / x c₀) * (x c₀ / x c) := by field_simp
    exact this ▸ mul_mem (hx₀ c') hu'
  · have : s i' / s i = (s i' / s i₀) * (s i₀ / s i) := by field_simp
    exact this ▸ mul_mem (hs₀ i') hv'
end GlobalTheory.CompanionTheory.Ar.AddBlock
