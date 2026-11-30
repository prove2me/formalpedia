-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.scale_two_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:04:22.538169+00:00
-- url     : https://prove2.me/submissions/52b6cc12-a256-4042-ba40-b4152ebbc87d

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Theorems.hex_59.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_half_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution : (frameLat ξZ (fun _ : Fin 1 => (1 : ℚ))).scale 2 ≠ frameLat ξZ (fun _ : Fin 1 => (1 : ℚ)) := by
  intro h
  have h1 : (1 : ℚ) ∈ (frameLat ξZ (fun _ : Fin 1 => (1 : ℚ))).scale 2 pt2 := by
    rw [h]; exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨x, hx, e⟩ := h1
  have e' : 2 * x = 1 := e
  have hx' : x ∈ Submodule.span (regAt ξZ pt2) (Set.range fun _ : Fin 1 => (1 : ℚ)) := hx
  rw [Set.range_const, Submodule.mem_span_singleton] at hx'
  obtain ⟨c, hc⟩ := hx'
  have hc' : (c : ℚ) * 1 = x := hc
  have : (c : ℚ) = 2⁻¹ := by linarith
  exact half_notMem (this ▸ c.2)
end GlobalTheory.CompanionTheory.Ar.LatModel
