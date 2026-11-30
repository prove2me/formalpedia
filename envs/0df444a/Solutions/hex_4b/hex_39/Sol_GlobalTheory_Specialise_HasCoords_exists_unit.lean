-- Prove2me | solution 1 for GlobalTheory.Specialise.HasCoords.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:11.803703+00:00
-- url     : https://prove2.me/submissions/09ff9316-c517-4dd0-83d4-9c956263d8e6

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {A : Type} [CommRing A] {X Y : Scheme.{0}} {H : LB X} {ι : Type*} {t : ι → LB.Sec H}
  {x : Sp A ⟶ X} {c : ι → A}
namespace GlobalTheory.Specialise
namespace HasCoords
theorem _root_.solution {c' : ι → A} (h : HasCoords x t c) (h' : HasCoords x t c') :
    ∃ u : Aˣ, ∀ l, c' l = c l * u := by
  obtain ⟨k, hk, u', hu'⟩ := h'
  obtain ⟨u, hu⟩ := h.chart hk
  exact ⟨u * u'⁻¹, fun l => by rw [Units.val_mul, ← mul_assoc, ← hu, hu', Units.mul_inv_cancel_right]⟩
end HasCoords
end GlobalTheory.Specialise
