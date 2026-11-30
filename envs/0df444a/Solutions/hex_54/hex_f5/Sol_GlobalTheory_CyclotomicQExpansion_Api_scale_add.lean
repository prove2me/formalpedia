-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.scale_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:22.934062+00:00
-- url     : https://prove2.me/submissions/6eeb21f7-cbd1-4975-af0d-2924c9b593dc

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {R : Type*} [CommRing R]
open GlobalTheory.CyclotomicQExpansion.Api
namespace GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] _root_.GlobalTheory.CyclotomicQExpansion.Api.coeff_cm
attribute [local simp] _root_.GlobalTheory.CyclotomicQExpansion.Api.coeff_qD
theorem _root_.solution (a : ℚ) (φ ψ : HahnSeries ℚ R) : scale a (φ + ψ) = scale a φ + scale a ψ := by
  by_cases ha : 0 < a
  · ext r; simp [coeff_scale ha]
  · simp [scale, ha]
end GlobalTheory.CyclotomicQExpansion.Api
