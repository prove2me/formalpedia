-- Prove2me | solution 1 for GlobalTheory.T.den_inv_and_hs_inv_of_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:41.689882+00:00
-- url     : https://prove2.me/submissions/13554d5d-229b-4207-a1df-03b3d4db2e47

import Mathlib
import Definitions.hex_9e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesInvConverges
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_3e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesInvConvergesStatement
import Theorems.hex_22.hex_b7.Thm_GlobalTheory_fn_hahnSeries_inv_converges


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (C : ℝ) (φ : ℂ → ℂ) (h : HahnSeries ℚ Ω), Den h → h ≠ 0 → HS ε C φ h → Den h⁻¹ ∧ ∃ C' : ℝ, HS ε C' φ⁻¹ h⁻¹ := by
  first | exact @GlobalTheory.fn_hahnSeries_inv_converges | exact GlobalTheory.fn_hahnSeries_inv_converges | (intros; apply GlobalTheory.fn_hahnSeries_inv_converges <;> assumption)
end _root_.GlobalTheory.T
