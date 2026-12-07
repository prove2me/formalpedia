-- Prove2me | solution 1 for GlobalTheory.T.ddc_vanishes_off_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:34:56.82258+00:00
-- url     : https://prove2.me/submissions/966a15dd-d4e5-47e5-845c-2a013c278db5

import Mathlib
import Definitions.hex_3f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupport
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupportStatement
import Theorems.hex_26.hex_3a.Thm_GlobalTheory_BcUnique_ddc_elim_eq_zero_off_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] (A : HolAtlas M 1) (φ : ℂ → ℝ), HasCompactSupport φ → ∀ x : (famAtlas A).Pt, x.pt.2 ∉ ((↑) : ℂ → OnePoint ℂ) '' tsupport φ → (famAtlas A).ddc ((famAtlas A).fn fun y => y.2.elim 0 φ) x = 0 := by
  first | exact @GlobalTheory.BcUnique.ddc_elim_eq_zero_off_support | exact GlobalTheory.BcUnique.ddc_elim_eq_zero_off_support | (intros; apply GlobalTheory.BcUnique.ddc_elim_eq_zero_off_support <;> assumption)
end _root_.GlobalTheory.T
