-- Prove2me | solution 1 for GlobalTheory.SecondOrderNbhd.isNilpotent_span_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:27.971523+00:00
-- url     : https://prove2.me/submissions/6c245d92-56ee-411d-a2e0-233737736d92

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhdCommutingDerivations
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_SecondOrderNbhd_deform_fst
import Theorems.hex_5c.hex_90.Thm_GlobalTheory_SecondOrderNbhd_deform_snd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SecondOrderNbhd.deform_fst
attribute [local simp] GlobalTheory.SecondOrderNbhd.deform_snd

set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
open GlobalTheory GlobalTheory.SecondOrderNbhd
open TrivSqZeroExt
namespace GlobalTheory.SecondOrderNbhd
theorem _root_.solution {C : Type} [CommRing C] {e : C} (h : e * e = 0) :
    IsNilpotent (Ideal.span {e}) := by
  refine ⟨2, ?_⟩
  rw [Ideal.span_singleton_pow, pow_two, h]
  simp
end GlobalTheory.SecondOrderNbhd
