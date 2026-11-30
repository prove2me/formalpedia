-- Prove2me | solution 1 for GlobalTheory.SecondOrderNbhd.deform_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:08:13.562788+00:00
-- url     : https://prove2.me/submissions/1f61adbe-a9b6-4251-8128-2c21147426db

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhdCommutingDerivations
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_SecondOrderNbhd_deform_fst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SecondOrderNbhd.deform_fst

set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
open GlobalTheory GlobalTheory.SecondOrderNbhd
open TrivSqZeroExt
namespace GlobalTheory.SecondOrderNbhd
theorem _root_.solution {O R : Type} [CommRing O] [Algebra ℂ O] [CommRing R]
    (D : Derivation ℂ O O) (f : O →+* R) (x : O) : (deform D f x).snd = f (D x) := by
  simp [deform]
end GlobalTheory.SecondOrderNbhd
