-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.not_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:57:06.398222+00:00
-- url     : https://prove2.me/submissions/2d4233f7-543b-40e0-be0f-0434aef84933

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Theorems.hex_7a.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_unitAt_of_isLineGenOn
import Theorems.hex_65.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_gen
import Theorems.hex_16.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_half_notMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
open CptModel
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution : ¬ IsLineGenOn (line ![2, 0]) (line ![0, 1]) 1 1
    ((2 : ℚ)⁻¹ • exteriorPower.ιMulti ℚ 1 ![![2, 0]]) (exteriorPower.ιMulti ℚ 1 ![![0, 1]]) {two} := by
  intro h
  have hg : IsLineGenOn (line ![2, 0]) (line ![0, 1]) 1 1 (exteriorPower.ιMulti ℚ 1 ![![2, 0]])
      (exteriorPower.ιMulti ℚ 1 ![![0, 1]]) {two} := ⟨gen.1, gen.2.1, fun x _ => gen.2.2 x trivial⟩
  exact half_notMem (unitAt_of_isLineGenOn (inv_ne_zero two_ne_zero) hg h (Set.mem_singleton _)).2.1
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
