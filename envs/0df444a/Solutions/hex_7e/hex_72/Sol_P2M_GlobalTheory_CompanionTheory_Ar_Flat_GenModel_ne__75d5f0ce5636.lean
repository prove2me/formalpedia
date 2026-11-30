-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_ne__75d5f0ce5636
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:25:58.713299+00:00
-- url     : https://prove2.me/submissions/bf21c7be-478a-497c-ad31-5b61fcc45a51

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn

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
theorem _root_.solution : (![0, 1] : Fin 2 → ℚ) ≠ 0 := by
  intro h
  simpa using congrFun h 1
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
