-- Prove2me | solution 1 for GlobalTheory.InertThetaCompare.eq_of_getD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:55:33.250644+00:00
-- url     : https://prove2.me/submissions/dda1aec4-d1e7-4a7c-9998-b0b9fa4679a3

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
namespace GlobalTheory.InertThetaCompare
theorem _root_.solution {n : ℕ} {d d' : List ℤ} (h1 : d.length = n) (h2 : d'.length = n)
    (h : ∀ i : Fin n, d.getD i.1 0 = d'.getD i.1 0) : d = d' := by
  refine List.ext_getElem (h1.trans h2.symm) fun i a b => ?_
  have := h ⟨i, h1 ▸ a⟩
  rwa [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at this
end GlobalTheory.InertThetaCompare
