-- Prove2me | solution 1 for GlobalTheory.InertThetaCompare.exists_fun_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:39.098673+00:00
-- url     : https://prove2.me/submissions/62ece23e-2d52-418e-a57e-5a655d302ee3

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
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting
namespace GlobalTheory.InertThetaCompare
theorem _root_.solution {m : ℕ} (M : Multiset ℂ) (h : M.card = m) :
    ∃ β : Fin m → ℂ, Finset.univ.val.map β = M := by
  induction M using Quotient.inductionOn with
  | h l =>
    obtain rfl : l.length = m := h
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
end GlobalTheory.InertThetaCompare
