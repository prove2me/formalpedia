-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.onPart_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:17.097615+00:00
-- url     : https://prove2.me/submissions/12b00109-960c-4319-ae8d-4ce22bb481ae

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_17.hex_f9.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_mul
import Theorems.hex_37.hex_5a.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_one_right
import Theorems.hex_c0.hex_c5.Thm_GlobalTheory_CompanionTheory_LeviGen_comm_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n : ℕ} {J : Matrix (Fin n) (Fin n) A}
variable {Q Q' G H : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution (hQ : Q * Q = Q) (hc : G * Q = Q * G) (hGH : G * H = 1) (hHG : H * G = 1) :
    onPart Q G * onPart Q H = 1 := by
  rw [onPart_mul hQ (comm_inv hc hGH hHG), hGH, onPart_one_right]
end GlobalTheory.CompanionTheory.LeviGen
