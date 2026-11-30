-- Prove2me | solution 1 for P2M_GlobalTheory_Et_TrivTors_idx___33741988ff2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:20.89174+00:00
-- url     : https://prove2.me/submissions/0b3f54ff-eef0-4272-9310-e65060112f51

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors
variable {n : ℕ} {V : Scheme.{0}}
namespace GlobalTheory.Et.TrivTors
theorem _root_.solution (h : ZMod n) (x : V) : idx n V ((Sigma.ι (fun _ : ZMod n => V) h).base x) = h := by
  have e := sigmaMk_mk (fun _ : ZMod n => V) h x
  change ((sigmaMk (fun _ : ZMod n => V)).symm ((Sigma.ι (fun _ : ZMod n => V) h).base x)).1 = h
  have e' : (sigmaMk (fun _ : ZMod n => V)).symm ((Sigma.ι (fun _ : ZMod n => V) h).base x) = ⟨h, x⟩ :=
    (sigmaMk (fun _ : ZMod n => V)).symm_apply_eq.mpr e.symm
  rw [e']
end GlobalTheory.Et.TrivTors
