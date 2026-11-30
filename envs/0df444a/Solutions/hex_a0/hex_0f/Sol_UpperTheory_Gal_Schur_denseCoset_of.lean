-- Prove2me | solution 1 for UpperTheory.Gal.Schur.denseCoset_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:47.512366+00:00
-- url     : https://prove2.me/submissions/96760092-f891-485c-a768-f242182e69e2

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_37.hex_18.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PDenseCoset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Schur
namespace UpperTheory.Gal.Schur
theorem _root_.solution : DenseSub → SpanTop → DenseOff → DenseCoset := by
  intro hS hT hO O K ι _ _ _ _ τ hτ N hN k a Q hQ
  have hspan : Submodule.span K ((latt τ N k : AddSubgroup (ι × Fin k → K)) : Set (ι × Fin k → K)) = ⊤ :=
    hT O K ι τ hτ N hN k
  have hd := hS K (ι × Fin k) (latt τ N k) (pt τ a) hspan
  have hd2 := hO K (ι × Fin k) _ hd Q hQ
  intro P hP
  apply hd2
  rintro x ⟨hx, hxQ⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin k → O, x - pt τ a = pt τ (fun s => N * β s) := hx
  have hxe : x = pt τ (fun s => a s + N * β s) := by
    rw [sub_eq_iff_eq_add.mp hβ]
    funext p
    simp [pt, add_comm]
  refine hP x ⟨fun s => a s + N * β s, fun s => ?_, ?_, hxe⟩
  · simp
  · rw [← hxe]
    exact hxQ
end UpperTheory.Gal.Schur
