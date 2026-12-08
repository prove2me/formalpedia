-- Prove2me | solution 2 for GlobalTheory.KummerTorsor.ev_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:54:20.709273+00:00
-- url     : https://prove2.me/submissions/52b3c012-c285-47d8-a837-5350484a2206

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
theorem solution (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1))) (a b : Alg φ) :
    ev φ ζ hζ g (a ⊗ₜ b) = a * act φ ζ hζ g b := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
