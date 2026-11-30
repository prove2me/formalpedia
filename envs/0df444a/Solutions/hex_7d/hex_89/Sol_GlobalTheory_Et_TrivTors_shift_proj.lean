-- Prove2me | solution 1 for GlobalTheory.Et.TrivTors.shift_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:14.029524+00:00
-- url     : https://prove2.me/submissions/6e1e9465-e50e-4a42-9a25-ef858771c3d1

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Theorems.hex_3d.hex_01.Thm_P2M_GlobalTheory_Et_TrivTors___shift_f37e8876d03e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc (attr := simp)] GlobalTheory.Et.TrivTors.ι_shift

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors
variable {n : ℕ} {V : Scheme.{0}}
namespace GlobalTheory.Et.TrivTors
theorem _root_.solution (k : ZMod n) : shift n V k ≫ proj n V = proj n V := by
  ext h
  simp [shift]
end GlobalTheory.Et.TrivTors
