-- Prove2me | solution 1 for UpperTheory.V.CongNum.pow_val_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:21:19.72588+00:00
-- url     : https://prove2.me/submissions/b375efdb-be05-4547-9cc8-41c0bb5e55bf

import Mathlib
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_99.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CongNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.CongNum
namespace UpperTheory.V.CongNum
theorem _root_.solution {k : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1) (a b : ZMod k) : z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  rw [← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hz]
end UpperTheory.V.CongNum
