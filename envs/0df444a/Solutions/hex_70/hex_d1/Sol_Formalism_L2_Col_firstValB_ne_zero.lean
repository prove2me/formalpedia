-- Prove2me | solution 1 for Formalism.L2.Col.firstValB_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:01:01.087149+00:00
-- url     : https://prove2.me/submissions/93acd9d3-030c-4129-a26f-efc442cbfe00

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial
variable {L : Type} [Field L]
variable {Pl : Type}
namespace Formalism.L2.Col
theorem _root_.solution {K Pl : Type} [Field K] [CharZero K] (muV : Pl → Kˣ) {q : Pl → ℕ} (r m t : ℕ) {P : Pl}
    (hq : q P ≠ 0) : firstValB muV q r m t P ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (Nat.cast_ne_zero.2 hq))
end Formalism.L2.Col
