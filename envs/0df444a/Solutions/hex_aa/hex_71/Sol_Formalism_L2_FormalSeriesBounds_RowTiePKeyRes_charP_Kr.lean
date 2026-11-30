-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.charP_Kr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:41:14.733667+00:00
-- url     : https://prove2.me/submissions/c2a3ed22-b623-4e60-bc88-453e327570e8

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
variable {C : Type} [Field C] (V : VF C)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
theorem _root_.solution : CharP (Kr V) V.l := by
  rw [CharP.charP_iff_prime_eq_zero V.3]
  rw [← map_natCast (Ideal.Quotient.mk (mm V)) V.l, Ideal.Quotient.eq_zero_iff_mem]
  show (0 : WithTop ℝ) < V.v ((V.l : Rv V) : C)
  rw [SubringClass.coe_natCast, V.4]
  first
  | exact WithTop.coe_lt_coe.2 zero_lt_one
  | norm_num
  | simp
end Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
