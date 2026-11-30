-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.jacobi_neg_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:56:02.45629+00:00
-- url     : https://prove2.me/submissions/72fc6b21-9c66-4494-816e-4b061848abe3

import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {d N : ℕ} (hd : d.Prime) (hd2 : d ≠ 2) (h4 : N % 4 = 1) (hdN : N % d = 1) :
    jacobiSym (-(d : ℤ)) N = 1 := by
  have hNodd : Odd N := Nat.odd_iff.2 (by omega)
  have hdodd : Odd d := hd.odd_of_ne_two hd2
  rw [jacobiSym.neg _ hNodd, ZMod.χ₄_nat_one_mod_four h4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four h4 hdodd]
  have hm : (N : ℤ) % (d : ℤ) = 1 := by
    rw [← Int.natCast_mod, hdN]
    rfl
  rw [jacobiSym.mod_left, hm, jacobiSym.one_left]
end Formalism.MainNotions.DIV.Proofs
