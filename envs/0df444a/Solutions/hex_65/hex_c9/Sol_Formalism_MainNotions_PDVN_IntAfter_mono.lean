-- Prove2me | solution 1 for Formalism.MainNotions.PDVN.IntAfter.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:12.426198+00:00
-- url     : https://prove2.me/submissions/3fd66e0c-7876-4d2f-a2a5-a69f6a4ebe60

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
variable {D}
namespace Formalism.MainNotions.PDVN
namespace IntAfter
theorem _root_.solution {i : D.ntw.Tw} {a b : ℕ} (h : a ≤ b) {x : FractionRing (D.ntw.O i)}
    (hx : IntAfter D i a x) : IntAfter D i b x := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨((D.ntw.l i : ℕ) : D.ntw.O i) ^ (b - a) * y, ?_⟩
  rw [map_mul, map_pow, hy, map_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
end IntAfter
end Formalism.MainNotions.PDVN
