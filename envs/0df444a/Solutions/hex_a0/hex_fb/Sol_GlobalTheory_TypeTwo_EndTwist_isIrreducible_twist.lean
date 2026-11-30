-- Prove2me | solution 1 for GlobalTheory.TypeTwo.EndTwist.isIrreducible_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:07.167666+00:00
-- url     : https://prove2.me/submissions/eeb4d1a8-aa4c-41d2-92ca-932f95dc12e2

import Mathlib
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Definitions.hex_ae.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacTwistMapSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeTwo GlobalTheory.TypeTwo.EndTwist
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
namespace GlobalTheory.TypeTwo.EndTwist
theorem _root_.solution {ρ : Representation F G V} (h : ρ.IsIrreducible) (χ : G →* Fˣ) :
    (twist ρ χ).IsIrreducible :=
  (OrderIso.isSimpleOrder_iff (twistSubIso ρ χ)).1 h
end GlobalTheory.TypeTwo.EndTwist
