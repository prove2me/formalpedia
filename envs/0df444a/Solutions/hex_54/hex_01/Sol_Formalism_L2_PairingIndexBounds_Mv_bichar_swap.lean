-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.bichar_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:58.862027+00:00
-- url     : https://prove2.me/submissions/b2edb375-f624-4f04-9998-fa9774062f71

import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution {k : Type*} [Field k] {A B : Type*} [AddCommGroup A] [AddCommGroup B] {c : B → A → k}
    (h : IsBichar c) : IsBichar (fun a b => c b a) :=
  ⟨fun a b => h.1 b a, fun a a' b => h.2.2 b a a', fun a b b' => h.2.1 b b' a⟩
end Formalism.L2.PairingIndexBounds.Mv
