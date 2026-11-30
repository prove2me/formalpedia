-- Prove2me | solution 1 for GlobalTheory.AdeleSplitP.restr_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:19:45.224875+00:00
-- url     : https://prove2.me/submissions/26267eeb-d7aa-4fb9-9715-724466b0b4b2

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_98.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleSplitP
open GlobalTheory.LKTrip Rat.HeightOneSpectrum
attribute [local instance] GlobalTheory.AdeleSplitP._p2m_local_instance_a1390c31c6_11
namespace GlobalTheory.AdeleSplitP
theorem _root_.solution (p : ℕ) (a : FiniteAdeleRing ℤ ℚ) (w : AwayP p) :
    AfP.eval w (AfP.restr p a) = a w.1 := rfl
end GlobalTheory.AdeleSplitP
