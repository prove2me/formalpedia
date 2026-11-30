-- Prove2me | solution 1 for GlobalTheory.quotSpanNatBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:38.280968+00:00
-- url     : https://prove2.me/submissions/4f125178-5f0b-4e7a-91d2-559e0fc5173e

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {S : Type} [CommRing S] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ S) (n : ℕ) [NeZero n] [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})]
    (i : ι) : quotSpanNatBasis b n i = Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) (b i) :=
  Module.Basis.mk_apply _ _ _
end GlobalTheory
