-- Prove2me | solution 1 for GlobalTheory.quotSpanNatBasis_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:55.124714+00:00
-- url     : https://prove2.me/submissions/7a593e49-f6af-4e3b-8ec4-07422b23f6f8

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
import Theorems.hex_a4.hex_51.Thm_GlobalTheory_quotSpanNatBasis_apply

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
    (s : S) (i : ι) : (quotSpanNatBasis b n).repr (Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) s) i =
      ((b.repr s i : ℤ) : ZMod n) := by
  have h := quotSpanNat_mk_eq_sum b n s
  simp_rw [← quotSpanNatBasis_apply b n] at h
  rw [h, (quotSpanNatBasis b n).repr_sum_self]
end GlobalTheory
