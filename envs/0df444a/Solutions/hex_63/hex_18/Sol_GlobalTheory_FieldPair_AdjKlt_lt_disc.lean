-- Prove2me | solution 1 for GlobalTheory.FieldPair.AdjKlt.lt_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:59:02.310145+00:00
-- url     : https://prove2.me/submissions/f3f7c831-c94b-486c-8b99-08f607561332

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.TopForm
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
open GlobalTheory.FieldPair.AdjKlt
variable {c : k →+* K} {n : ℕ} {T T' : Subring K} {S : Place c} {η : Forms c n} {φ : K →₀ ℚ}
namespace GlobalTheory.FieldPair.AdjKlt
theorem _root_.solution (h : AdjKlt c n T S η φ) {Q : Subring K} (hQ : IsLocModel c Q) {t u : Q}
    {E : Place c} (hT : T ≤ Q)
    (hm : Ideal.span {t, u} = (letI := hQ.isLocalRing; IsLocalRing.maximalIdeal Q))
    (hd : ringKrullDim Q = 2) (hS : S.IsPrimeOf Q) (hE : E.IsPrimeOf Q)
    (ht : S.ord (t : K) = 1) (hu : E.ord (u : K) = 1)
    (h0 : ∀ P : Place c, P.IsPrimeOf Q → P.ring ≠ S.ring → P.ring ≠ E.ring → P.disc η φ = 0) :
    -1 < E.disc η φ :=
  h.2.2 Q hQ t u E hT hm hd hS hE ht hu h0
end GlobalTheory.FieldPair.AdjKlt
