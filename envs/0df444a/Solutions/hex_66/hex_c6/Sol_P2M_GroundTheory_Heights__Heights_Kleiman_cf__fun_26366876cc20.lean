-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_cf__fun_26366876cc20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:41:39.025909+00:00
-- url     : https://prove2.me/submissions/6af5f514-53e9-40c2-9921-1702a0342aed

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_eb.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Kleiman__fun_emb_549e71da508c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (K : Chart x) (z : ((G.twist (B.pow n)).twist (twistSys S x c)).sub K) :
    cf η M₀ n c K.1 K.2.2 (ιfun η M₀ n c hG hB K z) = z := by
  change (UT.toL (locEmb η M₀ K.1 K.2.2 (ιfun η M₀ n c hG hB K z))).coeff _ = _
  rw [ιfun_emb, coeff_single, Finsupp.single_eq_same]
end GroundTheory.Heights₂.Heights.Kleiman
