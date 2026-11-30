-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_Gm_d_99c186f14370
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:15:13.939048+00:00
-- url     : https://prove2.me/submissions/8342ae3f-8f05-425a-9b97-6ef20184327e

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_2b.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_tval_d_8d1b2f0eabc8
import Theorems.hex_4f.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_d_b4200cc9ac24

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
theorem _root_.solution (i : ℕ) (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
    (hs : s ∈ Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) i)
    (hs' : Cech.d _ locResS i s ∈
      Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) (i + 1)) :
    Gm η M₀ n c hG hB (i + 1) (Cech.d _ locResS i s) hs' =
      Cech.d _ ((G.twist (B.pow n)).twist (twistSys S x c)).res i (Gm η M₀ n c hG hB i s hs) := by
  funext K
  apply Subtype.ext
  rw [tval_d]
  exact gm_d η M₀ n c i s K
end GroundTheory.Heights₂.Heights.Kleiman
