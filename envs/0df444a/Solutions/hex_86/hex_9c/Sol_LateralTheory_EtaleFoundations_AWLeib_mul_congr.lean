-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.AWLeib.mul_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:48:47.773752+00:00
-- url     : https://prove2.me/submissions/33912ff6-0530-4dd6-8585-68e6acfb2288

import Definitions.hex_61.hex_6e.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibniz
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AWLeib
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.AWLeib
theorem _root_.solution {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) {E : Spc} {n m : ℤ}
    (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m) (p q : ℕ) (y : Sx E p U) (z : Sx E q U)
    (s t w s' t' : ℤ) (h : s + t = w) (h' : s' + t' = w) (hs : -(p : ℤ) + n = s) (ht : -(q : ℤ) + m = t)
    (hs' : -(p : ℤ) + n = s') (ht' : -(q : ℤ) + m = t') :
    μ.mul U s t w h (ev α p s hs U y) (ev β q t ht U z) = μ.mul U s' t' w h' (ev α p s' hs' U y) (ev β q t' ht' U z) := by
  subst hs ht hs' ht'; rfl
end LateralTheory.EtaleFoundations.AWLeib
