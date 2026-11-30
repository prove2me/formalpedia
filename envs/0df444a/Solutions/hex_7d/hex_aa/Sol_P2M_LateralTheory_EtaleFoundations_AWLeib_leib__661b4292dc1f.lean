-- Prove2me | solution 1 for P2M_LateralTheory_EtaleFoundations_AWLeib_leib__661b4292dc1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:48:55.43073+00:00
-- url     : https://prove2.me/submissions/2b5d28e6-ea13-457d-ad8d-bf731f77f77e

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
theorem _root_.solution {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (s t w s' t' w' : ℤ) (h : s + t = w) (hs : s + 1 = s')
    (ht : t + 1 = t') (hw : w + 1 = w') (a : Sec (I.X s) U) (b : Sec (J.X t) U) :
    Sec.map (K.d w w') (μ.mul U s t w h a b) = μ.mul U s' t w' (by omega) (Sec.map (I.d s s') a) b +
      s.negOnePow • μ.mul U s t' w' (by omega) a (Sec.map (J.d t t') b) := by
  subst hs ht hw; exact μ.leibniz U s t w h a b
end LateralTheory.EtaleFoundations.AWLeib
