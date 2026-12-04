-- Prove2me | solution 1 for PositivityTheory.RgJS.LocalizationEmbedding.qx_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:36:36.346409+00:00
-- url     : https://prove2.me/submissions/7885e1e0-67bc-4ce1-a439-0caeec95753d

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding
namespace PositivityTheory.RgJS.LocalizationEmbedding
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 1 < s.re) : (q : ℝ) ^ (1 - s.re) < 1 := by
  have h1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
end PositivityTheory.RgJS.LocalizationEmbedding
