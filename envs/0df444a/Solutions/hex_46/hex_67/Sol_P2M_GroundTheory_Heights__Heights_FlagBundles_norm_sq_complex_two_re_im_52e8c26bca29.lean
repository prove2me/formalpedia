-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_norm_sq_complex_two_re_im_52e8c26bca29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:09:22.29751+00:00
-- url     : https://prove2.me/submissions/056b4376-e9a2-48d3-89b8-ef0d466404a2

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_e9.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBlochOverlap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped InnerProductSpace ComplexConjugate Matrix
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (e : EuclideanSpace ℂ (Fin 2)) :
    ‖e‖ ^ 2 = (e 0).re ^ 2 + (e 0).im ^ 2 + (e 1).re ^ 2 + (e 1).im ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  ring
end GroundTheory.Heights₂.Heights.FlagBundles
