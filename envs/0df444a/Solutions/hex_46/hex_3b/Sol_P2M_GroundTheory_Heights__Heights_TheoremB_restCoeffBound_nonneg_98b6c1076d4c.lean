-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_restCoeffBound_nonneg_98b6c1076d4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:28.419794+00:00
-- url     : https://prove2.me/submissions/850ab182-7185-4040-a614-21f52bb1b913

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e7.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (Q : ℕ → Fin d.f → XPoly d) (τ : Fin d.f) (k : ℕ) :
    0 ≤ restCoeffBound d Q τ k :=
  sum_nonneg fun _ _ => abs_nonneg _
end GroundTheory.Heights₂.Heights.TheoremB
