-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_section_latVec_d4dfccf0e577
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:33.218133+00:00
-- url     : https://prove2.me/submissions/d4d40bbc-9638-457f-b4a6-582278e14789

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution {n : ℕ} {f : P.Fn} (hf : f ∈ thetaSec P.pt P.ch n) (u v : Fin P.g → ℤ)
    (w : Fin P.g → ℂ) : f (w + P.latVec u v) = P.autL n u v w * f w := by
  obtain ⟨-, h1, h2⟩ := hf
  rw [latVec, show w + (intVec v + P.pt.τ *ᵥ intVec u) = (w + P.pt.τ *ᵥ intVec u) + intVec v by abel,
    h1, h2, autL]
  ring
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
