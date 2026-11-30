-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.B.fderiv_detAm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:39:20.38185+00:00
-- url     : https://prove2.me/submissions/a09f74bb-fa63-4923-aeae-510c0ecdce10

import Definitions.hex_9a.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundB
import Definitions.hex_01.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBound
import Theorems.hex_46.hex_e5.Thm_PositivityTheory_Rg_Sw_WR_B_line_hasDerivAt
import Theorems.hex_fc.hex_4e.Thm_PositivityTheory_Rg_Sw_WR_B_det_line
import Theorems.hex_32.hex_3c.Thm_PositivityTheory_Rg_Sw_WR_B_Am_line
import Theorems.hex_37.hex_58.Thm_PositivityTheory_Rg_Sw_WR_B_contDiff_detAm
import Theorems.hex_1f.hex_6f.Thm_PositivityTheory_Rg_Sw_WR_B_det_Am_ne
import Theorems.hex_49.hex_e3.Thm_PositivityTheory_Rg_Sw_WR_B_diffAt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.B
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.WR.B
theorem _root_.solution {s : ℂ} (hs : s = 1 ∨ s = -1) (y h : E n) :
    fderiv ℝ (fun y => (Am s y).det) y h = (Am s y).det * ((Am s y)⁻¹ * (-((Complex.I * s) • herm h))).trace := by
  have h1 := line_hasDerivAt (diffAt_of (contDiff_detAm s) y) h
  have h2 := det_line (Am s y) (-((Complex.I * s) • herm h)) (det_Am_ne hs y)
  have e : (fun t : ℝ => (Am s (y + t • h)).det) = fun t : ℝ => (Am s y + (t : ℂ) • (-((Complex.I * s) • herm h))).det :=
    funext fun t => by rw [Am_line]
  rw [e] at h1
  exact h1.unique h2
end PositivityTheory.Rg.Sw.WR.B
