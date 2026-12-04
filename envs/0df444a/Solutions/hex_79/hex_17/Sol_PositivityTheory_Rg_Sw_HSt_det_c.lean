-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.det_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:33.094311+00:00
-- url     : https://prove2.me/submissions/28bbcb9b-7b1c-4d99-a6e4-89099764b8b1

import Mathlib
import Definitions.hex_51.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadHol
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_1c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionConjugationSwap
import Theorems.hex_7a.hex_e4.Thm_PositivityTheory_Rg_Sw_HSt_mR_c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution (y : GR n) : (mR (cHom n y)).det = (mR y).det := by
  have h := congrArg Matrix.det (epsM_mul_self (n := n))
  rw [det_mul, det_one] at h
  rw [mR_c, det_mul, det_mul]
  calc (epsM n).det * (mR y).det * (epsM n).det = (mR y).det * ((epsM n).det * (epsM n).det) := by ring
    _ = (mR y).det := by rw [h, mul_one]
end PositivityTheory.Rg.Sw.HSt
