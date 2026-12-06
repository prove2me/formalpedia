-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.VacI.det_mM_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:13:49.774608+00:00
-- url     : https://prove2.me/submissions/da684065-62aa-49ef-a01d-5e04ead6f4ff

import Definitions.hex_a2.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LevFUnitary
import Definitions.hex_a9.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetMMUnitary
import Theorems.hex_2e.hex_0c.Thm_PositivityTheory_Rg_Sw_Glob_VacG_mM_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Complex
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacI
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacB PositivityTheory.Rg.Sw.Glob.VacD PositivityTheory.Rg.Sw.Glob.VacG
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.VacI
theorem _root_.solution (u : Matrix (Fin n) (Fin n) ℂ) (hu : uᴴ * u = 1) : (mM u).det = u.det * u.det := by
  rw [mM_unitary u hu, det_fromBlocks_zero₂₁]
end PositivityTheory.Rg.Sw.Glob.VacI
