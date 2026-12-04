-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.fderiv_fQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:59.807216+00:00
-- url     : https://prove2.me/submissions/6ff9a284-9838-4387-8ac6-607372fdc8ee

import Mathlib
import Definitions.hex_4d.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeC
import Definitions.hex_e9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_Bridge
import Theorems.hex_c6.hex_11.Thm_PositivityTheory_Rg_Sw_SP_an_fQ
import Theorems.hex_b9.hex_21.Thm_PositivityTheory_Rg_Sw_SP_hasDerivAt_line
import Theorems.hex_99.hex_97.Thm_PositivityTheory_Rg_Sw_SP_line_fQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.Z
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution (s : ℂ) (hs : s = 1 ∨ s = -1) (z : ℂ) (m : ℕ) (Q : Fm n) (x : MC n) (hx : x ∈ OmS s) (k l : Fin n) :
    fderiv ℂ (fQ s z m Q) x (eU k l) = fQ s z m (opD s m k l Q) x := by
  have hd := (an_fQ s z m Q x hx).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℂ => x + t • eU k l) (eU k l) 0 := hasDerivAt_line x (eU k l)
  have h1 : HasDerivAt (fun t : ℂ => fQ s z m Q (x + t • eU k l)) (fderiv ℂ (fQ s z m Q) x (eU k l)) 0 :=
    hd.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact h1.unique (line_fQ s hs z m Q x hx k l)
end PositivityTheory.Rg.Sw.SP
