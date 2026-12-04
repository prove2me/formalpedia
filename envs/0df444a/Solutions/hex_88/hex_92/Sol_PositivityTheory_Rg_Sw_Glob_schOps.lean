-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.schOps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:22:13.40015+00:00
-- url     : https://prove2.me/submissions/cbbe51d3-b001-4a60-a390-ffce8fa257ba

import Definitions.hex_e3.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenSt
import Definitions.hex_c1.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenA
import Theorems.hex_9c.hex_23.Thm_P2M_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_add__54cd54440049
import Theorems.hex_cb.hex_4a.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_cmul
import Theorems.hex_94.hex_e2.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_rmul
import Theorems.hex_0c.hex_19.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_phase
import Theorems.hex_d2.hex_48.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_exists_isSch_one
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ContDiff
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.OpGenAH
namespace PositivityTheory.Rg.Sw.Glob.OpGenAH
namespace _root_.PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : SchOps := fun _ _ =>
  ⟨fun _ _ hf hg => isSch_add' hf hg, fun c _ hf => isSch_cmul c hf, fun a _ ha hf => isSch_rmul a ha hf,
    fun ε t b _ hb hf => isSch_phase ε t b hb hf, exists_isSch_one⟩
end _root_.PositivityTheory.Rg.Sw.Glob
end PositivityTheory.Rg.Sw.Glob.OpGenAH
