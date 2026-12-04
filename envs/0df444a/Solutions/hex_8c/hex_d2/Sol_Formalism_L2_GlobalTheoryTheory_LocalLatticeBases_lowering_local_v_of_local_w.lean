-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lowering_local_v_of_local_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:33:54.125428+00:00
-- url     : https://prove2.me/submissions/bfdd5ab1-52dd-4bdb-a779-e1ac92f9bb14

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Theorems.hex_16.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_Q_of_dualP
import Theorems.hex_e9.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_dnUp_latP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (h : RDnLocW Tf) : RDnLocV Tf := by
  intro i hi v c g hg γ' η' κ' hsup' hrel' hl1' hfun'
  obtain ⟨e, he1, he2⟩ := h i hi v c g hg γ' η' κ' hsup' hrel' hl1' hfun'
  refine ⟨e, he1, fun z hz γ η κ hsup hrel hl1 hl2 hfun => ?_⟩
  obtain ⟨hPd, hF⟩ := he2 z hz γ η κ hsup hrel hl1 hl2 hfun
  exact ⟨rlv_dnUp_latP Tf i hi v c _ _ γ' γ hl1' hl1,
    rlv_Q_of_dualP Tf i hi v c _ (γ'.1 * γ.1) (mul_mem γ'.2 γ.2) hPd, hF⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
