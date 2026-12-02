-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dilation_local_v_of_kernel_and_local_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:12:28.343283+00:00
-- url     : https://prove2.me/submissions/402bc1f1-04ca-49a9-9904-b90fb179f792

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Theorems.hex_53.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ddk_latP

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
theorem _root_.solution (Tf : FormsTied D u) (hK : LocalToGlobal₂ Tf) (h : DnDilLocW Tf) : DnDilLocV Tf := by
  intro i hi v c g a k hk hg γ η κ hsup hrel hl hfun γ' η' κ' hsup' hrel' hl' hfun'
  exact ⟨ddk_latP Tf i hi v c _ _ (hK i hi v c).2 (hK i hi v _).1 (hK i hi v _).1 (hK i hi v _).2 (hK i hi v _).2 g a γ γ'
    hl hfun hl' hfun', h i hi v c g a k hk hg γ η κ hsup hrel hl hfun γ' η' κ' hsup' hrel' hl' hfun'⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
