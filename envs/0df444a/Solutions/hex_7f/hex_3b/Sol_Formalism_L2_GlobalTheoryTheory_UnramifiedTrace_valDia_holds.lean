-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.valDia_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:21:25.770711+00:00
-- url     : https://prove2.me/submissions/e3f1b1f7-3556-42d5-a7f6-b76aac783a42

import Definitions.hex_40.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_ProjectionKernelEqFunctional
import Definitions.hex_3f.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TNotinSq
import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
import Theorems.hex_1a.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptLat_holds
import Theorems.hex_20.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_valDia_of_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) : ValDia T :=
  valDia_of_lat T (ptLat_holds T)
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
