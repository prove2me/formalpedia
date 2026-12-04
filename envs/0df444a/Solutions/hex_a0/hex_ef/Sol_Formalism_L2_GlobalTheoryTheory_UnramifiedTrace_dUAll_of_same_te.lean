-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_of_same_te
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:36:58.342814+00:00
-- url     : https://prove2.me/submissions/703efc4d-a06e-44cf-b65d-f68ff3af2e64

import Definitions.hex_40.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_ProjectionKernelEqFunctional
import Definitions.hex_3f.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TNotinSq
import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
import Theorems.hex_7f.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_valDia_holds
import Theorems.hex_fe.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dUAll_of_vals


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
theorem _root_.solution (h : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), ValSame T ∧ ValTe T) :
    Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.DUAll :=
  dUAll_of_vals fun D u T => ⟨(h D u T).1, (h D u T).2, valDia_holds T⟩
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
