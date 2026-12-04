-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:27.165869+00:00
-- url     : https://prove2.me/submissions/4b54755c-1395-4286-9ede-6610a22aacc6

import Definitions.hex_92.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_EopUEq
import Definitions.hex_01.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_SumFib
import Definitions.hex_71.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DuFormulaOfFibreCount
import Theorems.hex_47.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_du_formula_of_fibre_count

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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (h : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), DUFib0F T) : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.DUAll :=
  fun D u T => du_formula_of_fibre_count T (h D u T)
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
