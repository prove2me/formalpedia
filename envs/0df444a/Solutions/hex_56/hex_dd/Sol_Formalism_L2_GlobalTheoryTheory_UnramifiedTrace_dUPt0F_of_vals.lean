-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUPt0F_of_vals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:00:55.367283+00:00
-- url     : https://prove2.me/submissions/b57268be-a001-4cfe-a58c-b2c04ce418c7

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Theorems.hex_ad.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptEx_holds
import Theorems.hex_f0.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptWd_holds
import Theorems.hex_83.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptInj_holds
import Theorems.hex_e6.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptSurj_holds
import Theorems.hex_1d.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dUPt0F_of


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
theorem _root_.solution (T : Forms0 D u) (vS : ValSame T) (vT : ValTe T) (vD : ValDia T) : DUPt0F T :=
  dUPt0F_of T (ptEx_holds T) (ptWd_holds T) (ptInj_holds T) (ptSurj_holds T) vS vT vD
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
