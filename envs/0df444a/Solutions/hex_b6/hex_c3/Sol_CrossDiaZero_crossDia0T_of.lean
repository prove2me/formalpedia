-- Prove2me | solution 1 for CrossDiaZero.crossDia0T_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:30:09.871345+00:00
-- url     : https://prove2.me/submissions/1cf25ea4-4f4f-4815-bd6a-8a7cf43045ac

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_d7.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Development
import Theorems.hex_d6.hex_f1.Thm_CrossDiaZero_crossDia0_of_forms0
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.MainNotions.RT Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
namespace CrossDiaZero
theorem _root_.solution (hU : UpMatchAll) (hD : DnMatchAll) (D : D7) (u : D.what₂.Word) : CrossDia0T D u := by
  rintro ⟨Ch, chOf, T, -⟩ _ _
  exact crossDia0_of_forms0 T.to0 (hU D u T.to0) (hD D u T.to0)
end CrossDiaZero
