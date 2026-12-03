-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:46:25.217+00:00
-- url     : https://prove2.me/submissions/d0e8f8b3-0153-4792-8f04-ce44018a70e8

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_52.hex_54.Thm_Formalism_L2_Col_ofQ_w
import Theorems.hex_4b.hex_05.Thm_Formalism_L2_Col_RowPar_sgQ_anti
import Theorems.hex_db.hex_26.Thm_Formalism_L2_Col_RowPar_sgQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution (i : Fin (R.N R.m - 1)) :
    (((of P).sg).w i : ℚ) = (of P).sgHC i.1 - rhoVec (R.N R.m - 1) i := by
  exact ofQ_w (sgQ_anti P) (sgQ_int P) i
end Formalism.L2.Col.RowPar
