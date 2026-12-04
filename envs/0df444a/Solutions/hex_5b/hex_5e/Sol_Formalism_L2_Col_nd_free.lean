-- Prove2me | solution 1 for Formalism.L2.Col.nd_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:52.835918+00:00
-- url     : https://prove2.me/submissions/4c107ef7-055c-4884-9a0f-614f8adf8b1e

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_9d.hex_22.Thm_Formalism_L2_Col_ndX_ok
import Theorems.hex_cb.hex_c9.Thm_Formalism_L2_Col_nd_big
import Theorems.hex_e2.hex_17.Thm_Formalism_L2_Col_colDiaFree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
namespace Formalism.L2.Col
theorem _root_.solution (u : ndPr.Word) :
    (colGSD ndW ndCh u 0).Free ∧ (colGSD ndW ndCh u 0).FreeOnCl (DiaG ndX.E (ndPr.vT u)) :=
  ⟨colFree ndW ndCh ndX_ok ndPr_ok nd_big u, colDiaFree ndW ndCh ndX_ok ndPr_ok nd_big u⟩
end Formalism.L2.Col
