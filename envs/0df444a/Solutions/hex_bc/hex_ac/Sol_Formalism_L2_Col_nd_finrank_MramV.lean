-- Prove2me | solution 1 for Formalism.L2.Col.nd_finrank_MramV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:47:31.960659+00:00
-- url     : https://prove2.me/submissions/72a1011f-778a-4b24-8419-128029ee3c36

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_f6.hex_d5.Thm_Formalism_L2_Col_le_finrank_MramV
import Theorems.hex_9d.hex_22.Thm_Formalism_L2_Col_ndX_ok
import Theorems.hex_5c.hex_a8.Thm_Formalism_L2_Col_ndX_f
import Theorems.hex_2f.hex_98.Thm_Formalism_L2_Col_ndPr_alt
import Theorems.hex_cb.hex_c9.Thm_Formalism_L2_Col_nd_big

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
theorem _root_.solution (u : ndPr.Word) : 763521676554815 ≤ finrank ndX.K (MramV ndW ndCh u) := by
  have := le_finrank_MramV ndW ndCh ndX_ok ndPr_ok nd_big u
  rw [ndX_f, ndPr_alt, pow_one] at this
  exact this
end Formalism.L2.Col
