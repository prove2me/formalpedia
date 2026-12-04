-- Prove2me | solution 1 for Formalism.L2.Col.nd_rank_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:47:37.653033+00:00
-- url     : https://prove2.me/submissions/e38cc166-7cbb-4c36-87f8-426430f7eb8a

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_cc.hex_03.Thm_Formalism_L2_Col_exists_finrank_Mf_Mram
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
theorem _root_.solution (u : ndPr.Word) :
    finrank ndX.K (MramV ndW ndCh u) * 763521676554816 = finrank ndX.K (MfV ndW ndCh u) * 763521676554815 := by
  obtain ⟨d0, -, h1, h2⟩ := exists_finrank_Mf_Mram ndW ndCh ndX_ok ndPr_ok nd_big u
  rw [h1, h2, ndX_f, ndPr_alt, pow_one, pow_one]
  have e1 : (763521676554817 : ℕ) - 2 = 763521676554815 := by norm_num
  have e2 : (763521676554817 : ℕ) - 1 = 763521676554816 := by norm_num
  rw [e1, e2]
  ring
end Formalism.L2.Col
