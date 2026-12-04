-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.goodReduction_of_integral_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:55:44.120727+00:00
-- url     : https://prove2.me/submissions/2972080c-e324-4fe8-95ac-7f94c8d8cce9

import Mathlib
import Definitions.hex_cb.hex_27.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_Interface
import Definitions.hex_b6.hex_19.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedModel
import Definitions.hex_f4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormWeierstrassCoeffSmallJ
import Definitions.hex_c6.hex_cf.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_Norm1728EqOneOfFiveLe
import Definitions.hex_4a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedStatus
import Theorems.hex_0b.hex_02.Thm_ReciprocityTheory_ChartRestriction_L1_model_of_valDiv
import Theorems.hex_69.hex_bf.Thm_ReciprocityTheory_ChartRestriction_L1_valDiv2
import Theorems.hex_ed.hex_17.Thm_ReciprocityTheory_ChartRestriction_L1_valDiv3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hI : JInt) (hU : JUnram) : CM2 := by
  intro d L hsq hd4 hCM l _ h5 hld ι
  have hJ := hU d L hsq hd4 hCM l h5 hld ι
  have hJ1 := hI d L hsq hd4 hCM l ι
  exact model_of_valDiv L l h5 ι hJ hJ1 (valDiv3 d L hsq hd4 hCM l h5 hld ι hJ hJ1)
    (valDiv2 d L hsq hd4 hCM l h5 hld ι hJ hJ1)
end ReciprocityTheory.ChartRestriction.L1
