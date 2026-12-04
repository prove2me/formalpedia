-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.tD_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:51.828865+00:00
-- url     : https://prove2.me/submissions/d115e627-e186-438f-a6e8-9803ae84ecef

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_d9.hex_3f.Thm_Formalism_L2_DIV_Test_tB_ok
import Theorems.hex_c8.hex_83.Thm_Formalism_L2_NCov_maxGen_smul_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test
namespace Formalism.L2.DIV.Test3
theorem _root_.solution : tD.Ok3 where
  comm i j := by
    rcases i with i | i <;> rcases j with j | j
    · exact tB_ok.comm i j
    · exact (Commute.one_right _).smul_right _
    · exact (Commute.one_left _).smul_left _
    · exact ((Commute.one_left _).smul_left _).smul_right _
  split i := top_unique (le_iSup_of_le 1 (maxGen_smul_one (V := tB.S.Forms) (1 : ℚ)).ge)
  opG _ _ := (Commute.one_left _).smul_left _
  plI_inj := Function.injective_id
end Formalism.L2.DIV.Test3
