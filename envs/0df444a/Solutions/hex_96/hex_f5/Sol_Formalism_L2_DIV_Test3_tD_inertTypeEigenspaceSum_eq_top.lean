-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.tD_inertTypeEigenspaceSum_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:48:48.808154+00:00
-- url     : https://prove2.me/submissions/aac95499-d6a7-4ad4-9c5e-d249f3ecbd67

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_60.hex_a5.Thm_Formalism_L2_DIV_Test3_tD_eigAt
import Theorems.hex_0b.hex_b9.Thm_Formalism_L2_DIV_Test3_tD_hasRes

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
theorem _root_.solution : tD.inertTypeEigenspaceSum p1 = ⊤ := by
  rw [eq_top_iff, ← tD_eigAt]
  exact eigAt_le_eigSum (op := tD.opAll) tD_hasRes
end Formalism.L2.DIV.Test3
