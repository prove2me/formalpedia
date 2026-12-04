-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.example_family_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:31.889422+00:00
-- url     : https://prove2.me/submissions/ff2d7e76-41ec-4297-b28a-36f48a92245e

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_5b.hex_78.Thm_Formalism_L2_DIV_Test3_tD_ok
import Theorems.hex_73.hex_22.Thm_Formalism_L2_DIV_Test_tF_ok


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
theorem _root_.solution : exampleRationalFamily.Ok3 1 := ⟨tF_ok, fun _ => tD_ok, fun _ _ => tD_ok⟩
end Formalism.L2.DIV.Test3
