-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.example_types_separated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:43:25.658607+00:00
-- url     : https://prove2.me/submissions/fcd36769-4bd6-4661-b4cd-467a8c6632a7

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_4a.hex_c9.Thm_Formalism_L2_DIV_DefFam3_typesSep3_of
import Theorems.hex_d9.hex_3f.Thm_Formalism_L2_DIV_Test_tB_ok
import Theorems.hex_8e.hex_a5.Thm_Formalism_L2_DIV_Test_tF_sep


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
theorem _root_.solution : exampleRationalFamily.TypesSep3 :=
  exampleRationalFamily.typesSep3_of tB_ok.comm tF_sep (fun _ _ _ _ _ h => h)
end Formalism.L2.DIV.Test3
