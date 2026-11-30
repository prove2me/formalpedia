-- Prove2me | solution 1 for Formalism.L2.DIV.idempotent_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T10:35:25.656409+00:00
-- url     : https://prove2.me/submissions/d0660e29-ea39-4fa6-b4aa-ffd5506765f4

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Theorems.hex_73.hex_32.Thm_Formalism_L2_DIV_idemOfSpec_of
import Theorems.hex_7c.hex_b6.Thm_Formalism_L2_DIV_idemOf_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues
namespace Formalism.L2.DIV
theorem _root_.solution : IdemOfSpec := by
  exact idemOfSpec_of (fun K _ _ G _ _ X hX => idemOf_mul_self X hX)
end Formalism.L2.DIV
