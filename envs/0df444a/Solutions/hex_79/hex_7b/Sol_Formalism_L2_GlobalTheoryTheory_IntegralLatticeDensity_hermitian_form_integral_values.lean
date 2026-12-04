-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.hermitian_form_integral_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:53.454582+00:00
-- url     : https://prove2.me/submissions/112015fb-e135-4f7a-9c81-03324104a40e

import Mathlib
import Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Theorems.hex_9d.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_HfGenRec_of_arith
import Theorems.hex_d4.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_HfIntRec_of_gen
import Theorems.hex_80.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_arithmetic_hermitian_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : HfIntRec := HfIntRec_of_gen (HfGenRec_of_arith arithmetic_hermitian_form)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
