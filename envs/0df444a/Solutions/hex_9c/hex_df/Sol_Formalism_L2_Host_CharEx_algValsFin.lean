-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.algValsFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:31.073597+00:00
-- url     : https://prove2.me/submissions/56a5ecc7-7f14-447b-8d34-421fda6993ed

import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Definitions.hex_2b.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgValsFin
import Definitions.hex_f1.hex_87.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExVal
import Theorems.hex_f3.hex_b4.Thm_algebraic_values_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (L : Type) [Field L] [NumberField L] : AlgValsFin L := algebraic_values_finite L
end Formalism.L2.Host.CharEx
