-- Prove2me | solution 1 for GlobalTheory.DGamCoprime.one_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:28.228054+00:00
-- url     : https://prove2.me/submissions/31a6324e-0a66-4e17-96e5-5e9e8603f896

import Mathlib
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Theorems.hex_74.hex_49.Thm_GlobalTheory_DGamCoprime_one_le_L

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.DGamCoprime
variable {D : D7} (L : SizeData₂ D)
namespace GlobalTheory.DGamCoprime
theorem _root_.solution : 1 ≤ L.sc.b := Real.one_le_exp (by linarith [one_le_L L])
end GlobalTheory.DGamCoprime
