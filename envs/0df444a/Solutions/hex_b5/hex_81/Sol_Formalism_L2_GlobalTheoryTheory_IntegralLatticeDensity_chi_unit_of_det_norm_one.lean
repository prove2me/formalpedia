-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.chi_unit_of_det_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:07.348919+00:00
-- url     : https://prove2.me/submissions/eaa2131d-745f-43c6-8710-48f36f4c257f

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Theorems.hex_76.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_norm_chi_eq_one_of_normOne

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
theorem _root_.solution (D : D7) (hd : DetIdealsKernelNormOne D) (χ : IdE D → ℂ) (hχ : IsChi D χ) :
    ChiUnitDet D χ :=
  fun N L L' he h1 h2 => CU.norm_chi_eq_one_of_normOne D χ hχ (hd N L L' he h1 h2)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
