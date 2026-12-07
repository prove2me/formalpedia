-- Prove2me | solution 2 for Formalism.L2.SG.Pf.ProdEApprox.mem_ballS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:26.552635+00:00
-- url     : https://prove2.me/submissions/43324f95-d0fb-482b-8135-3e2533a66f51

import Mathlib
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocalIntegralOfSubstitution
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_ExistsLatticeAutomorphismApprox
import Definitions.hex_98.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_DedekindLFunctions
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
variable {K : Type*} [Field K] [ValuativeRel K]
theorem solution {c x : K} : x ∈ ballS c ↔ valuation K x ≤ valuation K c := by 
  exact Iff.rfl
