-- Prove2me | solution 2 for PI.AlgValsFin.W.evI_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:20.517781+00:00
-- url     : https://prove2.me/submissions/073bff11-da70-433c-a81f-89a70a3f6b6a

import Definitions.hex_23.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_ValuedAtFin
import Definitions.hex_ab.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_EvFLocalIdeleSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open PI PI.AlgValsFin PI.AlgValsFin.W
variable {L : Type} [Field L] [NumberField L]
theorem solution (w : InfinitePlace L) (k : Lˣ) : evI w (diagUnits L k) = atInf w k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
