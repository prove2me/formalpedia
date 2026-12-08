-- Prove2me | solution 3 for PI.AlgValsFin.W.evI_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:19.824545+00:00
-- url     : https://prove2.me/submissions/18a9a329-7ab0-4f53-8986-d101f2b6fee0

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evI; try unfold diagUnits; try unfold atInf; first | rfl | ring | abel | norm_num | simp_all | grind)
