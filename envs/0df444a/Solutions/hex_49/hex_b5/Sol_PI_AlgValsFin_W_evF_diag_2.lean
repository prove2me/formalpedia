-- Prove2me | solution 2 for PI.AlgValsFin.W.evF_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:35:47.629038+00:00
-- url     : https://prove2.me/submissions/7386d2c2-2489-4ba2-82b1-5ade0335cb5a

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
theorem solution (v : HeightOneSpectrum (𝓞 L)) (k : Lˣ) : evF v (diagUnits L k) = atFin v k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
