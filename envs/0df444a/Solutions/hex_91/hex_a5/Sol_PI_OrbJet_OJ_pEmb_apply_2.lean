-- Prove2me | solution 2 for PI.OrbJet.OJ.pEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:51.553278+00:00
-- url     : https://prove2.me/submissions/59f4c062-59ad-4cad-a897-cfe3aa473226

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt Lt' : Type} {N0 N1 : ℕ}
theorem solution (φ : Lt ↪ Lt') (γ : Type) (v : Lt × γ) : pEmb φ γ v = (φ v.1, v.2) := by 
  rfl
