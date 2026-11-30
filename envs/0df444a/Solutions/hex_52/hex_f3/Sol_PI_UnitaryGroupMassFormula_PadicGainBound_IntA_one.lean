-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PadicGainBound.IntA_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:41:19.775761+00:00
-- url     : https://prove2.me/submissions/538bf6d3-fc20-49be-9131-8db798d5afe1

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
import Theorems.hex_a9.hex_ab.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_zero
import Theorems.hex_a7.hex_d6.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PadicGainBound
variable {σ τ Kc : Type} [Field Kc] (Oc : Subring Kc)
namespace PI.UnitaryGroupMassFormula.PadicGainBound
theorem _root_.solution : IntA Oc (1 : MvPowerSeries σ (MvPolynomial τ Kc)) := fun n => by
  classical
  rw [MvPowerSeries.coeff_one]; split_ifs
  · exact coeffsIn_one Oc
  · exact coeffsIn_zero Oc
end PI.UnitaryGroupMassFormula.PadicGainBound
