-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:31:33.086379+00:00
-- url     : https://prove2.me/submissions/e3585b9e-b7d8-4221-9d67-dc9579dc5e37

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound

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
theorem _root_.solution : IntP Oc (1 : MvPolynomial τ Kc) := fun m => by
  classical
  rw [MvPolynomial.coeff_one]; split_ifs
  · exact Oc.one_mem
  · exact Oc.zero_mem
end PI.UnitaryGroupMassFormula.PadicGainBound
