-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:38:36.502962+00:00
-- url     : https://prove2.me/submissions/131d2523-4b40-4544-b857-99014f7065d8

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
theorem _root_.solution {x y : MvPolynomial τ Kc} (hx : IntP Oc x) (hy : IntP Oc y) : IntP Oc (x + y) := fun m => by
  rw [MvPolynomial.coeff_add]; exact Oc.add_mem (hx m) (hy m)
end PI.UnitaryGroupMassFormula.PadicGainBound
