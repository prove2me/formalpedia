-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PadicGainBound.IntA_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:44.412552+00:00
-- url     : https://prove2.me/submissions/a7ac626c-5f45-4475-9e2e-21770332a048

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
import Theorems.hex_4b.hex_92.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_add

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
theorem _root_.solution {F G : MvPowerSeries σ (MvPolynomial τ Kc)} (hF : IntA Oc F) (hG : IntA Oc G) :
    IntA Oc (F + G) := fun n => by
  rw [map_add]; exact coeffsIn_add Oc (hF n) (hG n)
end PI.UnitaryGroupMassFormula.PadicGainBound
