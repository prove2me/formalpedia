-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PadicGainBound.IntA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:41:34.264476+00:00
-- url     : https://prove2.me/submissions/c3f9ca9f-b3f7-4a91-84d9-5263955d9438

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
import Theorems.hex_9f.hex_42.Thm_P2M_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_mul__fb114941055d
import Theorems.hex_98.hex_18.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_sum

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
    IntA Oc (F * G) := fun n => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact coeffsIn_sum Oc _ _ fun q _ => coeffsIn_mul₂ Oc (hF _) (hG _)
end PI.UnitaryGroupMassFormula.PadicGainBound
