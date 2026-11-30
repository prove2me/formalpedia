-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.aaI_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:22:58.902296+00:00
-- url     : https://prove2.me/submissions/d787feb1-ec9d-4219-af3a-7f8b24394c42

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_9b.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemInvCoe
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (a : Fin D.R.rS) :
    aaI D a = (((ddI D ^ (D.R.rS - (a : ℕ)) : Ideal (𝓞 D.host.E)) :
      FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E))⁻¹ := by
  unfold aaI
  have h : ((D.R.rS : ℤ) - (a : ℕ)) = ((D.R.rS - (a : ℕ) : ℕ) : ℤ) := by
    have := a.isLt
    omega
  rw [h, zpow_neg, zpow_natCast, FractionalIdeal.coeIdeal_pow]
  try rfl
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
