-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.Iota.iota_surjective_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:10.700454+00:00
-- url     : https://prove2.me/submissions/1ddf65fb-20d4-4d36-8828-3fa88b24b266

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
import Theorems.hex_c9.hex_fd.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_iota_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaModX.Iota
theorem _root_.solution : IotaSurj := by
  intro D u u' F0 Λ hΛ x w hw
  have hg : gS D ≠ 0 := by
    unfold gS
    exact Nat.mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero
  exact iota_gen Λ hΛ.2.1.1 hΛ.2.1.2.1 (gS D) hg (lf D F0) x.1 hΛ.2.1.2.2.2 x.2.2.1 w hw
end PI.UnitaryGroupMassFormula.BetaModX.Iota
