-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.one_mem_aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:06:15.368573+00:00
-- url     : https://prove2.me/submissions/25257714-797a-444b-98f6-a1d1c0bb7ba7

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
import Theorems.hex_db.hex_2c.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_differentIdealPowers_eq_inv
import Theorems.hex_62.hex_a8.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_JdS_pow_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt IsDedekindDomain
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (D : Formalism.BasicNotions.D7) (i : Fin (D.R.rS + 1)) (o : 𝓞 D.host.E) :
    (o : D.host.E) ∈ differentIdealPowers D i := by
  obtain ⟨k, hk⟩ := differentIdealPowers_eq_inv D i
  rw [hk, FractionalIdeal.mem_inv_iff (JdS_pow_ne_zero D k)]
  intro y hy
  obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
  exact (FractionalIdeal.mem_one_iff _).2 ⟨o * a, by rw [map_mul]⟩
end PI.UnitaryGroupMassFormula.CntFormula.R6
