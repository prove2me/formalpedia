-- Prove2me | solution 1 for PI.FglChordFactor.Wk.hasSubst2
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:00:58.480802+00:00
-- url     : https://prove2.me/submissions/f3346bef-13e8-47aa-a618-93b2fe77af4d

import Mathlib
import Definitions.hex_08.hex_03.Def_Formalism_PeriodIntegrals_FglChordFactor
import Definitions.hex_30.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_SubstMem
import Definitions.hex_18.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_FormalGroupLawExists
import Definitions.hex_b9.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_SubstPairSecondVariable
import Theorems.hex_45.hex_f9.Thm_PI_AddIntG_Wk_mem_SerS
import Theorems.hex_dd.hex_5f.Thm_PI_AddIntG_Wk_mvsubst_mem_SerS
import Theorems.hex_2a.hex_d5.Thm_PI_AddIntG_Wk_subst_mem_SerS
import Theorems.hex_c7.hex_50.Thm_PI_AddIntG_Wk_subst_psubst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.FglChordFactor PI.FglChordFactor.Wk
open PI.AddIntG.Wk (SerS mem_SerS mvsubst_mem_SerS subst_mem_SerS subst_psubst)
variable {p : ℕ} [Fact p.Prime]
namespace PI.FglChordFactor.Wk
theorem _root_.solution {u v : MvPowerSeries (Fin 2) ℂ_[p]} (hu : MvPowerSeries.constantCoeff u = 0)
    (hv : MvPowerSeries.constantCoeff v = 0) : MvPowerSeries.HasSubst ![u, v] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.2 ⟨by simpa using hu, by simpa using hv⟩)
end PI.FglChordFactor.Wk
