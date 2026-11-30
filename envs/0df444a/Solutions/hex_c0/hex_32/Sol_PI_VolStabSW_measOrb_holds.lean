-- Prove2me | solution 1 for PI.VolStabSW.measOrb_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:31:34.329063+00:00
-- url     : https://prove2.me/submissions/bec2bc56-aea3-4270-bb28-bfb6fdcd1526

import Mathlib
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_62.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_MeasOrbSt
import Definitions.hex_2c.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_PosNear
import Definitions.hex_eb.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoMeas
import Theorems.hex_a9.hex_72.Thm_PI_VolStabSW_TopoMeas_measurable_adm
import Theorems.hex_ca.hex_32.Thm_PI_VolStabSW_PositiveNearLattice_continuous_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField MeasureTheory PI.VolFromSW
namespace PI.VolStabSW
theorem _root_.solution : MeasOrb := by
  intro F E _ _ _ _ _ σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet Φ hΦ
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  exact (TopoMeas.measurable_adm Φ hΦ).comp
    (PositiveNearLattice.continuous_orbit σ J (ratTup (AF F) X0)).measurable
end PI.VolStabSW
