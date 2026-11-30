-- Prove2me | solution 1 for PI.PoleLengthCount.column_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:05:17.896452+00:00
-- url     : https://prove2.me/submissions/5ec41c39-6702-42dd-b1ee-99e7d44ba445

import Definitions.hex_e7.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_ColDeriv
import Definitions.hex_ec.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_UnitCols
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
import Definitions.hex_0b.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Closed
import Theorems.hex_fa.hex_6c.Thm_PI_PoleLengthCount_colDeriv_of
import Theorems.hex_79.hex_f9.Thm_PoleLengthBounds_taylorHasse_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) : ColDeriv G la :=
  colDeriv_of PoleLengthBounds.taylorHasse_holds G la
end PI.PoleLengthCount
