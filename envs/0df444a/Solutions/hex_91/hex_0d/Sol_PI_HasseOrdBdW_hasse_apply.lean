-- Prove2me | solution 1 for PI.HasseOrdBdW.hasse_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:32:22.244048+00:00
-- url     : https://prove2.me/submissions/d4fa5db2-0624-40fd-9e07-35bc93125f2b

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_70.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TayInvPow
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps MvPowerSeries
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.HasseOrdBdW
theorem _root_.solution (β : Idx D j N →₀ ℕ) (x : Lc X la w) :
    hasse X la w β x = MvPowerSeries.coeff β (tayLc X la w x) := rfl
end PI.HasseOrdBdW
