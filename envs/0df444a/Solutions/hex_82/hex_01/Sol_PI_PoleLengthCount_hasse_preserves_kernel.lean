-- Prove2me | solution 1 for PI.PoleLengthCount.hasse_preserves_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:13:45.987252+00:00
-- url     : https://prove2.me/submissions/9a0ee729-e089-40ec-b86c-98a35746195e

import Definitions.hex_ad.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AssembleAlt
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Definitions.hex_bc.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Vanish
import Theorems.hex_45.hex_84.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_HK
import Theorems.hex_66.hex_a9.Thm_hasse_presentation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) : HKPres G la := fun β x hx =>
  (mem_HK X la G.w).2 (hasse_presentation X la G.w wF β x ((mem_HK X la G.w).1 hx))
end PI.PoleLengthCount
