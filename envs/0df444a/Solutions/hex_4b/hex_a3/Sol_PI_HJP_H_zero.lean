-- Prove2me | solution 1 for PI.HJP.H_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:37.890258+00:00
-- url     : https://prove2.me/submissions/94398ee3-909a-43c6-bf2a-cd4aa189695c

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Theorems.hex_bf.hex_6f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.HJP
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.HJP
theorem _root_.solution (x : Lw X la w) : H X la w 0 x = x := hasse_zero X la w x
end PI.HJP
