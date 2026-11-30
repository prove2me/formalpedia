-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.smul_Lc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:34.58125+00:00
-- url     : https://prove2.me/submissions/5f162496-04b1-4b5e-a348-19134866bdc9

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (c0 : X.Kl la) (z : Lc X la G.w) : (algebraMap (X.Kl la) (Kp X la G.N) c0) • z = c0 • z := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply (Kp X la G.N) (Rp X la G.N) (Lc X la G.w),
    IsScalarTower.algebraMap_apply (X.Kl la) (Rp X la G.N) (Lc X la G.w),
    IsScalarTower.algebraMap_apply (X.Kl la) (Kp X la G.N) (Rp X la G.N)]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
