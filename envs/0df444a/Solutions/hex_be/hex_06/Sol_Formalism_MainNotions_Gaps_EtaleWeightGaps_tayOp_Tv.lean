-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.tayOp_Tv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:43.503073+00:00
-- url     : https://prove2.me/submissions/b2d6ed6a-603e-40dd-a32f-ea90a0cba0bf

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (q : Idx D j N) : tayOp X la N (Tv X la N q) = MvPowerSeries.C (Tv X la N q) + MvPowerSeries.X q := by
  show tayOp X la N (algebraMap (Pol X la N) (Op X la N) (MvPolynomial.X q)) = _
  rw [tayOp, Tay.loc_algebraMap, tayPol, Tay.pol_X, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X] <;> rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
