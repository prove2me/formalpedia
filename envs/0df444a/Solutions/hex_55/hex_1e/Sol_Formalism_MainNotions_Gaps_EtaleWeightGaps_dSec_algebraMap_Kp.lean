-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.dSec_algebraMap_Kp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:09:05.409049+00:00
-- url     : https://prove2.me/submissions/43176134-3e63-4143-8d23-1175920df4b4

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Theorems.hex_11.hex_44.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLw_algebraMap_Kp
import Theorems.hex_b0.hex_da.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_dSec_apply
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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
attribute [local instance] LwAlgKl
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (l : Fin (WeightFamilies.dimY D j)) (c : Kp X la N) :
    ∃ c' : Kp X la N, dSec X la w l (algebraMap (Kp X la N) (Lw X la w) c) = algebraMap (Kp X la N) (Lw X la w) c' := by
  refine ⟨∑ κ, t0 X la κ * pdKp X la N (l.succ, κ) c, ?_⟩
  rw [dSec_apply, map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [pdLw_algebraMap_Kp, Algebra.smul_def, map_mul]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
