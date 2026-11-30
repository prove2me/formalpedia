-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_smul_Op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:04.848137+00:00
-- url     : https://prove2.me/submissions/28aa5490-6f1b-4e15-b262-b4940bea9b8c

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_b3.hex_53.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseKp_algebraMap
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_smul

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (β : Idx D j N →₀ ℕ) (a : Op X la N) (x : Rp X la N) : hasseRp X la N β (a • x) =
    ∑ q ∈ antidiagonal β, hasseOp X la N q.1 a • hasseRp X la N q.2 x := by
  rw [← algebraMap_smul (Kp X la N) a x, hasseRp_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hasseKp_algebraMap, algebraMap_smul]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
