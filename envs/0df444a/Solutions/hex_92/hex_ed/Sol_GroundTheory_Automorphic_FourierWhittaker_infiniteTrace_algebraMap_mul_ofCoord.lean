-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.infiniteTrace_algebraMap_mul_ofCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:07:53.427388+00:00
-- url     : https://prove2.me/submissions/3c154620-52ee-4d69-820c-9254e996da97

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Theorems.hex_2e.hex_2a.Thm_GroundTheory_Global_homeomorphMixedSpace_algebraMap
import Theorems.hex_3b.hex_58.Thm_GroundTheory_Global_homeomorphMixedSpace_mul
import Theorems.hex_03.hex_db.Thm_GroundTheory_Global_mixedTrace_homeomorphMixedSpace
import Theorems.hex_7f.hex_96.Thm_GroundTheory_Global_mixedTrace_mixedEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (q : K) (t : BIdx K → ℝ) :
    GroundTheory.Global.infiniteTrace K (algebraMap K (InfiniteAdeleRing K) q * ofCoord t) =
      ∑ j, t j * (Algebra.trace ℚ K (q * integralBasis K j) : ℝ) := by
  rw [← GroundTheory.Global.mixedTrace_homeomorphMixedSpace, GroundTheory.Global.homeomorphMixedSpace_mul,
    homeomorphMixedSpace_algebraMap, homeomorphMixedSpace_ofCoord, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_smul, latticeBasis_apply, ← map_mul,
    GroundTheory.Global.mixedTrace_mixedEmbedding, smul_eq_mul]
end GroundTheory.Automorphic.FourierWhittaker
