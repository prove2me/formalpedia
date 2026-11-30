-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.adelicChar_neg_pair_dualVec_torusPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:29.760318+00:00
-- url     : https://prove2.me/submissions/b1f59160-a13f-45c3-be36-f23140a65d75

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Theorems.hex_92.hex_ed.Thm_GroundTheory_Automorphic_FourierWhittaker_infiniteTrace_algebraMap_mul_ofCoord
import Theorems.hex_90.hex_f2.Thm_GroundTheory_Automorphic_FourierWhittaker_trace_dualVec_mul
import Theorems.hex_65.hex_db.Thm_GroundTheory_Automorphic_FourierWhittaker_pair_torusPt
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_c0.hex_c2.Thm_GroundTheory_Global_LatticePoisson_mFourier_toTorus
import Theorems.hex_c0.hex_de.Thm_GroundTheory_Global_adelicChar_infinite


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
theorem _root_.solution (n : ι × BIdx K → ℤ) (t : ι × BIdx K → ℝ) :
    (GroundTheory.Global.adelicChar K (-pair (dualVec n) (torusPt t)) : ℂ) =
      UnitAddTorus.mFourier n (GroundTheory.Global.LatticePoisson.toTorus t) := by
  rw [pair_torusPt, ← map_neg, GroundTheory.Global.LatticePoisson.mFourier_toTorus]
  have := GroundTheory.Global.adelicChar_infinite (K := K)
    (-∑ i, algebraMap K (InfiniteAdeleRing K) (dualVec n i) * ofCoord fun j => t (i, j))
  refine (congrArg (fun z : Circle => (z : ℂ)) this).trans ?_
  congr 2
  rw [map_neg (GroundTheory.Global.infiniteTrace K), neg_neg, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [infiniteTrace_algebraMap_mul_ofCoord]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_dualVec_mul]
  push_cast
  ring
end GroundTheory.Automorphic.FourierWhittaker
