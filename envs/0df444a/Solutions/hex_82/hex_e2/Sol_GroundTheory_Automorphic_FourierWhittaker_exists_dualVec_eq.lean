-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.exists_dualVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:07:40.548469+00:00
-- url     : https://prove2.me/submissions/5650c0e7-a28d-410c-b997-127d132dcbc6

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles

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
theorem _root_.solution {ξ : ι → K} (hξ : IsDual ξ) : ∃ n, dualVec n = ξ := by
  have hint : ∀ i k, ∃ m : ℤ, Algebra.trace ℚ K (ξ i * integralBasis K k) = m := by
    intro i k
    obtain ⟨m, hm⟩ := (GroundTheory.Global.algebraMap_mem_finiteInvDifferent_iff (ξ i)).1 (hξ i)
      (RingOfIntegers.basis K k)
    exact ⟨m, by rw [integralBasis_apply, ← hm]; rfl⟩
  choose m hm using hint
  refine ⟨fun p => m p.1 p.2, funext fun i => ?_⟩
  rw [dualVec]
  conv_rhs => rw [← (traceDualBasis K).sum_repr (ξ i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [traceDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, hm]
end GroundTheory.Automorphic.FourierWhittaker
