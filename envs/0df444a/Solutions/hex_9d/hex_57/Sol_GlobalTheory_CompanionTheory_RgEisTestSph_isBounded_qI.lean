-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisTestSph.isBounded_qI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:04:54.718894+00:00
-- url     : https://prove2.me/submissions/50c5b6ef-f936-4640-b759-27366c7c2de7

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Theorems.hex_47.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_RgEisTestSph_q__nonneg_8ffebc9a5cce
import Theorems.hex_4c.hex_9e.Thm_P2M_GlobalTheory_CompanionTheory_RgEisTestSph_norm_le_sqrt_q__38ebe3ba5f03
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap ContDiff Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTestSph
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisTestSph
theorem _root_.solution {ι : Type} [Fintype ι] (c : ℝ) :
    Bornology.IsBounded {u : ι → mixedSpace k | qI u ≤ c} := by
  refine (Metric.isBounded_closedBall (x := (0 : ι → mixedSpace k)) (r := Real.sqrt c)).subset ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg c)]
  intro i
  refine (norm_le_sqrt_q₀ (u i)).trans (Real.sqrt_le_sqrt ?_)
  have hu' : qI u ≤ c := hu
  unfold qI at hu'
  exact le_trans (Finset.single_le_sum (f := fun i => q₀ (u i)) (fun i _ => q₀_nonneg (u i))
    (Finset.mem_univ i)) hu'
end GlobalTheory.CompanionTheory.RgEisTestSph
