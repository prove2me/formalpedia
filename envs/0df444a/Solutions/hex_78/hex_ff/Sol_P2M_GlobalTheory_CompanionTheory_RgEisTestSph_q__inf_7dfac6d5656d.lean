-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RgEisTestSph_q__inf_7dfac6d5656d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:03:09.768358+00:00
-- url     : https://prove2.me/submissions/0529aa54-142c-4f71-8528-3a5fa0a8a2d4

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Theorems.hex_c6.hex_e3.Thm_GroundTheory_Global_normAtPlace_homeomorphMixedSpace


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
theorem _root_.solution (a : 𝔸[k]) : q₀ (homeomorphMixedSpace k a.1) =
    ∑ w : InfinitePlace k, ‖(adStd k).φ w a‖ ^ 2 := by
  unfold q₀
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [GroundTheory.Global.normAtPlace_homeomorphMixedSpace]
  show ‖a.1 w‖ ^ 2 = ‖(InfinitePlace.Completion.extensionEmbedding w) (a.1 w)‖ ^ 2
  rw [(InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
end GlobalTheory.CompanionTheory.RgEisTestSph
