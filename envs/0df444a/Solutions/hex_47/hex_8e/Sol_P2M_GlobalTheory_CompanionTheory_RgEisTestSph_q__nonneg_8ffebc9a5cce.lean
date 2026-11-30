-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RgEisTestSph_q__nonneg_8ffebc9a5cce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:03:20.09228+00:00
-- url     : https://prove2.me/submissions/ad7855c0-39d4-46c6-843b-caf6148753b2

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists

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
theorem _root_.solution (u : mixedSpace k) : 0 ≤ q₀ u := by
  unfold q₀
  exact Finset.sum_nonneg fun w _ => sq_nonneg _
end GlobalTheory.CompanionTheory.RgEisTestSph
