-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisTestSph.contDiff_normAtPlace_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:03:15.444854+00:00
-- url     : https://prove2.me/submissions/6cf0002a-0d56-44aa-afc9-b8c1e2473b22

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
theorem _root_.solution (w : InfinitePlace k) :
    ContDiff ℝ (∞) fun u : mixedSpace k => normAtPlace w u ^ 2 := by
  by_cases hw : w.IsReal
  · have h : (fun u : mixedSpace k => normAtPlace w u ^ 2) = fun u => ‖u.1 ⟨w, hw⟩‖ ^ 2 := by
      funext u
      rw [normAtPlace_apply_of_isReal hw]
    rw [h]
    exact (contDiff_norm_sq ℝ).comp
      ((contDiff_apply ℝ ℝ (⟨w, hw⟩ : {w : InfinitePlace k // w.IsReal})).comp contDiff_fst)
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have h : (fun u : mixedSpace k => normAtPlace w u ^ 2) = fun u => ‖u.2 ⟨w, hc⟩‖ ^ 2 := by
      funext u
      rw [normAtPlace_apply_of_isComplex hc]
    rw [h]
    exact (contDiff_norm_sq ℝ).comp
      ((contDiff_apply ℝ ℂ (⟨w, hc⟩ : {w : InfinitePlace k // w.IsComplex})).comp contDiff_snd)
end GlobalTheory.CompanionTheory.RgEisTestSph
