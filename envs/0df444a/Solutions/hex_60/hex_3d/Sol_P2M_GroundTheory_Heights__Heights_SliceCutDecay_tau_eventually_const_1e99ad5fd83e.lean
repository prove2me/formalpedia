-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutDecay_tau_eventually_const_1e99ad5fd83e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:12.524937+00:00
-- url     : https://prove2.me/submissions/f02fb70e-060e-4538-92cc-e6d347b3cd0a

import Mathlib
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_7e.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutDecay
import Theorems.hex_14.hex_23.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_mem_Icc_57a0d0358e0c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutDecay
namespace GroundTheory.Heights₂.Heights.SliceCutDecay
theorem _root_.solution {u : ℝ} (hu : u ∉ Set.Icc (0 : ℝ) 1) :
    ∃ a : ℝ, Real.smoothTransition =ᶠ[𝓝 u] fun _ => a := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hu | hu
  · exact ⟨0, Filter.eventually_of_mem (Iio_mem_nhds hu) fun v hv =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt hv)⟩
  · exact ⟨1, Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v hv =>
      Real.smoothTransition.one_of_one_le (le_of_lt hv)⟩
end GroundTheory.Heights₂.Heights.SliceCutDecay
