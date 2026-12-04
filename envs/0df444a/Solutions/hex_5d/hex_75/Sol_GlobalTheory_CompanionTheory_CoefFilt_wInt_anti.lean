-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefFilt.wInt_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:44:33.618957+00:00
-- url     : https://prove2.me/submissions/f596e435-c262-4fff-ac65-e3508e4990fa

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_35.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeFirstStatement
import Definitions.hex_c3.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecondStatement
import Definitions.hex_6e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapStarMul
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_d3.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefFilt
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefFilt
theorem _root_.solution {s s' : ℝ} (h : s ≤ s') (f : ℝ → ℂ) : wInt f s' ≤ wInt f s := by
  unfold wInt
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have : -2 * s' * t ≤ -2 * s * t := by nlinarith
  gcongr
end GlobalTheory.CompanionTheory.CoefFilt
