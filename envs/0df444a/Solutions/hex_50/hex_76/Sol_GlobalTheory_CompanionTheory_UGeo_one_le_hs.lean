-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.one_le_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:39.45517+00:00
-- url     : https://prove2.me/submissions/f895459d-e0fa-41dd-9796-ac31bc9f41bb

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Theorems.hex_48.hex_50.Thm_GlobalTheory_CompanionTheory_UGeo_hs_mul_le
import Theorems.hex_10.hex_55.Thm_GlobalTheory_CompanionTheory_UGeo_hs_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
namespace GlobalTheory.CompanionTheory.UGeo
theorem _root_.solution {P : Matrix (Fin n) (Fin n) ℂ} (h2 : P * P = P) (h0 : P ≠ 0) : 1 ≤ hs P := by
  have h := hs_mul_le P P
  rw [h2] at h
  have hp := hs_pos h0
  nlinarith
end GlobalTheory.CompanionTheory.UGeo
