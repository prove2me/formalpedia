-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.hs_Pz_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:56.296497+00:00
-- url     : https://prove2.me/submissions/03a480d5-6aba-4a65-b6ac-262f149c5282

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Theorems.hex_3c.hex_18.Thm_GlobalTheory_CompanionTheory_UGeo_Pz_conj
import Theorems.hex_2d.hex_e9.Thm_GlobalTheory_CompanionTheory_UGeo_Pz_J
import Theorems.hex_e9.hex_53.Thm_GlobalTheory_CompanionTheory_UGeo_hs_conjTranspose
import Theorems.hex_c3.hex_42.Thm_GlobalTheory_CompanionTheory_UGeo_hs_J_mul
import Theorems.hex_56.hex_21.Thm_GlobalTheory_CompanionTheory_UGeo_hs_mul_J
import Theorems.hex_8d.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_S7_toM_inv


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
theorem _root_.solution (hA : IsGrad ε A) (x : S7.UJ ε) : hs (Pz A * S7.toM x⁻¹) = hs (S7.toM x * Pz A) := by
  rw [S7.toM_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  show hs (Pz A * Formalism.REAL.Jm ε * (S7.toM x)ᴴ * Formalism.REAL.Jm ε) = _
  rw [hs_mul_J, Pz_J hA, Matrix.mul_assoc, hs_J_mul, ← hs_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    Pz_conj hA]
end GlobalTheory.CompanionTheory.UGeo
