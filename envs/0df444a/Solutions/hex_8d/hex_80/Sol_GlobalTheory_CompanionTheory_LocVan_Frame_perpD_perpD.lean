-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.Frame.perpD_perpD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:22.652715+00:00
-- url     : https://prove2.me/submissions/7b0abb58-02c3-4683-82a5-453b3390c9bb

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
import Theorems.hex_2d.hex_16.Thm_P2M_GlobalTheory_CompanionTheory_LocVan_Frame_perp_perp__7eba28cc9e10
import Theorems.hex_89.hex_9b.Thm_GlobalTheory_CompanionTheory_LocVan_perp_img


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan.Frame
theorem _root_.solution (d : GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) :
    perpD (starRingEnd ℂ) d (perpD (starRingEnd ℂ) d W) = img (d * thC n d) W := by
  rw [perpD, perpD, perp_img, perp_perp', img_mul]
end GlobalTheory.CompanionTheory.LocVan.Frame
