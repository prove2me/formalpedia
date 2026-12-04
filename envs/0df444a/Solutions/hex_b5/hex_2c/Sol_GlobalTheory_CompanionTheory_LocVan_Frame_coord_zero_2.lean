-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LocVan.Frame.coord_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:11.398457+00:00
-- url     : https://prove2.me/submissions/d0ad0e5c-4bed-49cd-9585-dd1a37ece497

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
import Theorems.hex_9a.hex_57.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_coord_mem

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
theorem _root_.solution (A : Matrix (Fin n) (Fin n) ℂ) (P : GL (Fin n) ℂ) (l : Fin n → ℂ)
    (hl : Function.Injective l) (hA : A * P.val = P.val * Matrix.diagonal l)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ x ∈ W, A *ᵥ x ∈ W) {x : Fin n → ℂ} (hx : x ∈ W)
    (i : Fin n) (hi : P.val *ᵥ Pi.single i 1 ∉ W) : ((P⁻¹ : GL (Fin n) ℂ).val *ᵥ x) i = 0 := by
  by_contra h
  exact hi (coord_mem A P l hl hA W hW hx i h)
end GlobalTheory.CompanionTheory.LocVan.Frame
