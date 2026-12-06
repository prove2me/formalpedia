-- Prove2me | solution 2 for GlobalTheory.ImageHeightUnique.imageHeight_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:32:42.688574+00:00
-- url     : https://prove2.me/submissions/0be9d33e-3891-448c-bad0-0650c74c843d

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Theorems.hex_9a.hex_36.Thm_GlobalTheory_ImageHeightUnique_isImageHeight_unique
import Theorems.hex_a1.hex_52.Thm_GlobalTheory_CompHt_isImageHeight_imageHeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt
open GlobalTheory GlobalTheory.ImageHeightUnique
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {N : ℕ}
set_option autoImplicit false
open MvPolynomial NumberField Module
open scoped Matrix
namespace GlobalTheory.ImageHeightUnique
namespace _root_.GlobalTheory.ImageHeightUnique
theorem _root_.solution : ∀ (K V Ω : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [Field Ω] [Algebra K Ω] (Nm : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V)
    (ev : V →ₗ[K] Ω) (D : ℕ) (h : ℝ), _root_.GlobalTheory.CompHt.IsImageHeight Nm L ev D h → _root_.GlobalTheory.CompHt.imageHeight Nm L ev D = h := by
  intro K V Ω _ _ _ _ _ _ _ _ Nm L ev D h hh
  exact _root_.GlobalTheory.ImageHeightUnique.isImageHeight_unique (_root_.GlobalTheory.CompHt.isImageHeight_imageHeight ⟨h, hh⟩) hh
end _root_.GlobalTheory.ImageHeightUnique
end GlobalTheory.ImageHeightUnique
