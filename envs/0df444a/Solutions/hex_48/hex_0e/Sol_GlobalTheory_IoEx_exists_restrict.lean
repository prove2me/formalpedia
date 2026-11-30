-- Prove2me | solution 1 for GlobalTheory.IoEx.exists_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:17:35.974682+00:00
-- url     : https://prove2.me/submissions/8296b2b6-36c5-4a59-a23e-c75a05118f1a

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
namespace GlobalTheory.IoEx
theorem _root_.solution {R : Type} [CommRing R] {M : ℕ} (hM : 0 < M) (φ : HahnSeries ℚ R) :
    ∃ C : HahnSeries ℤ R, ∀ r : ℤ, C.coeff r = φ.coeff ((r : ℚ) / (M : ℚ)) := by
  refine ⟨⟨fun r => φ.coeff ((r : ℚ) / (M : ℚ)), ?_⟩, fun _ => rfl⟩
  have h := φ.isPWO_support
  rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt] at h ⊢
  intro f hf
  obtain ⟨m, n, hmn, hle⟩ := h (fun i => (f i : ℚ) / (M : ℚ)) hf
  refine ⟨m, n, hmn, ?_⟩
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  exact_mod_cast (div_le_div_iff_of_pos_right hM').1 hle
end GlobalTheory.IoEx
