-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgStartOne.Qb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:07.854075+00:00
-- url     : https://prove2.me/submissions/5b7d4102-cddf-46bb-9740-4f213fc8cd9f

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgStartOne
theorem _root_.solution (X : GMod n) {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) (i : Fin 3) (Y : ℂ) :
    Qb X B i Y = qdet (Xb X B i) (Y + shB n B.j i) := by
  unfold Qb shB
  rw [add_sub_assoc]
  rfl
end GlobalTheory.CompanionTheory.RgStartOne
