-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm.ArchUnder.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:56:12.484833+00:00
-- url     : https://prove2.me/submissions/f151468e-8f3b-480d-8673-bb95c2add03d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
import Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
import Definitions.hex_e2.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IntegralCoordinatesNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts (NonArchimedeanDefectBound ArchimedeanHeightBound)
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
namespace ArchUnder
theorem _root_.solution {H H' : D7 → Prop} (hH : ∀ D, H' D → H D) (h : ArchUnder H) : ArchUnder H' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun D hD => h D (hH D hD)⟩
end ArchUnder
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
