-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm.IntUnder.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:02:01.333246+00:00
-- url     : https://prove2.me/submissions/c5d202bc-4116-4600-a324-e34cf9326da5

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
namespace IntUnder
theorem _root_.solution {H H' : D7 → Prop} {A A' : ∀ D : D7, Set (Ideal (𝓞 D.host.K))} (hH : ∀ D, H' D → H D)
    (hA : ∀ D, A' D ⊆ A D) (h : IntUnder H A) : IntUnder H' A' := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun D hD N B L Q hs => ?_⟩
  obtain ⟨S, dl, h1, h2⟩ := h D (hH D hD) N B L Q hs
  refine ⟨S, dl, h1, fun K _ _ emb ι zA zA' hn hz => h2 K emb ι zA zA' (fun ij => ?_) hz⟩
  obtain ⟨⟨c, hc, r⟩, ⟨c', hc', r'⟩⟩ := hn ij
  exact ⟨⟨c, hA D hc, r⟩, ⟨c', hA D hc', r'⟩⟩
end IntUnder
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
