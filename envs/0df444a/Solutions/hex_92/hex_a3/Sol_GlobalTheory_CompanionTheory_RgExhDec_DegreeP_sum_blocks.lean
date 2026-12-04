-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhDec.DegreeP.sum_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:19:36.675318+00:00
-- url     : https://prove2.me/submissions/8a0c8dbf-3cd5-43bf-84c6-a19eaee65cea

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.RgExhDec.DegreeP
theorem _root_.solution (B : GradBasis A) {N : Type*} [AddCommMonoid N] (f : Fin n → N) :
    ∑ p, f p = ∑ k : Fin (dims n B.j 0), f (stdBlocks (dims n B.j) B.hj ⟨0, k⟩) +
      (∑ k : Fin (dims n B.j 1), f (stdBlocks (dims n B.j) B.hj ⟨1, k⟩) +
      ∑ k : Fin (dims n B.j 2), f (stdBlocks (dims n B.j) B.hj ⟨2, k⟩)) := by
  rw [← (stdBlocks (dims n B.j) B.hj).sum_comp f, Fintype.sum_sigma, Fin.sum_univ_three, add_assoc]
end GlobalTheory.CompanionTheory.RgExhDec.DegreeP
