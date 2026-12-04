-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhDec.DegreeP.Wm_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:19:25.880957+00:00
-- url     : https://prove2.me/submissions/63010116-3217-4841-951f-09a4aa9c91f8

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
theorem _root_.solution (F : Filt X A) (c : ℝ) : Stab (Wm F c) := by
  intro Y
  have : Wm F c ≤ (Wm F c).comap (actM X.E Y).dualMap :=
    sSup_le fun M hM ψ hψ => (le_sSup hM : M ≤ Wm F c) (hM.2 Y ψ hψ)
  exact fun ψ hψ => this hψ
end GlobalTheory.CompanionTheory.RgExhDec.DegreeP
