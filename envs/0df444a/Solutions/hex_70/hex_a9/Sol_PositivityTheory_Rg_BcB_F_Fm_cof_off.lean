-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Fm.cof_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:15.606142+00:00
-- url     : https://prove2.me/submissions/0c23ecd0-737a-42d8-bf38-57390929fb61

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemKGL
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
import Theorems.hex_66.hex_c4.Thm_PositivityTheory_Rg_BcB_F_Fm_cof_of_test

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Fm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.Fm
theorem _root_.solution (P : Finset (Pl E)) {φ ψ : ∀ w : Pl E, LF a b w} (h : IsTestP φ) (hψ : ∀ w ∉ P, ψ w = φ w) :
    ∀ᶠ w in cofinite, ψ w = ((K2 a b w : Subgroup _) : Set _).indicator 1 := by
  filter_upwards [cof_of_test h, P.finite_toSet.compl_mem_cofinite] with w h1 h2
  rw [hψ w h2, h1]
end PositivityTheory.Rg.BcB.F.Fm
