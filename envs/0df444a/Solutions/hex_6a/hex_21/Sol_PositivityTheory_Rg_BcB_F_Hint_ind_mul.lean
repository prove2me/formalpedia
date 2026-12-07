-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Hint.ind_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:27:51.652075+00:00
-- url     : https://prove2.me/submissions/32e5968a-38f0-462c-960a-12fbb8137c46

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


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
open PositivityTheory.Rg.BcB.F.Hint
namespace PositivityTheory.Rg.BcB.F.Hint
theorem _root_.solution {H : Type} [Group H] (K : Subgroup H) {k : H} (hk : k ∈ K) (x : H) :
    (K : Set H).indicator (1 : H → ℂ) (x * k) = (K : Set H).indicator 1 x := by
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem (show x * k ∈ (K : Set H) from K.mul_mem hx hk),
      Set.indicator_of_mem (show x ∈ (K : Set H) from hx)]
    rfl
  · rw [Set.indicator_of_notMem (show x * k ∉ (K : Set H) from fun h => hx ((K.mul_mem_cancel_right hk).1 h)),
      Set.indicator_of_notMem (show x ∉ (K : Set H) from hx)]
end PositivityTheory.Rg.BcB.F.Hint
