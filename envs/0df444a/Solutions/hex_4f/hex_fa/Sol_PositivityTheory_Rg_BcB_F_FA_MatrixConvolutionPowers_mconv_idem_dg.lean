-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers.mconv_idem_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:48:01.128517+00:00
-- url     : https://prove2.me/submissions/6caa7ccc-287d-424b-ab28-d6cea5708410

import Definitions.hex_89.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_PfmpowLoc
import Definitions.hex_53.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_PfmpowLev
import Definitions.hex_48.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_PfmpowAlg
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_7c.hex_47.Thm_PositivityTheory_Rg_BcB_F_FA_MatrixConvolutionPowers_idem_left
import Theorems.hex_65.hex_d3.Thm_PositivityTheory_Rg_BcB_F_FA_MatrixConvolutionPowers_mconv_idem_left
import Theorems.hex_37.hex_2d.Thm_PositivityTheory_Rg_BcB_F_FA_MatrixConvolutionPowers_mconv_zero_right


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
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers
set_option linter.unusedSectionVars false
attribute [local instance] borelG borelF borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)]
namespace PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers
theorem _root_.solution {V : ∀ w : Pl E, Subgroup (GLw a w × GLw b w)} {w : Pl E}
    (hV : IsOpen (V w : Set (GLw a w × GLw b w))) (hle : V w ≤ K2 a b w) (x y : κ w) :
    mconv (idem (V w)) (dg V w x y) = dg V w x y := by
  unfold dg
  split_ifs
  · exact mconv_idem_left hV hle fun v hv g => idem_left hv g
  · exact mconv_zero_right _
end PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers
