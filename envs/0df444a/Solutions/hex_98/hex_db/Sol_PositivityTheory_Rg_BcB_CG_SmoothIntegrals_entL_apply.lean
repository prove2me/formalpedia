-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.SmoothIntegrals.entL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:57.150417+00:00
-- url     : https://prove2.me/submissions/201df8b3-794c-4e22-998e-2605c50e4bdd

import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_71.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped ContDiff Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.SmoothIntegrals
theorem _root_.solution (M : KMod n) (i j : Ix M) (A : M.V →L[ℂ] M.V) : entL M i j A = ent M A i j := rfl
end PositivityTheory.Rg.BcB.CG.SmoothIntegrals
