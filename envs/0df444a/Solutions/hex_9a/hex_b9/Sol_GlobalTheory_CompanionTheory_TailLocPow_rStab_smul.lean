-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TailLocPow.rStab_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:47.779949+00:00
-- url     : https://prove2.me/submissions/027d750e-f663-428b-aaf7-b353741a794b

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_ad.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocMIterateDiag
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcB.F (LF)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TailLocPow
namespace GlobalTheory.CompanionTheory.TailLocPow
theorem _root_.solution {H : Type} [Group H] (c : ℂ) (hc : c ≠ 0) (u : H → ℂ) :
    rStab (fun x => c * u x) = rStab u := by
  ext k
  show (∀ x, c * u (x * k) = c * u x) ↔ (∀ x, u (x * k) = u x)
  exact forall_congr' fun x => mul_right_inj' hc
end GlobalTheory.CompanionTheory.TailLocPow
