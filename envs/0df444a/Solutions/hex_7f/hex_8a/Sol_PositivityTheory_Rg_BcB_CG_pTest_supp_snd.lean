-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pTest_supp_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:17.005568+00:00
-- url     : https://prove2.me/submissions/586a3877-ab2d-4805-8d69-12b280967a3f

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X × Y → ℂ}
    (hf : HasCompactSupport f) (x : X) : HasCompactSupport fun y => f (x, y) :=
  HasCompactSupport.intro (hf.isCompact.image continuous_snd) fun y hy => by
    by_contra h; exact hy ⟨(x, y), subset_tsupport _ h, rfl⟩
end PositivityTheory.Rg.BcB.CG
