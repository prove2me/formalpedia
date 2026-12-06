-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pTest_gInf_embInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:06:33.432327+00:00
-- url     : https://prove2.me/submissions/326b3f8f-0095-4baa-a312-9d8485aef3bd

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_36.hex_a7.Thm_PositivityTheory_Rg_BcB_CG_pTest_gInf_infGL
import Theorems.hex_25.hex_1a.Thm_PositivityTheory_Rg_BcB_CG_pTest_embInf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open Classical
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (v w : InfinitePlace E) (d : G n) : gInf w (embInf n v d) = Pi.mulSingle (M := fun _ : InfinitePlace E => G n) v d w := by
  rw [pTest_embInf, pTest_gInf_infGL]
end PositivityTheory.Rg.BcB.CG
