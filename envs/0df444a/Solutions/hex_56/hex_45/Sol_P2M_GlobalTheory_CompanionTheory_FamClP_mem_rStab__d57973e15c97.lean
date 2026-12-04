-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_FamClP_mem_rStab__d57973e15c97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:17:46.273354+00:00
-- url     : https://prove2.me/submissions/814a75a1-223b-44e5-bf96-c042bd9a85c2

import Mathlib
import Definitions.hex_88.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FinConv
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.FC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FamClP
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.FamClP
theorem _root_.solution {u : H → ℂ} {r : H} : r ∈ rStab u ↔ ∀ x, u (x * r) = u x := Iff.rfl
end GlobalTheory.CompanionTheory.FamClP
