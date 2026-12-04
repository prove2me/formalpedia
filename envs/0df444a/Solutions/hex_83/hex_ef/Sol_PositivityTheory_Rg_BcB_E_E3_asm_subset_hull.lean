-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.asm.subset_hull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:32:45.568887+00:00
-- url     : https://prove2.me/submissions/64f1560b-def5-4e9c-a61f-1ff045fbd2d8

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.E.E3.asm
theorem _root_.solution {N : ℕ} (S : Set (Sm E N)) : S ⊆ (hull S : Set (Sm E N)) := fun _ hφ =>
  Submodule.mem_sInf.2 fun _ hU => hU.1 hφ
end PositivityTheory.Rg.BcB.E.E3.asm
