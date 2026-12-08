-- Prove2me | solution 3 for PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.mem_fixSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:59:00.037707+00:00
-- url     : https://prove2.me/submissions/855616ed-46e7-46f6-972d-cf87a0d792d9

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_8a.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_HeckeSumP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
open PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
theorem solution (ρ : Representation ℂ H V) (P : Set V) (g : H) :
    g ∈ fixSub ρ P ↔ ∀ v ∈ P, ρ g v = v := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fixSub; first | tauto | simp_all | grind | aesop)
