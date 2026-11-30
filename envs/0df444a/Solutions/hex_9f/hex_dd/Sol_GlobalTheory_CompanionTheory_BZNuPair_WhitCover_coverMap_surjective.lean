-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.WhitCover.coverMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:18.735172+00:00
-- url     : https://prove2.me/submissions/bfe42896-54b1-4d09-951e-fa70ee45c815

import Mathlib
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_ea.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockIntertwinersSpanStatement
import Definitions.hex_f4.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSubquotientEquiv
import Theorems.hex_bc.hex_d3.Thm_GlobalTheory_CompanionTheory_BZNuPair_WhitCover_stepMap_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.BZNuPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.WhitCover
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.CompanionTheory.BZNuPair.WhitCover
theorem _root_.solution (ψ : AddChar k Circle) (d : Fin 2 → ℕ)
    (J : Representation ℂ (Levi k fun a => Fin (d a)) Y) (T T' : Subrepresentation J) :
    Function.Surjective (coverMap ψ d J T T') := by
  intro y
  obtain ⟨x, rfl⟩ := stepMap_surjective ψ d J T T' y
  exact ⟨Submodule.Quotient.mk x, rfl⟩
end GlobalTheory.CompanionTheory.BZNuPair.WhitCover
