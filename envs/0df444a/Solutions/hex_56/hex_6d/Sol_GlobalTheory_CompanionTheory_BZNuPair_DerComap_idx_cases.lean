-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.DerComap.idx_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:28:28.267438+00:00
-- url     : https://prove2.me/submissions/1ac52dc5-05d3-4356-a2d4-a64a9d392d20

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.BZNuPair.DerComap
theorem _root_.solution (i : Fin N) : (∃ a : Fin (d 0), i = stdBlocks d h ⟨0, a⟩) ∨
    ∃ a : Fin (d 1), i = stdBlocks d h ⟨1, a⟩ := by
  obtain ⟨⟨c, i'⟩, rfl⟩ := (stdBlocks d h).surjective i
  have key : ∀ (c : Fin 2) (i' : Fin (d c)),
      (∃ a : Fin (d 0), stdBlocks d h ⟨c, i'⟩ = stdBlocks d h ⟨0, a⟩) ∨
        ∃ a : Fin (d 1), stdBlocks d h ⟨c, i'⟩ = stdBlocks d h ⟨1, a⟩ :=
    Fin.forall_fin_two.2 ⟨fun i' => Or.inl ⟨i', rfl⟩, fun i' => Or.inr ⟨i', rfl⟩⟩
  exact key c i'
end GlobalTheory.CompanionTheory.BZNuPair.DerComap
