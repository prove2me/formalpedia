-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.mem_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:48.48781+00:00
-- url     : https://prove2.me/submissions/e6f271cd-42c4-45f4-b738-e686ad0cab1e

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
variable {F : Type} [Zero F] {n : ℕ}
namespace PositivityTheory.Xgn.KernelLatticeBaseChange
theorem _root_.solution {i : ℕ} {g : (Fin n → F) → Ω} :
    g ∈ vanSub Ω F n i ↔ ∀ x : Fin n → F, (∀ j : Fin n, i ≤ (j : ℕ) → x j = 0) → g x = 0 :=
  Iff.rfl
end PositivityTheory.Xgn.KernelLatticeBaseChange
