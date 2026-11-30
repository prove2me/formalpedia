-- Prove2me | solution 1 for GlobalTheory.LoopC.CovTerm.entIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:30:21.91161+00:00
-- url     : https://prove2.me/submissions/72fc031e-c429-4f5c-804e-fb3566c59e64

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.CovTerm
open GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
namespace GlobalTheory.LoopC.CovTerm
theorem _root_.solution (I : Ideal (𝓞 K)) (x : Matrix (Fin N) (Fin N) K) :
    EntIn I x ↔ ∃ X : Matrix (Fin N) (Fin N) (𝓞 K), (∀ i j, X i j ∈ I) ∧
      X.map (algebraMap (𝓞 K) K) = x := by
  constructor
  · intro h
    choose X h1 h2 using h
    exact ⟨Matrix.of X, h1, by ext i j; exact h2 i j⟩
  · rintro ⟨X, h1, rfl⟩ i j
    exact ⟨X i j, h1 i j, rfl⟩
end GlobalTheory.LoopC.CovTerm
