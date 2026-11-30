-- Prove2me | solution 1 for GlobalTheory.FixedByDense.zetaQ_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:02:42.586336+00:00
-- url     : https://prove2.me/submissions/a99ac740-b91b-41cc-9544-4f5345ed10b7

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_fa.hex_20.Thm_GlobalTheory_FixedByDense_zetaQ_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.FixedByDense
theorem _root_.solution (P : LocPrime l) (m : ℕ) (hm : 1 ≤ m) : orderOf (P.ζQ m) = l ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  apply orderOf_eq_prime_pow
  · have := zetaQ_pow P 1 k
    rw [add_comm] at this
    rw [this]; exact P.ζQ_one
  · have := zetaQ_pow P 0 (k + 1)
    rw [zero_add] at this
    rw [this, P.ζQ_zero]
end GlobalTheory.FixedByDense
