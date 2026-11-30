-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lp_stab_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:47.964803+00:00
-- url     : https://prove2.me/submissions/2db8ffde-ac57-4051-8637-6fe103afccb1

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution {ι : Sort*} {T : Fin q → Fin q → Module.End K N} (S : ι → Submodule K N) (h : ∀ i, Stab T (S i)) :
    Stab T (⨆ i, S i) := by
  intro a b x hx
  exact Submodule.iSup_induction S (motive := fun x => T a b x ∈ ⨆ i, S i) hx
    (fun i y hy => Submodule.mem_iSup_of_mem i (h i a b y hy)) (by simp)
    (fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz)
end Formalism.CohomologicalDescent.LP
