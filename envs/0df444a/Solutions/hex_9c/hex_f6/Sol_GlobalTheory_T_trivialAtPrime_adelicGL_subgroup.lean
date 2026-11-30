-- Prove2me | solution 1 for GlobalTheory.T.trivialAtPrime_adelicGL_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:04:25.365706+00:00
-- url     : https://prove2.me/submissions/5c050b8f-0cad-4a78-8fcd-d81b551e0863

import Mathlib
import Definitions.hex_fe.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialAtPrimeAdelicGLSubgroup
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialAtPrimeAdelicGLSubgroupStatement
import Theorems.hex_b6.hex_34.Thm_GlobalTheory_TrivSubgroup_trivAt_subgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (n q : ℕ), q.Prime → TrivAt D q (1 : GL (Fin n) (AE D)) ∧ (∀ g h : GL (Fin n) (AE D), TrivAt D q g → TrivAt D q h → TrivAt D q (g * h)) ∧ ∀ g : GL (Fin n) (AE D), TrivAt D q g → TrivAt D q g⁻¹ := by
  first | exact @GlobalTheory.TrivSubgroup.trivAt_subgroup | exact GlobalTheory.TrivSubgroup.trivAt_subgroup | (intros; apply GlobalTheory.TrivSubgroup.trivAt_subgroup <;> assumption)
end _root_.GlobalTheory.T
