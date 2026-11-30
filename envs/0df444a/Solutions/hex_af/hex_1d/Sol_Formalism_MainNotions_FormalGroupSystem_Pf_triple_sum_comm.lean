-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.triple_sum_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:02:35.064687+00:00
-- url     : https://prove2.me/submissions/ef7b3ef0-e03f-4cc4-bbad-3ebbcefadb2f

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {α β γ M : Type} [AddCommMonoid M] [Fintype β] [Fintype γ] (s : Finset α) (f : α → β → γ → M) :
    ∑ x ∈ s, ∑ a, ∑ b, f x a b = ∑ a, ∑ b, ∑ x ∈ s, f x a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
end Formalism.MainNotions.FormalGroupSystem.Pf
