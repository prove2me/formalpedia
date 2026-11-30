-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CyclotomicLifting.range_inclusion_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:31:41.675515+00:00
-- url     : https://prove2.me/submissions/be3db616-6c86-4afb-975b-860bd516c55d

import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
import Definitions.hex_3f.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CyclotomicLifting
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.CyclotomicLifting
theorem _root_.solution (K : FinExt l) (hKK : K.1 ≤ (cycL K).1) (hle : GK (cycL K) ≤ GK K) :
    (Subgroup.inclusion hle).range = GKin hKK := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact Subgroup.mem_subgroupOf.2 y.2
  · intro hx
    exact ⟨⟨x.1, Subgroup.mem_subgroupOf.1 hx⟩, rfl⟩
end Formalism.MainNotions.N.Ln34.CyclotomicLifting
