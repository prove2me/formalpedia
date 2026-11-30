-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.mem_limKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:44.763876+00:00
-- url     : https://prove2.me/submissions/2e30e3cf-4c7c-4df1-8286-23b5d846a4f8

import Mathlib
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable (l : ℕ) (G : Type) [Group G] [TopologicalSpace G]
variable {G}
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution {ι : Type} {F : Filter ι} {K : ι → Subgroup G} {g : G} :
    g ∈ limKer F K ↔ ∀ O : OpenNormalSubgroup G, ∀ᶠ i in F, g ∈ K i ⊔ O.toSubgroup := Iff.rfl
end UpperTheory.V.AlgebraTools
