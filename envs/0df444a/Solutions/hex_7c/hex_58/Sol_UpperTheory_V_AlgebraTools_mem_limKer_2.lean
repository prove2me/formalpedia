-- Prove2me | solution 2 for UpperTheory.V.AlgebraTools.mem_limKer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:42.906147+00:00
-- url     : https://prove2.me/submissions/1a652673-76da-4aa8-9e0a-82deaf0ec2fd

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
theorem solution {ι : Type} {F : Filter ι} {K : ι → Subgroup G} {g : G} :
    g ∈ limKer F K ↔ ∀ O : OpenNormalSubgroup G, ∀ᶠ i in F, g ∈ K i ⊔ O.toSubgroup := by 
  exact Iff.rfl
