-- Prove2me | solution 1 for GroundTheory.ProfCoh.ord_eq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:56.162661+00:00
-- url     : https://prove2.me/submissions/847960ab-b1e6-4fa1-903d-5a0cb3f00db5

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution {E₁ E₂ : IntermediateField K Ω} [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    (h : E₁ = E₂) (y : Ω) (h₁ : y ∈ E₁) (h₂ : y ∈ E₂) :
    ord (⟨y, h₁⟩ : E₁) = ord (⟨y, h₂⟩ : E₂) := by
  subst h
  rfl
end GroundTheory.ProfCoh
