-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.exists_isUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:45.100697+00:00
-- url     : https://prove2.me/submissions/11821afe-0505-4974-a30a-ac861564f287

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
variable {k n}
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution : ∃ x : kˣ, IsUnif x := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[k]
  have : algebraMap 𝒪[k] k p ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  exact ⟨Units.mk0 _ this, p, hp, rfl⟩
end UpperTheory.V.AlgebraTools
