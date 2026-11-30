-- Prove2me | solution 1 for GlobalTheory.CtAbs.countable_subgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:45.449962+00:00
-- url     : https://prove2.me/submissions/831e6f6e-69b9-4f0c-b7ac-11f104287b47

import Mathlib
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOne
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.CtAbs
namespace GlobalTheory.CtAbs
theorem _root_.solution {G : Type} [Group G] (N Γ : Subgroup G) [Countable Γ] :
    Countable (Γ.subgroupOf N) := by
  refine Function.Injective.countable
    (f := fun x : Γ.subgroupOf N => (⟨((x : N) : G), Subgroup.mem_subgroupOf.1 x.2⟩ : Γ)) ?_
  intro a b h
  have h' : ((a : N) : G) = ((b : N) : G) := by simpa using congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')
end GlobalTheory.CtAbs
