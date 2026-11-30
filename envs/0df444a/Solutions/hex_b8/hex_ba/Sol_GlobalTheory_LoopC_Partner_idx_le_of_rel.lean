-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.idx_le_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:32:59.495489+00:00
-- url     : https://prove2.me/submissions/073300ad-cd6e-4ad0-80df-1abe936cdf7e

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (A₁ B₁ : Submodule R W) (A₂ B₂ : Submodule R V) (Rel : W → V → Prop)
    (h1 : ∀ w ∈ A₁, ∃ v ∈ A₂, Rel w v) (h2 : ∀ w w' v v', Rel w v → Rel w' v' → -v + v' ∈ B₂ → -w + w' ∈ B₁)
    (h0 : Mass.idxN A₂ B₂ ≠ 0) : Mass.idxN A₁ B₁ ≤ Mass.idxN A₂ B₂ := by
  choose φ hφ hR using h1
  unfold Mass.idxN AddSubgroup.relIndex AddSubgroup.index at *
  haveI := Nat.finite_of_card_ne_zero h0
  refine Nat.card_le_card_of_injective
    (fun c => (QuotientAddGroup.mk (⟨φ c.out.1 c.out.2, hφ _ _⟩ : A₂.toAddSubgroup))) fun c c' h => ?_
  rw [← c.out_eq', ← c'.out_eq', QuotientAddGroup.eq]
  exact h2 _ _ _ _ (hR _ c.out.2) (hR _ c'.out.2) (QuotientAddGroup.eq.1 h)
end GlobalTheory.LoopC.Partner
