-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_of_le_of_card_591727fbe378
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:43.179758+00:00
-- url     : https://prove2.me/submissions/dd5e6aa0-7f9d-4d3c-b0f7-62083b46ccc0

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
namespace GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
theorem _root_.solution {R X : Type*} [Semiring R] [AddCommMonoid X] [Module R X] [Finite X]
    {S T : Submodule R X} (h : S ≤ T) (hc : Nat.card T ≤ Nat.card S) : S = T := by
  have hb := (Submodule.inclusion_injective h).bijective_of_nat_card_le hc
  refine le_antisymm h fun x hx => ?_
  obtain ⟨⟨y, hy⟩, e⟩ := hb.2 ⟨x, hx⟩
  have : y = x := congrArg Subtype.val e
  exact this ▸ hy
end GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
