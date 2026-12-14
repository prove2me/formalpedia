-- Prove2me | solution 1 for GlobalTheory.T.twoLevelCuspForms_restrict_holInvariant
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:33:02.780091+00:00
-- url     : https://prove2.me/submissions/b0b7b523-6190-4d4f-8a14-6e26018cdc60

import Mathlib
import Definitions.hex_f7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsRestrictHolInvariant
import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsRestrictHolInvariantStatement
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn GlobalTheory.CuspEmb
set_option maxHeartbeats 1000000

theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (U C : Type) [Group U] [MulAction U C] (M : TwoLevels E r U C) (la : Wt M.Ψ r) (F : C → Frame M.Ψ r → ℂ), F ∈ M.SS la → M.res F ∈ HA M := by
  intro E _ _ _ r U C _ _ M la F hF
  have hmaps : ∀ c, Set.MapsTo
      (GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.castFrame (M.comp_Ψ c).symm)
      M.dom (M.comp c).dom := by
    intro c x hx τ
    have h1 := hx ⟨τ.1, (M.comp_Ψ c) ▸ τ.2⟩
    rw [M.comp_Gm c, M.comp_basePoint c]
    exact h1
  refine ⟨fun c => ⟨F c, ?_, fun x => rfl⟩, fun c γ hγ x hx => ?_⟩
  · obtain ⟨⟨⟨hd, -, -⟩, -⟩, -⟩ := hF c
    have hdiff : Differentiable ℂ
        (GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.castFrame (M.comp_Ψ c).symm :
          ReciprocityTheory.ChartRestriction.G.FD.Frame M.Ψ r →
            ReciprocityTheory.ChartRestriction.G.FD.Frame (M.comp c).Ψ r) := by
      unfold GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.castFrame
      exact differentiable_pi.2 fun τ => differentiable_apply _
    exact hd.comp hdiff.differentiableOn (hmaps c)
  · obtain ⟨⟨⟨-, -, hinv⟩, -⟩, -⟩ := hF c
    have h2 := hinv γ hγ _ (hmaps c x.2)
    rw [M.χ_one c _ γ hγ, one_mul] at h2
    exact h2
