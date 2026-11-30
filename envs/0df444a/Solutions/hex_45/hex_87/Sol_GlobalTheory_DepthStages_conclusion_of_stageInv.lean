-- Prove2me | solution 1 for GlobalTheory.DepthStages.conclusion_of_stageInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:40.679075+00:00
-- url     : https://prove2.me/submissions/2d7b5588-6f6b-4c61-aec3-b7f443178a9d

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages
namespace GlobalTheory.DepthStages
theorem _root_.solution {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d h : ℕ}
    {G : LogFGL v d} {p : ℕ} {ty : Fin d → ZMod h} {j K : ℕ} {γ : Fin d → Fin d → PowerSeries C}
    {dp : Fin d → ℤ} (hI : StageInv G p ty j K γ dp) :
    IsBasis G p ty γ ∧ (∀ a, -1 ≤ dp a ∧ dp a ≤ K) ∧ (∀ a, Odd (ty a).val → dp a = -1) ∧
      (∀ i : ZMod h, Even i.val →
        (Finset.univ.filter fun a => ty a = i ∧ dp a < K).card ≤ (K + 1) * j) ∧
      ∀ a, 0 ≤ dp a → G.lc p (γ a) 1 = 0 ∧
        G.lc p (γ a) 2 ∈ Submodule.span C
          (Set.range fun b : {b // dp a - 1 ≤ dp b} => tangent (γ b.1)) := by
  obtain ⟨hB, hr, ho, hc, hl⟩ := hI
  refine ⟨hB, hr, ho, fun i hi => ?_, fun a ha => ?_⟩
  · have hsub : (Finset.univ.filter fun a => ty a = i ∧ dp a < K) ⊆
        (Finset.Icc (-1 : ℤ) (K - 1)).biUnion
          (fun l => Finset.univ.filter fun a => ty a = i ∧ dp a = l) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨dp a, ⟨(hr a).1, by omega⟩, ha.1, rfl⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => j) fun l hl' => hc i hi l ?_).trans ?_
    · simp only [Finset.mem_Icc] at hl'; omega
    · rw [Finset.sum_const, smul_eq_mul, Int.card_Icc]
      have : (K - 1 + 1 - -1 : ℤ).toNat = K + 1 := by omega
      rw [this]
  · obtain ⟨h1, h2⟩ := hl a ha
    refine ⟨h1, Submodule.span_mono ?_ h2⟩
    rintro _ ⟨b, rfl⟩
    exact ⟨⟨b.1, b.2.2⟩, rfl⟩
end GlobalTheory.DepthStages
