-- Prove2me | solution 1 for GlobalTheory.AnValAd.sameSum_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:11.516225+00:00
-- url     : https://prove2.me/submissions/83d62956-6030-4df3-8188-33a5b133eb67

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_3b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjReadingOne
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProducts
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_b4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameAdjointnessSeriesTrivial
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnValAd
namespace GlobalTheory.AnValAd
theorem _root_.solution {X Y : Scheme.{0}} {K : Type} [Fintype K] (φ : K ⊕ K → (Y ⟶ X)) (ψ ψ' : K → (Y ⟶ X))
    (ε : K → ℤ) (h1 : ∀ k, φ (Sum.inl k) = ψ' k) (h2 : ∀ k, φ (Sum.inr k) = ψ k) :
    LB.SameSum (Sum.elim φ ψ) (Sum.elim (Sum.elim ε fun k => -ε k) ε) ψ' ε := by
  have hφ : φ = Sum.elim ψ' ψ := by
    funext k
    cases k with
    | inl k => exact h1 k
    | inr k => exact h2 k
  subst hφ
  intro x
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc, ← Finset.sum_add_distrib]
  refine (congrArg (HAdd.hAdd _) (Finset.sum_eq_zero fun k _ => ?_)).trans (add_zero _)
  dsimp only [Sum.elim_inl, Sum.elim_inr]
  have key : ∀ (P : Prop) (i1 i2 : Decidable P) (b : ℤ), @ite ℤ P i1 (-b) 0 + @ite ℤ P i2 b 0 = 0 := by
    intro P i1 i2 b
    by_cases hP : P
    · rw [@if_pos P i1 hP, @if_pos P i2 hP]
      omega
    · rw [@if_neg P i1 hP, @if_neg P i2 hP]
      omega
  exact key _ _ _ _
end GlobalTheory.AnValAd
