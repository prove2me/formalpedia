-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieValue.chart_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:47:16.387819+00:00
-- url     : https://prove2.me/submissions/0c933587-d7ae-4656-8778-1539cf6a387f

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_5a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAt
import Theorems.hex_ee.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_chartMonomial_homog
import Theorems.hex_08.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_eval_chartMonomial
import Theorems.hex_df.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_C_homog
import Theorems.hex_c4.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_add_95ee52bfb1b9
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieValue
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.TieValue
theorem _root_.solution (y : (Σ k, J k) → Ω) (c : ∀ k, J k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {t : Ω}
    (ht : t ∈ Algebra.adjoin ℤ (Set.range fun j : (∀ k, J k) =>
      (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩)) :
    ∃ (d : K → ℕ) (G : MRing J), IsMultiHomog G d ∧
      MvPolynomial.eval₂ (Int.castRingHom Ω) (fun p => y p / y ⟨p.1, c p.1⟩) G = t := by
  have hone : ∀ k, (fun p : Σ k, J k => y p / y ⟨p.1, c p.1⟩) ⟨k, c k⟩ = 1 := fun k => div_self (hc k)
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨fun _ => 1, chartMonomial j fun _ => 1, chartMonomial_homog j _, ?_⟩
    simp [chartMonomial, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X, Finset.prod_div_distrib]
  | algebraMap r =>
    exact ⟨0, MvPolynomial.C r, C_homog r, by rw [MvPolynomial.eval₂_C]; simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨d₁, G₁, h₁, rfl⟩ := ha
    obtain ⟨d₂, G₂, h₂, rfl⟩ := hb
    refine ⟨d₁ + d₂, G₁ * chartMonomial c d₂ + G₂ * chartMonomial c d₁,
      GroundTheory.Heights₂.Heights.LowerBoundFree.isMultiHomog_add
        (GroundTheory.Heights₂.Heights.LowerBoundFree.isMultiHomog_mul h₁ (chartMonomial_homog c d₂)) ?_, ?_⟩
    · rw [add_comm d₁ d₂]
      exact GroundTheory.Heights₂.Heights.LowerBoundFree.isMultiHomog_mul h₂ (chartMonomial_homog c d₁)
    · rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
        eval_chartMonomial _ c _ hone, eval_chartMonomial _ c _ hone, _root_.mul_one, _root_.mul_one]
  | mul a b _ _ ha hb =>
    obtain ⟨d₁, G₁, h₁, rfl⟩ := ha
    obtain ⟨d₂, G₂, h₂, rfl⟩ := hb
    exact ⟨d₁ + d₂, G₁ * G₂, GroundTheory.Heights₂.Heights.LowerBoundFree.isMultiHomog_mul h₁ h₂,
      MvPolynomial.eval₂_mul _ _⟩
end GlobalTheory.CompanionTheory.Ar.TieValue
