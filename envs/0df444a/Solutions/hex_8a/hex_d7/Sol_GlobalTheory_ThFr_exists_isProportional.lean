-- Prove2me | solution 1 for GlobalTheory.ThFr.exists_isProportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:56.945028+00:00
-- url     : https://prove2.me/submissions/c186dd0f-08a2-4122-8b91-124e63f42d3c

import Mathlib
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_7c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceFiniteIndex
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_84.hex_44.Thm_GlobalTheory_ThFr_exists_sq_law_zero
import Theorems.hex_17.hex_8e.Thm_GlobalTheory_ThFr_isProportional_of_sq_law
import Theorems.hex_90.hex_9b.Thm_GlobalTheory_ThFr_IsProportional_translate
import Theorems.hex_5e.hex_a2.Thm_GlobalTheory_CanTh_norm_translConst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
variable {idx} {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {κ : ℂ} {a b a' b' : Fin g → ℝ}
variable (hs : IsSympl X bas) (hs' : IsSympl X bas')
include hs hs'
variable (idx)
namespace GlobalTheory.ThFr
theorem _root_.solution : ∃ k k' : Fin g → ℤ, ∀ u u' : Fin g ⊕ Fin g → ℝ,
    IsSamePt X bas bas' u u' → ∃ κ : ℂ, ‖κ‖ = 1 ∧ IsProportional X idx κ bas (u ∘ Sum.inr)
      (u ∘ Sum.inl) bas' ((fun i => (k i : ℝ) / 2) + u' ∘ Sum.inr)
        ((fun i => (k' i : ℝ) / 2) + u' ∘ Sum.inl) := by
  obtain ⟨k, k', c, hc4, hsq⟩ := exists_sq_law_zero idx hs hs'
  refine ⟨k, k', fun u u' hu => ?_⟩
  have hp0 : IsProportional X idx c bas 0 0 bas' (ReciprocityTheory.ChartRestriction.G.Key.halfVec k) (ReciprocityTheory.ChartRestriction.G.Key.halfVec k') :=
    isProportional_of_sq_law hs hs' hsq
  have hpt := hp0.translate hs hs' hu
  rw [zero_add, zero_add] at hpt
  have hcn : ‖c‖ = 1 := by
    have h4 : ‖c‖ ^ 4 = 1 := by rw [← norm_pow, hc4, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 h4
  refine ⟨_, ?_, hpt⟩
  rw [norm_mul, norm_pow, norm_div, GlobalTheory.CanTh.norm_translConst, GlobalTheory.CanTh.norm_translConst, hcn]
  norm_num
end GlobalTheory.ThFr
