-- Prove2me | solution 1 for GlobalTheory.ThFr.IsProportional.translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:02:03.049537+00:00
-- url     : https://prove2.me/submissions/f55f4b30-6b8b-4e10-a3ff-c17c9a937473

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
import Theorems.hex_19.hex_18.Thm_GlobalTheory_ThFr_canFn_translate_eq_mul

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
namespace GlobalTheory.ThFr
namespace IsProportional
theorem _root_.solution (h : IsProportional X idx κ bas a b bas' a' b')
    {u u' : Fin g ⊕ Fin g → ℝ} (hu : IsSamePt X bas bas' u u') :
    IsProportional X idx (κ * (translConst b (u ∘ Sum.inr) (u ∘ Sum.inl) /
      translConst b' (u' ∘ Sum.inr) (u' ∘ Sum.inl)) ^ 2) bas (a + u ∘ Sum.inr) (b + u ∘ Sum.inl)
      bas' (a' + u' ∘ Sum.inr) (b' + u' ∘ Sum.inl) := by
  intro x hx
  obtain ⟨μ, hμ, hf⟩ := h x hx
  refine ⟨translConst b (u ∘ Sum.inr) (u ∘ Sum.inl) / translConst b' (u' ∘ Sum.inr) (u' ∘ Sum.inl) * μ,
    ?_, fun z => canFn_translate_eq_mul hs hs' hx hf hu z⟩
  linear_combination (translConst b (u ∘ Sum.inr) (u ∘ Sum.inl) /
    translConst b' (u' ∘ Sum.inr) (u' ∘ Sum.inl)) ^ 2 * hμ
end IsProportional
end GlobalTheory.ThFr
