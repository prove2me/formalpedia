-- Prove2me | solution 1 for UnitaryProducts.PaperProof.fact_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:57.636013+00:00
-- url     : https://prove2.me/submissions/959fac98-dc61-4cfa-8bec-efb8fe836c4d

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Theorems.hex_02.hex_3e.Thm_UnitaryProducts_PaperProof_hasDerivAt_conjugation
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
public import Theorems.hex_ec.hex_52.Thm_UnitaryProducts_Paper_UnitStepsProse_pow_sub_pow_sum
public import Theorems.hex_db.hex_30.Thm_UnitaryProducts_Prose_norm_adL_apply_le_twice
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Real Complex Set UnitaryProducts.Corrector
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (X X₁ Ω : 𝕄) (hΩ : Ω.IsHermitian) {w : ℝ}
    (hw : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (n : ℕ) :
    ((∀ A B : 𝕄, adL (A + B) = adL A + adL B) ∧
      (∀ (c : ℂ) (A : 𝕄), adL (c • A) = c • adL A) ∧
      (∀ μ : ℂ, adL (X + μ • 1) = adL X) ∧
      ‖adL X‖ ≤ 2 * ‖X‖ ∧ ‖adL Ω‖ ≤ w) ∧
    (adL X₁ ^ n - adL X ^ n =
      ∑ k ∈ Finset.range n, adL X₁ ^ k * adL (X₁ - X) * adL X ^ (n - 1 - k)) ∧
    (∀ (Y : ℝ → 𝕄) (Y' : 𝕄) (t : ℝ), HasDerivAt Y Y' t →
      HasDerivAt (fun s ↦ evol Ω (-s) * Y s * evol Ω s)
        (evol Ω (-t) * (Y' + I • adL Ω (Y t)) * evol Ω t) t) := by
  -- The commutator estimate ‖XE - EX‖ ≤ 2‖X‖‖E‖ gives the operator norm bound.
  have hnorm : ‖adL X‖ ≤ 2 * ‖X‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_adL_apply_le_twice X)
  -- The spectral-width bound is the n = 1 case of the power estimate.
  have hwidth : ‖adL Ω‖ ≤ w := by simpa using ad_power_norm_le hΩ hw 1
  refine ⟨⟨?_, ?_, ?_, hnorm, hwidth⟩, ?_, ?_⟩
  · -- Additivity of the commutator.
    exact fun A B ↦ (adLCLM d).map_add A B
  · -- Complex homogeneity of the commutator.
    exact fun c A ↦ (adLCLM d).map_smul c A
  · -- Adding a scalar matrix leaves the commutator unchanged.
    refine fun μ ↦ ContinuousLinearMap.ext fun E ↦ ?_
    simp only [adL_apply, add_mul, mul_add, smul_one_mul, mul_smul_one]
    abel
  · -- Telescope the difference of the two operator powers.
    rw [show adL (X₁ - X) = adL X₁ - adL X from (adLCLM d).map_sub X₁ X]
    exact pow_sub_pow_sum _ _ n
  · -- Differentiate conjugation by the fixed-generator evolution.
    exact fun Y Y' t hY ↦ hasDerivAt_conjugation Ω hY
end UnitaryProducts.PaperProof
