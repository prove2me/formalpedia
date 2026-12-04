-- Prove2me | solution 1 for GlobalTheory.PeriodFormPos.betaAt_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:17.897509+00:00
-- url     : https://prove2.me/submissions/495369f2-9b29-4e2c-a142-37780e1180b6

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrderStatement
import Definitions.hex_0a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocalStatement
import Definitions.hex_3c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealPosOfDiscrete
import Theorems.hex_db.hex_3a.Thm_GlobalTheory_PeriodFormPos_real_pos_of_discrete
import Theorems.hex_6a.hex_70.Thm_Formalism_L2_Pj_betaAt_symm
import Theorems.hex_b7.hex_c9.Thm_GlobalTheory_T_betaAt_add_left_and_diag_eq_two_order
import Theorems.hex_3c.hex_24.Thm_GlobalTheory_T_psiCoord_exists_unique_up_to_unit_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.PeriodFormPos
namespace GlobalTheory.PeriodFormPos
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R] [IsDiscreteValuationRing R] (Dg : DegData R (maximalIdeal R)) (C : Type) [NormedField C] [IsUltrametricDist C] (f : R →+* C) (p : ℕ), 1 < p → (∀ a ∈ maximalIdeal R, ‖f a‖ < 1) → (∀ a, ‖f a‖ ≤ 1) → (∀ χ r, PsiCoord Dg.toPre χ r → f r ≠ 0) → ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ Dg.toPre.X), ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * betaAt Dg.toPre f p (b i) (b k) := by
  intro R _ _ _ _ _ Dg C _ _ f p hp hm hle hne
  have hic : IsIntegrallyClosed R := inferInstance
  obtain ⟨hadd, hsq⟩ := GlobalTheory.T.betaAt_add_left_and_diag_eq_two_order R Dg C f p hic hle hne
  have hco := GlobalTheory.T.psiCoord_exists_unique_up_to_unit_local R Dg hic
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hunit : ∀ u : Rˣ, ‖f u‖ = 1 := by
    intro u
    have h1 : ‖f u‖ * ‖f (u⁻¹ : Rˣ)‖ = 1 := by
      rw [← norm_mul, ← map_mul]; simp
    have h2 := hle (u⁻¹ : Rˣ)
    have h3 := hle u
    nlinarith [norm_nonneg (f u), norm_nonneg (f (u⁻¹ : Rˣ))]
  have hv : ∀ χ, ∃ r, PsiCoord Dg.toPre χ r ∧ vPsiAt Dg.toPre f p χ = -Real.logb p ‖f r‖ := by
    intro χ
    obtain ⟨r, hr, -⟩ := (hco χ).1
    have h : ∃ r, PsiCoord Dg.toPre χ r := ⟨r, hr⟩
    exact ⟨h.choose, h.choose_spec, by simp only [vPsiAt, dif_pos h]⟩
  have hvn : ∀ χ, ∃ n : ℕ, vPsiAt Dg.toPre f p χ = (-Real.logb p ‖f ϖ‖) * n := by
    intro χ
    obtain ⟨r, hr, hvr⟩ := hv χ
    have hr0 : r ≠ 0 := fun h => hne χ r hr (by rw [h, map_zero])
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
    refine ⟨n, ?_⟩
    rw [hvr, hu, map_mul, norm_mul, hunit, one_mul, map_pow, norm_pow, Real.logb_pow]
    ring
  have hvpos : ∀ χ, χ ≠ 0 → 0 < vPsiAt Dg.toPre f p χ := by
    intro χ hχ
    obtain ⟨r, hr, hvr⟩ := hv χ
    obtain ⟨r₀, hr₀, -, hmem, -⟩ := (hco χ).1
    obtain ⟨u, hu⟩ := (hco χ).2.1 r₀ r hr₀ hr
    have hrm : r ∈ maximalIdeal R := hu ▸ Ideal.mul_mem_left _ _ (hmem hχ)
    rw [hvr, neg_pos]
    exact Real.logb_neg hp' (norm_pos_iff.2 (hne χ r hr)) (hm r hrm)
  refine ⟨Module.Free.ChooseBasisIndex ℤ Dg.toPre.X, inferInstance,
    Module.Free.chooseBasis ℤ Dg.toPre.X, fun x hx => ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 hx
  have hc : 0 < -Real.logb p ‖f ϖ‖ := by
    obtain ⟨n, hn⟩ := hvn (Module.Free.chooseBasis ℤ Dg.toPre.X i)
    have h := hvpos _ ((Module.Free.chooseBasis ℤ Dg.toPre.X).ne_zero i)
    rw [hn] at h
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  refine real_pos_of_discrete _ _ (betaAt_symm Dg.toPre f p) hadd _ hc (fun a a' => ?_)
    (fun a ha => ?_) x hx
  · obtain ⟨n₁, h₁⟩ := hvn (a + a')
    obtain ⟨n₂, h₂⟩ := hvn a
    obtain ⟨n₃, h₃⟩ := hvn a'
    refine ⟨(n₁ : ℤ) - n₂ - n₃, ?_⟩
    rw [betaAt, h₁, h₂, h₃]
    push_cast
    ring
  · rw [hsq]
    exact mul_pos two_pos (hvpos a ha)
end GlobalTheory.PeriodFormPos
