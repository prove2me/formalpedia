-- Prove2me | solution 1 for Malliavin.BrownianIteratedConstruction.span_range_eq_top_of_isMonicOfDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:06:34.174833+00:00
-- url     : https://prove2.me/submissions/77d596ff-a00f-4d32-b47a-c07cba58ae50

import Definitions.hex_bb.hex_a3.Def_Malliavin_BrownianMultipleIntegral
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Definitions.hex_db.hex_d0.Def_Malliavin_BrownianHermite
import Theorems.hex_1a.hex_83.Thm_Malliavin_BrownianIteratedConstruction_brownianPositiveTowerLI_single
import Theorems.hex_71.hex_e2.Thm_Malliavin_BrownianIteratedConstruction_brownianSimplexIntegralLI_apply
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_8f.hex_d5.Thm_Malliavin_bestNaturalItoIntegrand_centeredNaturalItoIntegral
import Theorems.hex_28.hex_ac.Thm_Malliavin_centeredNaturalItoEquiv_apply
import Theorems.hex_ea.hex_fb.Thm_Malliavin_centeredNaturalItoIntegralIsometry_apply
import Theorems.hex_3c.hex_d9.Thm_Malliavin_centeredPartL2_coe
import Theorems.hex_43.hex_1f.Thm_Malliavin_centeredWienerIntegral_coe
import Theorems.hex_af.hex_0d.Thm_Malliavin_elementaryBrownianCoefficientCLM_apply
import Theorems.hex_ad.hex_c9.Thm_Malliavin_elementaryBrownianValueLinear_apply
import Theorems.hex_74.hex_a6.Thm_Malliavin_elementaryPredictableCoefficientCLM_apply
import Theorems.hex_ed.hex_87.Thm_Malliavin_expectationL2_wienerIntegral
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianPositiveTowerLI_single
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianSimplexIntegralLI_apply
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.density_zero
attribute [local simp] Malliavin.CameronMartin.expectationMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.translated_zero
attribute [local simp] Malliavin.bestNaturalItoIntegrand_centeredNaturalItoIntegral
attribute [local simp] Malliavin.centeredNaturalItoEquiv_apply
attribute [local simp] Malliavin.centeredNaturalItoIntegralIsometry_apply
attribute [local simp] Malliavin.centeredPartL2_coe
attribute [local simp] Malliavin.centeredWienerIntegral_coe
attribute [local simp] Malliavin.elementaryBrownianCoefficientCLM_apply
attribute [local simp] Malliavin.elementaryBrownianValueLinear_apply
attribute [local simp] Malliavin.elementaryPredictableCoefficientCLM_apply
attribute [local simp] Malliavin.expectationL2_wienerIntegral
attribute [local simp] Malliavin.mem_symmetricSubmodule



set_option autoImplicit false
noncomputable section
open MeasureTheory
open Malliavin Malliavin.BrownianIteratedConstruction
namespace Malliavin.BrownianIteratedConstruction
theorem _root_.solution (p : ℕ → Polynomial ℝ)
    (hp : ∀ n, Polynomial.IsMonicOfDegree (p n) n) :
    Submodule.span ℝ (Set.range p) = ⊤ := by
  let H := Submodule.span ℝ (Set.range p)
  apply top_unique
  intro f _hf
  change f ∈ H
  have hpow : ∀ n : ℕ, (Polynomial.X : Polynomial ℝ) ^ n ∈ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : n = 0
        · subst n
          have hp0 : p 0 = 1 := Polynomial.isMonicOfDegree_zero_iff.mp (hp 0)
          have hgen : p 0 ∈ H := Submodule.subset_span ⟨0, rfl⟩
          simpa [hp0] using hgen
        · let q : Polynomial ℝ := p n - Polynomial.X ^ n
          have hqdeg : q.natDegree < n := (hp n).natDegree_sub_X_pow hn
          have hq : q ∈ H := by
            rw [q.as_sum_support_C_mul_X_pow]
            apply Submodule.sum_mem
            intro i hi
            rw [← Polynomial.smul_eq_C_mul]
            exact H.smul_mem (q.coeff i) <|
              ih i ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hqdeg)
          have hgen : p n ∈ H := Submodule.subset_span ⟨n, rfl⟩
          have hrecover : p n - q = Polynomial.X ^ n := by
            simp [q]
          rw [← hrecover]
          exact H.sub_mem hgen hq
  rw [f.as_sum_support_C_mul_X_pow]
  apply Submodule.sum_mem
  intro i _hi
  rw [← Polynomial.smul_eq_C_mul]
  exact H.smul_mem (f.coeff i) (hpow i)
end Malliavin.BrownianIteratedConstruction
