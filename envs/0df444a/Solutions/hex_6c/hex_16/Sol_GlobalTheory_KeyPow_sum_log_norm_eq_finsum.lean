-- Prove2me | solution 1 for GlobalTheory.KeyPow.sum_log_norm_eq_finsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:01:16.434454+00:00
-- url     : https://prove2.me/submissions/74f84da6-03a7-429a-bca2-1ec0fe169f8a

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyPow
namespace GlobalTheory.KeyPow
theorem _root_.solution {K : Type} [Field K] [NumberField K] {z : K} (hz : z ≠ 0)
    (c : HeightOneSpectrum (𝓞 K) → ℤ) (hc : ∀ 𝔭, 𝔭.valuation K z = WithZero.exp (-c 𝔭)) :
    (Function.support c).Finite ∧
      ∑ σ : K →+* ℂ, Real.log ‖σ z‖ = ∑ᶠ 𝔭, (c 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) := by
  have hN : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := fun 𝔭 => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hv : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), FinitePlace.mk 𝔭 z = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-c 𝔭) := fun 𝔭 => by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hc,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    push_cast
    rfl
  have hfin : (Function.mulSupport fun 𝔭 : HeightOneSpectrum (𝓞 K) => FinitePlace.mk 𝔭 z).Finite :=
    (FinitePlace.hasFiniteMulSupport hz).preimage (f := FinitePlace.mk) fun _ _ _ _ h => FinitePlace.mk_eq_iff.1 h
  have hs : (Function.support c).Finite := hfin.subset fun 𝔭 h h1 => h (by
    have := (zpow_eq_one_iff_right₀ (zero_lt_one.trans (hN 𝔭)).le (hN 𝔭).ne').1 ((hv 𝔭).symm.trans h1)
    omega)
  refine ⟨hs, ?_⟩
  have h1 : ∏ σ : K →+* ℂ, ‖σ z‖ = (|Algebra.norm ℚ z| : ℚ) := by
    have := congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ z)
    simp only [norm_prod] at this
    rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f z‖) (fun φ => ‖φ z‖)
      fun _ => by simp [RingHom.equivRatAlgHom_apply], ← this, eq_ratCast, Rat.cast_abs, ← Real.norm_eq_abs,
      ← Complex.norm_real, Complex.ofReal_ratCast]
  have h2 : ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), FinitePlace.mk 𝔭 z = ((|Algebra.norm ℚ z| : ℚ) : ℝ)⁻¹ := by
    have := FinitePlace.prod_eq_inv_abs_norm hz
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at this
    exact this.trans (Rat.cast_inv _)
  rw [← Real.log_prod fun σ _ => by simpa using hz, h1, ← inv_inv ((|Algebra.norm ℚ z| : ℚ) : ℝ), ← h2, Real.log_inv,
    finprod_eq_prod_of_mulSupport_subset _ (s := hs.toFinset) fun 𝔭 h => by
      simp only [Set.Finite.coe_toFinset, Function.mem_support]
      intro h0
      exact h ((hv 𝔭).trans (by rw [h0]; simp)),
    finsum_eq_sum_of_support_subset _ (s := hs.toFinset) fun 𝔭 h => by
      simp only [Set.Finite.coe_toFinset, Function.mem_support]
      intro h0
      exact h (by simp [h0]),
    Real.log_prod fun 𝔭 _ => by rw [hv]; exact zpow_ne_zero _ (zero_lt_one.trans (hN 𝔭)).ne', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun 𝔭 _ => ?_
  rw [hv, Real.log_zpow]
  push_cast
  ring
end GlobalTheory.KeyPow
