-- Prove2me | solution 1 for GlobalTheory.OrderNorm.log_adicAbv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:13:48.163802+00:00
-- url     : https://prove2.me/submissions/a534ddfc-5504-425a-bd2e-020106e77583

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm
namespace GlobalTheory.OrderNorm
theorem _root_.solution (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra (𝓞 F) A]
    [IsLocalization.AtPrime A v.asIdeal] [Algebra A F] [IsScalarTower (𝓞 F) A F]
    [IsFractionRing A F] {a : A} (ha : a ≠ 0) :
    ((addVal A a).toNat : ℝ) * Real.log (Nat.card (ResidueField A)) =
      -Real.log (NumberField.HeightOneSpectrum.adicAbv F v (algebraMap A F a)) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl a
  have hspec : IsLocalization.mk' A r s * algebraMap (𝓞 F) A s = algebraMap (𝓞 F) A r :=
    IsLocalization.mk'_spec A r s
  have hsu : IsUnit (algebraMap (𝓞 F) A s) := IsLocalization.map_units A s
  have hra : algebraMap (𝓞 F) A r ≠ 0 := by
    rw [← hspec]
    exact mul_ne_zero ha hsu.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hra (map_zero _)
  have hval : addVal A (IsLocalization.mk' A r s) = addVal A (algebraMap (𝓞 F) A r) := by
    rw [← hspec, addVal_mul, addVal_eq_zero_iff.mpr hsu, add_zero]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, addVal A (algebraMap (𝓞 F) A r) = n :=
    ENat.ne_top_iff_exists.mp (fun h => hra (addVal_eq_top_iff.mp h)) |>.imp fun _ h => h.symm
  have hmem : ∀ k : ℕ, r ∈ v.asIdeal ^ k ↔ k ≤ n := by
    intro k
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow v.asIdeal A k, Ideal.under_def,
      Ideal.mem_comap, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← addVal_le_iff_dvd, addVal_pow,
      addVal_uniformizer hϖ, hn]
    simp
  have hne : v.intValuation r ≠ 0 := v.intValuation_ne_zero r hr0
  have hint : v.intValuation r = WithZero.exp (-(n : ℤ)) := by
    have h1 := (v.intValuation_le_pow_iff_mem r n).mpr ((hmem n).mpr le_rfl)
    have h2 : ¬ v.intValuation r ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
      rw [v.intValuation_le_pow_iff_mem r (n + 1), hmem]
      omega
    rw [← WithZero.exp_log hne] at h1 h2 ⊢
    rw [WithZero.exp_le_exp] at h1 h2
    congr 1
    push_cast at h2
    omega
  have hF : algebraMap A F (IsLocalization.mk' A r s) * algebraMap (𝓞 F) F s =
      algebraMap (𝓞 F) F r := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) A F s, IsScalarTower.algebraMap_apply (𝓞 F) A F r,
      ← map_mul, hspec]
  have hvF : v.valuation F (algebraMap A F (IsLocalization.mk' A r s)) =
      WithZero.exp (-(n : ℤ)) := by
    have := congrArg (v.valuation F) hF
    rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      (v.intValuation_eq_one_iff_mem_primeCompl (s : 𝓞 F)).mpr s.2, mul_one] at this
    rw [this, hint]
  have hcard : Nat.card (ResidueField A) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal A).toEquiv.symm
  rw [NumberField.HeightOneSpectrum.adicAbv_def, hvF,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, hval, hn, hcard]
  have hz : ∀ h : WithZero.exp (-(n : ℤ)) ≠ 0, Multiplicative.toAdd (WithZero.unzero h) = -(n : ℤ) :=
    fun _ => rfl
  rw [hz]
  simp
end GlobalTheory.OrderNorm
