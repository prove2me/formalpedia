-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_flatHerm_of_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:41:06.921965+00:00
-- url     : https://prove2.me/submissions/58b3c9d3-ca49-47ff-ab87-d43795c38aa4

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsDataStatement
import Definitions.hex_56.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariantStatement
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_fe.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormula
import Theorems.hex_6e.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_homog_pow
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_notMem_of_aeval_ne
import Theorems.hex_c0.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_exists_forms_of_elem
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_exists_forms_deg
import Theorems.hex_f0.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_sum_log_of_val
import Theorems.hex_79.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_exists_global
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_unit_chartRing
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
import Theorems.hex_80.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isUnitSec_iff_chart
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_30.hex_29.Thm_GlobalTheory_T_norm_scale_conjugate_invariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open OfAdelic UnitChart
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (F : Type) [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (X : Scheme.{0}) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (e₀ : E) (c₀ : Ω) (A : HermLine ι) (r : HeightOneSpectrum (𝓞 F) →₀ ℚ) (cinf : (F →+* ℂ) → ℝ), OverInt y φ → Birational y → IsConjInvariantH A → CoordTie ℤ ξ (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) → NormalCpt ξ → L.IsDegOn Set.univ y A.a e₀ → c₀ ≠ 0 → (∀ p : Cpt ξ, ((∀ a : F, φ a ∈ regAt ξ p) ∧ OrderAt L (c₀ • e₀) 1 1 0 p) ∨ ∃ (v : HeightOneSpectrum (𝓞 F)) (π : F) (m : ℕ) (n : ℤ), (∀ a : F, v.valuation F a ≤ 1 → φ a ∈ regAt ξ p) ∧ v.valuation F π = WithZero.exp (-1 : ℤ) ∧ 0 < m ∧ (n : ℚ) = m * r v ∧ OrderAt L (c₀ • e₀) (φ π) m n p) → (∀ σ, 0 < cinf σ) → (∀ (σ : F →+* ℂ) z (g h : MRing ι) (dg dh : K → ℕ), PtOver y φ σ z → IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) - dh k = A.a k) → aeval y g = c₀ * aeval y h → ‖evC z g‖ = cinf σ * A.h z * ‖evC z h‖) → ∃ S : FlatHerm y φ A, S.ht = ((r.sum fun v q => (q : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) - ∑ σ : F →+* ℂ, Real.log (cinf σ)) / (Module.finrank ℚ F : ℝ) := by
  intro K _ ι _ Ω _ F _ _ y φ X ξ E _ _ L e₀ c₀ A r cinf hO hB hC hT hN hD hc0 hloc hcinf hnorm
  classical
  obtain ⟨M, α, hM, hα, hval, hU⟩ := exists_global hT hN hD hc0 hloc
  obtain ⟨dg, dh, g, h, hg, hh, hd, hh0, hgh⟩ := exists_forms_deg hO hB A.a c₀
  obtain ⟨d, P, Q, hP, hQ, hQ0, hPQ⟩ := exists_forms_of_elem hO hα
  have hφα : φ α ≠ 0 := (map_ne_zero φ).2 hα
  have hg0 : aeval y g ≠ 0 := by rw [hgh]; exact mul_ne_zero hc0 hh0
  have hP0 : aeval y P ≠ 0 := by rw [hPQ]; exact mul_ne_zero hφα hQ0
  have hf0 : aeval y (g ^ M * Q) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hg0) hQ0
  have hgg0 : aeval y (h ^ M * P) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hh0) hP0
  have hfH : IsMultiHomog (g ^ M * Q) (M • dg + d) := homog_mul (homog_pow hg M) hQ
  have hgH : IsMultiHomog (h ^ M * P) (M • dh + d) := homog_mul (homog_pow hh M) hP
  have hdeg : ∀ k, ((M • dg + d) k : ℤ) - ((M • dh + d) k : ℕ) = M * A.a k := fun k => by
    rw [← hd k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hunit : IsUnitSec (mCoordIdeal y) (g ^ M * Q) (h ^ M * P) := by
    refine (isUnitSec_iff_chart K ι Ω y _ _ _ _ hO.1 hfH hgH (notMem_of_aeval_ne hf0)
      (notMem_of_aeval_ne hgg0)).2 fun c hc => ?_
    have hBc : (∏ k, y ⟨k, c k⟩ ^ A.a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k)
    have hw : aeval y (g ^ M * Q) / aeval y (h ^ M * P) *
        ∏ k, y ⟨k, c k⟩ ^ (-(((M • dg + d) k : ℤ) - ((M • dh + d) k : ℕ))) =
        (c₀ / ∏ k, y ⟨k, c k⟩ ^ A.a k) ^ M / φ α := by
      have hprod : (∏ k, y ⟨k, c k⟩ ^ (-(((M • dg + d) k : ℤ) - ((M • dh + d) k : ℕ)))) =
          ((∏ k, y ⟨k, c k⟩ ^ A.a k) ^ M)⁻¹ := by
        rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hdeg k, zpow_neg, mul_comm, zpow_mul, zpow_natCast]
      rw [hprod, map_mul, map_mul, map_pow, map_pow, hgh, hPQ, mul_pow, div_pow]
      field_simp
    rw [hw]
    exact unit_chartRing hT hc fun p hp => hU c p hp
  have hnα : ∀ σ : F →+* ℂ, 0 < ‖σ α‖ := fun σ => norm_pos_iff.2 ((map_ne_zero σ).2 hα)
  let κ : (F →+* ℂ) → ℝ := fun σ => cinf σ / ‖σ α‖ ^ ((M : ℝ)⁻¹)
  have hκ_pos : ∀ σ, 0 < κ σ := fun σ => div_pos (hcinf σ) (Real.rpow_pos_of_pos (hnα σ) _)
  have hκM : ∀ σ, κ σ ^ M * ‖σ α‖ = cinf σ ^ M := fun σ => by
    simp only [κ]
    rw [div_pow, Real.rpow_inv_natCast_pow (hnα σ).le hM.ne']
    exact div_mul_cancel₀ _ (hnα σ).ne'
  have hnorm' : ∀ σ z, PtOver y φ σ z → ‖evC z (g ^ M * Q)‖ = (κ σ * A.h z) ^ M * ‖evC z (h ^ M * P)‖ := by
    intro σ z hz
    have h1 := hnorm σ z g h dg dh hz hg hh hd hgh
    have h2 := hz.2 α d P Q hP hQ hPQ
    simp only [evC, map_mul, map_pow, norm_mul, norm_pow] at h1 h2 ⊢
    rw [h1, h2, norm_mul, mul_pow, mul_pow, ← hκM σ]
    ring
  let S : FlatHerm y φ A :=
    { M := M, M_pos := hM, f := g ^ M * Q, g := h ^ M * P, df := M • dg + d, dg := M • dh + d, hf := hfH, hg := hgH
      deg := hdeg, f_ne := notMem_of_aeval_ne hf0, g_ne := notMem_of_aeval_ne hgg0, unit := hunit, κ := κ
      κ_pos := hκ_pos
      κ_conj := GlobalTheory.T.norm_scale_conjugate_invariant K ι Ω F y φ A M _ _ _ κ hO hM hgH (notMem_of_aeval_ne hgg0) hC hκ_pos hnorm'
      norm := hnorm' }
  refine ⟨S, ?_⟩
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hlog : ∀ σ, Real.log (κ σ) = Real.log (cinf σ) - (M : ℝ)⁻¹ * Real.log ‖σ α‖ := fun σ => by
    simp only [κ]
    rw [Real.log_div (hcinf σ).ne' (Real.rpow_pos_of_pos (hnα σ) _).ne', Real.log_rpow (hnα σ)]
  have hsum := sum_log_of_val r M α hα hval hM
  change -((∑ σ, Real.log (κ σ)) / (Module.finrank ℚ F : ℝ)) = _
  simp only [hlog]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, inv_mul_cancel_left₀ hMne]
  ring
end GlobalTheory.CompanionTheory.Ar.Flat
