-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.deepCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:32.441204+00:00
-- url     : https://prove2.me/submissions/94f20272-af10-459c-ac00-963424cf387c

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_fd.hex_63.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_lnN_pos
import Theorems.hex_42.hex_67.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_sum_vAdd
import Theorems.hex_45.hex_ae.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_sum_vDiff
import Theorems.hex_61.hex_cb.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_exists_minor_ne_zero
import Theorems.hex_a0.hex_77.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_core_val
import Theorems.hex_95.hex_8e.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_core_arch
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (M : Submodule (𝓞 K) V) {ρ : ℕ} (z : Fin ρ → (ι →₀ ℕ) →₀ V)
    (c : HeightOneSpectrum (𝓞 K) → ℝ) (hc0 : ∀ la, 0 ≤ c la) (hG : GaussLe M z c)
    (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0)
    {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ} (Hm : Herm N2 dH) {m : ℕ} (cf : Fin m → (V →ₗ[K] K))
    (hspan : Submodule.span K (Set.range cf) = ⊤) (hcod : ∀ j, ∀ f ∈ M, InCodiff (cf j f))
    (Bop : ℝ) (hB : 0 < Bop) (hop : ∀ σ j, Hm.OpLe σ (cf j) Bop)
    (E : (K →+* ℂ) → Fin ρ → ℝ)
    (hE : ∀ σ k, ∑ γ ∈ (z k).support, N2 σ (z k γ) ≤ Real.exp (E σ k)) :
    Summable (fun la => c la * lnN la) ∧
      ∑' la, c la * lnN la ≤ ρ * Real.log |((discr K : ℤ) : ℝ)| +
        ∑ σ : K →+* ℂ, (ρ * Real.log Bop + ∑ k, E σ k) := by
  classical
  obtain ⟨J, hJ⟩ := exists_minor_ne_zero cf hspan z hW
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.mp hJ
  set a := (detPoly (fun i => cf (J i)) z).coeff β with ha
  obtain ⟨hf1, hs1⟩ := sum_vAdd a hβ
  obtain ⟨hf2, hs2⟩ := sum_vDiff K
  have hle : ∀ la, c la * lnN la ≤ (vAdd la a : ℝ) * lnN la + ρ * ((vDiff K la : ℝ) * lnN la) := by
    intro la
    have h1 := core_val hG (fun i => cf (J i)) (fun i => hcod (J i)) β hβ la
    have h2 := (lnN_pos la).le
    calc c la * lnN la ≤ ((vAdd la a : ℝ) + ρ * (vDiff K la : ℝ)) * lnN la :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  have hS1 : Summable fun la : HeightOneSpectrum (𝓞 K) => (vAdd la a : ℝ) * lnN la :=
    summable_of_hasFiniteSupport hf1
  have hS2 : Summable fun la : HeightOneSpectrum (𝓞 K) => (vDiff K la : ℝ) * lnN la :=
    summable_of_hasFiniteSupport hf2
  have hSg := hS1.add (hS2.mul_left (ρ : ℝ))
  have hSc : Summable fun la => c la * lnN la :=
    Summable.of_nonneg_of_le (fun la => mul_nonneg (hc0 la) (lnN_pos la).le) hle hSg
  refine ⟨hSc, ?_⟩
  have h1 : ∑' la, c la * lnN la ≤ ∑ σ : K →+* ℂ, Real.log ‖σ a‖ + ρ * Real.log |((discr K : ℤ) : ℝ)| := by
    refine (hSc.tsum_le_tsum hle hSg).trans (le_of_eq ?_)
    rw [hS1.tsum_add (hS2.mul_left _), tsum_mul_left, tsum_eq_finsum hf1, tsum_eq_finsum hf2, hs1, hs2]
  have h2 : ∀ σ : K →+* ℂ, Real.log ‖σ a‖ ≤ ρ * Real.log Bop + ∑ k, E σ k := by
    intro σ
    have hpos : 0 < ‖σ a‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hβ)
    have hb := core_arch Hm σ (fun i => cf (J i)) (fun _ => Bop) (fun i => hop σ (J i)) z β
    have hb2 : ‖σ a‖ ≤ Bop ^ ρ * Real.exp (∑ k, E σ k) := by
      refine hb.trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_pos hB _).le
      refine Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun γ _ => ?_) fun k _ => hE σ k
      rw [← Hm.norm_e]; exact norm_nonneg _
    calc Real.log ‖σ a‖ ≤ Real.log (Bop ^ ρ * Real.exp (∑ k, E σ k)) := Real.log_le_log hpos hb2
      _ = _ := by rw [Real.log_mul (pow_pos hB _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  linarith [Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h2 σ]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
