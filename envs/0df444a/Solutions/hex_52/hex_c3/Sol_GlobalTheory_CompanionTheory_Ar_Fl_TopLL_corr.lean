-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.TopLL.corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:50:41.449703+00:00
-- url     : https://prove2.me/submissions/d0ec6257-92d6-4cc0-b127-154ee10e35f6

import Mathlib
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_3f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_DifferentIdealLogSumRootDiscriminantStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_a5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumEmbeddingsBaseChangeStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_1e.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormula
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_fb.hex_ab.Thm_GlobalTheory_T_different_ideal_log_sum_root_discriminant
import Theorems.hex_6b.hex_31.Thm_GlobalTheory_T_logIdeal_support_finite
import Theorems.hex_7b.hex_13.Thm_GlobalTheory_T_log_norms_of_nonzero_adelic
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_T_product_formula_log_norms
import Theorems.hex_58.hex_9a.Thm_GlobalTheory_T_sum_embeddings_base_change
import Theorems.hex_e3.hex_d0.Thm_PositivityTheory_Xgf_logIdeal_support_finite
import Theorems.hex_14.hex_24.Thm_PositivityTheory_Xgf_sum_embeddings_base_change
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.TopLL
namespace GlobalTheory.CompanionTheory.Ar.Fl.TopLL
theorem _root_.solution {E k : Type} [Field E] [NumberField E] [Field k] [NumberField k] (f : E →+* k) (d : ℕ) (hd : d ≠ 0) :
    {p : Nat.Primes | ∃ κ : k →+* ℂ_[p], logIdeal ((κ.comp f).comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)) -
      Real.log ‖((d : ℕ) : ℂ_[p])‖ ≠ 0}.Finite ∧
    ∑ᶠ p : Nat.Primes, ∑ κ : k →+* ℂ_[p], (logIdeal ((κ.comp f).comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)) -
      Real.log ‖((d : ℕ) : ℂ_[p])‖) = Module.finrank ℚ k * (Real.log d - Real.log (rootDiscr E)) := by
  have hdk : (d : k) ≠ 0 := by exact_mod_cast hd
  have hI := GlobalTheory.T.logIdeal_support_finite E (differentIdeal ℤ (𝓞 E)) differentIdeal_ne_bot
  have hX := GlobalTheory.T.log_norms_of_nonzero_adelic k (d : k) hdk
  have hP := GlobalTheory.T.product_formula_log_norms k (d : k) hdk
  have hD := GlobalTheory.T.different_ideal_log_sum_root_discriminant E
  have hcast : ∀ (p : Nat.Primes) (κ : k →+* ℂ_[p]), κ (d : k) = ((d : ℕ) : ℂ_[p]) := fun _ κ => map_natCast κ d
  constructor
  · refine (hI.union hX).subset ?_
    rintro p ⟨κ, hκ⟩
    by_cases h0 : logIdeal ((κ.comp f).comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)) = 0
    · right
      refine ⟨κ, ?_⟩
      simp only [LogNorms.ofElt, hcast]
      intro h
      exact hκ (by rw [h0, h, sub_zero])
    · left
      exact ⟨_, h0⟩
  · set A : Nat.Primes → ℝ := fun p => ∑ κ : k →+* ℂ_[p],
      logIdeal ((κ.comp f).comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)) with hAdef
    set B : Nat.Primes → ℝ := fun p => (LogNorms.ofElt (d : k)).finSum p with hBdef
    have hAB : ∀ p : Nat.Primes, ∑ κ : k →+* ℂ_[p], (logIdeal ((κ.comp f).comp (algebraMap (𝓞 E) E))
        (differentIdeal ℤ (𝓞 E)) - Real.log ‖((d : ℕ) : ℂ_[p])‖) = A p - B p := by
      intro p
      simp only [hAdef, hBdef, LogNorms.finSum, LogNorms.ofElt, hcast, Finset.sum_sub_distrib]
    have hA : Function.HasFiniteSupport A := by
      refine hI.subset ?_
      intro p hp
      obtain ⟨κ, _, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      exact ⟨_, hκ⟩
    have hB : Function.HasFiniteSupport B := hP.1
    have hF : ∀ p : Nat.Primes, (Module.finrank ℚ E : ℝ) * A p = (Module.finrank ℚ k : ℝ) *
        ∑ j : E →+* ℂ_[p], logIdeal (j.comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)) := fun p =>
      GlobalTheory.T.sum_embeddings_base_change E k ℂ_[p] f (fun j => logIdeal (j.comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)))
    have hE : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
    have hsA : ∑ᶠ p, A p = -(Module.finrank ℚ k : ℝ) * Real.log (rootDiscr E) := by
      have h1 : (Module.finrank ℚ E : ℝ) * ∑ᶠ p, A p =
          (Module.finrank ℚ k : ℝ) * (-(Module.finrank ℚ E : ℝ) * Real.log (rootDiscr E)) := by
        rw [mul_finsum, finsum_congr hF, ← mul_finsum, hD.2]
      apply mul_left_cancel₀ hE
      rw [h1]
      ring
    have hsB : ∑ᶠ p, B p = -(Module.finrank ℚ k : ℝ) * Real.log d := by
      have h2 := hP.2
      have h3 : ∑ s : k →+* ℂ, Real.log ‖s (d : k)‖ = (Module.finrank ℚ k : ℝ) * Real.log d := by
        simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, Embeddings.card,
          nsmul_eq_mul]
      rw [h3] at h2
      simp only [hBdef]
      linarith
    rw [finsum_congr hAB, finsum_sub_distrib hA hB, hsA, hsB]
    ring
end GlobalTheory.CompanionTheory.Ar.Fl.TopLL
