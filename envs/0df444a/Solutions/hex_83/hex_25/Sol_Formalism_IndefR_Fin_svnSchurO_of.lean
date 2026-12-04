-- Prove2me | solution 1 for Formalism.IndefR.Fin.svnSchurO_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:28:19.454485+00:00
-- url     : https://prove2.me/submissions/c451d164-9221-4d3f-8f70-e01f3743faab

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_e0.hex_22.Thm_Formalism_IndefR_Fin_integrableOn_of_periodic
import Theorems.hex_4e.hex_76.Thm_Formalism_IndefR_Fin_norm_theta_shift
import Theorems.hex_49.hex_0e.Thm_Formalism_IndefR_Fin_theta_add
import Theorems.hex_d7.hex_cc.Thm_Formalism_IndefR_Fin_theta_smul
import Theorems.hex_36.hex_0f.Thm_Formalism_IndefR_Fin_polar_pt
import Theorems.hex_27.hex_18.Thm_Formalism_IndefR_Fin_norm_sq_integral_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_81.hex_dd.Thm_Formalism_IndefR_PHeisFC_finCovol
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (hK : KernelId D)
    (hH : ∀ (w : MO S T) (f : MO S T → ℂ), IsThetaFunO ψ S T f → IsThetaFunO ψ S T (heisO ψ S T w f))
    (hψ : IsStdChar D ψ (-1)) : SvNSchurO ψ S T := by
  intro A hAθ hAc hAn
  obtain ⟨⟨μ, 𝓕, hμ, h𝓕⟩, -⟩ := Formalism.IndefR.PHeisFC.finCovol T S
  have hint : ∀ h : WO S T → ℂ, IsThetaFunO ψ S T h →
      MeasureTheory.Integrable (fun x => ((‖h x‖ ^ 2 : ℝ) : ℂ)) (μ.restrict 𝓕) := by
    intro h hh
    refine integrableOn_of_periodic S T _ (Complex.continuous_ofReal.comp (hh.3.norm.pow 2))
      (fun a z => ?_) μ 𝓕 hμ h𝓕
    show ‖(((‖h (ratW T S a + z)‖ ^ 2 : ℝ)) : ℂ)‖ = ‖(((‖h z‖ ^ 2 : ℝ)) : ℂ)‖
    rw [norm_theta_shift S T hψ hh a z]
  have hsq : ∀ h : WO S T → ℂ, IsThetaFunO ψ S T h →
      ∫ x in 𝓕, ((‖A h x‖ ^ 2 : ℝ) : ℂ) ∂μ = ∫ x in 𝓕, ((‖h x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro h hh
    rw [integral_complex_ofReal, integral_complex_ofReal,
      norm_sq_integral_eq S T hψ (hAθ h hh) hh μ 𝓕 hμ h𝓕 (hAn μ 𝓕 hμ h𝓕 h hh)]
  have hthsub : ∀ f g : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g →
      IsThetaFunO ψ S T (f - g) := by
    intro f g hf hg
    have h1 := theta_add S T hf (theta_smul S T (-1) hg)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h1
  have hpol : ∀ f g : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g →
      ∫ x in 𝓕, f x * conj (g x) ∂μ = (1 / 4) *
        ((∫ x in 𝓕, ((‖(f + g) x‖ ^ 2 : ℝ) : ℂ) ∂μ - ∫ x in 𝓕, ((‖(f - g) x‖ ^ 2 : ℝ) : ℂ) ∂μ) +
          Complex.I * ∫ x in 𝓕, ((‖(f + Complex.I • g) x‖ ^ 2 : ℝ) : ℂ) ∂μ -
          Complex.I * ∫ x in 𝓕, ((‖(f - Complex.I • g) x‖ ^ 2 : ℝ) : ℂ) ∂μ) := by
    intro f g hf hg
    have i1 := hint _ (theta_add S T hf hg)
    have i2 := hint _ (hthsub f g hf hg)
    have i3 := hint _ (theta_add S T hf (theta_smul S T Complex.I hg))
    have i4 := hint _ (hthsub f _ hf (theta_smul S T Complex.I hg))
    have e : ∀ x, f x * conj (g x) = (1 / 4) * ((((‖(f + g) x‖ ^ 2 : ℝ) : ℂ) -
        ((‖(f - g) x‖ ^ 2 : ℝ) : ℂ)) + Complex.I * ((‖(f + Complex.I • g) x‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖(f - Complex.I • g) x‖ ^ 2 : ℝ) : ℂ)) := fun x => polar_pt (f x) (g x)
    simp_rw [e]
    rw [integral_const_mul, integral_sub, integral_add, integral_sub, integral_const_mul,
      integral_const_mul]
    all_goals first
      | exact (i1.sub i2).add (i3.const_mul _)
      | exact i4.const_mul _
      | exact i1.sub i2
      | exact i3.const_mul _
      | exact i1
      | exact i2
  have hinner : ∀ f g : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g →
      ∫ x in 𝓕, A f x * conj (A g x) ∂μ = ∫ x in 𝓕, f x * conj (g x) ∂μ := by
    intro f g hf hg
    rw [hpol (A f) (A g) (hAθ f hf) (hAθ g hg), hpol f g hf hg, ← map_add A f g, ← map_sub A f g,
      ← map_smul A Complex.I g, ← map_add A f (Complex.I • g), ← map_sub A f (Complex.I • g),
      hsq _ (theta_add S T hf hg), hsq _ (hthsub f g hf hg),
      hsq _ (theta_add S T hf (theta_smul S T Complex.I hg)),
      hsq _ (hthsub f _ hf (theta_smul S T Complex.I hg))]
  have hcoefA : ∀ f g : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g →
      ∀ w, coefO ψ S T μ 𝓕 (A f) (A g) w = coefO ψ S T μ 𝓕 f g w := by
    intro f g hf hg w
    unfold coefO
    rw [← hAc w f hf]
    exact hinner _ _ (hH w f hf) hg
  have hker : ∀ f g : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g → ∀ x y,
      A f y * conj (A g x) = f y * conj (g x) := fun f g hf hg =>
    hK ψ hψ S T μ 𝓕 hμ h𝓕 (A f) (A g) f g (hAθ f hf) (hAθ g hg) hf hg (hcoefA f g hf hg)
  by_cases hall : ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f → ∀ x, f x = 0
  · refine ⟨1, norm_one, fun f hf => ?_⟩
    funext y
    have hk := hker f f hf hf y y
    rw [Complex.mul_conj, Complex.mul_conj, hall f hf y, map_zero] at hk
    have hz : A f y = 0 := by
      have h0 : Complex.normSq (A f y) = 0 := by exact_mod_cast hk
      exact Complex.normSq_eq_zero.mp h0
    rw [one_smul, hz, hall f hf y]
  · push_neg at hall
    obtain ⟨f0, hf0, x0, hx0⟩ := hall
    have hk0 := hker f0 f0 hf0 hf0 x0 x0
    rw [Complex.mul_conj, Complex.mul_conj] at hk0
    have hn : Complex.normSq (A f0 x0) = Complex.normSq (f0 x0) := by exact_mod_cast hk0
    have hA0 : A f0 x0 ≠ 0 := by
      intro h
      rw [h, map_zero, eq_comm, Complex.normSq_eq_zero] at hn
      exact hx0 hn
    have hnorm : ‖A f0 x0‖ = ‖f0 x0‖ := by
      have h2 : ‖A f0 x0‖ ^ 2 = ‖f0 x0‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hn]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
    refine ⟨conj (f0 x0) / conj (A f0 x0), ?_, fun f hf => ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_conj, hnorm, div_self (norm_ne_zero_iff.mpr hx0)]
    · funext y
      have hk := hker f f0 hf hf0 x0 y
      have hc0 : conj (A f0 x0) ≠ 0 := (map_ne_zero _).mpr hA0
      rw [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hk
end Formalism.IndefR.Fin
