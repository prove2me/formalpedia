-- Prove2me | solution 1 for GlobalTheory.SecLift.inner_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:58:59.032236+00:00
-- url     : https://prove2.me/submissions/19de1f2f-37fa-436a-83ec-1cafeae33f03

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Theorems.hex_87.hex_3a.Thm_Formalism_IndefR_Mult_ipM_spec
import Theorems.hex_f0.hex_98.Thm_GlobalTheory_SecLift_integral_four
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SecLift
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
theorem solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : H →ₗ[ℂ] MMap M) (d : ℂ)
    (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (hip : ∀ x y, inner ℂ x y = d * ipM M μ 𝓕 (e x) (e y)) (v : M.Vec)
    (hv : ∀ τ, ‖(v τ : M.H τ)‖ = 1) (x y : H) :
    IntegrableOn (fun g => star (e x v g) * e y v g) 𝓕 μ ∧ inner ℂ x y = d * ∫ g in 𝓕, star (e x v g) * e y v g ∂μ := by
  have hp : ∏ τ, ⟪(v τ : M.H τ), (v τ : M.H τ)⟫_ℂ = 1 :=
    Finset.prod_eq_one fun τ _ => by rw [inner_self_eq_norm_sq_to_K, hv τ]; simp
  have diag : ∀ x, IntegrableOn (fun g => star (e x v g) * e x v g) 𝓕 μ ∧
      inner ℂ x x = d * ∫ g in 𝓕, star (e x v g) * e x v g ∂μ := fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    have hc : ∃ c, IsMultIP M μ 𝓕 (e x) (e x) c := by
      by_contra hc
      apply hx
      rw [← inner_self_eq_zero (𝕜 := ℂ), hip, ipM, dif_neg hc, mul_zero]
    have := ipM_spec M μ 𝓕 _ _ hc v v
    rw [hp, mul_one] at this
    exact ⟨this.1, by rw [hip, this.2]⟩
  have key : (fun g => star (e x v g) * e y v g) = fun g => (1 / 4 : ℂ) *
      (star (e (x + y) v g) * e (x + y) v g - star (e (x - y) v g) * e (x - y) v g -
        Complex.I * (star (e (x + Complex.I • y) v g) * e (x + Complex.I • y) v g) +
        Complex.I * (star (e (x - Complex.I • y) v g) * e (x - Complex.I • y) v g)) := by
    funext g
    simp only [map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
    linear_combination (-(1/2 : ℂ) * ((starRingEnd ℂ) (e y v g) * e x v g - (starRingEnd ℂ) (e x v g) * e y v g)) * Complex.I_mul_I
  obtain ⟨i1, e1⟩ := diag (x + y)
  obtain ⟨i2, e2⟩ := diag (x - y)
  obtain ⟨i3, e3⟩ := diag (x + Complex.I • y)
  obtain ⟨i4, e4⟩ := diag (x - Complex.I • y)
  rw [key]
  refine ⟨(((i1.sub i2).sub (i3.const_mul _)).add (i4.const_mul _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_four i1 i2 i3 i4]
  generalize (∫ g in 𝓕, star (e (x + y) v g) * e (x + y) v g ∂μ) = a1 at e1
  generalize (∫ g in 𝓕, star (e (x - y) v g) * e (x - y) v g ∂μ) = a2 at e2
  generalize (∫ g in 𝓕, star (e (x + Complex.I • y) v g) * e (x + Complex.I • y) v g ∂μ) = a3 at e3
  generalize (∫ g in 𝓕, star (e (x - Complex.I • y) v g) * e (x - Complex.I • y) v g ∂μ) = a4 at e4
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I] at e1 e2 e3 e4
  linear_combination (1 / 4 : ℂ) * (e1 - e2 - Complex.I * e3 + Complex.I * e4) +
    ((1/2 : ℂ) * (inner ℂ x y - inner ℂ y x)) * Complex.I_mul_I
