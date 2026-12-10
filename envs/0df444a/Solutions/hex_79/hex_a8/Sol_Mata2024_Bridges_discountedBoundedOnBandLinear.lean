-- Prove2me | solution 1 for Mata2024.Bridges.discountedBoundedOnBandLinear
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:12:26.027082+00:00
-- url     : https://prove2.me/submissions/4effad43-32d4-4a7d-8b1b-d7ac0ff06926

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω×ℝ→ℝ) (hY : Measurable Y) (b α C r : ℝ) (hα : 0<α) (hC : 0≤C)
    (hPath : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)∈Icc 0 b)
    (g w : ℝ→ℝ) (hg : Measurable g) (hw : ContinuousOn w (Icc 0 b))
    (hBw : ∀ x∈Icc 0 b, ‖w x‖≤C) (hBg : ∀ x∈Icc 0 b, ‖g x‖≤C) :
    let I (u : ℝ→ℝ) := ∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-α*t)*u (Y (ω,t)) ∂volume ∂P
    I (fun x => g x-r*w x)=I g-r*I w := by
  let S := Icc (0:ℝ) b
  let W := S.piecewise w (fun _ => 0)
  have hWm : Measurable W := hw.measurable_piecewise continuousOn_const measurableSet_Icc
  have hW (x : ℝ) (hx : x∈S) : W x=w x := if_pos hx
  let μ : Measure ℝ := volume.restrict (Ici (0:ℝ))
  have hWeight : Integrable (fun t : ℝ => Real.exp (-α*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)
  let K (f : ℝ→ℝ) (z : Ω×ℝ) := Real.exp (-α*z.2)*f (Y z)
  have hS : ∀ᵐ z ∂P.prod μ, Y z∈S := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [hPath] with ω ho
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht using ho t ht
    · exact hY measurableSet_Icc
  have hKI (u : ℝ→ℝ) (D : ℝ) (hu : Measurable u) (hD : ∀ x∈S,‖u x‖≤D) :
      Integrable (K u) (P.prod μ) := by
    have H : Integrable (fun p : Ω×ℝ => D*Real.exp (-α*p.2)) (P.prod μ) := by
      exact (hWeight.const_mul D).comp_snd P
    refine H.mono' ((show Measurable (fun z : Ω×ℝ => Real.exp (-α*z.2)) by fun_prop).mul
      (hu.comp hY)).aestronglyMeasurable ?_
    filter_upwards [hS] with z hz
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hD _ hz) (Real.exp_pos _).le
  have hIG := hKI g C hg hBg
  have hIW := hKI W C hWm (fun x hx => by rw [hW x hx]; exact hBw x hx)
  have Eq (u v : ℝ→ℝ) (hv : Integrable (K v) (P.prod μ)) (he : EqOn u v S) :
      (∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-α*t)*u (Y (ω,t)) ∂volume ∂P)=∫ z,K v z ∂P.prod μ := by
    rw [integral_prod _ hv]
    apply integral_congr_ae
    filter_upwards [hPath] with ω ho
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change Real.exp (-α*t)*u (Y (ω,t))=Real.exp (-α*t)*v (Y (ω,t))
    rw [he (ho t ht)]
  have he (z : Ω×ℝ) : K (fun x => g x-r*W x) z=K g z-r*K W z := by dsimp [K]; ring
  have hI : Integrable (K (fun x => g x-r*W x)) (P.prod μ) := by
    convert hIG.sub (hIW.const_mul r) using 1
    funext z; exact he z
  dsimp only
  rw [Eq (fun x => g x-r*w x) (fun x => g x-r*W x) hI (fun x hx => by dsimp only; rw [hW x hx]),
    Eq g g hIG (fun _ _ => rfl), Eq w W hIW (fun x hx => (hW x hx).symm)]
  simp_rw [he]
  rw [integral_sub hIG (hIW.const_mul r),integral_const_mul]
