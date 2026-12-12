-- Prove2me | solution 1 for SymBoolFunc.exterior_hermite
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:56:07.164592+00:00
-- url     : https://prove2.me/submissions/0f31e98d-8ca2-40f9-9abe-23fadaa09353

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Theorems.hex_33.hex_67.Thm_SymBoolFunc_pullIntegral_div_rootProd

section

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

theorem rectIntegral_eq_zero {f : ℂ → ℂ} {z w : ℂ}
    (hf : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral f z w = 0 := by
  have := integral_boundary_rect_eq_zero_of_differentiableOn f z w hf
  simpa [rectIntegral, smul_eq_mul] using this

theorem mem_rectBdry_bot {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + z.im * I ∈ rectBdry z w := Or.inl ⟨Or.inl (by simp), by simpa using hx⟩

theorem mem_rectBdry_top {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + w.im * I ∈ rectBdry z w := Or.inl ⟨Or.inr (by simp), by simpa using hx⟩

theorem mem_rectBdry_right {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (w.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inr (by simp), by simpa using hy⟩

theorem mem_rectBdry_left {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (z.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inl (by simp), by simpa using hy⟩

theorem rectBdry_subset {z w : ℂ} : rectBdry z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  intro ζ hζ
  rcases hζ with ⟨h | h, hr⟩ | ⟨h | h, hi⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact left_mem_uIcc⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact right_mem_uIcc⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact left_mem_uIcc, hi⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact right_mem_uIcc, hi⟩

theorem intervalIntegrable_bot {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + z.im * I)) MeasureTheory.volume z.re w.re :=
  (hf.comp (by fun_prop) fun _ hx ↦ mem_rectBdry_bot hx).intervalIntegrable

theorem intervalIntegrable_top {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + w.im * I)) MeasureTheory.volume z.re w.re :=
  (hf.comp (by fun_prop) fun _ hx ↦ mem_rectBdry_top hx).intervalIntegrable

theorem intervalIntegrable_right {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ ↦ f (w.re + y * I)) MeasureTheory.volume z.im w.im :=
  (hf.comp (by fun_prop) fun _ hy ↦ mem_rectBdry_right hy).intervalIntegrable

theorem intervalIntegrable_left {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ ↦ f (z.re + y * I)) MeasureTheory.volume z.im w.im :=
  (hf.comp (by fun_prop) fun _ hy ↦ mem_rectBdry_left hy).intervalIntegrable

theorem rectIntegral_congr {f g : ℂ → ℂ} {z w : ℂ} (h : ∀ ζ ∈ rectBdry z w, f ζ = g ζ) :
    rectIntegral f z w = rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_congr fun x hx ↦ h _ (mem_rectBdry_bot hx),
    integral_congr fun x hx ↦ h _ (mem_rectBdry_top hx),
    integral_congr fun y hy ↦ h _ (mem_rectBdry_right hy),
    integral_congr fun y hy ↦ h _ (mem_rectBdry_left hy)]

theorem rectIntegral_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w))
    (hg : ContinuousOn g (rectBdry z w)) :
    rectIntegral (fun ζ ↦ f ζ + g ζ) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_add (intervalIntegrable_bot hf) (intervalIntegrable_bot hg),
    integral_add (intervalIntegrable_top hf) (intervalIntegrable_top hg),
    integral_add (intervalIntegrable_right hf) (intervalIntegrable_right hg),
    integral_add (intervalIntegrable_left hf) (intervalIntegrable_left hg)]
  ring

theorem rectIntegral_const_mul (a : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectIntegral (fun ζ ↦ a * f ζ) z w = a * rectIntegral f z w := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

theorem InRect.not_mem_bdry {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∉ rectBdry z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro (⟨h | h, -⟩ | ⟨h | h, -⟩) <;> linarith

theorem InRect.mem_rectSet {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∈ rectSet z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_⟩
  · change ζ.re ∈ [[z.re, w.re]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h1.le, h2.le⟩
  · change ζ.im ∈ [[z.im, w.im]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h3.le, h4.le⟩

theorem IsInsidePt.ne_on_bdry {φ : ℂ → ℂ} {z w c : ℂ} (h : IsInsidePt φ z w c) :
    ∀ ζ ∈ rectBdry z w, φ ζ ≠ c := by
  obtain ⟨ζc, hin, -, -, hne⟩ := h
  intro ζ hζ
  exact hne ζ (rectBdry_subset hζ) fun h ↦ hin.not_mem_bdry (h ▸ hζ)

section Pull

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

theorem continuousOn_deriv_of_open (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) : ContinuousOn (deriv φ) (rectBdry z w) :=
  ((hφ.deriv hU).continuousOn).mono (rectBdry_subset.trans hR)

end Pull

section Pull2

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

theorem pullIntegral_eq_zero (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ (fun ζ ↦ F (φ ζ)) (rectSet z w)) :
    pullIntegral φ F z w = 0 :=
  rectIntegral_eq_zero (hF.mul ((hφ.deriv hU).mono hR))

theorem continuousOn_pull (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {F : ℂ → ℂ} (hF : ContinuousOn (fun ζ ↦ F (φ ζ)) (rectBdry z w)) :
    ContinuousOn (fun ζ ↦ F (φ ζ) * deriv φ ζ) (rectBdry z w) :=
  hF.mul (continuousOn_deriv_of_open hU hφ hR)

theorem pullIntegral_add (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {F G : ℂ → ℂ} (hF : ContinuousOn (fun ζ ↦ F (φ ζ)) (rectBdry z w))
    (hG : ContinuousOn (fun ζ ↦ G (φ ζ)) (rectBdry z w)) :
    pullIntegral φ (fun ξ ↦ F ξ + G ξ) z w = pullIntegral φ F z w + pullIntegral φ G z w := by
  unfold pullIntegral
  rw [← rectIntegral_add (continuousOn_pull hU hφ hR hF) (continuousOn_pull hU hφ hR hG)]
  congr 1; funext ζ; ring

theorem pullIntegral_const_mul (a : ℂ) (F : ℂ → ℂ) :
    pullIntegral φ (fun ξ ↦ a * F ξ) z w = a * pullIntegral φ F z w := by
  unfold pullIntegral
  rw [← rectIntegral_const_mul]
  congr 1; funext ζ; ring

theorem pullIntegral_congr {F G : ℂ → ℂ} (h : ∀ ζ ∈ rectBdry z w, F (φ ζ) = G (φ ζ)) :
    pullIntegral φ F z w = pullIntegral φ G z w := by
  unfold pullIntegral
  exact rectIntegral_congr fun ζ hζ ↦ by rw [h ζ hζ]

end Pull2

open Polynomial in
theorem eval_rootProd (s : Multiset ℂ) (ξ : ℂ) :
    (rootProd s).eval ξ = (s.map fun c ↦ ξ - c).prod := by
  rw [rootProd, eval_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun c _ ↦ ?_; simp

theorem eval_rootProd_ne_zero {s : Multiset ℂ} {ξ : ℂ} (h : ∀ c ∈ s, ξ ≠ c) :
    (rootProd s).eval ξ ≠ 0 := by
  rw [eval_rootProd]
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp h0
  exact h c hc (sub_eq_zero.mp hc0)

open Polynomial in
theorem natDegree_rootProd (s : Multiset ℂ) : (rootProd s).natDegree = Multiset.card s :=
  natDegree_multiset_prod_X_sub_C_eq_card s

open Polynomial in
theorem monic_rootProd (s : Multiset ℂ) : (rootProd s).Monic :=
  monic_multiset_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c

section Residues2

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

open Polynomial in
theorem continuousOn_div_rootProd (_hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) {s : Multiset ℂ} (hs : ∀ c ∈ s, IsInsidePt φ z w c) (P : ℂ[X]) :
    ContinuousOn (fun ζ ↦ P.eval (φ ζ) / (rootProd s).eval (φ ζ)) (rectBdry z w) :=
  (P.continuous.comp_continuousOn (hφ.continuousOn.mono (rectBdry_subset.trans hR))).div
    ((rootProd s).continuous.comp_continuousOn (hφ.continuousOn.mono (rectBdry_subset.trans hR)))
    fun ζ hζ ↦ eval_rootProd_ne_zero fun c hc ↦ (hs c hc).ne_on_bdry ζ hζ

end Residues2

section Hermite

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

open Polynomial in
/-- Hermite's exterior formula: if `Ω_s ∣ A - ϖ V` with `deg ϖ < deg Ω_s`, all roots of `Ω_s`
inside `Γ = φ(∂R)` and `V ≠ 0` on the closed region, then for `x` outside,
`ϖ(x) = -Ω_s(x)/(2πi) ∮_Γ A(ξ)/(V(ξ) Ω_s(ξ) (ξ - x)) dξ`. -/
theorem exterior_hermite__sol (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {s : Multiset ℂ} (hs : ∀ c ∈ s, IsInsidePt φ z w c) {ϖ A V W : ℂ[X]}
    (hϖ : ϖ.natDegree < Multiset.card s) (hAV : A = ϖ * V + rootProd s * W)
    (hV : ∀ ζ ∈ rectSet z w, V.eval (φ ζ) ≠ 0) {x : ℂ} (hx : ∀ ζ ∈ rectSet z w, φ ζ ≠ x) :
    ϖ.eval x = -((rootProd s).eval x / (2 * π * I)) *
      pullIntegral φ (fun ξ ↦ A.eval ξ / (V.eval ξ * (rootProd s).eval ξ * (ξ - x))) z w := by
  set Ω := rootProd s with hΩ
  set k := Multiset.card s with hk
  have hk1 : 1 ≤ k := by omega
  have hΩx : Ω.eval x ≠ 0 := eval_rootProd_ne_zero fun c hc ↦ by
    obtain ⟨ζc, hin, hφc, -, -⟩ := hs c hc
    rw [← hφc]; exact (hx ζc hin.mem_rectSet).symm
  have hΩm := monic_rootProd s
  have hΩd : Ω.natDegree = k := natDegree_rootProd s
  set N : ℂ[X] := C (Ω.eval x) * ϖ - C (ϖ.eval x) * Ω with hN
  have hNx : N.eval x = 0 := by rw [hN]; simp; ring
  set Q := N /ₘ (X - C x) with hQ
  have hNQ : N = (X - C x) * Q := by
    have := modByMonic_add_div N (X - C x)
    rw [modByMonic_X_sub_C_eq_C_eval, hNx, C_0, zero_add] at this
    exact this.symm
  have hNdeg : N.natDegree ≤ k := by
    rw [hN]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans hϖ.le
    · exact (natDegree_C_mul_le _ _).trans hΩd.le
  have hNk : N.coeff k = -ϖ.eval x := by
    rw [hN, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hϖ, ← hΩd,
      hΩm.coeff_natDegree]
    ring
  have hQdeg : Q.natDegree < k := by
    rw [hQ, natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]; omega
  have hQk : Q.coeff (k - 1) = -ϖ.eval x := by
    have h := congrArg (fun P : ℂ[X] ↦ P.coeff k) hNQ
    rw [show k = (k - 1) + 1 by omega, coeff_X_sub_C_mul, show k - 1 + 1 = k by omega,
      coeff_eq_zero_of_natDegree_lt hQdeg, mul_zero, sub_zero, hNk] at h
    exact h.symm
  -- the decomposition on the boundary
  have hbdry : ∀ ζ ∈ rectBdry z w,
      A.eval (φ ζ) / (V.eval (φ ζ) * Ω.eval (φ ζ) * (φ ζ - x)) =
        W.eval (φ ζ) / (V.eval (φ ζ) * (φ ζ - x)) +
          ((Ω.eval x)⁻¹ * (Q.eval (φ ζ) / Ω.eval (φ ζ)) +
            ϖ.eval x / Ω.eval x * (φ ζ - x)⁻¹) := by
    intro ζ hζ
    have h1 := hV ζ (rectBdry_subset hζ)
    have h2 : Ω.eval (φ ζ) ≠ 0 := eval_rootProd_ne_zero fun c hc ↦ (hs c hc).ne_on_bdry ζ hζ
    have h3 : φ ζ - x ≠ 0 := sub_ne_zero.mpr (hx ζ (rectBdry_subset hζ))
    have hNe : N.eval (φ ζ) = (φ ζ - x) * Q.eval (φ ζ) := by
      rw [hNQ]; simp
    have hNe' : N.eval (φ ζ) = Ω.eval x * ϖ.eval (φ ζ) - ϖ.eval x * Ω.eval (φ ζ) := by
      rw [hN]; simp
    rw [hAV]
    simp only [eval_add, eval_mul]
    field_simp
    linear_combination (V.eval (φ ζ)) * (hNe'.symm.trans hNe)
  have hcontW : ContinuousOn (fun ζ ↦ W.eval (φ ζ) / (V.eval (φ ζ) * (φ ζ - x)))
      (rectBdry z w) := by
    have hφc := hφ.continuousOn.mono (rectBdry_subset.trans hR)
    exact (W.continuous.comp_continuousOn hφc).div ((V.continuous.comp_continuousOn hφc).mul
      (hφc.sub continuousOn_const)) fun ζ hζ ↦ mul_ne_zero (hV ζ (rectBdry_subset hζ))
        (sub_ne_zero.mpr (hx ζ (rectBdry_subset hζ)))
  have hcontQ := continuousOn_div_rootProd hU hφ hR hs Q
  have hcontX : ContinuousOn (fun ζ ↦ (φ ζ - x)⁻¹) (rectBdry z w) :=
    ((hφ.continuousOn.mono (rectBdry_subset.trans hR)).sub continuousOn_const).inv₀
      fun ζ hζ ↦ sub_ne_zero.mpr (hx ζ (rectBdry_subset hζ))
  have hW0 : pullIntegral φ (fun ξ ↦ W.eval ξ / (V.eval ξ * (ξ - x))) z w = 0 := by
    refine pullIntegral_eq_zero hU hφ hR fun ζ hζ ↦ ?_
    have hφd : DifferentiableAt ℂ φ ζ := hφ.differentiableAt (hU.mem_nhds (hR hζ))
    exact ((W.differentiable.differentiableAt.comp ζ hφd).div
      ((V.differentiable.differentiableAt.comp ζ hφd).mul (hφd.sub_const x))
      (mul_ne_zero (hV ζ hζ) (sub_ne_zero.mpr (hx ζ hζ)))).differentiableWithinAt
  have hX0 : pullIntegral φ (fun ξ ↦ (ξ - x)⁻¹) z w = 0 := by
    refine pullIntegral_eq_zero hU hφ hR fun ζ hζ ↦ ?_
    have hφd : DifferentiableAt ℂ φ ζ := hφ.differentiableAt (hU.mem_nhds (hR hζ))
    exact ((hφd.sub_const x).inv (sub_ne_zero.mpr (hx ζ hζ))).differentiableWithinAt
  have hJ : pullIntegral φ (fun ξ ↦ A.eval ξ / (V.eval ξ * Ω.eval ξ * (ξ - x))) z w =
      -(2 * π * I * ϖ.eval x / Ω.eval x) := by
    rw [pullIntegral_congr (G := fun ξ ↦ W.eval ξ / (V.eval ξ * (ξ - x)) +
        ((Ω.eval x)⁻¹ * (Q.eval ξ / Ω.eval ξ) + ϖ.eval x / Ω.eval x * (ξ - x)⁻¹)) hbdry,
      pullIntegral_add hU hφ hR (F := fun ξ ↦ W.eval ξ / (V.eval ξ * (ξ - x))) hcontW
        ((continuousOn_const.mul hcontQ).add (continuousOn_const.mul hcontX)),
      pullIntegral_add hU hφ hR (F := fun ξ ↦ (Ω.eval x)⁻¹ * (Q.eval ξ / Ω.eval ξ))
        (G := fun ξ ↦ ϖ.eval x / Ω.eval x * (ξ - x)⁻¹)
        (continuousOn_const.mul hcontQ) (continuousOn_const.mul hcontX),
      pullIntegral_const_mul, pullIntegral_const_mul, hW0, hX0,
      pullIntegral_div_rootProd hU hφ hR s hs Q hQdeg, hQk]
    field_simp
    ring
  rw [hJ]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

end Hermite

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.exterior_hermite__sol := @SymBoolFunc.exterior_hermite__sol
