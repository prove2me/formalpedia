-- Prove2me | solution 1 for SymBoolFunc.pullIntegral_inv_rootProd
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:58.902774+00:00
-- url     : https://prove2.me/submissions/9a685645-5621-4e15-bdf3-2d4793202263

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
import Theorems.hex_31.hex_83.Thm_SymBoolFunc_pullIntegral_inv_sub

section

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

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

theorem rectIntegral_sub {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w))
    (hg : ContinuousOn g (rectBdry z w)) :
    rectIntegral (fun ζ ↦ f ζ - g ζ) z w = rectIntegral f z w - rectIntegral g z w := by
  have h := rectIntegral_add (g := fun ζ ↦ -1 * g ζ) hf (continuousOn_const.mul hg)
  have h2 := rectIntegral_const_mul (-1) g z w
  rw [show (fun ζ ↦ f ζ - g ζ) = fun ζ ↦ f ζ + -1 * g ζ by funext; ring, h, h2]
  ring

/-- The integral of a derivative over the boundary of a rectangle vanishes. -/
theorem rectIntegral_deriv {G g : ℂ → ℂ} {z w : ℂ}
    (hG : ∀ ζ ∈ rectBdry z w, HasDerivAt G (g ζ) ζ) (hg : ContinuousOn g (rectBdry z w)) :
    rectIntegral g z w = 0 := by
  have hb : (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) =
      G (w.re + z.im * I) - G (z.re + z.im * I) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ G (x + z.im * I))
      (fun x hx ↦ ?_) (intervalIntegrable_bot hg)
    have h1 : HasDerivAt (fun w : ℂ ↦ G (w + z.im * I)) (g (x + z.im * I)) (x : ℂ) := by
      have := (hG _ (mem_rectBdry_bot hx)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const _)
      simpa [Function.comp_def] using this
    exact h1.comp_ofReal
  have ht : (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) =
      G (w.re + w.im * I) - G (z.re + w.im * I) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ G (x + w.im * I))
      (fun x hx ↦ ?_) (intervalIntegrable_top hg)
    have h1 : HasDerivAt (fun v : ℂ ↦ G (v + w.im * I)) (g (x + w.im * I)) (x : ℂ) := by
      have := (hG _ (mem_rectBdry_top hx)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const _)
      simpa [Function.comp_def] using this
    exact h1.comp_ofReal
  have hr : I * (∫ y : ℝ in z.im..w.im, g (w.re + y * I)) =
      G (w.re + w.im * I) - G (w.re + z.im * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ G (w.re + y * I))
      (fun y hy ↦ ?_) ((intervalIntegrable_right hg).const_mul I)
    have h1 : HasDerivAt (fun v : ℂ ↦ G (w.re + v * I)) (I * g (w.re + y * I)) (y : ℂ) := by
      have := (hG _ (mem_rectBdry_right hy)).comp (y : ℂ)
        (((hasDerivAt_id (y : ℂ)).mul_const I).const_add _)
      simpa [Function.comp_def, mul_comm] using this
    exact h1.comp_ofReal
  have hl : I * (∫ y : ℝ in z.im..w.im, g (z.re + y * I)) =
      G (z.re + w.im * I) - G (z.re + z.im * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ G (z.re + y * I))
      (fun y hy ↦ ?_) ((intervalIntegrable_left hg).const_mul I)
    have h1 : HasDerivAt (fun v : ℂ ↦ G (z.re + v * I)) (I * g (z.re + y * I)) (y : ℂ) := by
      have := (hG _ (mem_rectBdry_left hy)).comp (y : ℂ)
        (((hasDerivAt_id (y : ℂ)).mul_const I).const_add _)
      simpa [Function.comp_def, mul_comm] using this
    exact h1.comp_ofReal
  simp only [rectIntegral]
  rw [hb, ht, hr, hl]
  ring

theorem InRect.not_mem_bdry {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∉ rectBdry z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro (⟨h | h, -⟩ | ⟨h | h, -⟩) <;> linarith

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

theorem continuousOn_pull (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {F : ℂ → ℂ} (hF : ContinuousOn (fun ζ ↦ F (φ ζ)) (rectBdry z w)) :
    ContinuousOn (fun ζ ↦ F (φ ζ) * deriv φ ζ) (rectBdry z w) :=
  hF.mul (continuousOn_deriv_of_open hU hφ hR)

theorem pullIntegral_sub (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {F G : ℂ → ℂ} (hF : ContinuousOn (fun ζ ↦ F (φ ζ)) (rectBdry z w))
    (hG : ContinuousOn (fun ζ ↦ G (φ ζ)) (rectBdry z w)) :
    pullIntegral φ (fun ξ ↦ F ξ - G ξ) z w = pullIntegral φ F z w - pullIntegral φ G z w := by
  unfold pullIntegral
  rw [← rectIntegral_sub (continuousOn_pull hU hφ hR hF) (continuousOn_pull hU hφ hR hG)]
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

/-- Higher poles have zero residue: `∮_Γ (ξ - c)^{-k} dξ = 0` for `k ≥ 2`. -/
theorem pullIntegral_inv_pow (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) {c : ℂ} (hc : ∀ ζ ∈ rectBdry z w, φ ζ ≠ c) {k : ℕ} (hk : 2 ≤ k) :
    pullIntegral φ (fun ξ ↦ ((ξ - c) ^ k)⁻¹) z w = 0 := by
  unfold pullIntegral
  have hk1 : ((k : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < k := by exact_mod_cast hk
    intro h; have := congrArg Complex.re h; simp at this; linarith
  refine rectIntegral_deriv (G := fun ζ ↦ -(((k : ℂ) - 1) * (φ ζ - c) ^ (k - 1))⁻¹)
    (fun ζ hζ ↦ ?_) ?_
  · have hζU := hR (rectBdry_subset hζ)
    have hd : HasDerivAt φ (deriv φ ζ) ζ := (hφ.differentiableAt (hU.mem_nhds hζU)).hasDerivAt
    have hne : φ ζ - c ≠ 0 := sub_ne_zero.mpr (hc ζ hζ)
    have h1 : HasDerivAt (fun ξ ↦ ((k : ℂ) - 1) * (φ ξ - c) ^ (k - 1))
        (((k : ℂ) - 1) * (((k - 1 : ℕ) : ℂ) * (φ ζ - c) ^ (k - 1 - 1) * deriv φ ζ)) ζ :=
      ((hd.sub_const c).pow (k - 1)).const_mul _
    have h2 := (h1.inv (mul_ne_zero hk1 (pow_ne_zero _ hne))).neg
    convert h2 using 1 <;> try with_reducible_and_instances rfl
    have hk' : (((k - 1 : ℕ) : ℂ)) = (k : ℂ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    rw [hk']
    have e1 : (φ ζ - c) ^ k = (φ ζ - c) ^ (k - 1 - 1) * (φ ζ - c) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have e2 : (φ ζ - c) ^ (k - 1) = (φ ζ - c) ^ (k - 1 - 1) * (φ ζ - c) := by
      rw [← pow_succ]; congr 1; omega
    change ((φ ζ - c) ^ k)⁻¹ * deriv φ ζ = _
    rw [e1, e2]
    field_simp
  · have hcont : ContinuousOn (fun ζ ↦ ((φ ζ - c) ^ k)⁻¹) (rectBdry z w) :=
      ContinuousOn.inv₀ (((hφ.continuousOn.mono (rectBdry_subset.trans hR)).sub
        continuousOn_const).pow k) fun ζ hζ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hc ζ hζ))
    exact continuousOn_pull (F := fun ξ ↦ ((ξ - c) ^ k)⁻¹) hU hφ hR hcont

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
theorem rootProd_cons (c : ℂ) (s : Multiset ℂ) : rootProd (c ::ₘ s) = (X - C c) * rootProd s := by
  simp [rootProd]

section Residues

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

theorem continuousOn_inv_rootProd (_hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) {s : Multiset ℂ} (hs : ∀ c ∈ s, IsInsidePt φ z w c) :
    ContinuousOn (fun ζ ↦ ((rootProd s).eval (φ ζ))⁻¹) (rectBdry z w) :=
  ContinuousOn.inv₀ ((rootProd s).continuous.comp_continuousOn
    (hφ.continuousOn.mono (rectBdry_subset.trans hR))) fun ζ hζ ↦
      eval_rootProd_ne_zero fun c hc ↦ (hs c hc).ne_on_bdry ζ hζ

/-- `∮_Γ dξ/Ω(ξ) = 0` when `Ω` has at least two roots, all inside `Γ`. -/
theorem pullIntegral_inv_rootProd__sol (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) :
    ∀ k : ℕ, 2 ≤ k → ∀ s : Multiset ℂ, Multiset.card s = k → (∀ c ∈ s, IsInsidePt φ z w c) →
      pullIntegral φ (fun ξ ↦ ((rootProd s).eval ξ)⁻¹) z w = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk s hcard hs
  obtain ⟨c, hc⟩ : ∃ c, c ∈ s := Multiset.card_pos_iff_exists_mem.mp (by omega)
  obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [Multiset.card_cons] at hcard
  by_cases hall : ∀ c' ∈ s₁, c' = c
  · -- all roots coincide
    have hrep : s₁ = Multiset.replicate (Multiset.card s₁) c :=
      Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have hΩ : rootProd (c ::ₘ s₁) = (Polynomial.X - Polynomial.C c) ^ k := by
      rw [hrep, ← Multiset.replicate_succ, rootProd, Multiset.map_replicate,
        Multiset.prod_replicate, hcard]
    rw [pullIntegral_congr (G := fun ξ ↦ ((ξ - c) ^ k)⁻¹) (fun ζ _ ↦ by simp [hΩ])]
    exact pullIntegral_inv_pow hU hφ hR ((hs c (Multiset.mem_cons_self c s₁)).ne_on_bdry) hk
  · push Not at hall
    obtain ⟨c', hc'₁, hcc'⟩ := hall
    obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem hc'₁
    rw [Multiset.card_cons] at hcard
    have hsc : ∀ d ∈ c ::ₘ s₂, IsInsidePt φ z w d := fun d hd ↦ hs d (by
      rcases Multiset.mem_cons.mp hd with rfl | hd
      · exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hd))
    have hsc' : ∀ d ∈ c' ::ₘ s₂, IsInsidePt φ z w d := fun d hd ↦ hs d
      (Multiset.mem_cons_of_mem hd)
    have hdiff : (c - c') ≠ 0 := sub_ne_zero.mpr hcc'.symm
    have hbdry : ∀ ζ ∈ rectBdry z w, ((rootProd (c ::ₘ c' ::ₘ s₂)).eval (φ ζ))⁻¹ =
        (c - c')⁻¹ * (((rootProd (c ::ₘ s₂)).eval (φ ζ))⁻¹ -
          ((rootProd (c' ::ₘ s₂)).eval (φ ζ))⁻¹) := by
      intro ζ hζ
      have h1 := (hs c (Multiset.mem_cons_self _ _)).ne_on_bdry ζ hζ
      have h2 := (hs c' (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).ne_on_bdry ζ hζ
      have h3 : (rootProd s₂).eval (φ ζ) ≠ 0 := eval_rootProd_ne_zero fun d hd ↦
        (hs d (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hd))).ne_on_bdry ζ hζ
      have h1' : φ ζ - c ≠ 0 := sub_ne_zero.mpr h1
      have h2' : φ ζ - c' ≠ 0 := sub_ne_zero.mpr h2
      simp only [rootProd_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      field_simp
      ring
    rw [pullIntegral_congr (G := fun ξ ↦ (c - c')⁻¹ * (((rootProd (c ::ₘ s₂)).eval ξ)⁻¹ -
        ((rootProd (c' ::ₘ s₂)).eval ξ)⁻¹)) hbdry, pullIntegral_const_mul,
      pullIntegral_sub hU hφ hR (F := fun ξ ↦ ((rootProd (c ::ₘ s₂)).eval ξ)⁻¹)
        (G := fun ξ ↦ ((rootProd (c' ::ₘ s₂)).eval ξ)⁻¹)
        (continuousOn_inv_rootProd hU hφ hR hsc) (continuousOn_inv_rootProd hU hφ hR hsc')]
    by_cases hk2 : k = 2
    · -- two distinct simple roots
      have hs₂ : s₂ = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hs₂
      have e1 : ∀ d : ℂ, rootProd {d} = Polynomial.X - Polynomial.C d := fun d ↦ by simp [rootProd]
      rw [show (c ::ₘ (0 : Multiset ℂ)) = {c} from rfl,
        show (c' ::ₘ (0 : Multiset ℂ)) = {c'} from rfl]
      simp only [e1, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [pullIntegral_inv_sub hU hφ hR (hsc c (Multiset.mem_cons_self _ _)),
        pullIntegral_inv_sub hU hφ hR (hsc' c' (Multiset.mem_cons_self _ _))]
      ring
    · rw [ih (k - 1) (by omega) (by omega) _ (by rw [Multiset.card_cons]; omega) hsc,
        ih (k - 1) (by omega) (by omega) _ (by rw [Multiset.card_cons]; omega) hsc']
      ring

end Residues

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.pullIntegral_inv_rootProd__sol := @SymBoolFunc.pullIntegral_inv_rootProd__sol
