-- Prove2me | solution 1 for Arxiv1906_02008.kirchhoff_strip_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:49:22.612757+00:00
-- url     : https://prove2.me/submissions/ec1884b3-a26f-4728-b74c-44df62435b3d

import Mathlib
import Definitions.hex_a4.hex_da.Def_Arxiv1906_02008_Basic

open MeasureTheory Set
open scoped RealInnerProductSpace

open Arxiv1906_02008 ProbabilityTheory

lemma e66_fin {n : ℕ} (D : Set (Rn n)) (hD : IsScatteringDomain D) :
    IsFiniteMeasure (volume.restrict D) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact hD.2.1.measure_lt_top

lemma e66_iexp {n : ℕ} (D : Set (Rn n)) (hD : IsScatteringDomain D) (φ : Rn n) :
    integrableExpSet (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D) = univ := by
  haveI := e66_fin D hD
  obtain ⟨R, hR⟩ := hD.2.1.exists_norm_le
  ext t
  simp only [mem_univ, iff_true, integrableExpSet, mem_setOf_eq]
  refine Integrable.of_bound (C := Real.exp (|t| * (R * ‖φ‖))) ?_ ?_
  · exact (by fun_prop : Continuous fun y : Rn n => Real.exp (t * ⟪y, φ⟫)).aestronglyMeasurable
  · refine (ae_restrict_iff' hD.1.measurableSet).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc t * ⟪y, φ⟫ ≤ |t * ⟪y, φ⟫| := le_abs_self _
      _ = |t| * |⟪y, φ⟫| := abs_mul _ _
      _ ≤ |t| * (R * ‖φ‖) := by
        gcongr
        calc |⟪y, φ⟫| ≤ ‖y‖ * ‖φ‖ := abs_real_inner_le_norm _ _
          _ ≤ R * ‖φ‖ := by gcongr; exact hR y hy

lemma e66_an {n : ℕ} (D : Set (Rn n)) (hD : IsScatteringDomain D) (φ : Rn n) :
    AnalyticOnNhd ℂ (complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D)) univ := by
  haveI := e66_fin D hD
  have h := analyticOnNhd_complexMGF (X := fun y : Rn n => ⟪y, φ⟫) (μ := volume.restrict D)
  rw [e66_iexp D hD φ, interior_univ] at h
  simpa using h

theorem solution {n : ℕ} (hn : n = 2 ∨ n = 3)
    (km kp : ℝ) (hkm : 0 < km) (hk : km < kp)
    (xh θ : Rn n) (hxh : ‖xh‖ = 1) (hθ : ‖θ‖ = 1) (hne : xh ≠ θ) (soft : Bool)
    (D₁ D₂ : Set (Rn n)) (h₁ : IsScatteringDomain D₁) (hc₁ : Convex ℝ D₁)
    (h₂ : IsScatteringDomain D₂) (hc₂ : Convex ℝ D₂)
    (hdata : ∀ k ∈ Ioo km kp, kirchhoffU soft D₁ xh θ k = kirchhoffU soft D₂ xh θ k) :
    strip D₁ (phiDir xh θ) = strip D₂ (phiDir xh θ) := by
  set c : Rn n := θ - xh with hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  set φ : Rn n := phiDir xh θ with hφ
  have hin : ∀ y : Rn n, ⟪c, y⟫ = ‖c‖ * ⟪y, φ⟫ := by
    intro y
    rw [hφ, phiDir, inner_smul_right, ← hc, real_inner_comm]
    field_simp
  have hθc : ⟪θ, c⟫ ≠ 0 := by
    have h1 : ‖c‖ ^ 2 = 2 - 2 * ⟪θ, xh⟫ := by
      rw [hc, norm_sub_sq_real, hθ, hxh]; ring
    have h2 : ⟪θ, c⟫ = 1 - ⟪θ, xh⟫ := by
      rw [hc, inner_sub_right, real_inner_self_eq_norm_sq, hθ]; ring
    rw [h2]; nlinarith [pow_pos hcpos 2]
  -- the mgf identity
  have hint : ∀ (D : Set (Rn n)) (k : ℝ),
      ∫ y in D, Complex.exp (Complex.I * (k : ℂ) * (⟪c, y⟫ : ℂ)) =
        complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D)
          (Complex.I * ((k * ‖c‖ : ℝ) : ℂ)) := by
    intro D k
    unfold complexMGF
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [hin y]
    congr 1
    push_cast
    ring
  have heq : ∀ k ∈ Ioo km kp,
      complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D₁)
          (Complex.I * ((k * ‖c‖ : ℝ) : ℂ)) =
      complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D₂)
          (Complex.I * ((k * ‖c‖ : ℝ) : ℂ)) := by
    intro k hk'
    have h := hdata k hk'
    unfold kirchhoffU at h
    have hk0 : (0 : ℝ) < k := hkm.trans hk'.1
    have hne0 : -((k : ℂ) ^ 2 * (⟪θ, θ - xh⟫ : ℂ) * (gammaD soft : ℂ)) ≠ 0 := by
      have : (gammaD soft : ℂ) ≠ 0 := by
        unfold gammaD; split_ifs <;> norm_num
      have h3 : (⟪θ, θ - xh⟫ : ℂ) ≠ 0 := by exact_mod_cast hθc
      have h4 : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      simpa using And.intro (And.intro (pow_ne_zero 2 h4) h3) this
    have h' := mul_left_cancel₀ hne0 h
    rw [← hc] at h'
    rw [← hint, ← hint]
    exact h'
  -- identity theorem
  have hall : complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D₁) =
      complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D₂) := by
    set k₀ : ℝ := (km + kp) / 2 with hk₀
    have hk₀m : k₀ ∈ Ioo km kp := ⟨by rw [hk₀]; linarith, by rw [hk₀]; linarith⟩
    let ψ : ℝ → ℂ := fun t => Complex.I * ((t * ‖c‖ : ℝ) : ℂ)
    have hψc : Continuous ψ := by fun_prop
    have hψi : Function.Injective ψ := by
      intro a b hab
      have : ((a * ‖c‖ : ℝ) : ℂ) = ((b * ‖c‖ : ℝ) : ℂ) := by
        simpa [ψ, Complex.I_ne_zero] using hab
      have := Complex.ofReal_injective this
      exact mul_right_cancel₀ hcpos.ne' this
    have htend : Filter.Tendsto ψ (nhdsWithin k₀ {k₀}ᶜ) (nhdsWithin (ψ k₀) {ψ k₀}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hψc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun h => hx (hψi h)
    have hfreq : ∃ᶠ z in nhdsWithin (ψ k₀) {ψ k₀}ᶜ,
        complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D₁) z =
        complexMGF (fun y : Rn n => ⟪y, φ⟫) (volume.restrict D₂) z := by
      refine htend.frequently ?_
      have : ∀ᶠ t in nhdsWithin k₀ {k₀}ᶜ, t ∈ Ioo km kp :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hk₀m)
      exact (this.mono fun t ht => heq t ht).frequently
    have := (e66_an D₁ h₁ φ).eqOn_of_preconnected_of_frequently_eq (e66_an D₂ h₂ φ)
      isPreconnected_univ (mem_univ (ψ k₀)) hfreq
    exact funext fun z => this (mem_univ z)
  haveI := e66_fin D₁ h₁
  haveI := e66_fin D₂ h₂
  have hmap := Measure.ext_of_complexMGF_eq (by fun_prop) (by fun_prop) hall
  -- lower / upper bounds
  have key : ∀ (t : ℝ),
      ((∀ y ∈ D₁, t ≤ ⟪y, φ⟫) ↔ ∀ y ∈ D₂, t ≤ ⟪y, φ⟫) ∧
      ((∀ y ∈ D₁, ⟪y, φ⟫ ≤ t) ↔ ∀ y ∈ D₂, ⟪y, φ⟫ ≤ t) := by
    intro t
    have gen : ∀ (D : Set (Rn n)), IsScatteringDomain D → ∀ (U : Set ℝ), IsOpen U →
        ((volume.restrict D).map (fun y : Rn n => ⟪y, φ⟫) U = 0 ↔ ∀ y ∈ D, ⟪y, φ⟫ ∉ U) := by
      intro D hD U hU
      have hm : Measurable (fun y : Rn n => ⟪y, φ⟫) := by fun_prop
      rw [Measure.map_apply hm hU.measurableSet, Measure.restrict_apply (hm hU.measurableSet)]
      have hopen : IsOpen ((fun y : Rn n => ⟪y, φ⟫) ⁻¹' U ∩ D) :=
        (hU.preimage (by fun_prop)).inter hD.1
      rw [← nonpos_iff_eq_zero, ← not_lt]
      constructor
      · intro h y hy hyU
        apply h
        exact hopen.measure_pos volume ⟨y, hyU, hy⟩
      · intro h hpos
        obtain ⟨y, hyU, hy⟩ := nonempty_of_measure_ne_zero hpos.ne'
        exact h y hy hyU
    have g1 := fun D hD => gen D hD (Iio t) isOpen_Iio
    have g2 := fun D hD => gen D hD (Ioi t) isOpen_Ioi
    refine ⟨?_, ?_⟩
    · have e := g1 D₁ h₁
      rw [hmap, g1 D₂ h₂] at e
      simpa using e.symm
    · have e := g2 D₁ h₁
      rw [hmap, g2 D₂ h₂] at e
      simpa using e.symm
  have hlow : lowerBounds ((fun z => ⟪z, φ⟫) '' D₁) = lowerBounds ((fun z => ⟪z, φ⟫) '' D₂) := by
    ext t
    simp only [mem_lowerBounds, forall_mem_image]
    exact (key t).1
  have hup : upperBounds ((fun z => ⟪z, φ⟫) '' D₁) = upperBounds ((fun z => ⟪z, φ⟫) '' D₂) := by
    ext t
    simp only [mem_upperBounds, forall_mem_image]
    exact (key t).2
  have hbdd : ∀ D : Set (Rn n), IsScatteringDomain D →
      BddBelow ((fun z => ⟪z, φ⟫) '' D) ∧ BddAbove ((fun z => ⟪z, φ⟫) '' D) := by
    intro D hD
    obtain ⟨R, hR⟩ := hD.2.1.exists_norm_le
    refine ⟨⟨-(R * ‖φ‖), ?_⟩, ⟨R * ‖φ‖, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      have := abs_real_inner_le_norm y φ
      have := mul_le_mul_of_nonneg_right (hR y hy) (norm_nonneg φ)
      linarith [neg_abs_le ⟪y, φ⟫]
    · rintro _ ⟨y, hy, rfl⟩
      have := abs_real_inner_le_norm y φ
      have := mul_le_mul_of_nonneg_right (hR y hy) (norm_nonneg φ)
      linarith [le_abs_self ⟪y, φ⟫]
  have hne1 : ((fun z => ⟪z, φ⟫) '' D₁).Nonempty := h₁.2.2.1.image _
  have hne2 : ((fun z => ⟪z, φ⟫) '' D₂).Nonempty := h₂.2.2.1.image _
  have hinf : sInf ((fun z => ⟪z, φ⟫) '' D₁) = sInf ((fun z => ⟪z, φ⟫) '' D₂) := by
    have h1 : IsGLB ((fun z => ⟪z, φ⟫) '' D₁) (sInf ((fun z => ⟪z, φ⟫) '' D₁)) :=
      isGLB_csInf hne1 (hbdd D₁ h₁).1
    have h2 : IsGLB ((fun z => ⟪z, φ⟫) '' D₂) (sInf ((fun z => ⟪z, φ⟫) '' D₁)) := by
      unfold IsGLB at h1 ⊢; rwa [← hlow]
    exact h2.csInf_eq hne2 |>.symm
  have hsup : sSup ((fun z => ⟪z, φ⟫) '' D₁) = sSup ((fun z => ⟪z, φ⟫) '' D₂) := by
    have h1 : IsLUB ((fun z => ⟪z, φ⟫) '' D₁) (sSup ((fun z => ⟪z, φ⟫) '' D₁)) :=
      isLUB_csSup hne1 (hbdd D₁ h₁).2
    have h2 : IsLUB ((fun z => ⟪z, φ⟫) '' D₂) (sSup ((fun z => ⟪z, φ⟫) '' D₁)) := by
      unfold IsLUB at h1 ⊢; rwa [← hup]
    exact h2.csSup_eq hne2 |>.symm
  unfold strip
  rw [hinf, hsup]
