-- Prove2me | solution 1 for FiniteEnergyPlane.exists_lintegral_halfDisk_le_rpow_of_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T12:13:30.895363+00:00
-- url     : https://prove2.me/submissions/7f703e08-6f01-4220-974c-e13091be16dc

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_36.hex_9c.Thm_FiniteEnergyPlane_exists_bilin_tame_isotropic_of_isCompl_map
import Theorems.hex_2d.hex_89.Thm_FiniteEnergyPlane_fderivWithin_one_mem_of_eventually_real
import Theorems.hex_04.hex_bd.Thm_FiniteEnergyPlane_abs_integral_bilin_sub_le_of_bilin_eq_zero
import Theorems.hex_8f.hex_f1.Thm_FiniteEnergyPlane_integral_mul_integral_bilin_halfCircle_eq
import Theorems.hex_b6.hex_9f.Thm_FiniteEnergyPlane_setIntegral_halfAnnulus_eq_integral_circleMap
import Theorems.hex_31.hex_e9.Thm_FiniteEnergyPlane_monotoneOn_div_rpow_of_mul_le
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real Interval

set_option maxHeartbeats 4000000 in
theorem exists_lintegral_halfDisk_le_rpow_of_puncture_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hE : ∫⁻ z in {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∃ K : ℝ, ∀ s : ℝ, 0 < s → s ≤ r →
      ∫⁻ z in {z : ℂ | ‖z‖ < s ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤
        ENNReal.ofReal (K * s ^ (2 * μ)) := by
  obtain ⟨hO, hJs, hJJ⟩ := hJ
  obtain ⟨C, hC⟩ := hG
  set Dp : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} with hDp
  set S : Set ℂ := Dp \ {0} with hSdef
  set U0 : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} with hU0
  have h0 : (0 : ℂ) ∈ Dp := ⟨by simpa using hρ, by simp⟩
  have hU0o : IsOpen U0 :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hU0S : ∀ z ∈ U0, S ∈ 𝓝 z := by
    intro z hz
    refine Filter.mem_of_superset (hU0o.mem_nhds hz) (fun w hw => ⟨⟨hw.1, hw.2.le⟩, ?_⟩)
    rintro rfl; have := hw.2; simp at this
  ------------------------------------------------------------------
  -- the derivative up to the boundary
  ------------------------------------------------------------------
  set Du : ℂ → ℂ →L[ℝ] E := fderivWithin ℝ u S with hDudef
  have hUD : UniqueDiffOn ℝ S := by
    have hDpeq : Dp = ball (0 : ℂ) ρ ∩ {w : ℂ | 0 ≤ Complex.imLm w} := by
      ext z; simp [hDp, mem_ball]
    have hconv : Convex ℝ Dp := by
      rw [hDpeq]
      exact (convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)
    have hint : (interior Dp).Nonempty := by
      refine ⟨((ρ / 2 : ℝ) : ℂ) * Complex.I, ?_⟩
      rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset (hU0o.mem_nhds ?_) (fun w hw => ⟨hw.1, hw.2.le⟩)
      refine ⟨?_, ?_⟩
      · simp [Complex.norm_real, abs_of_pos hρ]; linarith
      · simp; linarith
    have := (uniqueDiffOn_convex hconv hint).inter (isOpen_compl_singleton (x := (0 : ℂ)))
    simpa [hSdef, Set.diff_eq] using this
  have h1inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by norm_cast <;> exact le_top
  have h2inf : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by norm_cast <;> exact le_top
  have hDc : ContinuousOn Du S := hs.continuousOn_fderivWithin hUD h1inf
  have hDuint : ∀ z ∈ U0, Du z = fderiv ℝ u z := fun z hz => fderivWithin_of_mem_nhds (hU0S z hz)
  ------------------------------------------------------------------
  -- a constant taming form with `L` isotropic
  ------------------------------------------------------------------
  set x₀ := u 0 with hx₀
  have hx₀O : x₀ ∈ O := hmaps h0
  have hx₀L : x₀ ∈ L := hbdry 0 (by simpa using hρ) (by simp)
  set J₀ := J x₀ with hJ₀
  have hJ₀J₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E := hJJ x₀ hx₀O
  obtain ⟨σ, hσanti, hσL, c, hcpos, hcT⟩ :=
    exists_bilin_tame_isotropic_of_isCompl_map J₀ hJ₀J₀ L (hL 0 (by simpa using hρ) (by simp))
  set ε₀ : ℝ := 1 / (2 * c * (‖σ‖ + 1)) with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have htame : ∀ A : E →L[ℝ] E, ‖A - J₀‖ ≤ ε₀ → ∀ ξ, ‖ξ‖ ^ 2 ≤ 2 * c * σ ξ (A ξ) := by
    intro A hA ξ
    have hsplit : σ ξ (A ξ) = σ ξ (J₀ ξ) + σ ξ ((A - J₀) ξ) := by
      rw [← map_add]; congr 1; simp
    have herr : |σ ξ ((A - J₀) ξ)| ≤ ‖σ‖ * ε₀ * ‖ξ‖ ^ 2 := by
      have h1 := σ.le_opNorm₂ ξ ((A - J₀) ξ)
      have h3 : ‖(A - J₀) ξ‖ ≤ ε₀ * ‖ξ‖ :=
        ((A - J₀).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ ‖σ‖ * ‖ξ‖ * ‖(A - J₀) ξ‖ := h1
        _ ≤ ‖σ‖ * ‖ξ‖ * (ε₀ * ‖ξ‖) := by gcongr
        _ = ‖σ‖ * ε₀ * ‖ξ‖ ^ 2 := by ring
    have hkey : 2 * c * (‖σ‖ * ε₀) ≤ 1 := by
      rw [hε₀]
      rw [show 2 * c * (‖σ‖ * (1 / (2 * c * (‖σ‖ + 1)))) = ‖σ‖ / (‖σ‖ + 1) by
        field_simp]
      rw [div_le_one (by positivity)]; linarith
    have hT := hcT ξ
    have hab := neg_abs_le (σ ξ ((A - J₀) ξ))
    have hx2 : 0 ≤ ‖ξ‖ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hkey hx2
    nlinarith
  ------------------------------------------------------------------
  -- pointwise bound near `0`
  ------------------------------------------------------------------
  have hJc : ContinuousWithinAt (fun z => J (u z)) Dp 0 :=
    (hJs.continuousOn.continuousAt (hO.mem_nhds hx₀O)).comp_continuousWithinAt (hc 0 h0)
  obtain ⟨δJ, hδJ, hδJ'⟩ := Metric.continuousWithinAt_iff.1 hJc ε₀ hε₀pos
  set r₁ : ℝ := min δJ ρ with hr₁
  have hr₁pos : 0 < r₁ := lt_min hδJ hρ
  have hr₁ρ : r₁ ≤ ρ := min_le_right _ _
  set β : ℝ := ‖J₀‖ + ε₀ with hβ
  set c₂ : ℝ := (1 + β) ^ 2 * (2 * c) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hDI : ∀ z ∈ U0, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) := by
    intro z hz
    have hd := (hhol z hz).2
    unfold JHolomorphic.dbarJ at hd
    have huO : u z ∈ O := hmaps ⟨hz.1, hz.2.le⟩
    have hJz : ∀ ξ, J (u z) (J (u z) ξ) = -ξ := fun ξ => by
      simpa using congrArg (fun T : E →L[ℝ] E => T ξ) (hJJ (u z) huO)
    have := congrArg (J (u z)) hd
    rw [map_add, hJz, map_zero] at this
    exact (sub_eq_zero.1 (by rw [sub_eq_neg_add]; simpa [add_comm] using this)).symm
  have hpt : ∀ z ∈ U0, ‖z‖ < r₁ →
      ‖fderiv ℝ u z‖ ^ 2 ≤ c₂ * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) := by
    intro z hz hzr
    set A := J (u z)
    have hA : ‖A - J₀‖ ≤ ε₀ := by
      have := hδJ' (show z ∈ Dp from ⟨hz.1, hz.2.le⟩) (show dist z 0 < δJ by
        rw [dist_zero_right]; exact lt_of_lt_of_le hzr (min_le_left _ _))
      rw [dist_eq_norm] at this; exact this.le
    have hAn : ‖A‖ ≤ β := by
      calc ‖A‖ = ‖(A - J₀) + J₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖A - J₀‖ + ‖J₀‖ := norm_add_le _ _
        _ ≤ β := by rw [hβ]; linarith
    set X := fderiv ℝ u z 1
    have hY : fderiv ℝ u z Complex.I = A X := hDI z hz
    have hLh : ∀ h : ℂ, fderiv ℝ u z h = h.re • X + h.im • A X := by
      intro h
      have e : h = h.re • (1 : ℂ) + h.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, hY]
    have hDn : ‖fderiv ℝ u z‖ ≤ (1 + β) * ‖X‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
      rw [hLh]
      have hre : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
      have him : |h.im| ≤ ‖h‖ := Complex.abs_im_le_norm h
      have hAX : ‖A X‖ ≤ β * ‖X‖ :=
        (A.le_opNorm X).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
      calc ‖h.re • X + h.im • A X‖ ≤ |h.re| * ‖X‖ + |h.im| * (β * ‖X‖) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left hAX (abs_nonneg _)
        _ ≤ ‖h‖ * ‖X‖ + ‖h‖ * (β * ‖X‖) := by gcongr
        _ = (1 + β) * ‖X‖ * ‖h‖ := by ring
    have ht := htame A hA X
    rw [hY]
    calc ‖fderiv ℝ u z‖ ^ 2 ≤ ((1 + β) * ‖X‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hDn 2
      _ = (1 + β) ^ 2 * ‖X‖ ^ 2 := by ring
      _ ≤ (1 + β) ^ 2 * (2 * c * σ X (A X)) := by gcongr
      _ = c₂ * σ X (A X) := by rw [hc₂]; ring
  ------------------------------------------------------------------
  -- semicircles
  ------------------------------------------------------------------
  have hnormcm : ∀ r θ : ℝ, 0 < r → ‖circleMap 0 r θ‖ = r := fun r θ hr => by
    rw [norm_circleMap_zero, abs_of_pos hr]
  have hcmS : ∀ r θ : ℝ, 0 < r → r < ρ → θ ∈ Icc 0 π → circleMap 0 r θ ∈ S := by
    intro r θ h1 h2 hθ
    refine ⟨⟨by rw [hnormcm r θ h1]; exact h2, ?_⟩, ?_⟩
    · rw [circleMap_zero_im]; exact mul_nonneg h1.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    · intro h; have := congrArg norm (show circleMap 0 r θ = 0 from h)
      rw [hnormcm r θ h1, norm_zero] at this; linarith
  have hcmU : ∀ r θ : ℝ, 0 < r → r < ρ → θ ∈ Ioo 0 π → circleMap 0 r θ ∈ U0 := by
    intro r θ h1 h2 hθ
    refine ⟨by rw [hnormcm r θ h1]; exact h2, ?_⟩
    rw [circleMap_zero_im]; exact mul_pos h1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hcm0 : ∀ r : ℝ, circleMap 0 r 0 = (r : ℂ) := fun r => by simp [circleMap]
  have hcmπ : ∀ r : ℝ, circleMap 0 r π = -(r : ℂ) := fun r => by
    simp [circleMap, Complex.exp_pi_mul_I]
  have hcmc : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap; fun_prop
  have hπ0 : (0 : ℝ) ≤ π := Real.pi_pos.le
  -- clamped parametrization of the semicircles
  set cl : ℝ → ℝ := fun θ => (projIcc 0 π hπ0 θ : ℝ) with hcl
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclm : ∀ θ, cl θ ∈ Icc 0 π := fun θ => (projIcc 0 π hπ0 θ).2
  have hcleq : ∀ θ ∈ Icc 0 π, cl θ = θ := fun θ hθ => by
    simp [hcl, projIcc_of_mem hπ0 hθ]
  have hpar : ∀ g : ℂ → ℝ, ContinuousOn g S →
      ContinuousOn (fun r => ∫ θ in (0 : ℝ)..π, g (circleMap 0 r θ)) (Ioo 0 ρ) := by
    intro g hg
    have heq : EqOn (fun r => ∫ θ in (0 : ℝ)..π, g (circleMap 0 r θ))
        (fun r => ∫ θ in (0 : ℝ)..π, g (circleMap 0 r (cl θ))) (Ioo 0 ρ) := by
      intro r _
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [uIcc_of_le hπ0] at hθ
      simp only [hcleq θ hθ]
    refine ContinuousOn.congr ?_ heq
    rw [continuousOn_iff_continuous_restrict]
    let G : Ioo (0 : ℝ) ρ → ℝ → ℝ := fun r θ => g (circleMap 0 r (cl θ))
    have hGc : Continuous G.uncurry := by
      have : G.uncurry = g ∘ (fun p : Ioo (0 : ℝ) ρ × ℝ => circleMap 0 (p.1 : ℝ) (cl p.2)) := rfl
      rw [this]
      refine hg.comp_continuous (hcmc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (hclc.comp continuous_snd))) (fun p => hcmS _ _ p.1.2.1 p.1.2.2 (hclm _))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc 0 π
  have hcirc : ∀ g : ℂ → ℝ, ContinuousOn g S → ∀ r, 0 < r → r < ρ →
      ContinuousOn (fun θ => g (circleMap 0 r θ)) (Icc 0 π) := fun g hg r h1 h2 =>
    hg.comp (continuous_circleMap 0 r).continuousOn (fun θ hθ => hcmS r θ h1 h2 hθ)
  set nrm : ℂ → ℝ := fun z => ‖Du z‖ ^ 2 with hnrm
  set aF : ℂ → ℝ := fun z => σ (Du z 1) (Du z Complex.I) with haF
  have hnrmc : ContinuousOn nrm S := hDc.norm.pow 2
  have haFc : ContinuousOn aF S :=
    (σ.continuous.comp_continuousOn (hDc.clm_apply continuousOn_const)).clm_apply
      (hDc.clm_apply continuousOn_const)
  set e : ℝ → ℝ := fun r => r * ∫ θ in (0 : ℝ)..π, nrm (circleMap 0 r θ) with he_def
  have he : ContinuousOn e (Ioo 0 ρ) := continuousOn_id.mul (hpar nrm hnrmc)
  have he0 : ∀ r, 0 ≤ r → 0 ≤ e r := fun r hr =>
    mul_nonneg hr (intervalIntegral.integral_nonneg hπ0 (fun θ _ => by positivity))
  ------------------------------------------------------------------
  -- the energy function
  ------------------------------------------------------------------
  set HD : ℝ → Set ℂ := fun s => {z : ℂ | ‖z‖ < s ∧ 0 < z.im} with hHD
  have hHDm : ∀ s, MeasurableSet (HD s) := fun s =>
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt measurable_const Complex.measurable_im)
  set Ehd : ℝ → ℝ≥0∞ := fun s => ∫⁻ z in HD s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) with hEhd
  set Er : ℝ → ℝ := fun s => (Ehd s).toReal with hEr
  have hfin : ∀ s, s ≤ ρ → Ehd s ≠ ⊤ := by
    intro s hs
    refine ne_top_of_le_ne_top hE.ne (lintegral_mono_set ?_)
    intro z hz; exact ⟨lt_of_lt_of_le hz.1 hs, hz.2⟩
  have hdiff : ∀ a b : ℝ, 0 < a → a ≤ b → b < ρ → Er b = Er a + ∫ r in a..b, e r := by
    intro a b ha hab hb
    set A : Set ℂ := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im} with hA
    set Ac : Set ℂ := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im} with hAc
    have hAm : MeasurableSet A :=
      (measurableSet_le measurable_const measurable_norm).inter
        ((measurableSet_lt measurable_norm measurable_const).inter
          (measurableSet_lt measurable_const Complex.measurable_im))
    have hAcS : Ac ⊆ S := by
      intro z hz
      refine ⟨⟨lt_of_le_of_lt hz.2.1 hb, hz.2.2⟩, ?_⟩
      rintro rfl; have := hz.1; simp at this; linarith
    have hAck : IsCompact Ac := by
      refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ ?_
      · exact ((isClosed_le continuous_const continuous_norm).inter
          ((isClosed_le continuous_norm continuous_const).inter
            (isClosed_le continuous_const Complex.continuous_im)))
      · intro z hz; rw [mem_closedBall, dist_zero_right]; exact hz.2.1
    have hcont : ContinuousOn nrm Ac := hnrmc.mono hAcS
    have hint : IntegrableOn nrm A :=
      (hcont.integrableOn_compact hAck).mono_set (fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩)
    have hU : HD b = HD a ∪ A := by
      ext z; simp only [hHD, hA, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : ‖z‖ < a
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨not_lt.1 h, h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨lt_of_lt_of_le h1 hab, h2⟩
        · exact ⟨h2, h3⟩
    have hdisj : Disjoint (HD a) A := by
      rw [Set.disjoint_left]; rintro z ⟨h1, -⟩ ⟨h2, -⟩; linarith
    have hAU : ∀ z ∈ A, z ∈ U0 := fun z hz => ⟨lt_trans hz.2.1 hb, hz.2.2⟩
    have h1 : Ehd b = Ehd a + ∫⁻ z in A, ENNReal.ofReal (nrm z) := by
      show (∫⁻ z in HD b, _) = _
      rw [hU, lintegral_union hAm hdisj]
      congr 1
      refine setLIntegral_congr_fun hAm (fun z hz => ?_)
      simp only [hnrm, hDuint z (hAU z hz)]
    have h2 : ∫⁻ z in A, ENNReal.ofReal (nrm z) = ENNReal.ofReal (∫ z in A, nrm z) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall (fun z => by positivity))).symm
    have hnn : 0 ≤ ∫ z in A, nrm z := setIntegral_nonneg hAm (fun z _ => by positivity)
    have h3 := setIntegral_halfAnnulus_eq_integral_circleMap ha hab hcont
    show (Ehd b).toReal = (Ehd a).toReal + _
    rw [h1, h2, ENNReal.toReal_add (hfin a (by linarith)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hnn, h3]
    simp only [smul_eq_mul, he_def]
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) ρ, HasDerivAt Er (e s) s := by
    intro s hs
    have ha : 0 < s / 2 := by linarith [hs.1]
    have hsub : uIcc (s / 2) s ⊆ Ioo 0 ρ := by
      rw [uIcc_of_le (by linarith [hs.1])]
      exact Icc_subset_Ioo ha hs.2
    have hd := (intervalIntegral.integral_hasDerivAt_right
      ((he.mono hsub).intervalIntegrable)
      (he.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (he.continuousAt (Ioo_mem_nhds hs.1 hs.2))).const_add (Er (s / 2))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show s / 2 < s by linarith [hs.1]) hs.2] with t ht
    exact hdiff (s / 2) t ha ht.1.le ht.2
  ------------------------------------------------------------------
  -- boundary terms
  ------------------------------------------------------------------
  have hLc : IsClosed (L : Set E) := L.closed_of_finiteDimensional
  have hσLL : ∀ ξ ∈ L, ∀ η ∈ L, σ ξ η = 0 := hσL
  have hDuL : ∀ x : ℝ, x ≠ 0 → |x| < ρ → Du (x : ℂ) 1 ∈ L := by
    intro x hx0 hxρ
    have hxS : (x : ℂ) ∈ S :=
      ⟨⟨by simpa [Complex.norm_real] using hxρ, by simp⟩, by simpa using hx0⟩
    refine fderivWithin_one_mem_of_eventually_real L hLc u S x
      ((hs.differentiableOn (by simp)) _ hxS) ?_
    have hopen : IsOpen {t : ℝ | |t| < ρ ∧ t ≠ 0} :=
      (isOpen_lt continuous_abs continuous_const).inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hxρ, hx0⟩] with t ht
    have htn : ‖(t : ℂ)‖ < ρ := by simpa [Complex.norm_real] using ht.1
    exact ⟨⟨⟨htn, by simp⟩, by simpa using ht.2⟩, hbdry _ htn (by simp)⟩
  have huL : ∀ x : ℝ, |x| < ρ → u (x : ℂ) ∈ L := fun x hx =>
    hbdry _ (by simpa [Complex.norm_real] using hx) (by simp)
  set Fb : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..π, σ (u (circleMap 0 r θ) - x₀)
      (Du (circleMap 0 r θ) (circleMap 0 r θ * Complex.I)) with hFb
  have hstokes : ∀ ε s : ℝ, 0 < ε → ε ≤ s → s < r₁ →
      ∫ r in ε..s, e r ≤ c₂ * ((1 / 2) * Fb s - (1 / 2) * Fb ε) := by
    intro ε s hε hεs hsr
    have hsρ : s < ρ := lt_of_lt_of_le hsr hr₁ρ
    have hK := integral_mul_integral_bilin_halfCircle_eq σ hσanti (u := u) (Du := Du) hε hεs
      ((hs.mono (fun z hz => ⟨⟨lt_trans hz.2.1 hsρ, hz.2.2.le⟩, by
        rintro rfl; have := hz.1; simp at this; linarith⟩)).of_le h2inf)
      (fun z h1 h2 h3 => (hDuint z ⟨lt_trans h2 hsρ, h3⟩).symm)
      (hc.mono (fun z hz => ⟨lt_of_le_of_lt hz.2.1 hsρ, hz.2.2⟩))
      (hDc.mono (fun z hz => ⟨⟨lt_of_le_of_lt hz.2.1 hsρ, hz.2.2⟩, by
        rintro rfl; have := hz.1; simp at this; linarith⟩)) x₀
    have haxis : ∀ r ∈ uIcc ε s, (σ (u (-(r : ℂ)) - x₀) (Du (-(r : ℂ)) 1) +
        σ (u (r : ℂ) - x₀) (Du (r : ℂ) 1)) = 0 := by
      intro r hr
      rw [uIcc_of_le hεs] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hε hr.1
      have hrρ : |r| < ρ := by rw [abs_of_pos hr0]; linarith [hr.2]
      have hmρ : |-r| < ρ := by rw [abs_neg]; exact hrρ
      have e1 := hσLL _ (L.sub_mem (by simpa using huL (-r) hmρ) hx₀L) _
        (by simpa using hDuL (-r) (by linarith) hmρ)
      have e2 := hσLL _ (L.sub_mem (huL r hrρ) hx₀L) _ (hDuL r hr0.ne' hrρ)
      rw [e1, e2, add_zero]
    rw [intervalIntegral.integral_congr haxis, intervalIntegral.integral_zero, mul_zero,
      add_zero] at hK
    have hsub : uIcc ε s ⊆ Ioo 0 ρ := by
      rw [uIcc_of_le hεs]; exact Icc_subset_Ioo hε hsρ
    rw [show c₂ * ((1 / 2) * Fb s - (1 / 2) * Fb ε) =
      c₂ * ∫ r in ε..s, r * ∫ θ in (0 : ℝ)..π, aF (circleMap 0 r θ) by rw [hK] ]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hεs ((he.mono hsub).intervalIntegrable)
      (((continuousOn_id.mul (hpar aF haFc)).mono hsub).const_smul c₂ |>.intervalIntegrable)
      (fun ρ' hρ' => ?_)
    have hρ0 : 0 < ρ' := lt_of_lt_of_le hε hρ'.1
    have hρ1 : ρ' < ρ := lt_of_le_of_lt hρ'.2 hsρ
    have hin : ∫ θ in (0 : ℝ)..π, nrm (circleMap 0 ρ' θ) ≤
        ∫ θ in (0 : ℝ)..π, c₂ * aF (circleMap 0 ρ' θ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hπ0
        ((hcirc nrm hnrmc ρ' hρ0 hρ1).intervalIntegrable_of_Icc hπ0)
        (((hcirc aF haFc ρ' hρ0 hρ1).const_smul c₂).intervalIntegrable_of_Icc hπ0) (fun θ hθ => ?_)
      have hzU := hcmU ρ' θ hρ0 hρ1 hθ
      have := hpt _ hzU (by rw [hnormcm ρ' θ hρ0]; exact lt_of_le_of_lt hρ'.2 hsr)
      simp only [hnrm, haF, hDuint _ hzU]
      exact this
    rw [intervalIntegral.integral_const_mul] at hin
    show ρ' * _ ≤ c₂ * (ρ' * _)
    nlinarith [mul_le_mul_of_nonneg_left hin hρ0.le]
  have houter : ∀ s : ℝ, 0 < s → s < ρ → (1 / 2) * Fb s ≤ π * ‖σ‖ * s * e s := by
    intro s hs0 hsρ
    set γ : ℝ → E := fun θ => u (circleMap 0 s θ)
    set γ' : ℝ → E := fun θ => Du (circleMap 0 s θ) (circleMap 0 s θ * Complex.I)
    have hγc : ContinuousOn γ (Icc 0 π) :=
      hc.comp (continuous_circleMap 0 s).continuousOn (fun θ hθ => (hcmS s θ hs0 hsρ hθ).1)
    have hγ : ∀ θ ∈ Ioo (0 : ℝ) π, HasDerivAt γ (γ' θ) θ := by
      intro θ hθ
      have hzU := hcmU s θ hs0 hsρ hθ
      have := ((hhol _ hzU).1.hasFDerivAt).comp_hasDerivAt θ (hasDerivAt_circleMap 0 s θ)
      show HasDerivAt (u ∘ circleMap 0 s) (Du _ _) θ
      rw [hDuint _ hzU]; exact this
    have hγ'c : ContinuousOn γ' (Icc 0 π) :=
      ((hDc.comp (continuous_circleMap 0 s).continuousOn (fun θ hθ => hcmS s θ hs0 hsρ hθ))).clm_apply
        (((continuous_circleMap 0 s).mul continuous_const).continuousOn)
    have hsρ' : |s| < ρ := by rw [abs_of_pos hs0]; exact hsρ
    have hmρ : |-s| < ρ := by rw [abs_neg]; exact hsρ'
    have hend : σ (γ 0 - x₀) (γ π - γ 0) = 0 := by
      simp only [γ, hcm0, hcmπ]
      refine hσLL _ (L.sub_mem (huL s hsρ') hx₀L) _ (L.sub_mem ?_ (huL s hsρ'))
      simpa using huL (-s) hmρ
    have hCb := abs_integral_bilin_sub_le_of_bilin_eq_zero σ hπ0 hγc hγ hγ'c x₀ hend
    have hsq : ∫ θ in (0 : ℝ)..π, ‖γ' θ‖ ^ 2 ≤ s * e s := by
      have : ∫ θ in (0 : ℝ)..π, ‖γ' θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..π, s ^ 2 * nrm (circleMap 0 s θ) := by
        refine intervalIntegral.integral_mono_on hπ0
          ((hγ'c.norm.pow 2).intervalIntegrable_of_Icc hπ0)
          (((hcirc nrm hnrmc s hs0 hsρ).const_smul (s ^ 2)).intervalIntegrable_of_Icc hπ0)
          (fun θ _ => ?_)
        have h1 : ‖γ' θ‖ ≤ ‖Du (circleMap 0 s θ)‖ * s := by
          refine ((Du _).le_opNorm _).trans (le_of_eq ?_)
          rw [norm_mul, Complex.norm_I, mul_one, hnormcm s θ hs0]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        show ‖γ' θ‖ ^ 2 ≤ s ^ 2 * ‖Du (circleMap 0 s θ)‖ ^ 2
        nlinarith
      rw [intervalIntegral.integral_const_mul] at this
      show _ ≤ s * (s * _)
      nlinarith
    have hFb' : Fb s = ∫ θ in (0 : ℝ)..π, σ (γ θ - x₀) (γ' θ) := rfl
    rw [hFb']
    have hab := le_abs_self (∫ θ in (0 : ℝ)..π, σ (γ θ - x₀) (γ' θ))
    have hσ0 : 0 ≤ ‖σ‖ := norm_nonneg σ
    have hes : 0 ≤ s * e s := mul_nonneg hs0.le (he0 s hs0.le)
    have hk := mul_le_mul_of_nonneg_left hsq (mul_nonneg hσ0 Real.pi_pos.le)
    have hX : 0 ≤ ‖σ‖ * π * (s * e s) := by positivity
    rw [sub_zero] at hCb
    calc (1 / 2) * ∫ θ in (0 : ℝ)..π, σ (γ θ - x₀) (γ' θ)
        ≤ (1 / 2) * (‖σ‖ * π * (s * e s)) := by linarith
      _ ≤ π * ‖σ‖ * s * e s := by nlinarith
  have hinner : Tendsto Fb (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    set C' : ℝ := max C 0 + 1
    have hC' : 0 < C' := by positivity
    set κ : ℝ := η / (2 * π * (‖σ‖ + 1) * C') with hκ
    have hκ0 : 0 < κ := by positivity
    obtain ⟨δv, hδv, hδv'⟩ := Metric.continuousWithinAt_iff.1 (hc 0 h0) κ hκ0
    refine ⟨min δv ρ, lt_min hδv hρ, fun ε hε hεd => ?_⟩
    have hε0 : 0 < ε := hε
    rw [dist_zero_right] at hεd ⊢
    rw [Real.norm_eq_abs, abs_of_pos hε0] at hεd
    have hερ : ε < ρ := lt_of_lt_of_le hεd (min_le_right _ _)
    have hεv : ε < δv := lt_of_lt_of_le hεd (min_le_left _ _)
    have hbd : ∀ᵐ θ, θ ∈ Ι (0 : ℝ) π → ‖σ (u (circleMap 0 ε θ) - x₀)
        (Du (circleMap 0 ε θ) (circleMap 0 ε θ * Complex.I))‖ ≤ ‖σ‖ * κ * C' := by
      filter_upwards [Measure.ae_ne volume π] with θ hθπ hθ
      rw [uIoc_of_le hπ0] at hθ
      have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩
      set z := circleMap 0 ε θ
      have hzU := hcmU ε θ hε0 hερ hθ'
      have hz : ‖z‖ = ε := hnormcm ε θ hε0
      have h1 : ‖u z - x₀‖ ≤ κ := by
        have := hδv' (show z ∈ Dp from ⟨hzU.1, hzU.2.le⟩)
          (show dist z 0 < δv by rw [dist_zero_right, hz]; exact hεv)
        rw [dist_eq_norm] at this; exact this.le
      have h2 : ‖Du z (z * Complex.I)‖ ≤ C' := by
        rw [hDuint z hzU]
        refine ((fderiv ℝ u z).le_opNorm _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, mul_comm]
        exact (hC z hzU.1 hzU.2).trans ((le_max_left _ _).trans (by linarith))
      calc _ ≤ ‖σ‖ * ‖u z - x₀‖ * ‖Du z (z * Complex.I)‖ := σ.le_opNorm₂ _ _
        _ ≤ ‖σ‖ * κ * C' := by gcongr
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbd
    have hlt : ‖σ‖ * κ * C' * |π - 0| < η := by
      rw [sub_zero, abs_of_pos Real.pi_pos, hκ]
      rw [show ‖σ‖ * (η / (2 * π * (‖σ‖ + 1) * C')) * C' * π =
        η * (‖σ‖ / (2 * (‖σ‖ + 1))) by field_simp]
      have : ‖σ‖ / (2 * (‖σ‖ + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [norm_nonneg σ]
      nlinarith
    exact lt_of_le_of_lt hI hlt
  have hEr0 : Tendsto Er (𝓝[>] 0) (𝓝 0) := by
    set μB := volume.restrict U0
    have hfinB : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂μB ≠ ⊤ := hE.ne
    have hmeas : Tendsto (μB ∘ fun s : ℝ => ball (0 : ℂ) s) (𝓝[>] 0) (𝓝 0) := by
      have hvol : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ Module.finrank ℝ ℂ) *
          volume (ball (0 : ℂ) 1)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ Module.finrank ℝ ℂ)) (𝓝[>] 0) (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          refine ENNReal.tendsto_ofReal ?_
          have hc0 : Continuous (fun s : ℝ => s ^ Module.finrank ℝ ℂ) := continuous_pow _
          have := hc0.tendsto 0
          rw [Complex.finrank_real_complex] at this ⊢
          simpa using this.mono_left nhdsWithin_le_nhds
        simpa using ENNReal.Tendsto.mul_const this (Or.inr measure_ball_lt_top.ne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvol
        (Eventually.of_forall (fun _ => by simp)) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Function.comp_apply, ← Measure.addHaar_ball_of_pos volume 0 hs]
      exact Measure.restrict_apply_le _ _
    have hT := tendsto_setLIntegral_zero hfinB hmeas
    have hEq : ∀ᶠ s in 𝓝[>] (0 : ℝ), Ehd s =
        ∫⁻ z in ball 0 s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂μB := by
      filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
      rw [Measure.restrict_restrict measurableSet_ball]
      have : ball (0 : ℂ) s ∩ U0 = HD s := by
        ext z; simp only [hU0, hHD, mem_inter_iff, mem_ball, dist_zero_right, mem_setOf_eq]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith [hs.2], h3⟩
      rw [this]
    have hT' : Tendsto Ehd (𝓝[>] 0) (𝓝 0) := (tendsto_congr' hEq).2 hT
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT'
    rw [ENNReal.toReal_zero] at h
    exact h
  ------------------------------------------------------------------
  -- the differential inequality and its integration
  ------------------------------------------------------------------
  set Acst : ℝ := c₂ * (π * ‖σ‖) with hAcst
  have hA0 : 0 ≤ Acst := by positivity
  have hineq0 : ∀ s ∈ Ioo (0 : ℝ) r₁, Er s ≤ Acst * s * e s := by
    intro s hs
    have hsρ : s < ρ := lt_of_lt_of_le hs.2 hr₁ρ
    have hlim : Tendsto (fun ε => Acst * s * e s + (Er ε - c₂ * ((1 / 2) * Fb ε))) (𝓝[>] 0)
        (𝓝 (Acst * s * e s + (0 - c₂ * ((1 / 2) * 0)))) :=
      tendsto_const_nhds.add (hEr0.sub ((tendsto_const_nhds.mul hinner).const_mul c₂))
    simp only [mul_zero, sub_zero, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
    have h1 := hdiff ε s hε.1 hε.2.le hsρ
    have h2 := hstokes ε s hε.1 hε.2.le hs.2
    have h3 := houter s hs.1 hsρ
    have : c₂ * ((1 / 2) * Fb s) ≤ c₂ * (π * ‖σ‖ * s * e s) := mul_le_mul_of_nonneg_left h3 hc₂0
    rw [hAcst]
    nlinarith
  set α : ℝ := 1 / (Acst + 1) with hα
  have hαpos : 0 < α := by positivity
  have hineq : ∀ s ∈ Ioo (0 : ℝ) r₁, α * Er s ≤ s * e s := by
    intro s hs
    have h1 := hineq0 s hs
    have hse : 0 ≤ s * e s := mul_nonneg hs.1.le (he0 s hs.1.le)
    have h2 : Er s ≤ (Acst + 1) * (s * e s) := by nlinarith
    calc α * Er s ≤ α * ((Acst + 1) * (s * e s)) := mul_le_mul_of_nonneg_left h2 hαpos.le
      _ = s * e s := by rw [hα]; field_simp
  have hmono := monotoneOn_div_rpow_of_mul_le
    (fun s hs => hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 hr₁ρ⟩) hineq
  set r : ℝ := r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrr : r < r₁ := by linarith
  refine ⟨α / 2, by positivity, r, hr0, by linarith, Er r / r ^ α, fun s hs hsr => ?_⟩
  have hsr' : s ∈ Ioo (0 : ℝ) r₁ := ⟨hs, lt_of_le_of_lt hsr hrr⟩
  have h1 := hmono hsr' ⟨hr0, hrr⟩ hsr
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have h2 : Er s ≤ Er r / r ^ α * s ^ α := by
    have := (div_le_iff₀ hsα).1 h1
    simpa using this
  rw [show 2 * (α / 2) = α by ring]
  have hfs : Ehd s ≠ ⊤ := hfin s (by linarith [hsr'.2])
  calc ∫⁻ z in {z : ℂ | ‖z‖ < s ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) =
        ENNReal.ofReal (Er s) := (ENNReal.ofReal_toReal hfs).symm
    _ ≤ ENNReal.ofReal (Er r / r ^ α * s ^ α) := ENNReal.ofReal_le_ofReal h2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hE : ∫⁻ z in {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∃ K : ℝ, ∀ s : ℝ, 0 < s → s ≤ r →
      ∫⁻ z in {z : ℂ | ‖z‖ < s ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤
        ENNReal.ofReal (K * s ^ (2 * μ)) :=
  exists_lintegral_halfDisk_le_rpow_of_puncture_aux J O hJ L ρ hρ u hc hs hhol hmaps hbdry hL hE hG
