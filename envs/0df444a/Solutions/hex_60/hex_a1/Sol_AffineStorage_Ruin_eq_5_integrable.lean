-- Prove2me | solution 1 for AffineStorage.Ruin.eq_5_integrable
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T02:12:42.462863+00:00
-- url     : https://prove2.me/submissions/81048f55-21a2-4f88-ae60-af72770046df

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

/-! ## 1-D ingredients -/

/-- Translation of a half-line integral: `∫_{y>0} g (c + y) = ∫_{z>c} g z`. -/
lemma integral_Ioi_shift (c : ℝ) (g : ℝ → ℝ) :
    ∫ y in Set.Ioi (0:ℝ), g (c + y) = ∫ z in Set.Ioi c, g z := by
  calc ∫ y in Set.Ioi (0:ℝ), g (c + y)
      = ∫ y, (Set.Ioi (0:ℝ)).indicator (fun y => g (c + y)) y := by
        rw [integral_indicator measurableSet_Ioi]
    _ = ∫ y, (Set.Ioi c).indicator g (y + c) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        have hy : c < y + c ↔ 0 < y := by constructor <;> intro h <;> linarith
        simp only [Set.indicator, Set.mem_Ioi, add_comm c y, hy]
    _ = ∫ y, (Set.Ioi c).indicator g y := integral_add_right_eq_self _ c
    _ = ∫ z in Set.Ioi c, g z := by rw [integral_indicator measurableSet_Ioi]

/-- `∫_0^y exp (k x) dx = (exp (k y) - 1)/k` for `k ≠ 0`. -/
lemma integral_zero_to_exp (k y : ℝ) (hk : k ≠ 0) :
    ∫ x in (0:ℝ)..y, Real.exp (k * x) = (Real.exp (k * y) - 1) / k := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) y, HasDerivAt (fun x => Real.exp (k * x) / k)
      (Real.exp (k * x)) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_mul k).exp.div_const k
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x => Real.exp (k * x)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- `∫_0^z exp (k x) dx = (exp (k z) - 1)/k` for `k ≠ 0<` and `z > 0`. -/
lemma integral_Ioo_zero_exp (k z : ℝ) (hk : k ≠ 0) (hz : 0 < z) :
    ∫ x in Set.Ioo (0:ℝ) z, Real.exp (k * x) = (Real.exp (k * z) - 1) / k := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le]
  exact integral_zero_to_exp k z hk

/-! ## The kernel of the upward-jump term -/

/-- `K x z = ϑ e^{-ϑx} · μ e^{-μ(z-x)} · f z`: the integrand on the triangle `0 < x < z`. -/
noncomputable def eq5K (f : ℝ → ℝ) (ℓ ϑ x z : ℝ) : ℝ :=
  ϑ * Real.exp (-(ϑ * x)) * (ℓ * Real.exp (-(ℓ * (z - x))) * f z)

/-- The same integrand extended by zero outside `{x < z}`; this is the function whose
iterated integrals appear in (5). -/
noncomputable def eq5G (f : ℝ → ℝ) (ℓ ϑ : ℝ) (x z : ℝ) : ℝ :=
  (Set.Ioi x).indicator (fun z => eq5K f ℓ ϑ x z) z

lemma eq5K_eq (f : ℝ → ℝ) (ℓ ϑ x z : ℝ) :
    eq5K f ℓ ϑ x z = ϑ * ℓ * Real.exp (-(ℓ * z)) * Real.exp ((ℓ - ϑ) * x) * f z := by
  have h1 : Real.exp (-(ℓ * (z - x))) = Real.exp (-(ℓ * z)) * Real.exp (ℓ * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp ((ℓ - ϑ) * x) = Real.exp (ℓ * x) * Real.exp (-(ϑ * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold eq5K
  rw [h1, h2]
  ring


section Slice

variable {f : ℝ → ℝ} {ℓ ϑ : ℝ}

/-- `exp (c x)` is integrable on `(0, z)`. -/
lemma integrableOn_exp_Ioo (c z : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Set.Ioo (0:ℝ) z) (volume : Measure ℝ) := by
  rcases le_or_gt (0:ℝ) z with hz | hz
  · have h := (by fun_prop : Continuous fun x : ℝ => Real.exp (c * x)).intervalIntegrable
      (μ := volume) (0:ℝ) z
    rw [intervalIntegrable_iff, Set.uIoc_of_le hz] at h
    exact h.mono_set Set.Ioo_subset_Ioc_self
  · rw [show Set.Ioo (0:ℝ) z = ∅ from by
      ext x; simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      intro h; linarith]
    exact integrableOn_empty

/-- The `x`-slice of the triangle integrand is integrable on `(0, z)`. -/
lemma eq5_slice_integrable (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (z : ℝ) :
    Integrable (fun x => eq5K f ℓ ϑ x z) (volume.restrict (Set.Ioo (0:ℝ) z)) := by
  have hbase : Integrable (fun x : ℝ => Real.exp ((ℓ - ϑ) * x))
      (volume.restrict (Set.Ioo (0:ℝ) z)) := integrableOn_exp_Ioo (ℓ - ϑ) z
  have hscaled := hbase.const_mul (ϑ * ℓ * Real.exp (-(ℓ * z)) * f z)
  refine hscaled.congr (Filter.Eventually.of_forall fun x => ?_)
  show ϑ * ℓ * Real.exp (-(ℓ * z)) * f z * Real.exp ((ℓ - ϑ) * x) = eq5K f ℓ ϑ x z
  rw [eq5K_eq]
  ring

/-- For fixed `z`, the `x`-slice of `G` is integrable w.r.t. `volume.restrict (Ioi 0)`. -/
lemma eq5_slice_G_integrable (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (z : ℝ) :
    Integrable (fun x => eq5G f ℓ ϑ x z) (volume.restrict (Set.Ioi (0:ℝ))) := by
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ)) with hμ₀
  have hmeas : μ₀.restrict (Set.Ioo (0:ℝ) z) = volume.restrict (Set.Ioo (0:ℝ) z) := by
    rw [hμ₀, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
  have hK : IntegrableOn (fun x => eq5K f ℓ ϑ x z) (Set.Ioo (0:ℝ) z) μ₀ := by
    rw [IntegrableOn, hmeas]
    exact eq5_slice_integrable hℓ hϑ z
  have hG : Integrable ((Set.Ioo (0:ℝ) z).indicator (fun x => eq5K f ℓ ϑ x z)) μ₀ :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hK
  refine hG.congr ?_
  show ∀ᵐ x ∂μ₀, (Set.Ioo (0:ℝ) z).indicator (fun x => eq5K f ℓ ϑ x z) x = eq5G f ℓ ϑ x z
  rw [hμ₀, ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hx' : (0:ℝ) < x := hx
  simp only [eq5G, Set.indicator, Set.mem_Ioi, Set.mem_Ioo]
  by_cases h1 : x < z
  · simp [h1, hx']
  · simp [h1, hx', show ¬(0 < x ∧ x < z) from fun h => h1 h.2]

end Slice

section Main

variable {f : ℝ → ℝ} {ℓ ϑ : ℝ}

/-- Shift the inner integral of the upward-jump term. -/
lemma eq5_inner_shift (x : ℝ) :
    ∫ y in Set.Ioi (0:ℝ), ℓ * Real.exp (-(ℓ * y)) * f (x + y)
      = ℓ * Real.exp (ℓ * x) * ∫ z in Set.Ioi x, Real.exp (-(ℓ * z)) * f z := by
  have hpt : ∀ y : ℝ, ℓ * Real.exp (-(ℓ * y)) * f (x + y)
      = (ℓ * Real.exp (ℓ * x)) * (Real.exp (-(ℓ * (x + y))) * f (x + y)) := by
    intro y
    have h : Real.exp (-(ℓ * y)) = Real.exp (ℓ * x) * Real.exp (-(ℓ * (x + y))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h]; ring
  simp only [hpt, integral_const_mul]
  rw [integral_Ioi_shift x (fun z => Real.exp (-(ℓ * z)) * f z)]

/-- Pointwise description of the slice norm. -/
lemma eq5G_norm_apply (x z : ℝ) :
    ‖eq5G f ℓ ϑ x z‖ = if x < z then ‖eq5K f ℓ ϑ x z‖ else 0 := by
  unfold eq5G
  rw [Set.indicator]
  simp only [Set.mem_Ioi]
  by_cases h : x < z <;> simp [h]

/-- Pointwise description of `G`. -/
lemma eq5G_apply_eq (x z : ℝ) :
    eq5G f ℓ ϑ x z = if x < z then eq5K f ℓ ϑ x z else 0 := by
  unfold eq5G
  rw [Set.indicator]
  simp only [Set.mem_Ioi]

/-- `‖K x z‖` on the triangle. -/
lemma eq5K_norm (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (x z : ℝ) :
    ‖eq5K f ℓ ϑ x z‖
      = ϑ * ℓ * Real.exp (-(ℓ * z)) * |f z| * Real.exp ((ℓ - ϑ) * x) := by
  rw [eq5K_eq]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hϑ, abs_of_pos hℓ,
    abs_of_pos (Real.exp_pos (-(ℓ * z))), abs_of_pos (Real.exp_pos ((ℓ - ϑ) * x))]
  ring

/-- The `x`-integral of `‖G x z‖` for `z > 0`. -/
lemma eq5_slice_norm (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hne : ϑ ≠ ℓ) {z : ℝ} (hz : 0 < z) :
    ∫ x, ‖eq5G f ℓ ϑ x z‖ ∂(volume.restrict (Set.Ioi (0:ℝ)))
      = ϑ * ℓ * Real.exp (-(ℓ * z)) * |f z| * ((Real.exp ((ℓ - ϑ) * z) - 1) / (ℓ - ϑ)) := by
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ)) with hμ₀
  have hpt : ∀ x : ℝ, ‖eq5G f ℓ ϑ x z‖ = (Set.Iio z).indicator (fun x => ‖eq5K f ℓ ϑ x z‖) x := by
    intro x
    rw [eq5G_norm_apply, Set.indicator]
    simp only [Set.mem_Iio]
  have hshift : ∫ x in Set.Ioi (0:ℝ), ‖eq5G f ℓ ϑ x z‖
      = ∫ x in Set.Ioo (0:ℝ) z, ‖eq5K f ℓ ϑ x z‖ := by
    rw [show (fun x => ‖eq5G f ℓ ϑ x z‖) = (fun x => (Set.Iio z).indicator (fun x => ‖eq5K f ℓ ϑ x z‖) x)
      from funext hpt]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
  rw [show ∫ x, ‖eq5G f ℓ ϑ x z‖ ∂μ₀ = ∫ x in Set.Ioi (0:ℝ), ‖eq5G f ℓ ϑ x z‖ from by rw [hμ₀]]
  rw [hshift]
  rw [show ∫ x in Set.Ioo (0:ℝ) z, ‖eq5K f ℓ ϑ x z‖
      = ∫ x in Set.Ioo (0:ℝ) z, ϑ * ℓ * Real.exp (-(ℓ * z)) * |f z| * Real.exp ((ℓ - ϑ) * x) from by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => eq5K_norm hℓ hϑ x z]
  rw [integral_const_mul]
  rw [integral_Ioo_zero_exp (ℓ - ϑ) z (sub_ne_zero.mpr (Ne.symm hne)) hz]

/-- `z ↦ ∫ x, ‖G x z‖` is integrable, from the two Laplace integrability hypotheses. -/
lemma eq5_slice_norm_integrable (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hne : ϑ ≠ ℓ)
    (h1 : IntegrableOn (fun z => ϑ * Real.exp (-(ϑ * z)) * f z) (Set.Ioi (0:ℝ)))
    (h2 : IntegrableOn (fun z => ℓ * Real.exp (-(ℓ * z)) * f z) (Set.Ioi (0:ℝ))) :
    Integrable (fun z => ∫ x, ‖eq5G f ℓ ϑ x z‖ ∂(volume.restrict (Set.Ioi (0:ℝ))))
      (volume.restrict (Set.Ioi (0:ℝ))) := by
  have hϑ0 : ϑ ≠ 0 := ne_of_gt hϑ
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  have hu : Integrable (fun z => Real.exp (-(ϑ * z)) * |f z|) (volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := h1.norm
    have h' : Integrable (fun z => ϑ * (Real.exp (-(ϑ * z)) * |f z|)) (volume.restrict (Set.Ioi (0:ℝ))) :=
      h.congr (Filter.Eventually.of_forall fun z => by
        show ‖ϑ * Real.exp (-(ϑ * z)) * f z‖ = ϑ * (Real.exp (-(ϑ * z)) * |f z|)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hϑ, abs_of_pos (Real.exp_pos (-(ϑ * z)))]
        ring)
    have h'' := h'.const_mul (1 / ϑ)
    refine h''.congr (Filter.Eventually.of_forall fun z => ?_)
    show (1 / ϑ) * (ϑ * (Real.exp (-(ϑ * z)) * |f z|)) = Real.exp (-(ϑ * z)) * |f z|
    field_simp
  have hv : Integrable (fun z => Real.exp (-(ℓ * z)) * |f z|) (volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := h2.norm
    have h' : Integrable (fun z => ℓ * (Real.exp (-(ℓ * z)) * |f z|)) (volume.restrict (Set.Ioi (0:ℝ))) :=
      h.congr (Filter.Eventually.of_forall fun z => by
        show ‖ℓ * Real.exp (-(ℓ * z)) * f z‖ = ℓ * (Real.exp (-(ℓ * z)) * |f z|)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hℓ, abs_of_pos (Real.exp_pos (-(ℓ * z)))]
        ring)
    have h'' := h'.const_mul (1 / ℓ)
    refine h''.congr (Filter.Eventually.of_forall fun z => ?_)
    show (1 / ℓ) * (ℓ * (Real.exp (-(ℓ * z)) * |f z|)) = Real.exp (-(ℓ * z)) * |f z|
    field_simp
  have hnice : Integrable (fun z => ϑ * ℓ * Real.exp (-(ℓ * z)) * |f z| *
      ((Real.exp ((ℓ - ϑ) * z) - 1) / (ℓ - ϑ))) (volume.restrict (Set.Ioi (0:ℝ))) := by
    have hsub : Integrable (fun z => Real.exp (-(ϑ * z)) * |f z| - Real.exp (-(ℓ * z)) * |f z|)
        (volume.restrict (Set.Ioi (0:ℝ))) := hu.sub hv
    have hsc := hsub.const_mul (ϑ * ℓ / (ℓ - ϑ))
    refine hsc.congr (Filter.Eventually.of_forall fun z => ?_)
    show (ϑ * ℓ / (ℓ - ϑ)) * (Real.exp (-(ϑ * z)) * |f z| - Real.exp (-(ℓ * z)) * |f z|)
      = ϑ * ℓ * Real.exp (-(ℓ * z)) * |f z| * ((Real.exp ((ℓ - ϑ) * z) - 1) / (ℓ - ϑ))
    have key : Real.exp ((ℓ - ϑ) * z) = Real.exp (-(ϑ * z)) / Real.exp (-(ℓ * z)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hnum : ℓ - ϑ ≠ 0 := sub_ne_zero.mpr hne.symm
    rw [key]
    field_simp
  exact IntegrableOn.congr_fun hnice (fun z hz => (eq5_slice_norm hℓ hϑ hne hz).symm) measurableSet_Ioi

/-- Joint strong measurability of the triangle integrand. -/
lemma eq5G_aestronglyMeasurable (hℓ : 0 < ℓ) (hϑ : 0 < ϑ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0:ℝ)))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => eq5G f ℓ ϑ p.1 p.2)
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
  have hcont : Continuous fun p : ℝ × ℝ =>
      ϑ * Real.exp (-(ϑ * p.1)) * (ℓ * Real.exp (-(ℓ * (p.2 - p.1)))) := by fun_prop
  have hpair : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2)
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) := hf.comp_snd
  have hK : AEStronglyMeasurable (fun p : ℝ × ℝ => eq5K f ℓ ϑ p.1 p.2)
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
    have h := hcont.aestronglyMeasurable.mul hpair
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    show ϑ * Real.exp (-(ϑ * p.1)) * (ℓ * Real.exp (-(ℓ * (p.2 - p.1)))) * f p.2
      = ϑ * Real.exp (-(ϑ * p.1)) * (ℓ * Real.exp (-(ℓ * (p.2 - p.1))) * f p.2)
    ring
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hind : AEStronglyMeasurable ({p : ℝ × ℝ | p.1 < p.2}.indicator
      (fun p : ℝ × ℝ => eq5K f ℓ ϑ p.1 p.2))
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) :=
    hK.indicator hset
  refine hind.congr (Filter.Eventually.of_forall fun p => ?_)
  show ({p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ => eq5K f ℓ ϑ p.1 p.2)) p
    = eq5G f ℓ ϑ p.1 p.2
  rw [eq5G_apply_eq, Set.indicator]
  simp only [Set.mem_setOf_eq]

/-- The inner integral rewritten as a triangle integral: pointwise in `x`. -/
lemma eq5_triangle_pointwise {f : ℝ → ℝ} {ℓ ϑ : ℝ} {x : ℝ} (hx : 0 < x) :
    (∫ y in Set.Ioi (0:ℝ), ℓ * Real.exp (-(ℓ * y)) * f (x + y)) * (ϑ * Real.exp (-(ϑ * x)))
      = ∫ z in Set.Ioi (0:ℝ), eq5G f ℓ ϑ x z := by
  rw [eq5_inner_shift x]
  have hpt : (fun z : ℝ => eq5G f ℓ ϑ x z)
      = (fun z => (Set.Ioi x).indicator (fun z => eq5K f ℓ ϑ x z) z) := by
    funext z; rfl
  rw [hpt, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx.le)]
  have h1' : ∫ z in Set.Ioi x, eq5K f ℓ ϑ x z
      = ϑ * Real.exp (-(ϑ * x)) *
          ∫ z in Set.Ioi x, (ℓ * Real.exp (-(ℓ * (z - x))) * f z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    unfold eq5K
    ring
  have h2' : ∫ z in Set.Ioi x, (ℓ * Real.exp (-(ℓ * (z - x))) * f z)
      = ℓ * Real.exp (ℓ * x) * ∫ z in Set.Ioi x, (Real.exp (-(ℓ * z)) * f z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    rw [show Real.exp (-(ℓ * (z - x))) = Real.exp (-(ℓ * z)) * Real.exp (ℓ * x) from by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [h1', h2']
  ring

/-- The inner integral after the swap: pointwise in `z > 0`. -/
lemma eq5_swapped_pointwise {f : ℝ → ℝ} {ℓ ϑ : ℝ} (hne : ϑ ≠ ℓ) {z : ℝ} (hz : 0 < z) :
    (∫ x in Set.Ioi (0:ℝ), eq5G f ℓ ϑ x z)
      = ϑ * ℓ * Real.exp (-(ℓ * z)) * f z * ((Real.exp ((ℓ - ϑ) * z) - 1) / (ℓ - ϑ)) := by
  have hpt : (fun x : ℝ => eq5G f ℓ ϑ x z)
      = (fun x => (Set.Iio z).indicator (fun x => eq5K f ℓ ϑ x z) x) := by
    funext x
    rw [eq5G_apply_eq, Set.indicator]
    simp only [Set.mem_Iio]
  rw [hpt, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
  rw [show ∫ x in Set.Ioo (0:ℝ) z, eq5K f ℓ ϑ x z
      = ∫ x in Set.Ioo (0:ℝ) z, ϑ * ℓ * Real.exp (-(ℓ * z)) * f z * Real.exp ((ℓ - ϑ) * x) from by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    rw [eq5K_eq]; ring]
  rw [integral_const_mul, integral_Ioo_zero_exp (ℓ - ϑ) z (sub_ne_zero.mpr hne.symm) hz]

/-- **Equation (5)**, in the form used in the paper: for any `f` whose two Laplace-type
integrals converge absolutely, the iterated integral of the upward-jump term equals
`(μ/(μ-ϑ))·φ_ϑ - (ϑ/(μ-ϑ))·φ_μ`. -/
theorem eq5_core {f : ℝ → ℝ} {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hℓϑ : ℓ ≠ ϑ)
    (h1 : IntegrableOn (fun z => ϑ * Real.exp (-(ϑ * z)) * f z) (Set.Ioi (0:ℝ)))
    (h2 : IntegrableOn (fun z => ℓ * Real.exp (-(ℓ * z)) * f z) (Set.Ioi (0:ℝ))) :
    ∫ x in Set.Ioi (0:ℝ),
        (∫ y in Set.Ioi (0:ℝ), ℓ * Real.exp (-(ℓ * y)) * f (x + y)) * (ϑ * Real.exp (-(ϑ * x)))
      = (ℓ / (ℓ - ϑ)) * (∫ x in Set.Ioi (0:ℝ), ϑ * Real.exp (-(ϑ * x)) * f x)
        - (ϑ / (ℓ - ϑ)) * (∫ x in Set.Ioi (0:ℝ), ℓ * Real.exp (-(ℓ * x)) * f x) := by
  have hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0:ℝ))) := by
    have hcm : Continuous fun z : ℝ => (1 / ϑ) * Real.exp (ϑ * z) := by fun_prop
    have hmul := hcm.aestronglyMeasurable.mul h1.aestronglyMeasurable
    refine hmul.congr (Filter.Eventually.of_forall fun z => ?_)
    show (1 / ϑ) * Real.exp (ϑ * z) * (ϑ * Real.exp (-(ϑ * z)) * f z) = f z
    have hϑ0 : ϑ ≠ 0 := ne_of_gt hϑ
    have hexp : Real.exp (ϑ * z) * Real.exp (-(ϑ * z)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp
    rw [hexp, one_mul]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => eq5G f ℓ ϑ p.1 p.2)
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) :=
    eq5G_aestronglyMeasurable hℓ hϑ hf
  have hint : Integrable (fun p : ℝ × ℝ => eq5G f ℓ ϑ p.1 p.2)
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall fun z => eq5_slice_G_integrable hℓ hϑ z, ?_⟩
    exact eq5_slice_norm_integrable hℓ hϑ hℓϑ.symm h1 h2
  have hint' : Integrable (Function.uncurry (fun x z => eq5G f ℓ ϑ x z))
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) := hint
  have hswap := integral_integral_swap hint' 
  rw [show ∫ x in Set.Ioi (0:ℝ),
        (∫ y in Set.Ioi (0:ℝ), ℓ * Real.exp (-(ℓ * y)) * f (x + y)) * (ϑ * Real.exp (-(ϑ * x)))
      = ∫ x, ∫ z, eq5G f ℓ ϑ x z ∂(volume.restrict (Set.Ioi (0:ℝ)))
          ∂(volume.restrict (Set.Ioi (0:ℝ))) from by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => eq5_triangle_pointwise hx]
  rw [hswap]
  -- compute the `z`-integral
  have hstep : ∫ z, ∫ x, eq5G f ℓ ϑ x z ∂(volume.restrict (Set.Ioi (0:ℝ)))
        ∂(volume.restrict (Set.Ioi (0:ℝ)))
      = ∫ z in Set.Ioi (0:ℝ),
          ϑ * ℓ * Real.exp (-(ℓ * z)) * f z * ((Real.exp ((ℓ - ϑ) * z) - 1) / (ℓ - ϑ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => eq5_swapped_pointwise hℓϑ.symm hz
  rw [hstep]
  -- linearity: reduce to the two Laplace integrals
  have hua : IntegrableOn (fun z => f z * Real.exp (-(ϑ * z))) (Set.Ioi (0:ℝ)) := by
    have h' : Integrable (fun z => (1 / ϑ) * (ϑ * Real.exp (-(ϑ * z)) * f z))
        (volume.restrict (Set.Ioi (0:ℝ))) := h1.const_mul (1 / ϑ)
    refine h'.congr (Filter.Eventually.of_forall fun z => ?_)
    show (1 / ϑ) * (ϑ * Real.exp (-(ϑ * z)) * f z) = f z * Real.exp (-(ϑ * z))
    field_simp
  have hub : IntegrableOn (fun z => f z * Real.exp (-(ℓ * z))) (Set.Ioi (0:ℝ)) := by
    have h' : Integrable (fun z => (1 / ℓ) * (ℓ * Real.exp (-(ℓ * z)) * f z))
        (volume.restrict (Set.Ioi (0:ℝ))) := h2.const_mul (1 / ℓ)
    refine h'.congr (Filter.Eventually.of_forall fun z => ?_)
    show (1 / ℓ) * (ℓ * Real.exp (-(ℓ * z)) * f z) = f z * Real.exp (-(ℓ * z))
    field_simp
  have hkey : ∀ z ∈ Set.Ioi (0:ℝ),
      ϑ * ℓ * Real.exp (-(ℓ * z)) * f z * ((Real.exp ((ℓ - ϑ) * z) - 1) / (ℓ - ϑ))
        = (ϑ * ℓ / (ℓ - ϑ)) * (f z * Real.exp (-(ϑ * z)) - f z * Real.exp (-(ℓ * z))) := by
    intro z hz
    have key : Real.exp ((ℓ - ϑ) * z) = Real.exp (-(ϑ * z)) / Real.exp (-(ℓ * z)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hnum : ℓ - ϑ ≠ 0 := sub_ne_zero.mpr hℓϑ
    rw [key]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hkey, integral_const_mul, integral_sub hua hub]
  -- identify the two Laplace integrals
  have hA : ∫ z in Set.Ioi (0:ℝ), f z * Real.exp (-(ϑ * z))
      = (1 / ϑ) * ∫ x in Set.Ioi (0:ℝ), ϑ * Real.exp (-(ϑ * x)) * f x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    have hϑ0 : ϑ ≠ 0 := ne_of_gt hϑ
    field_simp
  have hB : ∫ z in Set.Ioi (0:ℝ), f z * Real.exp (-(ℓ * z))
      = (1 / ℓ) * ∫ x in Set.Ioi (0:ℝ), ℓ * Real.exp (-(ℓ * x)) * f x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
    field_simp
  rw [hA, hB]
  field_simp

end Main

section RhoBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `ϱ` is **nonnegative**, unconditionally: the penalty is an exponential and the
ruin-horizon indicator is nonnegative. -/
theorem rho_nonneg (P : Params) (B : Basis Ω) (x : ℝ) : 0 ≤ rho B P x := by
  unfold rho
  refine integral_nonneg (fun s => ?_)
  refine integral_nonneg (fun ω => ?_)
  rw [Set.indicator_apply]
  split_ifs with h
  · exact (Real.exp_pos _).le
  · exact le_refl 0

/-- `ϱ(x) ≤ 1` as soon as the *ruin indicator* `1{τ_x < T}·payoff` is a.e. at most `1` for
every horizon `T`.  This is the form the model delivers: at the ruin time the exponent
`-ατ + βX_τ - γX_{τ-}` is `≤ 0` (because `X_τ ≤ 0 ≤ X_{τ-}` and `α, β, γ ≥ 0`), and where
`τ_x = ∞` the indicator vanishes anyway. -/
theorem rho_le_one_of_indicator_le_one (P : Params) (B : Basis Ω) (hν : 0 < P.ν)
    [IsProbabilityMeasure B.P] (x : ℝ)
    (hind : ∀ s, ∀ᵐ ω ∂B.P,
      Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ≤ 1) :
    rho B P x ≤ 1 := by
  have hprob : IsProbabilityMeasure (expMeasure P.ν) := isProbabilityMeasure_expMeasure hν
  have hpay0 : ∀ᵐ ω ∂B.P, 0 ≤ B.payoff P x ω :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  unfold rho
  have hinner : ∀ s, (∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s}
      (B.payoff P x) ω ∂B.P) ≤ 1 := by
    intro s
    set g : Ω → ℝ := Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) with hg
    have hg0 : ∀ᵐ ω ∂B.P, 0 ≤ g ω := by
      filter_upwards [hpay0] with ω hω
      rw [hg, Set.indicator_apply]
      split_ifs with h
      · exact hω
      · exact le_refl 0
    have hg1 : ∀ᵐ ω ∂B.P, g ω ≤ 1 := by
      filter_upwards [hind s] with ω hω
      rw [hg]
      exact hω
    by_cases hm : AEStronglyMeasurable g B.P
    · have hint : Integrable g B.P :=
        Integrable.of_bound hm 1 (by
          filter_upwards [hg0, hg1] with ω h0 h1
          rwa [Real.norm_eq_abs, abs_of_nonneg h0])
      calc (∫ ω, g ω ∂B.P) ≤ ∫ ω, (1:ℝ) ∂B.P :=
            integral_mono_ae hint (integrable_const 1) hg1
        _ = 1 := by simp
    · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
      exact zero_le_one
  set I : ℝ → ℝ := fun s =>
    ∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ∂B.P with hI
  have hI0 : ∀ᵐ s ∂(expMeasure P.ν), 0 ≤ I s := Filter.Eventually.of_forall fun s => by
    rw [hI]
    refine integral_nonneg (fun ω => ?_)
    rw [Set.indicator_apply]
    split_ifs with h
    · exact (Real.exp_pos _).le
    · exact le_refl 0
  have hI1 : ∀ᵐ s ∂(expMeasure P.ν), I s ≤ 1 := Filter.Eventually.of_forall hinner
  by_cases hm : AEStronglyMeasurable I (expMeasure P.ν)
  · have hint : Integrable I (expMeasure P.ν) :=
      Integrable.of_bound hm 1 (by
        filter_upwards [hI0, hI1] with s h0 h1
        rwa [Real.norm_eq_abs, abs_of_nonneg h0])
    calc (∫ s, I s ∂(expMeasure P.ν)) ≤ ∫ s, (1:ℝ) ∂(expMeasure P.ν) :=
          integral_mono_ae hint (integrable_const 1) hI1
      _ = 1 := by simp
  · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
    exact zero_le_one

/-- `ϱ(x) ≤ 1` as soon as the penalty itself is a.e. at most `1` (a slightly stronger
hypothesis than `rho_le_one_of_indicator_le_one`). -/
theorem rho_le_one_of_payoff_le_one (P : Params) (B : Basis Ω) (hν : 0 < P.ν)
    [IsProbabilityMeasure B.P] (x : ℝ) (hpay : ∀ᵐ ω ∂B.P, B.payoff P x ω ≤ 1) :
    rho B P x ≤ 1 := by
  refine rho_le_one_of_indicator_le_one P B hν x (fun s => ?_)
  filter_upwards [hpay] with ω hω
  rw [Set.indicator_apply]
  split_ifs with h
  · exact hω
  · exact zero_le_one

end RhoBounds

section Target

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The weight `z ↦ k exp (-(k z))` is integrable on the half-line. -/
lemma integrableOn_const_mul_exp (k : ℝ) (hk : 0 < k) :
    IntegrableOn (fun z : ℝ => k * Real.exp (-(k * z))) (Set.Ioi (0:ℝ)) := by
  have h := integrableOn_exp_mul_Ioi (a := -k) (by linarith) (0:ℝ)
  have h2 : Integrable (fun z : ℝ => k * Real.exp (-(k * z)))
      (volume.restrict (Set.Ioi (0:ℝ))) := by
    simpa only [neg_mul] using h.const_mul k
  exact h2

/-- **Equation (5)** under the (mathematically natural) hypothesis that the two Laplace
integrals of `ϱ` converge absolutely.  This is the exact statement of the target
`AffineStorage.Ruin.eq_5` with those two hypotheses added. -/
theorem eq_5_of_integrable (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑμ : ϑ ≠ P.μ)
    (h1 : IntegrableOn (fun z => ϑ * Real.exp (-(ϑ * z)) * rho B P z) (Set.Ioi (0:ℝ)))
    (h2 : IntegrableOn (fun z => P.μ * Real.exp (-(P.μ * z)) * rho B P z) (Set.Ioi (0:ℝ))) :
    P.lamPlus * (∫ x in Set.Ioi (0:ℝ),
        (∫ y in Set.Ioi (0:ℝ), P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y))
          * (ϑ * Real.exp (-(ϑ * x))))
      = P.lamPlus * (P.μ / (P.μ - ϑ)) * phi B P ϑ
        - P.lamPlus * (ϑ / (P.μ - ϑ)) * phi B P P.μ := by
  have hμ : 0 < P.μ := hS.2.2.2.2.1
  have key := eq5_core (f := fun z => rho B P z) hμ hϑ hϑμ.symm h1 h2
  unfold phi
  rw [key]
  ring

/-- **Equation (5)** from a.e. strong measurability and boundedness of `ϱ` on the positive
half-line: this is the form in which the model's content enters, since `0 ≤ ϱ ≤ 1` holds for
the ruin penalty. -/
theorem eq_5_of_bounded (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑμ : ϑ ≠ P.μ)
    (hmeas : AEStronglyMeasurable (rho B P) (volume.restrict (Set.Ioi (0:ℝ))))
    (hb : ∀ x, 0 < x → |rho B P x| ≤ 1) :
    P.lamPlus * (∫ x in Set.Ioi (0:ℝ),
        (∫ y in Set.Ioi (0:ℝ), P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y))
          * (ϑ * Real.exp (-(ϑ * x))))
      = P.lamPlus * (P.μ / (P.μ - ϑ)) * phi B P ϑ
        - P.lamPlus * (ϑ / (P.μ - ϑ)) * phi B P P.μ := by
  have hμ : 0 < P.μ := hS.2.2.2.2.1
  have hbound : ∀ k : ℝ, 0 < k →
      IntegrableOn (fun z => k * Real.exp (-(k * z)) * rho B P z) (Set.Ioi (0:ℝ)) := by
    intro k hk
    have hw := integrableOn_const_mul_exp k hk
    have hae : AEStronglyMeasurable (fun z => k * Real.exp (-(k * z)) * rho B P z)
        (volume.restrict (Set.Ioi (0:ℝ))) := by
      have hc : AEStronglyMeasurable (fun z : ℝ => k * Real.exp (-(k * z)))
          (volume.restrict (Set.Ioi (0:ℝ))) := (by fun_prop : Continuous _).aestronglyMeasurable
      exact hc.mul hmeas
    refine Integrable.mono' hw hae ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have hz' : (0:ℝ) < z := hz
    have hgexp : (0:ℝ) < Real.exp (-(k * z)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk, abs_of_pos hgexp]
    calc k * Real.exp (-(k * z)) * |rho B P z| ≤ k * Real.exp (-(k * z)) * 1 := by
          exact mul_le_mul_of_nonneg_left (hb z hz') (by positivity)
      _ = k * Real.exp (-(k * z)) := mul_one _
  exact eq_5_of_integrable P hS B hB ϑ hϑ hϑμ (hbound ϑ hϑ) (hbound P.μ hμ)

end Target


/-- `exp (c ·)` is **not** integrable on `(0,∞)` for `c ≥ 0`. -/
lemma not_integrableOn_exp_mul_Ioi (c : ℝ) (hc : 0 ≤ c) :
    ¬ IntegrableOn (fun y : ℝ => Real.exp (c * y)) (Set.Ioi (0:ℝ)) := by
  intro h
  have hlint := h.lintegral_lt_top
  have hge : (∫⁻ y in Set.Ioi (0:ℝ), (1 : ℝ≥0∞)) ≤
      ∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (c * y)) := by
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun y hy => ?_
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from (ENNReal.ofReal_one).symm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.one_le_exp_iff]
    have : 0 ≤ c * y := mul_nonneg hc (le_of_lt hy)
    linarith
  have htop : (∫⁻ y in Set.Ioi (0:ℝ), (1 : ℝ≥0∞)) = ⊤ := by simp
  rw [htop] at hge
  exact absurd hge (not_le.mpr hlint)

/-- `∫_0^∞ exp (c y) = 0` for `c ≥ 0` (the integral of a non-integrable function is `0`). -/
lemma integral_Ioi_exp_mul_of_nonneg (c : ℝ) (hc : 0 ≤ c) :
    ∫ y in Set.Ioi (0:ℝ), Real.exp (c * y) = 0 :=
  integral_undef (not_integrableOn_exp_mul_Ioi c hc)

/-- **The hypothesis of absolute convergence in `eq5_core` cannot be dropped.**

Take `μ = 1`, `ϑ = 3` (so `ϑ ≠ μ`) and `f z = exp (2 z)` (measurable).  The left-hand side of
(5) is `0`, because for every `x` the inner integral `∫_0^∞ e^{-y} e^{2(x+y)} dy` equals
`e^{2x} ∫_0^∞ e^{y} dy = 0` (an integral of a non-integrable function), while the right-hand
side equals `(1/(1-3))·3 - (3/(1-3))·0 = -3/2 ≠ 0`.  So the identity of (5) is not a formal
identity valid for every measurable `f`: the model-specific integrability of `ϱ` is used. -/
theorem eq5_counterexample :
    (∫ x in Set.Ioi (0:ℝ),
        (∫ y in Set.Ioi (0:ℝ), 1 * Real.exp (-(1 * y)) * Real.exp (2 * (x + y)))
          * (3 * Real.exp (-(3 * x)))) = 0 ∧
    (1 / (1 - 3)) * (∫ x in Set.Ioi (0:ℝ), 3 * Real.exp (-(3 * x)) * Real.exp (2 * x))
      - (3 / (1 - 3)) * (∫ x in Set.Ioi (0:ℝ), 1 * Real.exp (-(1 * x)) * Real.exp (2 * x))
      = -(3 / 2) := by
  have hexp : ∀ x y : ℝ,
      1 * Real.exp (-(1 * y)) * Real.exp (2 * (x + y)) = Real.exp (2 * x) * Real.exp (1 * y) := by
    intro x y
    have h : Real.exp (-(1 * y)) * Real.exp (2 * (x + y)) = Real.exp (2 * x) * Real.exp (1 * y) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [one_mul, h]
  have hinner : ∀ x : ℝ,
      (∫ y in Set.Ioi (0:ℝ), 1 * Real.exp (-(1 * y)) * Real.exp (2 * (x + y))) = 0 := by
    intro x
    simp only [hexp, integral_const_mul, integral_Ioi_exp_mul_of_nonneg 1 (by norm_num), mul_zero]
  constructor
  · rw [show (fun x : ℝ => (∫ y in Set.Ioi (0:ℝ), 1 * Real.exp (-(1 * y)) * Real.exp (2 * (x + y)))
        * (3 * Real.exp (-(3 * x)))) = (fun x => (0 : ℝ) * (3 * Real.exp (-(3 * x))))
      from funext fun x => by rw [hinner x]]
    simp
  · have hphi3 : (∫ x in Set.Ioi (0:ℝ), 3 * Real.exp (-(3 * x)) * Real.exp (2 * x)) = 3 := by
      have hpt : ∀ x : ℝ, 3 * Real.exp (-(3 * x)) * Real.exp (2 * x) = Real.exp ((-1) * x) * 3 := by
        intro x
        have h : Real.exp (-(3 * x)) * Real.exp (2 * x) = Real.exp ((-1) * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc 3 * Real.exp (-(3 * x)) * Real.exp (2 * x)
            = 3 * (Real.exp (-(3 * x)) * Real.exp (2 * x)) := by ring
          _ = 3 * Real.exp ((-1) * x) := by rw [h]
          _ = Real.exp ((-1) * x) * 3 := by ring
      simp only [hpt]
      rw [integral_mul_const, integral_exp_mul_Ioi (a := -1) (by norm_num) (0:ℝ)]
      norm_num
    have hphi1 : (∫ x in Set.Ioi (0:ℝ), 1 * Real.exp (-(1 * x)) * Real.exp (2 * x)) = 0 := by
      have hpt : ∀ x : ℝ, 1 * Real.exp (-(1 * x)) * Real.exp (2 * x) = Real.exp (1 * x) := by
        intro x
        have h : Real.exp (-(1 * x)) * Real.exp (2 * x) = Real.exp (1 * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [one_mul, h]
      simp only [hpt]
      exact integral_Ioi_exp_mul_of_nonneg 1 (by norm_num)
    rw [hphi3, hphi1]
    norm_num


/-- **`AffineStorage.Ruin.eq_5`** — Equation (5) of Boxma–Mandjes (2021), reduced to the two
facts about `ϱ` and the ruin penalty that the model supplies:

* `hρmeas`: `ϱ(·)` is a.e. strongly measurable on `(0,∞)`;
* `hind`: for every horizon `T` the ruin indicator `1{τ_z < T}·payoff(z,·)` is a.e. at most
  `1` — which holds because at the ruin time `X_τ ≤ 0 ≤ X_{τ-}` and `α, β, γ ≥ 0`, and where
  `τ_z = ∞` the indicator vanishes.

By `rho_nonneg` and `rho_le_one_of_indicator_le_one` these give `|ϱ(z)| ≤ 1` for `z > 0`,
so the two Laplace integrals converge absolutely and `eq_5_of_bounded` applies. -/
theorem solution (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑμ : ϑ ≠ P.μ)
    (hρmeas : AEStronglyMeasurable (rho B P) (volume.restrict (Set.Ioi (0:ℝ))))
    (hind : ∀ z, 0 < z → ∀ s, ∀ᵐ ω ∂B.P,
      Set.indicator {ω | B.tau P z ω < ENNReal.ofReal s} (B.payoff P z) ω ≤ 1) :
    P.lamPlus * (∫ x in Set.Ioi 0,
        (∫ y in Set.Ioi 0, P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y))
          * (ϑ * Real.exp (-(ϑ * x))))
      = P.lamPlus * (P.μ / (P.μ - ϑ)) * phi B P ϑ
        - P.lamPlus * (ϑ / (P.μ - ϑ)) * phi B P P.μ := by
  have hν : 0 < P.ν := hS.2.2.2.2.2.1
  have hprob : IsProbabilityMeasure B.P := hB.1
  have hb : ∀ x, 0 < x → |rho B P x| ≤ 1 := by
    intro x hx
    have h1 := rho_nonneg P B x
    have h2 := rho_le_one_of_indicator_le_one P B hν x (hind x hx)
    rw [abs_of_nonneg h1]
    exact h2
  exact eq_5_of_bounded P hS B hB ϑ hϑ hϑμ hρmeas hb

/-- The same, with the stronger (and more readable) hypothesis that the penalty itself is a.e.
at most `1`. -/
theorem solution_of_payoff_le_one (P : Params) (hS : P.Standing) {Ω : Type*}
    [MeasurableSpace Ω] (B : Basis Ω) (hB : B.IsValid P) (ϑ : ℝ) (hϑ : 0 < ϑ)
    (hϑμ : ϑ ≠ P.μ)
    (hρmeas : AEStronglyMeasurable (rho B P) (volume.restrict (Set.Ioi (0:ℝ))))
    (hpay : ∀ z, 0 < z → ∀ᵐ ω ∂B.P, B.payoff P z ω ≤ 1) :
    P.lamPlus * (∫ x in Set.Ioi 0,
        (∫ y in Set.Ioi 0, P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y))
          * (ϑ * Real.exp (-(ϑ * x))))
      = P.lamPlus * (P.μ / (P.μ - ϑ)) * phi B P ϑ
        - P.lamPlus * (ϑ / (P.μ - ϑ)) * phi B P P.μ := by
  have hν : 0 < P.ν := hS.2.2.2.2.2.1
  have hprob : IsProbabilityMeasure B.P := hB.1
  have hb : ∀ x, 0 < x → |rho B P x| ≤ 1 := by
    intro x hx
    have h1 := rho_nonneg P B x
    have h2 := rho_le_one_of_payoff_le_one P B hν x (hpay x hx)
    rw [abs_of_nonneg h1]
    exact h2
  exact eq_5_of_bounded P hS B hB ϑ hϑ hϑμ hρmeas hb


end AffineStorage.Ruin

open AffineStorage.Ruin

theorem solution (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑμ : ϑ ≠ P.μ)
    (hρmeas : AEStronglyMeasurable (rho B P) (volume.restrict (Set.Ioi (0:ℝ))))
    (hind : ∀ z, 0 < z → ∀ s, ∀ᵐ ω ∂B.P,
      Set.indicator {ω | B.tau P z ω < ENNReal.ofReal s} (B.payoff P z) ω ≤ 1) :
    P.lamPlus * (∫ x in Set.Ioi 0,
        (∫ y in Set.Ioi 0, P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y))
          * (ϑ * Real.exp (-(ϑ * x))))
      = P.lamPlus * (P.μ / (P.μ - ϑ)) * phi B P ϑ
        - P.lamPlus * (ϑ / (P.μ - ϑ)) * phi B P P.μ := by
  have hν : 0 < P.ν := hS.2.2.2.2.2.1
  haveI : IsProbabilityMeasure B.P := hB.1
  have hb : ∀ x, 0 < x → |rho B P x| ≤ 1 := by
    intro x hx
    have h1 := rho_nonneg P B x
    have h2 := rho_le_one_of_indicator_le_one P B hν x (hind x hx)
    rw [abs_of_nonneg h1]
    exact h2
  exact eq_5_of_bounded P hS B hB ϑ hϑ hϑμ hρmeas hb
