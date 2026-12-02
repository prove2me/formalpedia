-- Prove2me | solution 1 for DeGiorgi.representation_formula_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:44:33.556875+00:00
-- url     : https://prove2.me/submissions/7e6edb0e-0123-43e2-adf4-35057a71f9c5

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Theorems.hex_0e.hex_21.Thm_DeGiorgi_sphere_radial_integral_ball
import Theorems.hex_8c.hex_9c.Thm_DeGiorgi_norm_sub_le_integral_fderiv_along_segment
import Theorems.hex_11.hex_19.Thm_DeGiorgi_star_shaped_polar_identity
import Theorems.hex_0e.hex_54.Thm_DeGiorgi_riesz_kernel_integrable
section
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 400000 in
omit [NeZero d] in
private lemma indicator_integrable_on_sphere_prod
    {R : ℝ} {F : E → ℝ} (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        (Metric.ball (0 : E) R).indicator F (p.2.1 • (p.1 : E)))
      ((volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  set σ := (volume : Measure E).toSphere
  set ρ := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  set G := (Metric.ball (0 : E) R).indicator F
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  rw [← hmp.integrable_comp_emb hemb]
  have hcomp : ((fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      G (p.2.1 • (p.1 : E))) ∘ homeomorphUnitSphereProd E) = G ∘ Subtype.val := by
    funext ⟨z, hz⟩
    simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    show G (‖z‖ • (‖z‖⁻¹ • z)) = G z
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hz)),
      one_smul]
  rw [hcomp, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  have hG_int : Integrable G volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hF
  exact hG_int.integrableOn
omit [NeZero d] in
private lemma ray_mem_ball_of_mem_ball
    {R : ℝ} {x : E} {ω : Metric.sphere (0 : E) 1} {s t : ℝ}
    (hx : x ∈ Metric.ball (0 : E) R)
    (hs_ball : x + s • (ω : E) ∈ Metric.ball (0 : E) R)
    (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) s) :
    x + t • (ω : E) ∈ Metric.ball (0 : E) R := by
  have hts : t / s ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg ht.1 hs.le
    · have hts' : t ≤ (1 : ℝ) * s := by simpa using ht.2
      exact (div_le_iff₀ hs).2 hts'
  have hconv := (convex_ball (0 : E) R).add_smul_sub_mem hx hs_ball hts
  have hrewrite : x + t • (ω : E) = x + (t / s) • ((x + s • (ω : E)) - x) := by
    calc
      x + t • (ω : E) = x + (((t / s) * s) • (ω : E)) := by
          congr 2
          rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
      _ = x + (t / s) • (s • (ω : E)) := by rw [smul_smul]
      _ = x + (t / s) • ((x + s • (ω : E)) - x) := by congr 2; abel_nf
  rw [hrewrite]
  exact hconv
omit [NeZero d] in
private lemma integrableOn_radial_indicator_fderiv
    {R : ℝ} (_hR : 0 < R) {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : E) (ω : Metric.sphere (0 : E) 1) :
    IntegrableOn
      (fun t : ℝ =>
        (Metric.ball (0 : E) R).indicator (fun y => ‖fderiv ℝ u y‖)
          (x + t • (ω : E)))
      (Set.Ioo (0 : ℝ) (2 * R)) volume := by
  set g : ℝ → ℝ := fun t => ‖fderiv ℝ u (x + t • (ω : E))‖
  set S : Set ℝ := {t : ℝ | ‖x + t • (ω : E)‖ < R}
  have hg_cont : Continuous g := by
    have hfderiv_cont : Continuous (fderiv ℝ u) := by
      have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
      exact h1.continuous_fderiv (by norm_num)
    have hline_cont : Continuous (fun t : ℝ => x + t • (ω : E)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact continuous_norm.comp (hfderiv_cont.comp hline_cont)
  have hg_int_Icc : IntegrableOn g (Set.Icc (0 : ℝ) (2 * R)) volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * R))))
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous fun t : ℝ => ‖x + t • (ω : E)‖ :=
      continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact (measurableSet_Iio).preimage hcont.measurable
  have hind_int_Icc : IntegrableOn (S.indicator g) (Set.Icc (0 : ℝ) (2 * R)) volume :=
    hg_int_Icc.indicator hS_meas
  have hsubset : Set.Ioo (0 : ℝ) (2 * R) ⊆ Set.Icc (0 : ℝ) (2 * R) := by
    intro t ht
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  refine (hind_int_Icc.mono_set hsubset).congr_fun ?_ measurableSet_Ioo
  intro t ht
  by_cases hmem : ‖x + t • (ω : E)‖ < R
  · simp [g, S, hmem, Metric.mem_ball, dist_zero_right]
  · simp [g, S, hmem, Metric.mem_ball, dist_zero_right]
omit [NeZero d] in
private theorem integrable_sphere_radial_integral_ball
    {R : ℝ} (_hR : 0 < R) {F : E → ℝ}
    (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E)) ∂volume)
      ((volume : Measure E).toSphere) := by
  set G : E → ℝ := (Metric.ball (0 : E) R).indicator F
  set σ := (volume : Measure E).toSphere
  set n := Module.finrank ℝ E - 1
  set ρ := Measure.volumeIoiPow n
  have hInteg : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      G (p.2.1 • (p.1 : E))) (σ.prod ρ) :=
    indicator_integrable_on_sphere_prod hF
  have hOuter : Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ r : Set.Ioi (0 : ℝ), G (r.1 • (ω : E)) ∂ρ) σ := by
    simpa [σ, ρ] using hInteg.integral_prod_left
  refine hOuter.congr ?_
  filter_upwards with ω
  simp only [ρ, Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
    (by filter_upwards with ⟨r, hr⟩; exact ENNReal.ofReal_lt_top)]
  have h5b : ∫ r : Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))
      ∂(Measure.comap Subtype.val volume) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ n • G (r • (ω : E)) ∂volume := by
    have : (fun (r : Set.Ioi (0 : ℝ)) =>
        (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))) =
        (fun (r : Set.Ioi (0 : ℝ)) => r.1 ^ n • G (r.1 • (ω : E))) := by
      ext ⟨r, hr⟩
      rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rw [this]
    exact integral_subtype_comap (α := ℝ) measurableSet_Ioi
      (fun r => r ^ n • G (r • (ω : E)))
  rw [h5b]
  have hfin : n = d - 1 := by simp [n]
  rw [show (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E))) =
    ∫ r in Set.Ioi (0 : ℝ),
      (Set.Ioo (0 : ℝ) R).indicator (fun r => r ^ (d - 1 : ℕ) • F (r • (ω : E))) r from by
    rw [setIntegral_indicator measurableSet_Ioo,
      show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  rw [hfin]
  have hr_pos : 0 < r := hr
  have hω_norm : ‖(ω : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  simp only [G, Set.indicator, Metric.mem_ball, dist_zero_right, Set.mem_Ioo, hr_pos, true_and,
    smul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω_norm, mul_one]
  by_cases hlt : r < R
  · simp [hlt]
  · simp [hlt]
private theorem integrable_polar_radial
    {R : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf : IntegrableOn (fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ s in Set.Ioo (0 : ℝ) R, f (s • (ω : E)) ∂volume)
      ((volume : Measure E).toSphere) := by
  have hbase := integrable_sphere_radial_integral_ball
    (d := d) (R := R) hR
    (F := fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) hf
  refine hbase.congr ?_
  filter_upwards with ω
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr_pos : 0 < r := hr.1
  have hω_norm : ‖(ω : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  simp only [smul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω_norm, mul_one]
  have hd_ge : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hrpow_nat : (r : ℝ) ^ (d - 1 : ℕ) * r ^ (1 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd_ge, ← Real.rpow_add hr_pos]
    norm_num
  rw [mul_comm (f (r • (ω : E))) _, ← mul_assoc, hrpow_nat, one_mul]
private theorem integrable_star_shaped_radial
    {R : ℝ} (hR : 0 < R) {x : E} (_hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)) ∂volume)
      ((volume : Measure E).toSphere) := by
  set B := Metric.ball (0 : E) R
  set g : E → ℝ := fun z => B.indicator (fun y => f y) (x + z)
  have hg_int :
      IntegrableOn (fun z => g z * ‖z‖ ^ (1 - (d : ℝ)))
        (Metric.ball (0 : E) (2 * R)) volume := by
    have heq : (fun z => g z * ‖z‖ ^ (1 - (d : ℝ))) =ᵐ[volume.restrict (Metric.ball 0 (2 * R))]
        (fun z => B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ))) (x + z)) := by
      filter_upwards with z
      simp only [g, Set.indicator]
      split_ifs with h
      · congr 1
        congr 1
        show ‖z‖ = ‖(x + z) - x‖
        abel_nf
      · simp
    rw [IntegrableOn, integrable_congr heq]
    apply Integrable.integrableOn
    set F := B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
    have hF_int : Integrable F volume := (integrable_indicator_iff measurableSet_ball).mpr hf
    rw [show (fun z => F (x + z)) = F ∘ (· + x) from by ext z; rw [add_comm]; rfl]
    exact (measurePreserving_add_right volume x).integrable_comp_of_integrable hF_int
  simpa [g, B] using integrable_polar_radial
    (d := d) (R := 2 * R) (hR := by linarith) (f := g) hg_int
private theorem translated_ball_sphere_radial_identity
    {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn f (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) (2 * R),
        s ^ (d - 1 : ℕ) •
          (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)) ∂volume)
      ∂(volume : Measure E).toSphere =
    ∫ y in Metric.ball (0 : E) R, f y ∂volume := by
  set B := Metric.ball (0 : E) R
  set g : E → ℝ := fun z => B.indicator (fun y => f y) (x + z)
  have hg_int : IntegrableOn g (Metric.ball (0 : E) (2 * R)) volume := by
    have hF_int : Integrable (B.indicator f) volume := (integrable_indicator_iff measurableSet_ball).mpr hf
    have hcomp : Integrable (fun z => B.indicator f (x + z)) volume := by
      rw [show (fun z => B.indicator f (x + z)) = (B.indicator f) ∘ (· + x) from by
        ext z
        rw [add_comm]
        rfl]
      exact (measurePreserving_add_right volume x).integrable_comp_of_integrable hF_int
    exact hcomp.integrableOn
  have hrad := sphere_radial_integral_ball (d := d) (R := 2 * R)
    (show (0 : ℝ) < 2 * R by linarith) (F := g) hg_int
  have hRHS : ∫ z in Metric.ball (0 : E) (2 * R), g z ∂volume =
      ∫ y in B, f y ∂volume := by
    have hx_norm : ‖x‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hx
    set h : E → ℝ := B.indicator f
    calc ∫ z in Metric.ball (0 : E) (2 * R), h (x + z) ∂volume
        = ∫ z, h (x + z) ∂volume := by
          rw [← integral_indicator measurableSet_ball]
          apply integral_congr_ae
          filter_upwards with z
          simp only [Set.indicator]
          split_ifs with hz
          · rfl
          · simp only [h, Set.indicator]
            split_ifs with hb
            · exfalso
              apply hz
              simp only [B, Metric.mem_ball, dist_zero_right] at hb ⊢
              calc ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by
                    calc ‖z‖ = ‖(x + z) + (-x)‖ := by abel_nf
                      _ ≤ ‖x + z‖ + ‖-x‖ := norm_add_le _ _
                      _ = ‖x + z‖ + ‖x‖ := by rw [norm_neg]
                _ < R + R := add_lt_add hb hx_norm
                _ = 2 * R := by ring
            · rfl
      _ = ∫ y, h y ∂volume := by
          rw [show (fun z => h (x + z)) = (fun z => h (z + x)) from by ext z; rw [add_comm]]
          exact integral_add_right_eq_self _ x
      _ = ∫ y in B, f y ∂volume := by
          exact integral_indicator measurableSet_ball
  calc ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => f y) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      = ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) • g (s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere := by rfl
    _ = ∫ z in Metric.ball (0 : E) (2 * R), g z ∂volume := hrad.symm
    _ = ∫ y in B, f y ∂volume := hRHS
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : E) (hx : x ∈ Metric.ball (0 : E) R) :
    ‖u x - ⨍ y in Metric.ball (0 : E) R, u y ∂volume‖ ≤
    (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) *
      ∫ y in Metric.ball (0 : E) R,
        ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
  set B := Metric.ball (0 : E) R
  set ubar := ⨍ y in B, u y ∂volume
  have h1 : ‖u x - ubar‖ ≤ ⨍ y in B, ‖u x - u y‖ ∂volume := by
    have hB_ne : volume B ≠ 0 := by
      simp [B]
      exact (measure_ball_pos volume 0 hR).ne'
    have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have hu_int : IntegrableOn u B volume :=
      (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall
    set μ := volume.restrict B
    haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
    haveI : NeZero μ := ⟨by rwa [ne_eq, Measure.restrict_eq_zero]⟩
    have havg_eq : u x - ubar = ⨍ y, (u x - u y) ∂μ := by
      show u x - ⨍ y, u y ∂μ = ⨍ y, (u x - u y) ∂μ
      rw [average_eq, average_eq,
        integral_sub (integrable_const (u x)) hu_int.integrable,
        integral_const, smul_sub]
      have hne : (μ.real Set.univ) ≠ 0 := by
        rw [measureReal_def, Measure.restrict_apply_univ]
        exact ENNReal.toReal_ne_zero.mpr ⟨hB_ne, hB_fin⟩
      rw [inv_smul_smul₀ hne]
    rw [havg_eq]
    show ‖⨍ y, (u x - u y) ∂μ‖ ≤ ⨍ y, ‖u x - u y‖ ∂μ
    simp only [average_eq]
    calc ‖(μ.real Set.univ)⁻¹ • ∫ y, (u x - u y) ∂μ‖
        ≤ ‖(μ.real Set.univ)⁻¹‖ * ‖∫ y, (u x - u y) ∂μ‖ := norm_smul_le _ _
      _ ≤ ‖(μ.real Set.univ)⁻¹‖ * ∫ y, ‖u x - u y‖ ∂μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
      _ = (μ.real Set.univ)⁻¹ • ∫ y, ‖u x - u y‖ ∂μ := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul]
  set C_rep := (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal)
  suffices h2 : ⨍ y in B, ‖u x - u y‖ ∂volume ≤
      C_rep * ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume from
    le_trans h1 h2
  have hB_ne : volume B ≠ 0 := by
    simp [B]; exact (measure_ball_pos volume 0 hR).ne'
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hvol_pos : (0 : ℝ) < (volume B).toReal :=
    ENNReal.toReal_pos hB_ne hB_fin
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hvol1_pos : (0 : ℝ) < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set volB := (volume B).toReal
  have hH_int : IntegrableOn (fun y : E => ‖u x - u y‖) B volume := by
    have hcont : Continuous (fun y : E => ‖u x - u y‖) :=
      continuous_norm.comp (continuous_const.sub hu.continuous)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have hfderiv_cont : Continuous (fderiv ℝ u) := by
    have h1u : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
    exact h1u.continuous_fderiv (by norm_num)
  have hgrad_cont : Continuous (fun y : E => ‖fderiv ℝ u y‖) :=
    continuous_norm.comp hfderiv_cont
  obtain ⟨C0, hC0⟩ :=
    IsCompact.exists_bound_of_continuousOn (isCompact_closedBall (0 : E) R) hgrad_cont.continuousOn
  set M : ℝ := max C0 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ y ∈ B, ‖fderiv ℝ u y‖ ≤ M := by
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : E) R := Metric.ball_subset_closedBall hy
    have hbound := hC0 y hy'
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hbound
    exact hbound.trans (le_max_left _ _)
  have hBsub : B ⊆ Metric.ball x (2 * R) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have hx_dist : dist x 0 < R := Metric.mem_ball.mp hx
    calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
      _ < R + R := by rw [dist_comm] at hx_dist; linarith [Metric.mem_ball.mp hy]
      _ = 2 * R := by ring
  have hk_big : IntegrableOn (fun y : E => ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball x (2 * R)) volume := by
    have hmp := measurePreserving_add_right (volume : Measure E) x
    have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
    have hpre : (· + x) ⁻¹' Metric.ball x (2 * R) = Metric.ball (0 : E) (2 * R) := by
      ext z
      simp [Metric.mem_ball]
    rw [← hmp.integrableOn_comp_preimage hemb, hpre]
    have h2R : (0 : ℝ) < 2 * R := by linarith
    exact (riesz_kernel_integrable (d := d) h2R).congr
      (ae_of_all _ (fun z => by
        show ‖z‖ ^ (1 - (d : ℝ)) = ‖(z + x) - x‖ ^ (1 - (d : ℝ))
        abel_nf))
  have hk : IntegrableOn (fun y : E => ‖y - x‖ ^ (1 - (d : ℝ))) B volume :=
    hk_big.mono_set hBsub
  have hfG : IntegrableOn (fun y : E => ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ))) B volume := by
    rw [IntegrableOn] at hk ⊢
    have hmajor : Integrable (fun y : E => M * ‖y - x‖ ^ (1 - (d : ℝ))) (volume.restrict B) :=
      hk.const_mul M
    apply Integrable.mono' hmajor
    · have hmeas :
          Measurable (fun y : E => ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ))) := by
          measurability
      exact hmeas.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hk_nonneg : 0 ≤ ‖y - x‖ ^ (1 - (d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have hleft_nonneg : 0 ≤ ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) :=
        mul_nonneg (norm_nonneg _) hk_nonneg
      have hright_nonneg : 0 ≤ M * ‖y - x‖ ^ (1 - (d : ℝ)) :=
        mul_nonneg hM_nonneg hk_nonneg
      simpa [Real.norm_of_nonneg hleft_nonneg, Real.norm_of_nonneg hright_nonneg] using
        (mul_le_mul_of_nonneg_right (hM_bound y hy) hk_nonneg)
  have houterG_int := integrable_star_shaped_radial
    (d := d) (R := R) hR (x := x) hx (f := fun y => ‖fderiv ℝ u y‖) hfG
  have hkernel_symm :
      ∫ y in B, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume =
      ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp [norm_sub_rev]
  have hrad_u :
      ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      = ∫ y in B, ‖u x - u y‖ ∂volume := by
    simpa [B] using translated_ball_sphere_radial_identity
      (d := d) (R := R) hR (x := x) hx (f := fun y => ‖u x - u y‖) hH_int
  have hpointwise :
      ∀ ω : Metric.sphere (0 : E) 1,
        ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume
        ≤ ((2 * R) ^ d / ↑d) *
          ∫ s in Set.Ioo (0 : ℝ) (2 * R),
            B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume := by
    intro ω
    set Cω := ∫ s in Set.Ioo (0 : ℝ) (2 * R),
      B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume
    have hCω_nonneg : 0 ≤ Cω := by
      apply integral_nonneg
      intro s
      by_cases hs_ball : x + s • (ω : E) ∈ B <;> simp [B, hs_ball]
    have hpow_int :
        IntegrableOn (fun s : ℝ => Cω * s ^ (d - 1 : ℕ))
          (Set.Ioo (0 : ℝ) (2 * R)) volume := by
      have hcont : Continuous (fun s : ℝ => Cω * s ^ (d - 1 : ℕ)) :=
        continuous_const.mul (continuous_id.pow _)
      have hsubset : Set.Ioo (0 : ℝ) (2 * R) ⊆ Set.Icc (0 : ℝ) (2 * R) := by
        intro s hs
        exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * R)))).mono_set hsubset
    have hnonneg_lhs :
        0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * R))]
          (fun s : ℝ => s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hs_ball : x + s • (ω : E) ∈ B
      · simpa [B, hs_ball, smul_eq_mul] using
          mul_nonneg (pow_nonneg hs.1.le _) (norm_nonneg (u x - u (x + s • (ω : E))))
      · simp [B, hs_ball, smul_eq_mul]
    have hrad_le :
        ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume
        ≤ ∫ s in Set.Ioo (0 : ℝ) (2 * R), Cω * s ^ (d - 1 : ℕ) ∂volume := by
      apply integral_mono_of_nonneg hnonneg_lhs hpow_int.integrable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_pos : 0 < s := hs.1
      by_cases hs_ball : x + s • (ω : E) ∈ B
      · have hω_norm : ‖(ω : E)‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
        have hnorm : ‖x - (x + s • (ω : E))‖ = s := by
          calc
            ‖x - (x + s • (ω : E))‖ = ‖-(s • (ω : E))‖ := by congr 1; abel_nf
            _ = ‖s • (ω : E)‖ := norm_neg _
            _ = s := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hω_norm, mul_one]
        have hdir : s⁻¹ • ((x + s • (ω : E)) - x) = (ω : E) := by
          calc
            s⁻¹ • ((x + s • (ω : E)) - x) = s⁻¹ • (s • (ω : E)) := by congr 2; abel_nf
            _ = (s⁻¹ * s) • (ω : E) := by rw [smul_smul]
            _ = (ω : E) := by rw [inv_mul_cancel₀ hs_pos.ne', one_smul]
        have hseg0 := norm_sub_le_integral_fderiv_along_segment
          (d := d) (u := u) hu x (x + s • (ω : E))
        have hseg :
            ‖u x - u (x + s • (ω : E))‖ ≤
            ∫ t in (0 : ℝ)..s, ‖fderiv ℝ u (x + t • (ω : E))‖ := by
          calc
            ‖u x - u (x + s • (ω : E))‖
                ≤ ∫ t in (0 : ℝ)..‖x - (x + s • (ω : E))‖,
                    ‖fderiv ℝ u (x + t • (‖x - (x + s • (ω : E))‖⁻¹ • ((x + s • (ω : E)) - x)))‖ := hseg0
            _ = ∫ t in (0 : ℝ)..s, ‖fderiv ℝ u (x + t • (ω : E))‖ := by
                  rw [hnorm]
                  congr with t
                  simp [smul_smul, hs_pos.ne']
        have hrad_eq :
            ∫ t in (0 : ℝ)..s, ‖fderiv ℝ u (x + t • (ω : E))‖ =
            ∫ t in (0 : ℝ)..s,
              B.indicator (fun y => ‖fderiv ℝ u y‖) (x + t • (ω : E)) ∂volume := by
          rw [intervalIntegral.integral_of_le hs_pos.le, intervalIntegral.integral_of_le hs_pos.le]
          apply setIntegral_congr_fun measurableSet_Ioc
          intro t ht
          have htIcc : t ∈ Set.Icc (0 : ℝ) s := ⟨le_of_lt ht.1, ht.2⟩
          have hmem := ray_mem_ball_of_mem_ball (d := d) hx hs_ball hs_pos htIcc
          simp [B, hmem]
        have hsubset_s : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) (2 * R) := by
          intro t ht
          exact ⟨ht.1, lt_of_lt_of_le ht.2 hs.2.le⟩
        have hmono :
            ∫ t in (0 : ℝ)..s,
              B.indicator (fun y => ‖fderiv ℝ u y‖) (x + t • (ω : E)) ∂volume
            ≤ Cω := by
          rw [intervalIntegral.integral_of_le hs_pos.le, integral_Ioc_eq_integral_Ioo]
          apply setIntegral_mono_set
            (integrableOn_radial_indicator_fderiv (d := d) hR hu x ω)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            by_cases ht_ball : x + t • (ω : E) ∈ B <;> simp [B, ht_ball]
          · exact hsubset_s.eventuallyLE
        have hk_nonneg : 0 ≤ s ^ (d - 1 : ℕ) := pow_nonneg hs_pos.le _
        have hseg' : ‖u x - u (x + s • (ω : E))‖ ≤ Cω := by
          exact hseg.trans (by rw [hrad_eq]; exact hmono)
        have hmul : ‖u x - u (x + s • (ω : E))‖ * s ^ (d - 1 : ℕ) ≤ Cω * s ^ (d - 1 : ℕ) :=
          mul_le_mul_of_nonneg_right hseg' hk_nonneg
        simpa [B, hs_ball, smul_eq_mul, mul_comm] using hmul
      · have : 0 ≤ Cω * s ^ (d - 1 : ℕ) := mul_nonneg hCω_nonneg (pow_nonneg hs_pos.le _)
        simpa [B, hs_ball, smul_eq_mul] using this
    have hpow_eval :
        ∫ s in Set.Ioo (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) ∂volume =
          (2 * R) ^ d / ↑d := by
      have h2R : (0 : ℝ) < 2 * R := by linarith
      calc
        ∫ s in Set.Ioo (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) ∂volume
            = ∫ s in Set.Ioc (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) ∂volume := by
                rw [integral_Ioc_eq_integral_Ioo]
        _ = ∫ s in (0 : ℝ)..(2 * R), s ^ (d - 1 : ℕ) := by
              rw [← intervalIntegral.integral_of_le h2R.le]
        _ = ((2 * R) ^ d - 0 ^ d) / ↑d := by
              rw [integral_pow (a := (0 : ℝ)) (b := 2 * R) (n := d - 1)]
              simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),
                Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
        _ = (2 * R) ^ d / ↑d := by
              simp [NeZero.ne d]
    calc
      ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume
          ≤ ∫ s in Set.Ioo (0 : ℝ) (2 * R), Cω * s ^ (d - 1 : ℕ) ∂volume := hrad_le
      _ = Cω * ((2 * R) ^ d / ↑d) := by
            rw [integral_const_mul, hpow_eval]
      _ = ((2 * R) ^ d / ↑d) * Cω := by ring
  have houter_nonneg :
      0 ≤ᵐ[(volume : Measure E).toSphere]
        (fun ω : Metric.sphere (0 : E) 1 =>
          ∫ s in Set.Ioo (0 : ℝ) (2 * R),
            s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume) := by
    filter_upwards with ω
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_nonneg
    intro s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) (2 * R)
    · by_cases hs_ball : x + s • (ω : E) ∈ B
      · simpa [hs, B, hs_ball, smul_eq_mul] using
          mul_nonneg (pow_nonneg hs.1.le _) (norm_nonneg (u x - u (x + s • (ω : E))))
      · simp [hs, B, hs_ball, smul_eq_mul]
    · simp [hs]
  have houter_le :
      ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      ≤
      ∫ ω in Set.univ,
        (((2 * R) ^ d / ↑d) *
          ∫ s in Set.Ioo (0 : ℝ) (2 * R),
            B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere := by
    simpa [setIntegral_univ] using integral_mono_of_nonneg houter_nonneg
      (houterG_int.const_mul ((2 * R) ^ d / ↑d))
      (ae_of_all _ hpointwise)
  have hrad_g :
      ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      = ∫ y in B, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
    simpa [B] using star_shaped_polar_identity
      (d := d) (R := R) hR (x := x) hx (f := fun y => ‖fderiv ℝ u y‖) hfG
  have hkey_integral : ∫ y in B, ‖u x - u y‖ ∂volume ≤
      ((2 * R) ^ d / ↑d) *
        ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
    calc
      ∫ y in B, ‖u x - u y‖ ∂volume
          = ∫ ω in Set.univ,
              (∫ s in Set.Ioo (0 : ℝ) (2 * R),
                s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume)
              ∂(volume : Measure E).toSphere := by
                symm
                exact hrad_u
      _ ≤ ∫ ω in Set.univ,
            (((2 * R) ^ d / ↑d) *
              ∫ s in Set.Ioo (0 : ℝ) (2 * R),
                B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
            ∂(volume : Measure E).toSphere := houter_le
      _ = ((2 * R) ^ d / ↑d) *
            ∫ ω in Set.univ,
              (∫ s in Set.Ioo (0 : ℝ) (2 * R),
                B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
              ∂(volume : Measure E).toSphere := by
                rw [integral_const_mul]
      _ = ((2 * R) ^ d / ↑d) *
            ∫ y in B, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
                rw [hrad_g]
      _ = ((2 * R) ^ d / ↑d) *
            ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
                rw [hkernel_symm]
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hvolB_eq : volB = (volume (Metric.ball (0 : E) 1)).toReal * R ^ d := by
    simp only [volB, B]
    rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ hR]
    rw [ENNReal.toReal_mul, hfin, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
    ring
  have havg_unfold : ⨍ y in B, ‖u x - u y‖ ∂volume =
      volB⁻¹ * ∫ y in B, ‖u x - u y‖ ∂volume := by
    show _ = (volume B).toReal⁻¹ * _
    rw [average_eq, smul_eq_mul, measureReal_restrict_apply_univ, measureReal_def]
  rw [havg_unfold]
  calc volB⁻¹ * ∫ y in B, ‖u x - u y‖ ∂volume
      ≤ volB⁻¹ * (((2 * R) ^ d / ↑d) *
          ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hvol_pos.le)
        exact hkey_integral
    _ = (volB⁻¹ * ((2 * R) ^ d / ↑d)) *
          ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by ring
    _ = C_rep * ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
        congr 1
        simp only [C_rep, hvolB_eq, mul_pow]
        field_simp
end DeGiorgi
