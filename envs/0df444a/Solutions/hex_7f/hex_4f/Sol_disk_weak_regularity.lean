-- Prove2me | solution 1 for disk_weak_regularity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:34.225159+00:00
-- url     : https://prove2.me/submissions/d9395501-e23d-46fa-9713-23c981682d3b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_7f.hex_e7.Thm_greenPot_eq_zero_of_norm_eq_one
public import Theorems.hex_ae.hex_ca.Thm_greenPot_contDiff
public import Theorems.hex_6f.hex_30.Thm_greenPot_laplacian
public import Theorems.hex_dd.hex_34.Thm_greenPot_eq_integral
public import Theorems.hex_b4.hex_a7.Thm_disk_weak_test

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
theorem _root_.solution {ρw : ℂ → ℝ} (hρ : ContDiffOn ℝ 1 ρw (ball 0 1)) {Mρ : ℝ}
    (hρb : ∀ z ∈ ball (0 : ℂ) 1, |ρw z| ≤ Mρ) {k : ℝ} {v : ℂ → ℝ}
    (hv : MemLp v 2 (volume.restrict (ball 0 1))) (hw : DiskWeak ρw k v) :
    ∃ Φ : ℂ → ℝ, ContDiff ℝ 1 Φ ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ContDiffAt ℝ 2 Φ z ∧ Laplacian.laplacian Φ z + k ^ 2 * ρw z * Φ z = 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, Φ z = 0) ∧ v =ᵐ[volume.restrict (ball 0 1)] Φ := by
  set D := ball (0 : ℂ) 1
  set μD := volume.restrict D
  have hρm : AEStronglyMeasurable ρw μD := hρ.continuousOn.aestronglyMeasurable measurableSet_ball
  have hg : MemLp (fun z => k ^ 2 * ρw z * v z) 2 μD := by
    refine MemLp.of_le (hv.const_mul (k ^ 2 * |Mρ|))
      ((aestronglyMeasurable_const.mul hρm).mul hv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, sq_abs]
    have h1 := (hρb z hz).trans (le_abs_self Mρ)
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  set f := D.indicator (hg.aestronglyMeasurable.mk _)
  have hfm : StronglyMeasurable f := hg.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_ball
  have hfe : f =ᵐ[μD] fun z => k ^ 2 * ρw z * v z := by
    filter_upwards [hg.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_ball] with z hz hzD
    simp only [f, indicator_of_mem hzD]; exact hz.symm
  have hf : MemLp f 2 μD := hg.ae_eq hfe.symm
  set Φ₀ := greenPotD f
  set C := √greenL2Const * √(∫ η in D, f η ^ 2)
  have hC0 : 0 ≤ C := by positivity
  have hΦ₀b : ∀ z ∈ D, |Φ₀ z| ≤ C := fun z hz =>
    abs_greenPotD_le hf (mem_ball_zero_iff.1 hz).le
  have hΦ₀m : StronglyMeasurable Φ₀ := stronglyMeasurable_greenPotD hfm
  have hvi : Integrable v μD := hv.integrable (by norm_num)
  have hΦ₀i : Integrable Φ₀ μD := Integrable.of_bound hΦ₀m.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with z hz; simpa using hΦ₀b z hz)
  have hae := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume) (f := fun z => v z - Φ₀ z) (IntegrableOn.locallyIntegrableOn (s := D) (hvi.sub hΦ₀i))
    (fun g hgs hgc hgt => by
      obtain ⟨Mg, hMg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
      have hgm := hgs.continuous.aestronglyMeasurable (μ := μD)
      have hb1 : Integrable (fun z => v z * g z) μD :=
        hvi.mul_bdd hgm (Eventually.of_forall fun z => hMg z)
      have hb2 : Integrable (fun z => g z * Φ₀ z) μD :=
        hΦ₀i.bdd_mul hgm (Eventually.of_forall fun z => hMg z)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hgt h))])]
      have e : ∀ z, g z • (v z - Φ₀ z) = v z * g z - g z * Φ₀ z := fun z => by
        simp only [smul_eq_mul]; ring
      simp_rw [e]
      rw [integral_sub hb1 hb2, disk_weak_test hv hw hf hfm hfe hgs hgc hgt, sub_self])
  have hve : v =ᵐ[μD] Φ₀ := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).2 hae] with z hz
    exact sub_eq_zero.1 hz
  set F₁ := D.indicator (fun z => k ^ 2 * ρw z * Φ₀ z)
  have hF₁e : F₁ =ᵐ[volume] f := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hve,
      (ae_restrict_iff' measurableSet_ball).1 hfe] with z h1 h2
    by_cases hz : z ∈ D
    · have h2' := h2 hz
      simp only [F₁, f, indicator_of_mem hz] at h2' ⊢
      rw [h2', h1 hz]
    · simp [F₁, f, indicator_of_notMem hz]
  have hb : BddSupp F₁ (k ^ 2 * |Mρ| * C) 1 := by
    refine ⟨hfm.aestronglyMeasurable.congr hF₁e.symm, fun x => ?_, fun x hx => ?_⟩
    · by_cases hx : x ∈ D
      · simp only [F₁, indicator_of_mem hx, abs_mul, abs_pow, sq_abs]
        have h1 := (hρb x hx).trans (le_abs_self Mρ)
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
        exact mul_le_mul h3 (hΦ₀b x hx) (abs_nonneg _) (by positivity)
      · simp only [F₁, indicator_of_notMem hx, abs_zero]; positivity
    · have : x ∉ D := fun h => by have := mem_ball_zero_iff.1 h; linarith
      simp [F₁, indicator_of_notMem this]
  have hΦeq : ∀ w, greenPot F₁ w = Φ₀ w := by
    intro w
    rw [greenPot_eq_integral hb]
    calc ∫ η, diskGreen w η * F₁ η = ∫ η, diskGreen w η * f η :=
          integral_congr_ae (by filter_upwards [hF₁e] with η hη; rw [hη])
      _ = Φ₀ w := by
          unfold Φ₀ greenPotD
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro η hη
          have : f η = 0 := indicator_of_notMem hη _
          rw [this, mul_zero]
  have hΦc : ContDiff ℝ 1 (greenPot F₁) := greenPot_contDiff hb zero_le_one
  have hF₁c : ContDiffOn ℝ 1 F₁ D := by
    refine (((contDiffOn_const (c := k ^ 2)).mul hρ).mul hΦc.contDiffOn).congr fun z hz => ?_
    simp only [F₁, indicator_of_mem hz, hΦeq]
  refine ⟨greenPot F₁, hΦc, fun z hz => ?_, fun z hz => greenPot_eq_zero_of_norm_eq_one hb
    (by simpa using hz), ?_⟩
  · obtain ⟨h1, h2⟩ := greenPot_laplacian hb zero_le_one le_rfl isOpen_ball subset_rfl hF₁c hz
    refine ⟨h1, ?_⟩
    rw [h2]; simp only [F₁, indicator_of_mem hz, hΦeq]; ring
  · filter_upwards [hve] with z hz; rw [hz, hΦeq]
