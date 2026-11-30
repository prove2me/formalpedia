-- Prove2me | solution 1 for disk_weak_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:35.557503+00:00
-- url     : https://prove2.me/submissions/d11f41c0-b2c5-478c-9d77-68a1111a2fe7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_7f.hex_e7.Thm_greenPot_eq_zero_of_norm_eq_one
public import Theorems.hex_ae.hex_ca.Thm_greenPot_contDiff
public import Theorems.hex_6f.hex_30.Thm_greenPot_laplacian
public import Theorems.hex_2e.hex_ed.Thm_greenPot_smooth_of_smooth
public import Theorems.hex_dd.hex_34.Thm_greenPot_eq_integral
public import Theorems.hex_cd.hex_56.Thm_green_duality
public import Theorems.hex_30.hex_46.Thm_exists_bound_ball_of_continuous

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
theorem _root_.solution {ρw : ℂ → ℝ} {k : ℝ} {v f : ℂ → ℝ}
    (hv : MemLp v 2 (volume.restrict (ball 0 1))) (hw : DiskWeak ρw k v)
    (hf : MemLp f 2 (volume.restrict (ball 0 1))) (hfm : StronglyMeasurable f)
    (hfe : f =ᵐ[volume.restrict (ball 0 1)] fun z => k ^ 2 * ρw z * v z)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 1) :
    ∫ z in ball (0 : ℂ) 1, v z * χ z = ∫ z in ball (0 : ℂ) 1, χ z * greenPotD f z := by
  set D := ball (0 : ℂ) 1
  set μD := volume.restrict D
  obtain ⟨ρ₀, hρ₀1, hρ₀s⟩ := exists_lt_subset_ball (isClosed_tsupport χ) hχs
  set ρ₁ := max ρ₀ 0
  have hρ₁0 : 0 ≤ ρ₁ := le_max_right _ _
  have hρ₁1 : ρ₁ < 1 := max_lt hρ₀1 one_pos
  have hsupp : ∀ x, ρ₁ < ‖x‖ → χ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have := mem_ball_zero_iff.1 (hρ₀s hxs)
    linarith [le_max_left ρ₀ 0]
  obtain ⟨Mχ, hMχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hb : BddSupp χ Mχ ρ₁ :=
    ⟨hχ.continuous.aestronglyMeasurable, fun x => by simpa using hMχ x, hsupp⟩
  obtain ⟨R, hR1, hRs⟩ := greenPot_smooth_of_smooth hχ hχc hρ₁0 hρ₁1 hsupp
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR1
  have hweq := hw (ball 0 R) (greenPot χ) isOpen_ball hcl hRs
    (fun z hz => greenPot_eq_zero_of_norm_eq_one hb (by simpa using hz))
  have hlap : ∀ z ∈ D, Laplacian.laplacian (greenPot χ) z = -χ z := fun z hz =>
    (greenPot_laplacian hb hρ₁0 hρ₁1.le isOpen_ball subset_rfl
      (hχ.of_le (by norm_cast)).contDiffOn hz).2
  have hWc : Continuous (greenPot χ) := (greenPot_contDiff hb hρ₁0).continuous
  obtain ⟨MW, hMW⟩ := exists_bound_ball_of_continuous hWc
  have hvi : Integrable v μD := hv.integrable (by norm_num)
  have hfi : Integrable f μD := hf.integrable (by norm_num)
  have hvχ : Integrable (fun z => v z * χ z) μD :=
    hvi.mul_bdd hχ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using hMχ z)
  have hfW : Integrable (fun z => f z * greenPot χ z) μD :=
    hfi.mul_bdd hWc.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with z hz; simpa using hMW z hz)
  have h1 : ∫ z in D, v z * (Laplacian.laplacian (greenPot χ) z + k ^ 2 * ρw z * greenPot χ z) =
      ∫ z in D, (-(v z * χ z) + f z * greenPot χ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hfe, ae_restrict_mem measurableSet_ball] with z hz hzD
    rw [hlap z hzD, hz]; ring
  rw [h1, integral_add (f := fun z => -(v z * χ z)) hvχ.neg hfW, integral_neg] at hweq
  have h2 : ∫ z in D, f z * greenPot χ z = ∫ z in D, χ z * greenPotD f z := by
    rw [← green_duality hf hfm hχ.continuous (fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (hχs h))) (fun x => by simpa using hMχ x)]
    congr 1; funext z; rw [greenPot_eq_integral hb]
  linarith
