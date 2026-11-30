-- Prove2me | solution 1 for minmax_weighted_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:31.924364+00:00
-- url     : https://prove2.me/submissions/35e2feff-efd8-4f23-9831-3831d3f244ef

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_44.hex_4a.Thm_dirichletEigenvalue_eq_minmax
public import Theorems.hex_aa.hex_bf.Thm_minmax_le_of_map
public import Theorems.hex_18.hex_d4.Thm_pullbackLin_apply
public import Theorems.hex_18.hex_29.Thm_pullback_test
public import Theorems.hex_72.hex_20.Thm_pullback_inj
public import Theorems.hex_90.hex_55.Thm_conf_setup
public import Theorems.hex_c6.hex_77.Thm_div_le_div_of_le_of_eq
public import Theorems.hex_02.hex_2a.Thm_dirichletEnergy_pullback_le
public import Theorems.hex_92.hex_18.Thm_lintegral_image_holomorphic


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {R0 : ℝ} {G : ℂ → ℂ}
theorem _root_.solution (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) (j : ℕ) :
    minmax (testFunctions (ball 0 1)) (wRayleigh (confWeight G)) j ≤
      dirichletEigenvalue (G '' ball 0 1) j := by
  obtain ⟨g, hΩ, hgd, hgmaps, hgG, hGg⟩ := conf_setup hR0 hG hinj
  have hD1 : ball (0 : ℂ) 1 ⊆ ball 0 R0 := ball_subset_ball hR0.le
  have hG1 := hG.mono hD1
  have hΨΦ : ∀ z ∈ ball (0 : ℂ) 1, G z ∈ G '' ball 0 1 ∧ g (G z) = z := fun z hz =>
    ⟨mem_image_of_mem G hz, hgG z (hD1 hz)⟩
  have htest := fun {u : ℂ → ℝ} (hu : u ∈ testFunctions (G '' ball 0 1)) =>
    pullback_test isOpen_ball hG1 hgd.continuousOn hgmaps hΨΦ hu
  rw [dirichletEigenvalue_eq_minmax]
  refine minmax_le_of_map (R1 := rayleigh) (R2 := wRayleigh (confWeight G))
    (pullbackLin (ball 0 1) G) (fun u hu => (htest hu).1)
    (fun u hu h0 => pullback_inj hgmaps hGg hu h0) (fun u hu _ => ?_) j
  refine div_le_div_of_le_of_eq
    (dirichletEnergy_pullback_le isOpen_ball hG1 (hinj.mono hD1) hu.1 (htest hu).2) ?_
  unfold massW l2NormSq
  have hsupp : Function.support (fun w => ‖u w‖ₑ ^ 2) ⊆ G '' ball 0 1 := by
    intro w hw
    refine hu.2.2 (subset_tsupport _ ?_)
    intro h; apply hw; simp [h]
  rw [← setLIntegral_eq_of_support_subset hsupp, lintegral_image_holomorphic isOpen_ball hG1
    (hinj.mono hD1)]
  have e : (fun z => ENNReal.ofReal (confWeight G z) * ‖pullbackLin (ball 0 1) G u z‖ₑ ^ 2) =
      (ball (0 : ℂ) 1).indicator fun z => ENNReal.ofReal (‖deriv G z‖ ^ 2) * ‖u (G z)‖ₑ ^ 2 := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [pullbackLin_apply, indicator_of_mem hz, confWeight]
    · simp [pullbackLin_apply, indicator_of_notMem hz]
  rw [e, lintegral_indicator measurableSet_ball]
