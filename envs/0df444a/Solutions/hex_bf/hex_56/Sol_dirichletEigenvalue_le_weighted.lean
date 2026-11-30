-- Prove2me | solution 1 for dirichletEigenvalue_le_weighted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:47.236307+00:00
-- url     : https://prove2.me/submissions/97916823-f756-4240-b48a-a0fd35f07cff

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
    dirichletEigenvalue (G '' ball 0 1) j ≤
      minmax (testFunctions (ball 0 1)) (wRayleigh (confWeight G)) j := by
  obtain ⟨g, hΩ, hgd, hgmaps, hgG, hGg⟩ := conf_setup hR0 hG hinj
  have hD1 : ball (0 : ℂ) 1 ⊆ ball 0 R0 := ball_subset_ball hR0.le
  have hG1 := hG.mono hD1
  have hGmaps : MapsTo G (ball 0 1) (G '' ball 0 1) := fun z hz => mem_image_of_mem G hz
  have hΨΦ : ∀ z ∈ G '' ball 0 1, g z ∈ ball (0 : ℂ) 1 ∧ G (g z) = z := fun z hz =>
    ⟨hgmaps hz, hGg z hz⟩
  have hginj : InjOn g (G '' ball 0 1) := fun a ha b hb hab => by
    rw [← hGg a ha, ← hGg b hb, hab]
  have htest := fun {u : ℂ → ℝ} (hu : u ∈ testFunctions (ball (0 : ℂ) 1)) =>
    pullback_test hΩ hgd hG1.continuousOn hGmaps hΨΦ hu
  rw [dirichletEigenvalue_eq_minmax]
  refine minmax_le_of_map (R1 := wRayleigh (confWeight G)) (R2 := rayleigh)
    (pullbackLin (G '' ball 0 1) g) (fun u hu => (htest hu).1)
    (fun u hu h0 => pullback_inj hGmaps (fun w hw => hgG w (hD1 hw)) hu h0) (fun u hu _ => ?_) j
  refine div_le_div_of_le_of_eq
    (dirichletEnergy_pullback_le hΩ hgd hginj hu.1 (htest hu).2) ?_
  unfold massW l2NormSq
  have hsupp : Function.support (fun w => ENNReal.ofReal (confWeight G w) * ‖u w‖ₑ ^ 2) ⊆
      ball 0 1 := by
    intro w hw
    refine hu.2.2 (subset_tsupport _ ?_)
    intro h; apply hw; simp [h]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  have e : (fun z => ‖pullbackLin (G '' ball 0 1) g u z‖ₑ ^ 2) =
      (G '' ball 0 1).indicator fun z => ‖u (g z)‖ₑ ^ 2 := by
    funext z
    by_cases hz : z ∈ G '' ball 0 1
    · simp [pullbackLin_apply, indicator_of_mem hz]
    · simp [pullbackLin_apply, indicator_of_notMem hz]
  rw [e, lintegral_indicator hΩ.measurableSet, lintegral_image_holomorphic isOpen_ball hG1
    (hinj.mono hD1)]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp [confWeight, hgG z (hD1 hz)]
