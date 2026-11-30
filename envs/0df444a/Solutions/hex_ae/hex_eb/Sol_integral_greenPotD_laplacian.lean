-- Prove2me | solution 1 for integral_greenPotD_laplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:14.753039+00:00
-- url     : https://prove2.me/submissions/3378d704-4f8e-4895-a404-5bad7e71ff52

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e6.hex_cb.Thm_exists_test_approx
public import Theorems.hex_4a.hex_13.Thm_memLp_greenPotD
public import Theorems.hex_bc.hex_91.Thm_memLp_of_continuousOn_closedBall
public import Theorems.hex_ff.hex_53.Thm_greenPotD_sub
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_c2.hex_55.Thm_DiskNice_green_second
public import Theorems.hex_ce.hex_53.Thm_DiskNice_laplacian_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_7e.hex_78.Thm_eq_zero_of_abs_le_mul_all
public import Theorems.hex_b5.hex_df.Thm_greenPot_test


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {f w : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hfm : StronglyMeasurable f) (hw : DiskNice w) :
    ∫ x in ball (0 : ℂ) 1, greenPotD f x * Laplacian.laplacian w x =
      -∫ x in ball (0 : ℂ) 1, f x * w x := by
  have hL2 := memLp_of_continuousOn_closedBall hw.laplacian_continuousOn
  have hw2 := memLp_of_continuousOn_closedBall hw.continuousOn
  set K1 := √greenL2Const * ∫ x in ball (0 : ℂ) 1, |Laplacian.laplacian w x|
  set K2 := √(∫ x in ball (0 : ℂ) 1, w x ^ 2)
  have hK1 : 0 ≤ K1 := mul_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  have hK2 : 0 ≤ K2 := Real.sqrt_nonneg _
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine eq_zero_of_abs_le_mul_all (c := K1 + K2) (add_nonneg hK1 hK2) fun ε hε => ?_
  obtain ⟨q, hq, hfq⟩ := exists_test_approx hf (show 0 < ε ^ 2 by positivity)
  have hqL := test_memLp hq
  have hqm : StronglyMeasurable q := hq.1.continuous.stronglyMeasurable
  set I := ∫ x in ball (0 : ℂ) 1, (f x - q x) ^ 2
  have hI : √I ≤ ε := by
    rw [show ε = √(ε ^ 2) by rw [Real.sqrt_sq hε.le]]; exact Real.sqrt_le_sqrt hfq
  -- the identity for test functions
  obtain ⟨hWn, hWL, hWeq⟩ := greenPot_test hq
  have hq_id : ∫ x in ball (0 : ℂ) 1, greenPotD q x * Laplacian.laplacian w x =
      -∫ x in ball (0 : ℂ) 1, q x * w x := by
    simp_rw [hWeq]
    rw [hWn.green_second hw, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [hWL x hx]; ring
  -- error terms
  have hfqL : MemLp (fun x => f x - q x) 2 (volume.restrict (ball (0 : ℂ) 1)) := hf.sub hqL
  have hfqm : StronglyMeasurable (fun x => f x - q x) := hfm.sub hqm
  have hu := memLp_greenPotD hfqL hfqm
  have e1 : (∫ x in ball (0 : ℂ) 1, greenPotD f x * Laplacian.laplacian w x) -
      ∫ x in ball (0 : ℂ) 1, greenPotD q x * Laplacian.laplacian w x =
      ∫ x in ball (0 : ℂ) 1, greenPotD (fun η => f η - q η) x * Laplacian.laplacian w x := by
    rw [← integral_sub (f := fun x => greenPotD f x * Laplacian.laplacian w x)
      (g := fun x => greenPotD q x * Laplacian.laplacian w x)
      ((memLp_greenPotD hf hfm).integrable_mul hL2)
      ((memLp_greenPotD hqL hqm).integrable_mul hL2)]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [greenPotD_sub hf hqL (mem_ball_zero_iff.1 hx).le]; ring
  have b1 : |∫ x in ball (0 : ℂ) 1, greenPotD (fun η => f η - q η) x *
      Laplacian.laplacian w x| ≤ K1 * √I := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x in ball (0 : ℂ) 1, |greenPotD (fun η => f η - q η) x * Laplacian.laplacian w x|
        ≤ ∫ x in ball (0 : ℂ) 1, (√greenL2Const * √I) * |Laplacian.laplacian w x| := by
          refine setIntegral_mono_on (hu.integrable_mul hL2).abs
            (((hL2.integrable (by norm_num)).abs).const_mul (√greenL2Const * √I))
            measurableSet_ball fun x hx => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_greenPotD_le hfqL (mem_ball_zero_iff.1 hx).le) (abs_nonneg _)
      _ = K1 * √I := by rw [integral_const_mul]; ring
  have b2 : |(∫ x in ball (0 : ℂ) 1, f x * w x) - ∫ x in ball (0 : ℂ) 1, q x * w x| ≤
      √I * K2 := by
    rw [← integral_sub (f := fun x => f x * w x) (g := fun x => q x * w x)
      (hf.integrable_mul hw2) (hqL.integrable_mul hw2)]
    have := abs_integral_mul_le_sqrt hfqL hw2
    simpa [sub_mul] using this
  have key : (∫ x in ball (0 : ℂ) 1, greenPotD f x * Laplacian.laplacian w x) +
      ∫ x in ball (0 : ℂ) 1, f x * w x =
      (∫ x in ball (0 : ℂ) 1, greenPotD (fun η => f η - q η) x * Laplacian.laplacian w x) +
      ((∫ x in ball (0 : ℂ) 1, f x * w x) - ∫ x in ball (0 : ℂ) 1, q x * w x) := by
    rw [← e1, hq_id]; ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ K1 * √I + √I * K2 := add_le_add b1 b2
    _ = (K1 + K2) * √I := by ring
    _ ≤ (K1 + K2) * ε := mul_le_mul_of_nonneg_left hI (add_nonneg hK1 hK2)
