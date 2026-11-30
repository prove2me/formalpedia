-- Prove2me | solution 1 for Auto.phiJProperties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:48.376282+00:00
-- url     : https://prove2.me/submissions/e5d7dc5b-48f8-4968-904c-fafe98ed1e2a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_32.hex_3d.Thm_Auto_aux_phiJ_theta_even
public import Theorems.hex_c1.hex_df.Thm_Auto_aux_phiJ_theta_support
public import Theorems.hex_e0.hex_ba.Thm_Auto_aux_phiJ_theta_one_on_annulus
public import Theorems.hex_c0.hex_45.Thm_Auto_aux_phiJ_theta_real_nonneg
public import Theorems.hex_ea.hex_46.Thm_Auto_aux_phiJ_theta_eq_ofReal
public import Theorems.hex_22.hex_c8.Thm_Auto_aux_phiJ_thetaReal_smooth
public import Theorems.hex_2e.hex_b7.Thm_Auto_aux_phiJ_thetaReal_deriv_bound_sharp
public import Theorems.hex_74.hex_2a.Thm_Auto_aux_phiJ_q_contDiff
public import Theorems.hex_4e.hex_1e.Thm_Auto_aux_phiJ_q_zero_outside
public import Theorems.hex_5b.hex_2c.Thm_Auto_aux_phiJ_q_hasCompactSupport
public import Theorems.hex_13.hex_1a.Thm_Auto_aux_phiJ_q_even
public import Theorems.hex_a7.hex_40.Thm_Auto_aux_phiJ_q_deriv_bound
public import Theorems.hex_71.hex_6f.Thm_Auto_aux_phiJ_profile_to_schwartz
public import Theorems.hex_64.hex_79.Thm_Auto_aux_phiJ_p_smooth
public import Theorems.hex_e6.hex_0a.Thm_Auto_aux_phiJ_P_eq_ofReal
public import Theorems.hex_ea.hex_86.Thm_Auto_aux_phiJ_p_nonneg
public import Theorems.hex_95.hex_2f.Thm_Auto_aux_phiJ_p_le_one
public import Theorems.hex_38.hex_ec.Thm_Auto_aux_phiJ_p_zero_of_not_ann3
public import Theorems.hex_c9.hex_c8.Thm_Auto_aux_phiJ_p_even__c9c847
public import Theorems.hex_90.hex_06.Thm_Auto_aux_phiJ_p_deriv_bound
public import Theorems.hex_21.hex_9a.Thm_Auto_aux_phiJ_ann3_closed
public import Theorems.hex_04.hex_33.Thm_Auto_aux_phiJ_ann3_subset_interior_ann4
public import Theorems.hex_c2.hex_94.Thm_Auto_aux_phiJ_ann6_compact
public import Theorems.hex_25.hex_c0.Thm_Auto_aux_phiJ_ann3_subset_ann6

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ) (hPsi : Psi ≠ 0)
    (hsym : ∀ u, Psi u = Psi (WithLp.toLp 2 ![u 1, u 0]))
    (hpos : ∀ g : ℝ → ℝ, Auto.aux_bounded g →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2), g (u 0) * g (u 1) * Psi u)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi x : ℂ))) ⊆
        Auto.aux_productSet
          (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (fun z : ℝ ↦ FourierTransform.fourier
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi x : ℂ))
          (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1) :
    ∃ psi : SchwartzMap ℝ ℝ,
      (∀ xi : ℝ,
        FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ)) xi ^ 2 =
          2 * (FourierTransform.fourier (fun x : ℝ ↦ (phi0 x : ℂ)) (2 ^ (-5 : ℤ) * xi) -
            FourierTransform.fourier (fun x : ℝ ↦ (phi1 x : ℂ)) (2 ^ (5 : ℤ) * xi)) ^ 2 -
            FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi x : ℂ))
              (WithLp.toLp 2 ![xi, -xi])) ∧
      (∀ x : ℝ, psi (-x) = psi x) ∧
      Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
        Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6) ∧
      (∀ m : ℕ, m < 3 → ∀ xi : ℝ,
        ‖iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) xi‖ ≤
            C_phiJProperties) := by
  have _hPsi := hPsi
  have hsym' : ∀ u : EuclideanSpace ℝ (Fin 2),
      Psi u = Psi (Auto.aux_swapTwo u) := by
    intro u
    simpa [Auto.aux_swapTwo] using hsym u
  have hPderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (aux_phiJ_P Psi) xi‖ ≤ 1 := by
    intro m hm xi
    change ‖iteratedDeriv m
      (fun z : ℝ => FourierTransform.fourier
        (fun x : EuclideanSpace ℝ (Fin 2) => (Psi x : ℂ))
        (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1
    exact hderiv m hm xi
  have htheta_nonneg : ∀ x : ℝ, 0 ≤ aux_phiJ_thetaReal phi0 phi1 x := by
    intro x
    rcases aux_phiJ_theta_real_nonneg phi0 phi1 hpair x with ⟨r, hr, hEq⟩
    change 0 ≤ (aux_phiJ_theta phi0 phi1 x).re
    rw [hEq]
    simpa using hr
  have htheta_one : ∀ x ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4),
      aux_phiJ_thetaReal phi0 phi1 x = 1 := by
    intro x hx
    have h := aux_phiJ_theta_one_on_annulus phi0 phi1 hpair x hx
    change (aux_phiJ_theta phi0 phi1 x).re = 1
    rw [h]
    norm_num
  have htheta_even : ∀ x : ℝ,
      aux_phiJ_thetaReal phi0 phi1 (-x) = aux_phiJ_thetaReal phi0 phi1 x := by
    intro x
    exact congrArg Complex.re (aux_phiJ_theta_even phi0 phi1 hpair x)
  have hp_nonneg : ∀ x : ℝ, 0 ≤ aux_phiJ_p Psi x := by
    intro x
    exact aux_phiJ_p_nonneg Psi hsym' hpos x
  have hp_le_one : ∀ x : ℝ, aux_phiJ_p Psi x ≤ 1 := by
    intro x
    exact aux_phiJ_p_le_one Psi hPderiv x
  have hp_off : ∀ x : ℝ,
      x ∉ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) →
        aux_phiJ_p Psi x = 0 := by
    intro x hx
    exact aux_phiJ_p_zero_of_not_ann3 Psi hsupp x hx
  have hp_even : ∀ x : ℝ, aux_phiJ_p Psi (-x) = aux_phiJ_p Psi x := by
    intro x
    exact aux_phiJ_p_even Psi hsym' x
  have hp_deriv : ∀ m : ℕ, m < 3 → ∀ x : ℝ,
      |iteratedDeriv m (aux_phiJ_p Psi) x| ≤ 1 := by
    intro m hm x
    exact aux_phiJ_p_deriv_bound Psi hsym' hPderiv m hm x
  have hrad : ∀ x : ℝ,
      0 ≤ 2 * (aux_phiJ_thetaReal phi0 phi1 x) ^ 2 - aux_phiJ_p Psi x := by
    intro x
    by_cases hx : x ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)
    · have hx4 : x ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4) :=
        interior_subset (aux_phiJ_ann3_subset_interior_ann4 hx)
      rw [htheta_one x hx4]
      linarith [hp_le_one x]
    · have hp0 : aux_phiJ_p Psi x = 0 := hp_off x hx
      rw [hp0]
      simpa using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (sq_nonneg (aux_phiJ_thetaReal phi0 phi1 x)))
  have htheta_zero : ∀ x : ℝ,
      x ∉ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6) →
        aux_phiJ_thetaReal phi0 phi1 x = 0 := by
    intro x hx
    have hzero : aux_phiJ_theta phi0 phi1 x = 0 := by
      apply Function.notMem_support.mp
      intro hs
      exact hx (aux_phiJ_theta_support phi0 phi1 hpair hs)
    change (aux_phiJ_theta phi0 phi1 x).re = 0
    rw [hzero]
    rfl
  have hqcompact : HasCompactSupport
      (aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)) :=
    aux_phiJ_q_hasCompactSupport
      (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3))
      (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6))
      (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)
      aux_phiJ_ann6_compact aux_phiJ_ann3_subset_ann6 htheta_zero hp_off
  have hqsmooth : ContDiff ℝ (⊤ : ℕ∞)
      (aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)) :=
    aux_phiJ_q_contDiff
      (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3))
      (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4))
      (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)
      (aux_phiJ_thetaReal_smooth phi0 phi1) (aux_phiJ_p_smooth Psi)
      aux_phiJ_ann3_closed aux_phiJ_ann3_subset_interior_ann4
      htheta_one htheta_nonneg hp_off hp_le_one
  have hqsupport : Function.support
      (aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6) := by
    intro x hx
    by_contra hnot
    exact Function.mem_support.mp hx
      (aux_phiJ_q_zero_outside
        (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3))
        (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6))
        (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)
        aux_phiJ_ann3_subset_ann6 htheta_zero hp_off x hnot)
  have hqeven : ∀ x : ℝ,
      aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi) (-x) =
        aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi) x :=
    aux_phiJ_q_even (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi) htheta_even hp_even
  have hqderiv : ∀ m : ℕ, m < 3 → ∀ x : ℝ,
      |iteratedDeriv m (aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)) x| ≤
        C_phiJProperties := by
    intro m hm x
    simpa [C_phiJProperties] using
      (aux_phiJ_q_deriv_bound
        (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3))
        (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4))
        (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi) C_uniPair
        aux_phiJ_ann3_closed aux_phiJ_ann3_subset_interior_ann4
        htheta_one htheta_nonneg hp_off (aux_phiJ_p_smooth Psi)
        hp_nonneg hp_le_one
        (fun k hk y => aux_phiJ_thetaReal_deriv_bound_sharp phi0 phi1 hpair k hk y)
        hp_deriv (by norm_num [C_uniPair]) m hm x)
  have hqdef : ∀ x : ℝ,
      aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi) x =
        √(2 * (aux_phiJ_thetaReal phi0 phi1 x) ^ 2 - aux_phiJ_p Psi x) := by
    intro x
    rfl
  have hthetaC : ∀ x : ℝ,
      aux_phiJ_theta phi0 phi1 x = (aux_phiJ_thetaReal phi0 phi1 x : ℂ) := by
    intro x
    exact congrFun (aux_phiJ_theta_eq_ofReal phi0 phi1 hpair) x
  have hpC : ∀ x : ℝ, aux_phiJ_P Psi x = (aux_phiJ_p Psi x : ℂ) := by
    intro x
    exact congrFun (aux_phiJ_P_eq_ofReal Psi hsym') x
  simpa [aux_phiJ_theta, aux_phiJ_profile, aux_phiJ_P] using
    (aux_phiJ_profile_to_schwartz
      (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi)
      (aux_phiJ_q (aux_phiJ_thetaReal phi0 phi1) (aux_phiJ_p Psi))
      (aux_phiJ_theta phi0 phi1) (aux_phiJ_P Psi)
      (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6)) C_phiJProperties
      hqdef hrad hqcompact hqsmooth hqeven hqsupport hqderiv hthetaC hpC)
end Auto
