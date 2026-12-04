-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.norm_lt_one_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:16:32.165165+00:00
-- url     : https://prove2.me/submissions/a8057491-9a3e-4356-a2d8-06dc21e978d1

import Mathlib
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Theorems.hex_96.hex_f7.Thm_GroundTheory_Automorphic_GodementJacquet_homSum_mul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_a7.hex_a1.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_sum_antidiagonalTuple
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric
open scoped ValuativeRel
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Polynomial Spherical HeckeAlgebra
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {m : ℕ} {b : Fin m → ℂ} (h : Summable fun k ↦ ‖homSum m b k‖) (i : Fin m) :
    ‖b i‖ < 1 := by
  set P : ℂ → ℂ := fun t ↦ ∑' k, homSum m b k * t ^ k with hPdef
  set Q : ℂ → ℂ := fun t ↦ ∏ j, (1 - t * b j) with hQdef
  set R : ℂ → ℂ := fun t ↦ Q t * P t with hRdef
  have hterm : ∀ k, ∀ t ∈ closedBall (0 : ℂ) 1, ‖homSum m b k * t ^ k‖ ≤ ‖homSum m b k‖ := by
    intro k t ht
    rw [norm_mul, norm_pow]
    have ht1 : ‖t‖ ≤ 1 := by simpa using ht
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht1)
  have hPd : DifferentiableOn ℂ P (ball 0 1) :=
    Complex.differentiableOn_tsum_of_summable_norm h
      (fun k ↦ ((differentiable_const _).mul (differentiable_pow k)).differentiableOn) isOpen_ball
      (fun k t ht ↦ hterm k t (ball_subset_closedBall ht))
  have hPc : ContinuousOn P (closedBall 0 1) :=
    continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn) h hterm
  have hQd : Differentiable ℂ Q := by
    rw [hQdef]
    fun_prop
  have hRa : AnalyticOnNhd ℂ R (ball 0 1) := (hQd.differentiableOn.mul hPd).analyticOnNhd isOpen_ball
  have hRc : ContinuousOn R (closedBall 0 1) := hQd.continuous.continuousOn.mul hPc

  set ε : ℝ := (1 + ∑ j, ‖b j‖)⁻¹ with hεdef
  have hpos : 0 < 1 + ∑ j, ‖b j‖ := by positivity
  have hε : 0 < ε := inv_pos.2 hpos
  have hnear : ∀ t : ℂ, ‖t‖ < ε → R t = 1 := by
    intro t ht
    have hsmall : ∀ j, ‖t * b j‖ < 1 := fun j ↦ by
      rw [norm_mul]
      have h2 : ‖b j‖ ≤ ∑ j, ‖b j‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖b j‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ j)
      calc ‖t‖ * ‖b j‖ ≤ ε * ∑ j, ‖b j‖ := mul_le_mul ht.le h2 (norm_nonneg _) hε.le
        _ < ε * (1 + ∑ j, ‖b j‖) := mul_lt_mul_of_pos_left (by linarith) hε
        _ = 1 := by rw [hεdef, inv_mul_cancel₀ hpos.ne']
    have hs := hasSum_sum_antidiagonalTuple hsmall
    have hP : P t = ∏ j, (1 - t * b j)⁻¹ := by
      rw [← hs.tsum_eq, hPdef]
      show ∑' k, homSum m b k * t ^ k = _
      congr 1
      funext k
      rw [← homSum, homSum_mul, mul_comm]
    have hne : ∀ j, 1 - t * b j ≠ 0 := fun j hj ↦ by
      have := hsmall j
      rw [← sub_eq_zero.1 hj, norm_one] at this
      exact lt_irrefl _ this
    simp only [hRdef, hQdef]
    rw [hP, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ mul_inv_cancel₀ (hne j)
  have hev : R =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hε) fun t ht ↦ hnear t (by simpa using ht)
  have hball : EqOn R (fun _ ↦ (1 : ℂ)) (ball 0 1) :=
    hRa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball 0 1).isPreconnected
      (mem_ball_self one_pos) hev
  have hclosed : EqOn R (fun _ ↦ (1 : ℂ)) (closedBall 0 1) :=
    hball.of_subset_closure hRc continuousOn_const ball_subset_closedBall
      (by rw [closure_ball (0 : ℂ) one_ne_zero])
  by_contra hi
  push Not at hi
  have hb0 : b i ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hi; linarith
  have hmem : (b i)⁻¹ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ hi
  have h1 := hclosed hmem
  have h0 : Q (b i)⁻¹ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [inv_mul_cancel₀ hb0, sub_self])
  simp only [hRdef, h0, zero_mul] at h1
  exact zero_ne_one h1
end GroundTheory.Automorphic.GodementJacquet
