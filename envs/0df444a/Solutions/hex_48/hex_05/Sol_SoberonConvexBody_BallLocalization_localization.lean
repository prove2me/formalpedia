-- Prove2me | solution 1 for SoberonConvexBody.BallLocalization.localization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:05.952891+00:00
-- url     : https://prove2.me/submissions/6809fc37-ff8e-4580-a2c6-83fb0604f711

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Theorems.hex_ef.hex_fe.Thm_SoberonConvexBody_BallLocalization_momentMinimum_pos
import Theorems.hex_ab.hex_b6.Thm_SoberonConvexBody_BallLocalization_momentMinimum_le
import Theorems.hex_ea.hex_71.Thm_SoberonConvexBody_BallLocalization_leading_term_bound
import Theorems.hex_aa.hex_e5.Thm_SoberonConvexBody_BallCompactness_ballVolume_pos
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_a9.hex_d6.Thm_SoberonConvexBody_BallCompactness_deviation_nonneg
import Theorems.hex_b8.hex_d8.Thm_SoberonConvexBody_BallCompactness_inner_le_deviation
import Theorems.hex_bc.hex_a4.Thm_SoberonConvexBody_BallCompactness_lowResidual_le
import Theorems.hex_e2.hex_88.Thm_SoberonConvexBody_BallCompactness_mem_compactConfigs
import Theorems.hex_74.hex_0d.Thm_SoberonConvexBody_BallCompactness_offset_le_deviation
import Theorems.hex_71.hex_30.Thm_SoberonConvexBody_BallCompactness_offsets_bounded_of_small_low
import Theorems.hex_4a.hex_8a.Thm_SoberonConvexBody_BallCompactness_small_residual_small_deviation
import Theorems.hex_c4.hex_c0.Thm_SoberonConvexBody_BallLocal_coefficient_estimates
import Theorems.hex_3e.hex_07.Thm_SoberonConvexBody_BallLocal_remainderConstant_pos
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_7e.hex_55.Thm_SoberonConvexBody_SphereGeometry_coordinateMoment_pos
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_f5.hex_02.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_near_orthonormal
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness
namespace SoberonConvexBody.BallLocalization
theorem _root_.solution :
    ∃ b0 C : Real, 0 < b0 ∧ 0 < C ∧
      forall b c, 0 ≤ b -> b < b0 -> UnitCfg c ->
        (forall I : Walsh4.Index, I.Nonempty -> I.card ≤ 2 ->
          |walsh ballMeasure c I| ≤ b) ->
        ∃ q : Fin 4 -> E4, IsONFrame q ∧
          (forall i, |c.offset i| ≤ C*b) ∧
          (forall i, norm (c.normal i-q i) ≤ C*b) := by
  classical
  obtain ⟨delta,hdelta,hcoeff⟩ := coefficient_estimates
  let m : Real := momentMinimum
  let K : Real := remainderConstant
  have hm : 0 < m := momentMinimum_pos
  have hK : 0 < K := remainderConstant_pos
  let zeta : Real := min (min (1/100) (delta/26)) (m/(54080*K))
  have hzeta : 0 < zeta := by dsimp [zeta]; positivity
  obtain ⟨r0,hr0,hqual⟩ := small_residual_small_deviation zeta hzeta
  let b0 : Real := min (ballVolume/2) (r0/32)
  have hb0 : 0 < b0 := by
    have hv := ballVolume_pos
    dsimp [b0]
    positivity
  have hC : 0 < 2080/m := by positivity
  refine ⟨b0,2080/m,hb0,hC,?_⟩
  intro b c hb hsmall hc hlow
  have hbvol : b < ballVolume := by
    have h : b < ballVolume/2 := lt_of_lt_of_le hsmall (min_le_left _ _)
    linarith [ballVolume_pos]
  have hoff2 : forall i, |c.offset i| ≤ 2 :=
    offsets_bounded_of_small_low c hc b hbvol
      (fun i => hlow {i} (Finset.singleton_nonempty i) (by simp))
  have hpc : param c ∈ compactConfigs := (mem_compactConfigs _).mpr ⟨hc,hoff2⟩
  have hres : lowResidual (param c) < r0 := by
    have h := lowResidual_le (param c) b hb (by simpa using hlow)
    have hb' : b < r0/32 := lt_of_lt_of_le hsmall (min_le_right _ _)
    linarith
  let gamma : Real := deviation (param c)
  have hg : 0 ≤ gamma := deviation_nonneg _
  have hgz : gamma < zeta := hqual (param c) hpc hres
  have hgnum : gamma < 1/100 :=
    lt_of_lt_of_le hgz ((min_le_left _ _).trans (min_le_left _ _))
  have hgdelta : gamma < delta/26 :=
    lt_of_lt_of_le hgz ((min_le_left _ _).trans (min_le_right _ _))
  have hgabsorb : gamma < m/(54080*K) := lt_of_lt_of_le hgz (min_le_right _ _)
  have hgoff (i : Fin 4) : |c.offset i| ≤ gamma := offset_le_deviation (param c) i
  have hgpair (i j : Fin 4) (hij : i ≠ j) :
      |inner Real (c.normal i) (c.normal j)| ≤ gamma :=
    inner_le_deviation (param c) i j hij
  obtain ⟨q,hq,hnq⟩ := QuantitativeFrame.near_orthonormal gamma hg hgnum c.normal hc hgpair
  have hd : 0 ≤ 26*gamma := by positivity
  have hdsmall : 26*gamma < delta := by linarith
  obtain ⟨J,hJlo,hJhi,hs,hp,_hh⟩ := hcoeff (26*gamma) c q hd hdsmall hq
    (fun i => (hgoff i).trans (by linarith)) hnq
  have hJpos : 0 ≤ J := by linarith
  have hlead (I : Walsh4.Index) : m/2 ≤ J*coordinateMoment I := by
    have hM := momentMinimum_le I
    have hMpos := (coordinateMoment_pos I).le
    have hmul := mul_le_mul hJlo hM hm.le hJpos
    nlinarith
  let T : Real := 2*b+2*(K*(26*gamma)^2)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsing (i : Fin 4) : m*|c.offset i| ≤ T := by
    have h := leading_term_bound (walsh ballMeasure c {i})
      (J*coordinateMoment {i}) (-c.offset i) b (K*(26*gamma)^2) m hm.le (hlead {i})
      (hlow {i} (Finset.singleton_nonempty i) (by simp)) (by simpa only [mul_neg,sub_neg_eq_add] using hs i)
    simpa only [abs_neg] using h
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      m*|inner Real (c.normal i) (c.normal j)| ≤ T := by
    exact leading_term_bound _ _ _ _ _ _ hm.le (hlead {i,j})
      (hlow {i,j} (Finset.insert_nonempty i _) (by simp [hij])) (hp i j hij)
  have hsum : m*gamma ≤ 20*T := by
    calc
      m*gamma = (∑ i : Fin 4, m*|c.offset i|)+
          ∑ i : Fin 4, ∑ j : Fin 4,
            m*(if i=j then 0 else |inner Real (c.normal i) (c.normal j)|) := by
              simp only [gamma,deviation,param,mul_add,Finset.mul_sum]
      _ ≤ (∑ _i : Fin 4, T)+∑ _i : Fin 4, ∑ _j : Fin 4, T := by
        apply add_le_add
        · exact Finset.sum_le_sum (fun i _ => hsing i)
        · apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          by_cases hij : i=j
          · simpa only [if_pos hij,mul_zero] using hT
          · simpa only [if_neg hij] using hpair i j hij
      _ = 20*T := by norm_num; ring
  have hquadratic : 54080*K*gamma^2 ≤ m*gamma := by
    have h1 : gamma*(54080*K) < m := (lt_div_iff₀ (by positivity : 0 < 54080*K)).mp hgabsorb
    have h2 := mul_le_mul_of_nonneg_right h1.le hg
    nlinarith only [h2]
  have hglinear : gamma ≤ 80*b/m := by
    apply (le_div_iff₀ hm).mpr
    dsimp [T] at hsum
    nlinarith only [hsum,hquadratic]
  refine ⟨q,hq,?_,?_⟩
  · intro i
    calc
      |c.offset i| ≤ gamma := hgoff i
      _ ≤ 80*b/m := hglinear
      _ ≤ (2080/m)*b := by
        have h1 : (80 * b) ≤ 2080 * b := by nlinarith
        have h2 : (80 * b) / m ≤ (2080 * b) / m := div_le_div_of_nonneg_right h1 hm.le
        have h3 : (2080 * b) / m = (2080 / m) * b := by ring
        linarith
  · intro i
    calc
      norm (c.normal i-q i) ≤ 26*gamma := hnq i
      _ ≤ 26*(80*b/m) := mul_le_mul_of_nonneg_left hglinear (by norm_num)
      _ = (2080/m)*b := by ring
end SoberonConvexBody.BallLocalization
