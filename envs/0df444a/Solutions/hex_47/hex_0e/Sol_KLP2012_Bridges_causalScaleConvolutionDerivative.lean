-- Prove2me | solution 1 for KLP2012.Bridges.causalScaleConvolutionDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:44:41.838539+00:00
-- url     : https://prove2.me/submissions/d058cffc-8a2f-4286-b570-cb1aaba1ebe6

import Mathlib
import Theorems.hex_b3.hex_e4.Thm_KLP2012_Bridges_triangularCausalFubini
import Theorems.hex_5a.hex_ed.Thm_KLP2012_Bridges_clippedScalePrimitive
import Theorems.hex_22.hex_b0.Thm_KLP2012_Bridges_causalDerivativeLocallyIntegrable

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (F V : ℝ → ℝ) (hF : Monotone F) (hFn : ∀ y,0≤F y)
    (hF0 : ∀ y<0,F y=0) (hFc : ContinuousOn F (Ici 0)) (hV : Monotone V) (hVc : ContinuousOn V (Ici 0))
    (hI : ∀ z≥0,IntegrableOn (deriv V) (Ioc 0 z))
    (hP : ∀ z≥0,V z=V 0+∫ y in Ioc (0:ℝ) z,deriv V y)
    (x : ℝ) (hx : 0<x) :
    HasDerivAt (fun z=>∫ s in Ioc (0:ℝ) z,F s*V (z-s))
      (V 0*F x+∫ s in Ioi (0:ℝ),deriv V s*F (x-s)) x := by
  let J := deriv V
  let G (z : ℝ) := ∫ t in (0:ℝ)..(max z 0),F t
  let C (z : ℝ) := ∫ t in Ioi (0:ℝ),J t*G (z-t)
  obtain ⟨hGc,hG0,hLip,hGd⟩ := KLP2012.Bridges.clippedScalePrimitive F hF hFn hFc
  have hJ := KLP2012.Bridges.causalDerivativeLocallyIntegrable J G F
    (measurable_deriv V) (fun _=>hV.deriv_nonneg) hI hGc.measurable hF.measurable hG0 hF0 hLip hGd x
  have hPrim := (hGd x hx).const_mul (V 0)
  have hE (z : ℝ) (hz : 0<z) : (∫ s in Ioc (0:ℝ) z,F s*V (z-s))=V 0*G z+C z := by
    have iF : IntegrableOn F (Ioc (0:ℝ) z) := hF.intervalIntegrable.1
    have HH := KLP2012.Bridges.triangularCausalFubini F J z hz.le hF.measurable (measurable_deriv V) iF (hI z hz.le)
    have hVA (s : ℝ) (hs : s∈Ioc (0:ℝ) z) :
        F s*V (z-s)=V 0*F s+F s*(∫ t in Ioc (0:ℝ) (z-s),J t) := by
      rw [hP (z-s) (sub_nonneg.mpr hs.2)]
      dsimp only [J]
      ring
    have iV : IntegrableOn (fun s=>F s*V (z-s)) (Ioc (0:ℝ) z) := by
      have hVC : ContinuousOn (fun s=>V (z-s)) (uIcc 0 z) := by
        apply hVc.comp (continuous_const.sub continuous_id).continuousOn
        intro t ht
        rw [uIcc_of_le hz.le] at ht
        exact sub_nonneg.mpr ht.2
      have hFC : ContinuousOn F (uIcc 0 z) := hFc.mono (by
        rw [uIcc_of_le hz.le]; exact Icc_subset_Ici_self)
      exact (hFC.mul hVC).intervalIntegrable.1
    have i2 : IntegrableOn (fun s=>F s*(∫ t in Ioc (0:ℝ) (z-s),J t)) (Ioc (0:ℝ) z) := by
      refine (iV.sub (iF.const_mul (V 0))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with s hs
      change F s*V (z-s)-V 0*F s=_
      rw [hVA s hs]
      ring
    have hzG : G z=∫ y in Ioc (0:ℝ) z,F y := by
      rw [show G z=∫ y in (0:ℝ)..z,F y by simp [G,max_eq_left hz.le],intervalIntegral.integral_of_le hz.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hVA,integral_add (iF.const_mul _) i2,integral_const_mul,HH,hzG]
    congr 1
    have Ccut : (∫ t in Ioi (0:ℝ),J t*G (z-t))=∫ t in Ioc (0:ℝ) z,J t*G (z-t) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      intro t ht
      have hz' : z≤t := le_of_not_gt fun K=>ht.2 ⟨ht.1,K.le⟩
      rw [show G (z-t)=0 from hG0 _ (sub_nonpos.mpr hz'),mul_zero]
    rw [show C z=∫ t in Ioi (0:ℝ),J t*G (z-t) from rfl,Ccut]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change J t*(∫ s in Ioc (0:ℝ) (z-t),F s)=J t*G (z-t)
    have hZ : 0≤z-t := sub_nonneg.mpr ht.2
    rw [show G (z-t)=∫ s in (0:ℝ)..(z-t),F s by simp [G,max_eq_left hZ],
      intervalIntegral.integral_of_le hZ]
  refine (hPrim.add hJ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact hE z hz
