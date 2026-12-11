-- Prove2me | solution 1 for Mata2024.Bridges.supremumReflectedIntegralFormula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:50:47.837647+00:00
-- url     : https://prove2.me/submissions/124f30fa-678b-4e6d-8312-6a5eefc53a82

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_2c.hex_c6.Thm_Mata2024_Bridges_bandDensityWeightedIdentity
import Theorems.hex_1e.hex_0c.Thm_Mata2024_Bridges_reflectedBandIntegralSub
import Theorems.hex_7c.hex_66.Thm_Mata2024_Bridges_separableScaleBandIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (q b x C : ℝ) (hx : x∈Ioo 0 b) (hC : 0≤C) (W : ℝ→ℝ→ℝ)
    (hCw : Continuous (W q)) (hM : Monotone (W q)) (h0 : W q 0=0)
    (hD : ∀ t>0,DifferentiableAt ℝ (W q) t)
    (hK : ∀ y∈Ioo 0 b,0≤W q x*deriv (W q) (b-y)/deriv (W q) b-W q (x-y))
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ t∈Ioo 0 b,‖f t‖≤C) :
    (∫ y,f (b-y) ∂supremumReflectedScaleResolvent W q (b-x) b)=
      W q x*(∫ y in Ioo (0:ℝ) b,deriv (W q) y / deriv (W q) b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f y*W q (x-y) := by
  let V := W q
  have hb : 0<b := hx.1.trans hx.2
  have hd (t : ℝ) (ht : 0<t) : derivWithin V (Ici t) t = deriv V t :=
    (hD t ht).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
  let K (y : ℝ) := V (b-(b-x))*derivWithin V (Ici y) y / derivWithin V (Ici b) b - V (y-(b-x))
  let J (y : ℝ) := V x*(deriv V y/deriv V b)-V (y-(b-x))
  have hk (y : ℝ) (hy : y∈Ioo 0 b) : K y=J y := by
    dsimp [K,J]
    rw [hd b hb,hd y hy.1,show b-(b-x)=x by ring,mul_div_assoc]
  have hJn (y : ℝ) (hy : y∈Ioo 0 b) : 0≤J y := by
    have H := hK (b-y) ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
    rw [show b-(b-y)=y by ring,show x-(b-y)=y-(b-x) by ring,mul_div_assoc] at H
    exact H
  have hmJ : Measurable J := ((measurable_deriv V).div_const _ |>.const_mul _).sub
    (hCw.measurable.comp (measurable_id.sub_const _))
  have he : supremumReflectedScaleResolvent W q (b-x) b=
      (volume.restrict (Ioo (0:ℝ) b)).withDensity (fun y => ENNReal.ofReal (J y)) := by
    unfold supremumReflectedScaleResolvent
    simp only [h0,mul_zero,zero_div,ENNReal.ofReal_zero,zero_smul,zero_add]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact congrArg ENNReal.ofReal (hk y hy)
  rw [he,Mata2024.Bridges.bandDensityWeightedIdentity b J (fun y => f (b-y)) hmJ hJn]
  have hi : IntegrableOn (fun y => deriv V y/deriv V b) (Ioo (0:ℝ) b) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp
      ((hM.monotoneOn _).intervalIntegrable_deriv)).div_const _
  have hI : IntegrableOn (fun y => V (y-(b-x))) (Ioo (0:ℝ) b) :=
    (((hCw.comp (continuous_id.sub continuous_const)).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  have hFb (t : ℝ) (ht : t∈Ioo (0:ℝ) b) : ‖f (b-t)‖≤C := hB _ ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have H := Mata2024.Bridges.separableScaleBandIntegral b C (V x) hb hC _ _ _
    hi hI (hf.comp (measurable_const.sub measurable_id)) hFb
  change (∫ y in Ioo (0:ℝ) b,(V x*(deriv V y/deriv V b)-V (y-(b-x)))*f (b-y)) = _
  dsimp only [Function.comp_def,Pi.sub_apply,id_eq] at H
  rw [H]
  have S := Mata2024.Bridges.reflectedBandIntegralSub b hb (fun y => f y*V (x-y))
  congr 1
  refine Eq.trans ?_ S
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change V (y-(b-x))*f (b-y)=f (b-y)*V (x-(b-y))
  rw [show y-(b-x)=x-(b-y) by ring,mul_comm]
