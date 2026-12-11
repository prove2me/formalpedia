-- Prove2me | solution 1 for Mata2024.Bridges.infimumReflectedIntegralFormula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:17.130978+00:00
-- url     : https://prove2.me/submissions/7f277ea0-2934-4110-824c-3227d3d64c3e

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_2c.hex_c6.Thm_Mata2024_Bridges_bandDensityWeightedIdentity
import Theorems.hex_7c.hex_66.Thm_Mata2024_Bridges_separableScaleBandIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (q b x C : ℝ) (hx : x∈Ioo 0 b) (hC : 0≤C) (W : ℝ→ℝ)
    (hW : Continuous W) (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ t∈Ioo 0 b,‖f t‖≤C)
    (hn : ∀ y∈Ioo 0 b,0≤W (b-y)*Zscale q W x/Zscale q W b-W (x-y)) :
    let U := (volume.restrict (Ico (0:ℝ) b)).withDensity
      (fun y => ENNReal.ofReal (W (b-y)*Zscale q W x/Zscale q W b-W (x-y)))
    (∫ y,f (b-y) ∂U) =
      Zscale q W x*(∫ y in Ioo (0:ℝ) b,W (b-y)/Zscale q W b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f (b-y)*W (x-y) := by
  let k := Zscale q W x
  let D := Zscale q W b
  let u (y : ℝ) := W (b-y)/D
  let v (y : ℝ) := W (x-y)
  let K (y : ℝ) := k*u y-v y
  have hb : 0<b := hx.1.trans hx.2
  have hK (y : ℝ) : W (b-y)*Zscale q W x/Zscale q W b-W (x-y)=K y := by unfold K u v k D; ring
  have hKn (y : ℝ) (hy : y∈Ioo 0 b) : 0≤K y := (hK y) ▸ hn y hy
  have hUc : Continuous u := (hW.comp (continuous_const.sub continuous_id)).div_const _
  have hVc : Continuous v := hW.comp (continuous_const.sub continuous_id)
  have hmK : Measurable K := ((hUc.const_mul k).sub hVc).measurable
  have hI : volume.restrict (Ico (0:ℝ) b)=volume.restrict (Ioo 0 b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  dsimp only
  simp_rw [hK,hI]
  rw [Mata2024.Bridges.bandDensityWeightedIdentity b K (fun y => f (b-y)) hmK hKn]
  have hUb : IntegrableOn u (Ioo (0:ℝ) b) := hUc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hVb : IntegrableOn v (Ioo (0:ℝ) b) := hVc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hFb (t : ℝ) (ht : t∈Ioo (0:ℝ) b) : ‖f (b-t)‖≤C := hB _ ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have H := Mata2024.Bridges.separableScaleBandIntegral b C k hb hC u v (fun y => f (b-y))
    hUb hVb (hf.comp (measurable_const.sub measurable_id)) hFb
  rw [show (∫ y in Ioo (0:ℝ) b,K y*f (b-y)) = _ from H]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  exact mul_comm _ _
