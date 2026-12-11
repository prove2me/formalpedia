-- Prove2me | solution 1 for Mata2024.Bridges.coreReflectedKernelSigns
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:12:41.605796+00:00
-- url     : https://prove2.me/submissions/3e58960f-fd36-4f27-b404-e1c8fd855629

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_90.hex_f5.Thm_Noba2021_Bridges_classicalKilledKernelNonnegative
import Theorems.hex_bb.hex_6e.Thm_AvramDividend_Classical_unbounded_scale_log_concavity_core
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (hV : ¬L.BoundedVariation) (q b x y : ℝ)
    (hq : 0<q) (hx : x∈Ioo 0 b) (hy : y∈Ioo 0 b)
    (W W' : ℝ→ℝ) (hw : IsScaleFunction L q W) (hw' : IsScaleFunction L (q+1) W')
    (h0 : ∀ t≤0,W t=0) (hD : ∀ t>0,DifferentiableAt ℝ W t)
    (hP : ∀ t>0,0<W t ∧ 0<deriv W t)
    (hDown : 0 ≤ Zscale q W x-Zscale q W b*W x/W b)
    (hZ : 0<Zscale q W b) :
    (0 ≤ W x*deriv W (b-y)/deriv W b-W (x-y)) ∧
      (0 ≤ W (b-y)*Zscale q W x/Zscale q W b-W (x-y)) := by
  have hb : 0 < b := hx.1.trans hx.2
  have hby : 0 < b-y := sub_pos.mpr hy.2
  have hwB := (hP b hb).1
  have hdB := (hP b hb).2
  have hwX := (hP x hx.1).1
  have hwY := (hP (b-y) hby).1
  have killed := Noba2021.Bridges.classicalKilledKernelNonnegative L hL q 1 hq zero_lt_one W W' hw hw'
    (fun t ht => (hP t ht).1) h0 b x y hx ⟨hy.1.le,hy.2.le⟩
  have hk : W (x-y) * W b ≤ W x * W (b-y) :=
    (le_div_iff₀ hwB).mp (sub_nonneg.mp killed)
  have hc := (unbounded_scale_log_concavity_core L q hq W hw hV).antitoneOn_deriv
    (fun u hu => ((hD u hu).hasDerivAt.log (hP u hu).1.ne').differentiableAt)
  have hlog := hc (show b-y∈Ioi (0:ℝ) from hby) (show b∈Ioi (0:ℝ) from hb) (sub_le_self _ hy.1.le)
  have eqlog (u : ℝ) (hu : 0<u) : deriv (fun z => Real.log (W z)) u = deriv W u / W u :=
    ((hD u hu).hasDerivAt.log (hP u hu).1.ne').deriv
  rw [eqlog _ hby,eqlog _ hb] at hlog
  have hs : deriv W b * W (b-y) ≤ deriv W (b-y) * W b :=
    (div_le_div_iff₀ hwB hwY).mp hlog
  have hi : Zscale q W b * W x ≤ Zscale q W x * W b :=
    (div_le_iff₀ hwB).mp (sub_nonneg.mp hDown)
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hdB).mpr
    apply le_of_mul_le_mul_right _ hwB
    calc
      W (x-y) * deriv W b * W b = (W (x-y) * W b) * deriv W b := by ring
      _ ≤ (W x * W (b-y)) * deriv W b := mul_le_mul_of_nonneg_right hk hdB.le
      _ = W x * (deriv W b * W (b-y)) := by ring
      _ ≤ W x * (deriv W (b-y) * W b) := mul_le_mul_of_nonneg_left hs hwX.le
      _ = W x * deriv W (b-y) * W b := by ring
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hZ).mpr
    apply le_of_mul_le_mul_right _ hwB
    calc
      W (x-y) * Zscale q W b * W b = (W (x-y) * W b) * Zscale q W b := by ring
      _ ≤ (W x * W (b-y)) * Zscale q W b := mul_le_mul_of_nonneg_right hk hZ.le
      _ = W (b-y) * (Zscale q W b * W x) := by ring
      _ ≤ W (b-y) * (Zscale q W x * W b) := mul_le_mul_of_nonneg_left hi hwY.le
      _ = W (b-y) * Zscale q W x * W b := by ring
