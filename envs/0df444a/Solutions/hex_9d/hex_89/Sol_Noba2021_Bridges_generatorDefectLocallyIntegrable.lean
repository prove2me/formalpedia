-- Prove2me | solution 1 for Noba2021.Bridges.generatorDefectLocallyIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:23:07.429306+00:00
-- url     : https://prove2.me/submissions/2f887c86-1c7a-43c1-9c57-9e031942a595

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_43.hex_d2.Thm_Noba2021_Bridges_shiftedJumpProductIntegrable
import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (q : ℝ) :
    LocallyIntegrableOn (fun x => generator M w d e x-q*w x) (Ioi 0) volume := by
  classical
  let G (x : ℝ) := generator M w d e x-q*w x
  intro y hy
  have hyp : 0<y := hy
  let ε := y/4
  let x := y-3*ε/2
  have hε : 0<ε := by unfold ε; positivity
  have hx : 0≤x := by unfold x ε; linarith
  let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict (Ioc ε (2*ε)) : Measure ℝ)
  letI : SigmaFinite M.ν := Noba2021.Bridges.levyMeasureSigmaFinite M.ν ⟨M.triplet.1,M.triplet.2.1⟩
  obtain ⟨hPm,hμ,hInt,_⟩ := Noba2021.Bridges.positiveAverageMeasure ε hε
  letI : IsProbabilityMeasure μ := hPm
  have hLo : 0 < x+ε := by linarith
  have hHi : 0 < x+2*ε := by linarith
  have hOrd : x+ε≤x+2*ε := by linarith
  have hID : Integrable (fun s => d (x+s)) μ := by
    apply hInt
    simpa only [add_sub_cancel_left] using (hw₁.2.1.2.2 _ hLo _ hHi hOrd).1.comp_add_left x
  have hW : Integrable (fun s => w (x+s)) μ :=
    hInt _ ((hw.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  have hJ := Noba2021.Bridges.shiftedJumpProductIntegrable M hBig w d e hw₁ hw₂ L hw x ε hx hε μ hμ
  have hJi : Integrable (fun s => ∫ z, jumpIntegrand w d (x+s) z ∂M.ν) μ := hJ.integral_prod_left
  have hG : Integrable (fun s => G (x+s)) μ := by
    by_cases h : BV M
    · have hZ : M.σ2=0 := h.1
      have H : Integrable (fun s => M.γ*d (x+s)+(∫ z, jumpIntegrand w d (x+s) z ∂M.ν)-q*w (x+s)) μ :=
        ((hID.const_mul M.γ).add hJi).sub (hW.const_mul q)
      simpa only [G,generator,hZ,NNReal.coe_zero,zero_div,zero_mul,add_zero] using H
    · have hE := ((hw₂ h).2.2.2.2.2 _ hLo _ hHi hOrd).1
      have hEi : Integrable (fun s => e (x+s)) μ := by
        apply hInt
        simpa only [add_sub_cancel_left] using hE.comp_add_left x
      exact (((hID.const_mul M.γ).add (hEi.const_mul ((M.σ2:ℝ)/2))).add hJi).sub (hW.const_mul q)
  have hN : ENNReal.ofReal (ε⁻¹)≠0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)).ne'
  have hG' : IntegrableOn (fun s => G (x+s)) (Ioc ε (2*ε)) volume :=
    (integrable_smul_measure hN ENNReal.ofReal_ne_top).mp hG
  have hh : IntervalIntegrable G volume (x+ε) (x+2*ε) := by
    have H := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : ε≤2*ε)).mpr hG'
    apply (IntervalIntegrable.comp_add_left_iff (f:=G) (a:=x+ε) (b:=x+2*ε) (c:=x)).mp
    simpa only [add_sub_cancel_left] using H
  refine ⟨Ioc (x+ε) (x+2*ε),?_,(intervalIntegrable_iff_integrableOn_Ioc_of_le hOrd).mp hh⟩
  apply mem_nhdsWithin_of_mem_nhds
  apply mem_of_superset (Ioo_mem_nhds (show x+ε<y by unfold x; linarith)
    (show y<x+2*ε by unfold x; linarith))
  exact Ioo_subset_Ioc_self
