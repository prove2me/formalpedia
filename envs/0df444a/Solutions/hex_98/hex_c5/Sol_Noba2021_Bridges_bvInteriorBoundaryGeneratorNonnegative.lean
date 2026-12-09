-- Prove2me | solution 1 for Noba2021.Bridges.bvInteriorBoundaryGeneratorNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:13:24.51882+00:00
-- url     : https://prove2.me/submissions/db54537c-f490-43de-84d1-0c6fda1823bb

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (a q : ℝ) (ha : 0<a)
    (hC : Cline1 w d) (hd : ∀ x>0, 1≤d x) (hda : d a=1)
    (hG : ∀ x∈Ioo (0:ℝ) a, generator M w d e x-q*w x=0)
    (hDrift : 0 < M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν) → Tendsto d (𝓝[<] a) (𝓝 1)) :
    0≤generator M w d e a-q*w a := by
  let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
  let J (x : ℝ) := ∫ z, w (x+z)-w x ∂M.ν
  let G (x : ℝ) := J x-q*w x
  have hJ : ContinuousOn J (Ioi 0) :=
    (Noba2021.generator_continuous P F M hM w d e hC (fun hc => (hc hBV).elim)).1 hBV
  have hC' : ContinuousAt G a :=
    ((hJ.sub (hC.1.continuousOn.const_mul q)) a ha).continuousAt (Ioi_mem_nhds ha)
  have he (x : ℝ) : generator M w d e x=b*d x+J x :=
    Noba2021.Bridges.bvGeneratorUncompensated M hBV hBig w L hw d e x
  have hIn : ∀ᶠ x : ℝ in 𝓝[<] a, x∈Ioo 0 a := by
    have H : ∀ᶠ x : ℝ in 𝓝[<] a, 0<x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)
    filter_upwards [H,self_mem_nhdsWithin] with x hx hx'
    exact ⟨hx,hx'⟩
  have hEq : G =ᶠ[𝓝[<] a] (fun x => -b*d x) := hIn.mono (fun x hx => by
    have H := hG x hx
    rw [he] at H
    unfold G
    linarith)
  rw [he,hda,mul_one]
  suffices hh : 0 ≤ b+G a by simpa only [G,← add_sub_assoc] using hh
  have hGt : Tendsto G (𝓝[<] a) (𝓝 (G a)) := hC'.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hb : 0<b
  · have H := ((hDrift hb).const_mul (-b)).congr' hEq.symm
    have hE := tendsto_nhds_unique hGt H
    linarith
  · have hGe : ∀ᶠ x : ℝ in 𝓝[<] a, -b≤G x := by
      filter_upwards [hEq,hIn] with x he hx
      rw [he]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hd x hx.1) (neg_nonneg.mpr (le_of_not_gt hb))
    have H := ge_of_tendsto hGt hGe
    linarith
