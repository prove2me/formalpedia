-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_original_discounted_jump_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:53:10.52248+00:00
-- url     : https://prove2.me/submissions/dfe1f547-5fa3-4d0c-be2c-ed753a590423

import Theorems.hex_ff.hex_88.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_discounted_source_jump_envelope
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (a : ℝ) (ha : 0 < a) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ (∫⁻ w, B w ∂P) < ⊤ ∧
      ∀ w,
        let j := fun t : ℝ≥0 => X.X t w - Function.leftLim (fun s => X.X s w) t
        B w = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
          ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
          ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ j s ≠ 0}).map (fun s => (s,j s))) := by
  obtain ⟨Z,mZ,κ,hκ,G,Y,hpath,_,_,hν⟩ :=
    LoeffenRenaud2010.Bridges.canonical_real_path_law X
  letI : MeasurableSpace Z := mZ
  obtain ⟨B,hBm,hBi,hB⟩ :=
    LoeffenRenaud2010.Bridges.actual_avram_finite_discounted_source_jump_envelope Y
      (by rw [hν]; exact hmean) a ha
  refine ⟨B ∘ κ, hBm.comp hκ, ?_, ?_⟩
  · have hh := lintegral_map (μ:=P) hBm hκ
    simpa only [Function.comp_apply] using (hh ▸ hBi)
  · intro w
    have H := hB (κ w)
    have hX : (fun t => Y.X t (κ w)) = fun t => X.X t w := funext (fun t => hpath t w)
    simpa only [Function.comp_apply, hpath, hX] using H
