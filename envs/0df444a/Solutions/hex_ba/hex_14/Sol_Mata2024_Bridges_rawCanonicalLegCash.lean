-- Prove2me | solution 1 for Mata2024.Bridges.rawCanonicalLegCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:38.036519+00:00
-- url     : https://prove2.me/submissions/dd4feeec-819e-4add-b702-7d851d847ca6

import Theorems.hex_d4.hex_17.Thm_Mata2024_Bridges_canonicalRawPositiveCash
import Theorems.hex_fe.hex_52.Thm_Mata2024_Bridges_canonicalRawVariation
import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b : ℝ) :
    ∃ L R : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ, Measurable L ∧ Measurable R ∧
      ∀ (x : ℝ) (Y : ℝ≥0→ℝ), IsCadlag Y → ∀ t : ℝ≥0,
        let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
        L (t,x,Y) = (if 0 < b then Lst y b (t : ℝ)
          else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0) ∧
        R (t,x,Y) = (if 0 < b then Rst y b (t : ℝ)
          else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0) := by
  by_cases hb : 0 < b
  · obtain ⟨L,R,hmL,hmR,h⟩ := Mata2024.Bridges.canonicalRawPositiveCash b hb
    let F (z : ℝ≥0×(ℝ×(ℝ≥0→ℝ))) := (z.1,fun t => z.2.1+z.2.2 t)
    have hmF : Measurable F := measurable_fst.prodMk
      (measurable_pi_lambda _ (fun t => (measurable_fst.comp measurable_snd).add
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))))
    refine ⟨L ∘ F,R ∘ F,hmL.comp hmF,hmR.comp hmF,?_⟩
    intro x Y hY t
    have hc : IsCadlag (fun t => x+Y t) := by
      intro t
      obtain ⟨hr,ℓ,hℓ⟩ := hY t
      exact ⟨continuousWithinAt_const.add hr,x+ℓ,tendsto_const_nhds.add hℓ⟩
    simpa only [Function.comp_def,F,if_pos hb] using h (fun t => x+Y t) hc t
  · obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.canonicalRawVariation
    obtain ⟨U,hmU,hU⟩ := Mata2024.Bridges.rawPathEvaluation
    let F (p : ℝ≥0×(ℝ×(ℝ≥0→ℝ))) := (p.1,p.2.2)
    have hmF : Measurable F := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    let L (p : ℝ≥0×(ℝ×(ℝ≥0→ℝ))) := ((V (F p)).toReal+U (F p))/2+max p.2.1 0
    let R (p : ℝ≥0×(ℝ×(ℝ≥0→ℝ))) := ((V (F p)).toReal-U (F p))/2+max (-p.2.1) 0
    have hv := (ENNReal.measurable_toReal.comp hmV).comp hmF
    have hu := hmU.comp hmF
    have hx : Measurable (fun p : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) => p.2.1) := measurable_fst.comp measurable_snd
    refine ⟨L,R,((hv.add hu).div_const _).add (hx.max measurable_const),
      ((hv.sub hu).div_const _).add (hx.neg.max measurable_const),?_⟩
    intro x Y hY t
    have hv : (V (t,Y)).toReal = variationOnFromTo Y univ 0 t := by
      rw [hV t Y (fun t => (hY t).1),variationOnFromTo.eq_of_le _ _ (show (0:ℝ≥0) ≤ t from bot_le),univ_inter]
    simp [L,R,F,hb,hv,hU Y (fun t => (hY t).1)]
