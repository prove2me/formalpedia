-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.no_global_population_tilt_on_extinct_space
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:44:15.747977+00:00
-- url     : https://prove2.me/submissions/7f07073c-db56-47f8-bf65-30a58ae03bda

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time)
    (hPath : ∀ w : Ω, ∃ n : ℕ, Y.process ((n : Time) + 1) w = 0) :
    ¬ (∃ C : Conditioning.CandidateLaw Ω,
      IsPopulationConditioning Y ρ x C ∧ C.tilted univ = 1) := by
  rintro ⟨C,hC,hProb⟩
  let E := fun n : ℕ => {w | Y.process ((n : Time) + 1) w = 0}
  have hE (n : ℕ) : C.tilted (E n) = 0 := by
    let t : Time := (n : Time) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hm : MeasurableSet[C.filtration t] (E n) := by
      rw [hC.2.1 t]
      exact ((Kyprianou.Ch10.Grey.population_natural_past Y).2.2 t t le_rfl) (measurableSet_singleton 0)
    rw [hC.2.2 t (E n) ht hm]
    have hm' : MeasurableSet (E n) := (Y.measurable_coordinate t) (measurableSet_singleton 0)
    have hz : ∀ᵐ w ∂(Y.law x).restrict (E n), populationDensity Y ρ x t w = 0 := by
      filter_upwards [ae_restrict_mem hm'] with w hw
      change Y.process t w = 0 at hw
      simp [populationDensity,hw]
    rw [lintegral_congr_ae hz,lintegral_zero]
  have hCover : (⋃ n, E n) = (univ : Set Ω) := by
    ext w
    exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr (hPath w)⟩
  have hn : C.tilted (⋃ n, E n) = 0 := measure_iUnion_null_iff.mpr hE
  rw [hCover,hProb] at hn
  exact one_ne_zero hn
