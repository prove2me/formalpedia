-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.diagonal_contact_iff_strict_clock_fixed_ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:57.992843+00:00
-- url     : https://prove2.me/submissions/ec347d9f-bace-418b-943a-8c0a296d9173

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_23.hex_ee.Thm_Kyprianou_Ch08_StageB_continuous_adapted_process_running_sup
import Theorems.hex_01.hex_cf.Thm_Kyprianou_Ch08_StageB_capped_diagonal_contact_stopping_time
import Theorems.hex_59.hex_97.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_contact_and_immediate_crossing
import Theorems.hex_14.hex_d9.Thm_Kyprianou_Ch08_StageB_immediate_strict_up_at_finite_stop

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch03 Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- A diagonal Brownian record contact exists exactly when the strict
level-passage clock has a positive fixed point, almost surely. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsLevyProcess B P) (hNat : IsCompletedNaturalFiltration P B F)
    (hAdapt : Adapted F B) (hM : ∀ t, Measurable (B t))
    (hCont : ∀ w, Continuous (fun t => B t w))
    (hReg : P {w | firstEntranceTime B 0 (Ioi 0) w = 0} = 1) :
    ∀ᵐ w ∂P, BrownianDiagonalContact B w ↔
      ∃ t : ℝ≥0, 0 < t ∧ firstUpperPassage B (t : ℝ) w = (t : WithTop ℝ≥0) := by
  obtain ⟨S₀, hS₀, hD₀⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let S := insert (0 : ℝ≥0) S₀
  have hS : S.Countable := hS₀.insert 0
  have hD : Dense S := hD₀.mono (subset_insert 0 S₀)
  have hZ : (0 : ℝ≥0) ∈ S := mem_insert _ _
  letI : Countable S := hS.to_subtype
  obtain ⟨hMA, hMC⟩ := continuous_adapted_process_running_sup F B hAdapt hCont S hS hD hZ
  let U (δ : ℝ≥0) (t : ℝ≥0) (w : Ω) : ℝ :=
    -|B t w - (t : ℝ)| - |runningSup B t w - B t w| - max ((δ : ℝ) - (t : ℝ)) 0
  let τ (δ : S) (n : ℕ) (w : Ω) :=
    sInf ((Icc (0 : ℝ≥0) (n : ℝ≥0) ∩ (fun t => U δ.1 t w) ⁻¹' Ici 0) ∪ {(n : ℝ≥0)})
  have hT := fun (δ : S) (n : ℕ) =>
    capped_diagonal_contact_stopping_time F B hAdapt hMA hCont hMC S hS hD hZ δ.1 (n : ℝ≥0)
  have hAE (δ : S) (n : ℕ) :
      ∀ᵐ w ∂P, ∀ ε : ℝ≥0, 0 < ε →
        ∃ u : ℝ≥0, 0 < u ∧ u < ε ∧ B (τ δ n w + u) w > B (τ δ n w) w :=
    immediate_strict_up_at_finite_stop P F B hB hNat hM hCont hReg
      (τ δ n) (hT δ n).1 S hS hD
  have hAll : ∀ᵐ w ∂P, ∀ (δ : S) (n : ℕ) (ε : ℝ≥0), 0 < ε →
      ∃ u : ℝ≥0, 0 < u ∧ u < ε ∧ B (τ δ n w + u) w > B (τ δ n w) w :=
    ae_all_iff.mpr fun δ => ae_all_iff.mpr fun n => hAE δ n
  have h0 (w : Ω) : B 0 w = 0 := congrFun hB.start_zero w
  filter_upwards [hAll] with w hw
  constructor
  · rintro ⟨t, ht, hrec, hval⟩
    obtain ⟨δ, hδ, hδS⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr ht)
    obtain ⟨n, hn⟩ := exists_nat_gt t
    let d : S := ⟨δ, hδS⟩
    have hloc := (hT d n).2 w t hδ.2.le hn hrec hval
    have hτp : 0 < τ d n w := hδ.1.trans_le hloc.1
    refine ⟨τ d n w, hτp, ?_⟩
    exact (strict_upper_clock_contact_and_immediate_crossing B w (hCont w)
      (h0 w) (τ d n w) hτp).2 hloc.2.2.1 hloc.2.2.2 (hw d n)
  · rintro ⟨t, ht, he⟩
    have hc := (strict_upper_clock_contact_and_immediate_crossing B w (hCont w) (h0 w) t ht).1 he
    exact ⟨t, ht, hc.1, hc.2⟩
