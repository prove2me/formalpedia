-- Prove2me | solution 1 for Mata2024.Bridges.switchObservableForecast
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:20.023671+00:00
-- url     : https://prove2.me/submissions/db18d6f8-e438-4cdd-b3a2-474ad9cd8520

import Theorems.hex_74.hex_c1.Thm_Mata2024_Bridges_activeSwitchIndexMeasurable
import Theorems.hex_32.hex_a4.Thm_Mata2024_Bridges_switchEpochStoppingTime
import Theorems.hex_14.hex_ac.Thm_Mata2024_Bridges_stoppedTimeClippedMeasurability
import Theorems.hex_c1.hex_1e.Thm_Mata2024_Bridges_observedCadlagSegmentAtHorizon
import Theorems.hex_30.hex_9e.Thm_Mata2024_Bridges_observeAtBoundedTime
import Theorems.hex_41.hex_02.Thm_Mata2024_Bridges_finiteBandJointCash
import Theorems.hex_fb.hex_b2.Thm_Mata2024_Bridges_measurableLegCashLeftLimit
import Theorems.hex_77.hex_6d.Thm_Mata2024_Bridges_measurableSegmentCashRecursion
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (t : ℝ≥0)
    (Z B : ℝ≥0 → Ω → ℝ) (hZa : Adapted (S.Fmap i) Z) (hBa : Adapted (S.Fmap i) B)
    (hZc : ∀ ω, IsCadlag (fun t => Z t ω))
    (hBc : ∀ ω s, ContinuousWithinAt (fun u => B u ω) (Ici s) s)
    (K : Set ℝ) (hK : K.Finite) (hBK : ∀ ω s, B s ω ∈ K) :
    let τ (n : ℕ) (ω : Ω) := min t (epoch S n ω)
    let T (n : ℕ) (ω : Ω) := τ (n+1) ω-τ n ω
    let W (n : ℕ) (ω : Ω) (s : ℝ≥0) := Z (min t (τ n ω+s)) ω-Z (τ n ω) ω
    let b (n : ℕ) (ω : Ω) := B (τ n ω) ω
    let y (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ) := if s < 0 then 0 else z+W n ω s.toNNReal
    let C₁ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Lst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s+W n ω s)/2+max z 0
    let C₂ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Rst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s-W n ω s)/2+max (-z) 0
    let l (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₁ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let r (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₂ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let δ (n : ℕ) (ω : Ω) := Z (τ (n+1) ω) ω-Z (τ n ω) ω
    let z (n : ℕ) (ω : Ω) : ℝ := Nat.rec x (fun j a => a+δ j ω-l j a ω+r j a ω) n
    Measurable[S.Fmap i t] (fun ω => let n := segmentIndex S t ω
      (∑ j ∈ Finset.range n,l j (z j ω) ω)+C₁ n (z n ω) ω (t-τ n ω)) ∧
    Measurable[S.Fmap i t] (fun ω => let n := segmentIndex S t ω
      (∑ j ∈ Finset.range n,r j (z j ω) ω)+C₂ n (z n ω) ω (t-τ n ω)) := by
  dsimp only
  let τ (n : ℕ) (ω : Ω) := min t (epoch S n ω)
  let T (n : ℕ) (ω : Ω) := τ (n+1) ω-τ n ω
  let W (n : ℕ) (ω : Ω) (s : ℝ≥0) := Z (min t (τ n ω+s)) ω-Z (τ n ω) ω
  let b (n : ℕ) (ω : Ω) := B (τ n ω) ω
  let y (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ) := if s < 0 then 0 else z+W n ω s.toNNReal
  let C₁ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) := if 0 < b n ω then Lst (y n z ω) (b n ω) (s : ℝ)
    else (variationOnFromTo (W n ω) univ 0 s+W n ω s)/2+max z 0
  let C₂ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) := if 0 < b n ω then Rst (y n z ω) (b n ω) (s : ℝ)
    else (variationOnFromTo (W n ω) univ 0 s-W n ω s)/2+max (-z) 0
  let δ (n : ℕ) (ω : Ω) := Z (τ (n+1) ω) ω-Z (τ n ω) ω
  let l (n : ℕ) (p : ℝ×Ω) := if T n p.2 = 0 then 0 else
    limUnder atTop (fun j : ℕ => C₁ n p.1 p.2 (((T n p.2 : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
  let r (n : ℕ) (p : ℝ×Ω) := if T n p.2 = 0 then 0 else
    limUnder atTop (fun j : ℕ => C₂ n p.1 p.2 (((T n p.2 : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
  let N := segmentIndex S t
  let Q : MeasurableSpace (ℝ×Ω) := (inferInstance : MeasurableSpace ℝ).prod (S.Fmap i t)
  have he (n : ℕ) := Mata2024.Bridges.switchEpochStoppingTime S hS i n
  have hmτ (n : ℕ) : Measurable[S.Fmap i t] (τ n) :=
    Mata2024.Bridges.stoppedTimeClippedMeasurability (S.Fmap i) (epoch S n) (he n) t
  have hmT (n : ℕ) : Measurable[S.Fmap i t] (T n) := (hmτ (n+1)).sub (hmτ n)
  have hb (n : ℕ) : Measurable[S.Fmap i t] (b n) :=
    Mata2024.Bridges.observeAtBoundedTime (S.Fmap i) B hBa hBc t (τ n) (hmτ n) (fun _ => min_le_left _ _)
  have hZτ (n : ℕ) : Measurable[S.Fmap i t] (fun ω => Z (τ n ω) ω) :=
    Mata2024.Bridges.observeAtBoundedTime (S.Fmap i) Z hZa (fun ω s => (hZc ω s).1)
      t (τ n) (hmτ n) (fun _ => min_le_left _ _)
  have hδ (n : ℕ) : Measurable[S.Fmap i t] (δ n) := (hZτ (n+1)).sub (hZτ n)
  have hW (n : ℕ) :=
    Mata2024.Bridges.observedCadlagSegmentAtHorizon (S.Fmap i) Z hZa hZc (epoch S n) (he n) t
  have hCash (n : ℕ) :
      Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod Q] (fun p : ℝ≥0×(ℝ×Ω) => C₁ n p.2.1 p.2.2 p.1) ∧
      Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod Q] (fun p : ℝ≥0×(ℝ×Ω) => C₂ n p.2.1 p.2.2 p.1) := by
    exact @Mata2024.Bridges.finiteBandJointCash (ℝ×Ω) Q
      (fun s p => W n p.2 s) (fun s => ((hW n).1 s).comp measurable_snd)
      (fun p => (hW n).2.1 p.2) Prod.fst measurable_fst (fun p => b n p.2)
      ((hb n).comp measurable_snd) (hK.subset (range_subset_iff.mpr (fun p => hBK p.2 (τ n p.2))))
  have hl (n : ℕ) : Measurable[Q] (l n) :=
    by simpa only [l,Function.comp_def] using
      (@Mata2024.Bridges.measurableLegCashLeftLimit (ℝ×Ω) Q _ (hCash n).1 _ ((hmT n).comp measurable_snd)).1
  have hr (n : ℕ) : Measurable[Q] (r n) :=
    by simpa only [r,Function.comp_def] using
      (@Mata2024.Bridges.measurableLegCashLeftLimit (ℝ×Ω) Q _ (hCash n).2 _ ((hmT n).comp measurable_snd)).1
  let L (n : ℕ) (p : ℝ×Ω) := C₁ n p.1 p.2 (t-τ n p.2)
  let R (n : ℕ) (p : ℝ×Ω) := C₂ n p.1 p.2 (t-τ n p.2)
  have hage (n : ℕ) : Measurable[Q] (fun p : ℝ×Ω => t-τ n p.2) :=
    measurable_const.sub ((hmτ n).comp measurable_snd)
  have hL (n : ℕ) : Measurable[Q] (L n) :=
    (hCash n).1.comp ((hage n).prodMk measurable_id)
  have hR (n : ℕ) : Measurable[Q] (R n) :=
    (hCash n).2.comp ((hage n).prodMk measurable_id)
  exact @Mata2024.Bridges.measurableSegmentCashRecursion Ω (S.Fmap i t) x N
    (Mata2024.Bridges.activeSwitchIndexMeasurable S hS i t) δ hδ l r L R hl hr hL hR
