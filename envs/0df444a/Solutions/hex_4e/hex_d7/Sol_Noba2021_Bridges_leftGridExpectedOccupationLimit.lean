-- Prove2me | solution 1 for Noba2021.Bridges.leftGridExpectedOccupationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:07:35.885665+00:00
-- url     : https://prove2.me/submissions/36896e03-e995-4c28-9e4d-3af87be3ba94

import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_90.hex_5f.Thm_Noba2021_Bridges_uniformGridSampleIntegral
import Theorems.hex_9b.hex_86.Thm_Noba2021_Bridges_cadlagCountableDiscontinuitiesReal
import Theorems.hex_f8.hex_2a.Thm_Noba2021_Bridges_expectedCompactOccupationConvergence
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T C : ℝ) (hT : 0<T) (hC : 0≤C)
    (g : Ω → ℝ → ℝ) (hm : ∀ s, Measurable (fun ω => g ω s))
    (hB : ∀ᵐ ω ∂P, ∀ s∈Icc (0:ℝ) T, |g ω s|≤C)
    (hPath : ∀ᵐ ω ∂P, (∀ s, ContinuousWithinAt (g ω) (Ici s) s) ∧
       (∀ s, ∃ l : ℝ, Tendsto (g ω) (𝓝[<] s) (𝓝 l))) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    Tendsto (fun n => δ n*(∑ i ∈ Finset.range (n+1),∫ ω, g ω ((i:ℝ)*δ n) ∂P)) atTop
      (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) T, g ω s ∂(volume : Measure ℝ) ∂P)) := by
  dsimp only
  let δ (n : ℕ) := T/((n:ℝ)+1)
  let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
  let G (n : ℕ) (ω : Ω) (s : ℝ) := g ω ((k n s:ℝ)*δ n)
  have hδ (n : ℕ) : 0<δ n := by unfold δ; positivity
  have ht (n : ℕ) (i : ℕ) (hi : i∈Finset.range (n+1)) : (i:ℝ)*δ n ∈ Icc 0 T := by
    have H : ((n:ℝ)+1)*δ n=T := by
      unfold δ
      field_simp [show (n:ℝ)+1≠0 by positivity]
    have hi' : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (Finset.mem_range.mp hi).le
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hδ n).le,
      (mul_le_mul_of_nonneg_right hi' (hδ n).le).trans_eq H⟩
  have hGs (n : ℕ) (ω : Ω) : Measurable (G n ω) := by
    have hk : Measurable (k n) :=
      (measurable_of_countable (f:=fun i : ℕ => i-1)).comp
        ((measurable_id.div_const (δ n)).nat_ceil)
    exact (measurable_of_countable (f:=fun i : ℕ => g ω ((i:ℝ)*δ n))).comp hk
  have hBG : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc 0 T), ‖G n ω s‖≤C := by
    filter_upwards [hB] with ω ho
    intro n
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with s hs
    have hk : k n s < n+1 := (Noba2021.Bridges.uniformTimeGridCell T s hT hs n).1
    rw [Real.norm_eq_abs]
    exact ho _ (ht n (k n s) (Finset.mem_range.mpr hk))
  have hGL : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc 0 T),
      Tendsto (fun n => G n ω s) atTop (𝓝 (g ω s)) := by
    filter_upwards [hPath] with ω ho
    have hc := Noba2021.Bridges.cadlagCountableDiscontinuitiesReal (g ω) ho.1 ho.2
    have hVol : ∀ᵐ s ∂(volume : Measure ℝ), ContinuousAt (g ω) s :=
      ae_iff.mpr (hc.measure_zero (volume : Measure ℝ))
    filter_upwards [ae_mono Measure.restrict_le_self hVol,
      ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with s hs hs'
    have hLeft := (Noba2021.Bridges.uniformTimeGridEndpointLimits T s hT hs').1
    exact hs.tendsto.comp (hLeft.mono_right nhdsWithin_le_nhds)
  have hGp (n : ℕ) : Measurable (fun ω => ∫ s in Ioc (0:ℝ) T, G n ω s ∂(volume : Measure ℝ)) := by
    have hE (ω : Ω) : (∫ s in Ioc (0:ℝ) T,G n ω s)=
        δ n*(∑ i ∈ Finset.range (n+1),g ω ((i:ℝ)*δ n)) :=
      (Noba2021.Bridges.uniformGridSampleIntegral T hT n (fun i => g ω ((i:ℝ)*δ n))).2
    simp_rw [hE]
    exact measurable_const.mul (Finset.measurable_sum _ (fun _ _ => hm _))
  have H := Noba2021.Bridges.expectedCompactOccupationConvergence P T C hC G g
    (Eventually.of_forall (fun ω n => (hGs n ω).aestronglyMeasurable)) hBG hGL
    (fun n => (hGp n).aestronglyMeasurable)
  have hI (n : ℕ) (i : ℕ) (hi : i∈Finset.range (n+1)) :
      Integrable (fun ω => g ω ((i:ℝ)*δ n)) P :=
    Integrable.of_bound (hm _).aestronglyMeasurable C (hB.mono (fun ω h => by
      rw [Real.norm_eq_abs]; exact h _ (ht n i hi)))
  have he (n : ℕ) :
      (∫ ω, ∫ s in Ioc (0:ℝ) T, G n ω s ∂(volume : Measure ℝ) ∂P) =
        δ n*(∑ i ∈ Finset.range (n+1),∫ ω,g ω ((i:ℝ)*δ n) ∂P) := by
    have hE (ω : Ω) : (∫ s in Ioc (0:ℝ) T,G n ω s)=
        δ n*(∑ i ∈ Finset.range (n+1),g ω ((i:ℝ)*δ n)) :=
      (Noba2021.Bridges.uniformGridSampleIntegral T hT n (fun i => g ω ((i:ℝ)*δ n))).2
    simp_rw [hE]
    rw [integral_const_mul,integral_finset_sum _ (hI n)]
  simpa only [he] using H
