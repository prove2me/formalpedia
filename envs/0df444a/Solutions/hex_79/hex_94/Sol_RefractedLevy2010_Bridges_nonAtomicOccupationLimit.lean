-- Prove2me | solution 1 for RefractedLevy2010.Bridges.nonAtomicOccupationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:34:02.633333+00:00
-- url     : https://prove2.me/submissions/9ffff095-fe45-45f4-859b-4e1ea7673305

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_5a.hex_76.Thm_RefractedLevy2010_Bridges_occupationSingletonFatou
import Theorems.hex_dd.hex_87.Thm_RefractedLevy2010_Bridges_noOccupationAtomFromZeroSingleton
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

private theorem occupationBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℝ≥0 → Ω → ℝ) (B : Set ℝ) :
    occupation P U 1 (fun _ => ⊤) B ≤ 1 := by
  have hi : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t))) = 1 := by
    have hI := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
    simp only [neg_mul,one_mul] at hI
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    have hv := integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
    simpa only [neg_mul, one_mul, mul_zero, neg_zero, Real.exp_zero, div_neg, div_one, neg_neg, ENNReal.ofReal_one] using congrArg ENNReal.ofReal hv
  calc
    _ ≤ ∫⁻ _w, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t))) ∂P := by
      apply lintegral_mono
      intro w
      apply lintegral_mono
      intro t
      dsimp
      split_ifs <;> simp
    _ = 1 := by simp [hi]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n, Regular (Un n))
    (hlim : UniformOnCompacts P Un U)
    (g : ℝ → ℝ≥0∞) (hg : AEMeasurable g volume)
    (hconv : ∀ l u : ℝ, l ≤ u →
      Tendsto (fun n => occupation P (Un n) 1 (fun _ => ⊤) (Icc l u))
        atTop (𝓝 (∫⁻ y in Icc l u, g y))) :
    ∀ a, NoOccupationAtom P U a := by
  intro a
  apply RefractedLevy2010.Bridges.noOccupationAtomFromZeroSingleton P U hU 1 a
  let μ := volume.withDensity g
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  let I : ℕ → Set ℝ := fun n => Icc (a-e n) (a+e n)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hm : Antitone I := by
    intro n m hnm
    have hle : e m ≤ e n := by
      dsimp [e]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hI : (⋂ n, I n) = {a} := by
    ext y
    rw [mem_iInter,mem_singleton_iff]
    constructor
    · intro h
      have h0 : Tendsto e atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : ∀ n, |y-a| ≤ e n := fun n => (abs_le).mpr ⟨by linarith [(h n).1],by linarith [(h n).2]⟩
      have heq : |y-a| ≤ 0 := ge_of_tendsto h0 (Eventually.of_forall h1)
      have hz : y-a = 0 := abs_nonpos_iff.mp heq
      linarith
    · rintro rfl n
      exact ⟨by linarith [he n],by linarith [he n]⟩
  have hfill (n : ℕ) : μ (I n) = ∫⁻ y in I n, g y :=
    withDensity_apply _ measurableSet_Icc
  have hfin : μ (I 0) ≠ ⊤ := by
    have hh : μ (I 0) ≤ 1 := by
      rw [hfill]
      exact le_of_tendsto (hconv _ _ (by linarith [he 0]))
        (Eventually.of_forall fun n => occupationBound P (Un n) (I 0))
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hh
  have hμ : μ {a} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton a)]
    simp
  apply le_antisymm _ bot_le
  change occupation P U 1 (fun _ => ⊤) {a} ≤ 0
  rw [← hμ, ← hI, hm.measure_iInter (fun _ => measurableSet_Icc.nullMeasurableSet) ⟨0,hfin⟩]
  rw [hI]
  apply le_iInf
  intro n
  have hc := hconv (a-e n) (a+e n) (by linarith [he n])
  have hb := RefractedLevy2010.Bridges.occupationSingletonFatou P U hU Un hUn hlim 1 a
    (a-e n) (a+e n) (by linarith [he n]) (by linarith [he n])
  rwa [hc.liminf_eq, ← hfill n] at hb
