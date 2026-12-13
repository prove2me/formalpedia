-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationIntervalsDetermineDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:43.423482+00:00
-- url     : https://prove2.me/submissions/00f7a2a2-a208-47eb-a75c-649cb1017e6a

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (q : ℝ) (hq : 0 < q) (g : ℝ → ℝ)
    (hg : Measurable g) (hg0 : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hI : ∀ l u : ℝ, l ≤ u →
      occupation P U q (fun _ => ⊤) (Icc l u) = ∫⁻ y in Icc l u, ENNReal.ofReal (g y)) :
    HasDensity P U q (fun _ => ⊤) g := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : Ω × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-q*z.2))
  let F : Ω × ℝ → ℝ := fun z => U z.2.toNNReal z.1
  let M := (P.prod μ).withDensity K
  let ψ := M.map F
  let ν := volume.withDensity (ENNReal.ofReal ∘ g)
  have hK : Measurable K := (measurable_const.mul measurable_snd).exp.ennreal_ofReal
  have hF : Measurable F :=
    hU.1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hψ (B : Set ℝ) (hB : MeasurableSet B) :
      ψ B = occupation P U q (fun _ => ⊤) B := by
    rw [Measure.map_apply hF hB,withDensity_apply _ (hB.preimage hF),
      ← lintegral_indicator (hB.preimage hF)]
    have hm : Measurable ((F ⁻¹' B).indicator K) := hK.indicator (hB.preimage hF)
    rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
    simp only [occupation, indicator, mem_preimage, F, K, ENNReal.ofReal_lt_top, and_true, μ]
  have hFin : IsFiniteMeasure ψ := by
    constructor
    change M.map F univ < ⊤
    rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ,withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, MeasureTheory.lintegral_prod _ hK.aemeasurable]
    have hI' : Integrable (fun t : ℝ => Real.exp (-q*t)) μ :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0
    change (∫⁻ _ : Ω, (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂μ) ∂P) < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hI'
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    simp
  letI := hFin
  have hEq : ψ = ν := by
    apply Measure.ext_of_Iic
    intro x
    let I : ℕ → Set ℝ := fun n => Icc (-(n : ℝ)) x
    have hMono : Monotone I := fun n k h => Icc_subset_Icc
      (neg_le_neg (by exact_mod_cast h)) le_rfl
    have hUnion : (⋃ n, I n) = Iic x := by
      ext y
      rw [mem_iUnion]
      constructor
      · rintro ⟨n,hn⟩
        exact hn.2
      · intro hy
        obtain ⟨n,hn⟩ := exists_nat_ge (-y)
        exact ⟨n,⟨by linarith,hy⟩⟩
    rw [← hUnion,hMono.measure_iUnion,hMono.measure_iUnion]
    congr 1
    funext n
    by_cases h : -(n : ℝ) ≤ x
    · rw [hψ (I n) measurableSet_Icc, hI _ _ h,withDensity_apply _ measurableSet_Icc]
      rfl
    · have hn : I n = ∅ := Icc_eq_empty h
      simp [hn]
  exact ⟨hg,hg0,fun B hB => by rw [← hψ B hB,hEq,withDensity_apply _ hB]; rfl⟩
