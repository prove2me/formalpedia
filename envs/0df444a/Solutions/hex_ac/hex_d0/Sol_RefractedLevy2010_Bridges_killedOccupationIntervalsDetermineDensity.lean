-- Prove2me | solution 1 for RefractedLevy2010.Bridges.killedOccupationIntervalsDetermineDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:16.745176+00:00
-- url     : https://prove2.me/submissions/580103bd-cb2d-473f-a649-3be0fdb3a48f

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (q : ℝ) (hq : 0 < q) (g : ℝ → ℝ)
    (hg : Measurable g) (hg0 : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hI : ∀ l u : ℝ, l ≤ u →
      occupation P U q T (Icc l u) = ∫⁻ y in Icc l u, ENNReal.ofReal (g y)) :
    HasDensity P U q T g := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : Ω × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-q*z.2))
  let F : Ω × ℝ → ℝ := fun z => U z.2.toNNReal z.1
  let J (z : Ω × ℝ) := if ENNReal.ofReal z.2 < T z.1 then K z else 0
  let M := (P.prod μ).withDensity J
  let ψ := M.map F
  let ν := volume.withDensity (ENNReal.ofReal ∘ g)
  have hK : Measurable K := (measurable_const.mul measurable_snd).exp.ennreal_ofReal
  have hJ : Measurable J := hK.ite
    (measurableSet_lt measurable_snd.ennreal_ofReal (hT.comp measurable_fst)) measurable_const
  have hF : Measurable F :=
    hU.1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hψ (B : Set ℝ) (hB : MeasurableSet B) :
      ψ B = occupation P U q T B := by
    rw [Measure.map_apply hF hB,withDensity_apply _ (hB.preimage hF),
      ← lintegral_indicator (hB.preimage hF)]
    have hm : Measurable ((F ⁻¹' B).indicator J) := hJ.indicator (hB.preimage hF)
    rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
    unfold occupation
    refine lintegral_congr fun ω => lintegral_congr fun t => ?_
    dsimp only [J,F,K]
    by_cases hm : U t.toNNReal ω ∈ B <;>
      by_cases ht : ENNReal.ofReal t < T ω <;>
      simp [Set.indicator_apply,hm,ht, F,J,K]
  have hFin : IsFiniteMeasure ψ := by
    constructor
    change M.map F univ < ⊤
    rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ,withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    have hJK : ∫⁻ z,J z ∂(P.prod μ) ≤ ∫⁻ z,K z ∂(P.prod μ) := by
      apply lintegral_mono
      intro z
      dsimp only [J]
      split_ifs <;> simp
    refine hJK.trans_lt ?_
    rw [MeasureTheory.lintegral_prod _ hK.aemeasurable]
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
