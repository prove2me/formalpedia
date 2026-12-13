-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonUnitCellExponentialMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:38:35.362859+00:00
-- url     : https://prove2.me/submissions/5065c307-7257-4cde-b71b-b99d2ea335f6

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1) (k : ℕ) :
    let C (ω : Ω) := N ω ((k:ℝ)+1)-N ω k
    Integrable (fun ω => Real.exp (C ω)) P ∧
    (∫ ω,Real.exp (C ω) ∂P) = Real.exp (Real.exp 1-1) := by
  intro C
  let L (ω : Ω) : ℕ := ⌊C ω⌋₊
  have hC : Measurable C := (hN.meas _).sub (hN.meas _)
  have hLm : Measurable L := hC.nat_floor
  have hLC (ω : Ω) : (L ω : ℝ) = C ω := by
    obtain ⟨i,hi⟩ := hN.nat_valued ω (k:ℝ) (Nat.cast_nonneg _)
    obtain ⟨j,hj⟩ := hN.nat_valued ω ((k:ℝ)+1) (by positivity)
    have h : (i:ℝ) ≤ j := by
      rw [← hi,← hj]
      exact hN.mono ω (mem_Ici.mpr (Nat.cast_nonneg _)) (mem_Ici.mpr (by positivity : 0 ≤ (k:ℝ)+1))
        (le_add_of_nonneg_right zero_le_one)
    have h' : i ≤ j := by exact_mod_cast h
    have he : C ω = ((j-i : ℕ):ℝ) := by
      dsimp only [C]
      rw [hi,hj,Nat.cast_sub h']
    simp [L,he]
  have hMap : P.map L = poissonMeasure 1 := by
    apply Measure.ext_of_singleton
    intro j
    rw [Measure.map_apply hLm (measurableSet_singleton _)]
    have he : L ⁻¹' {j} = {ω | C ω = j} := by
      ext ω
      simp only [mem_preimage,mem_singleton_iff,mem_setOf_eq,← hLC, Nat.cast_inj]
    rw [he]
    have h := hN.law (k:ℝ) ((k:ℝ)+1) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) j
    simpa only [C,one_mul,add_sub_cancel_left,Real.toNNReal_one] using h
  let G (j : ℕ) := Real.exp (j:ℝ)
  have hg (n : ℕ) :
      Real.exp (-1) * (1:ℝ)^n / (n.factorial:ℝ) * G n =
        Real.exp (-1) * (Real.exp 1)^n / (n.factorial:ℝ) := by
    dsimp [G]
    rw [one_pow,mul_one,← Real.exp_nat_mul]
    ring
  have hs : HasSum (fun n => Real.exp (-1)*(Real.exp 1)^n / (n.factorial:ℝ))
      (Real.exp (Real.exp 1-1)) := by
    have H : HasSum (fun n : ℕ => (Real.exp 1)^n / (n.factorial:ℝ)) (Real.exp (Real.exp 1)) := by
      simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (Real.exp 1)
    have HH := H.mul_left (Real.exp (-1))
    rw [← Real.exp_add,show -1+Real.exp 1=Real.exp 1-1 by ring] at HH
    simpa only [mul_div_assoc] using HH
  have hGi : Integrable G (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [G,NNReal.coe_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hg] using hs.summable
  have hGm : Measurable G := .of_discrete
  have hG : Integrable (G ∘ L) P := (integrable_map_measure hGm.aestronglyMeasurable hLm.aemeasurable).mp
    (hMap.symm ▸ hGi)
  have H : (fun ω => Real.exp (C ω)) = G ∘ L := by
    funext ω
    simp only [Function.comp_apply,G,hLC]
  refine ⟨H.symm ▸ hG,?_⟩
  rw [H]
  change (∫ ω,G (L ω) ∂P) = _
  rw [← integral_map hLm.aemeasurable hGm.aestronglyMeasurable,hMap,integral_poissonMeasure]
  simpa only [NNReal.coe_one,smul_eq_mul,hg] using hs.tsum_eq
