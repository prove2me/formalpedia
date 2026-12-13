-- Prove2me | solution 1 for RefractedLevy2010.Bridges.independentFiniteFamilyLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:42:06.699093+00:00
-- url     : https://prove2.me/submissions/3741ac32-39a7-4c15-a7c1-28e01ec0da27

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal ComplexConjugate
noncomputable section

private theorem charLimit {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → Ω → E) (G : Ω → E) (hF : ∀ n,AEMeasurable (F n) P) (hG : AEMeasurable G P)
    (hLim : ∀ᵐ ω ∂P,Tendsto (fun n => F n ω) atTop (𝓝 (G ω)))
    (L : StrongDual ℝ E) :
    Tendsto (fun n => charFunDual (P.map (F n)) L) atTop (𝓝 (charFunDual (P.map G) L)) := by
  let C (x : E) := Complex.exp ((L x : ℂ)*Complex.I)
  have hc : Continuous C := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  have hEq (g : Ω → E) (hm : AEMeasurable g P) :
      charFunDual (P.map g) L=∫ ω,C (g ω) ∂P := by
    rw [charFunDual_apply,integral_map hm hc.measurable.aestronglyMeasurable]
  simp_rw [hEq _ hG,fun n => hEq _ (hF n)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (hc.measurable.comp_aemeasurable (hF n)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => .of_forall fun ω => by simp [C,Complex.norm_exp]
  · exact hLim.mono fun ω h => hc.continuousAt.tendsto.comp h

theorem solution {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → ι → Ω → ℝ) (G : ι → Ω → ℝ)
    (hF : ∀ n i,AEMeasurable (F n i) P) (hG : ∀ i,AEMeasurable (G i) P)
    (hI : ∀ n,iIndepFun (F n) P)
    (hLim : ∀ i,∀ᵐ ω ∂P,Tendsto (fun n => F n i ω) atTop (𝓝 (G i ω))) :
    iIndepFun G P := by
  rw [iIndepFun_iff_charFunDual_pi hG]
  intro L
  have hj : Tendsto (fun n => charFunDual (P.map (fun ω i => F n i ω)) L) atTop
      (𝓝 (charFunDual (P.map (fun ω i => G i ω)) L)) :=
    charLimit P (fun n ω i => F n i ω) (fun ω i => G i ω)
      (fun n => aemeasurable_pi_lambda _ (hF n)) (aemeasurable_pi_lambda _ hG)
      ((ae_all_iff.mpr hLim).mono fun _ h => tendsto_pi_nhds.mpr h) L
  have hProd : Tendsto
      (fun n => ∏ i,charFunDual (P.map (F n i)) (L.comp (.single ℝ (fun _ => ℝ) i)))
      atTop (𝓝 (∏ i,charFunDual (P.map (G i)) (L.comp (.single ℝ (fun _ => ℝ) i)))) :=
    tendsto_finsetProd _ fun i _ => charLimit P (fun n => F n i) (G i)
      (fun n => hF n i) (hG i) (hLim i) (L.comp (.single ℝ (fun _ => ℝ) i))
  have hE (n : ℕ) := (iIndepFun_iff_charFunDual_pi (hF n)).mp (hI n) L
  exact tendsto_nhds_unique hj (hProd.congr fun n => (hE n).symm)
