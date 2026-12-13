-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativePoissonLaplaceFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:14.977926+00:00
-- url     : https://prove2.me/submissions/45051cc1-2df8-4272-a3f6-c5e48aba3fed

import Mathlib
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Theorems.hex_8b.hex_9f.Thm_ProbabilityTheory_indepFun_partialPieceSum_pieceSum
import Theorems.hex_b6.hex_82.Thm_RefractedLevy2010_Bridges_negativePoissonPieceLaplace
import Theorems.hex_5a.hex_63.Thm_RefractedLevy2010_Bridges_negativePoissonRawHasSum

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped Topology ENNReal BigOperators
noncomputable section

theorem solution {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν] {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → ℝ × ℝ}
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hneg : ∀ z,f z≤0)
    (hPf : ∀ᵐ ω ∂P,Integrable f (poissonRandomMeasure K J ω))
    (hI : Integrable (fun z => Real.exp (f z)-1) (volume.prod ν))
    (hM : AEMeasurable (fun ω => ∫ z,f z ∂poissonRandomMeasure K J ω) P) :
    (∫ ω,Real.exp (∫ z,f z ∂poissonRandomMeasure K J ω) ∂P) =
    Real.exp (∫ z, (Real.exp (f z)-1) ∂(volume.prod ν)) := by
  let μ := (volume : Measure ℝ).prod ν
  let g (z : ℝ × ℝ) := Real.exp (f z)-1
  let u (k : ℕ) (ω : Ω) := pieceSum K J f k ω
  let c (k : ℕ) := ∫ z in prmPiece μ k,g z ∂μ
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range n,u k ω
  have hu (k : ℕ) : Measurable (u k) :=
    measurable_pieceSum (hd.measurable_count k) (hd.measurable_point k) hf
  have hS (n : ℕ) : Measurable (S n) := Finset.measurable_sum _ fun k _ => hu k
  have hUn (n : ℕ) (ω : Ω) : u n ω≤0 := Finset.sum_nonpos fun i _ => hneg _
  have hSn (n : ℕ) (ω : Ω) : S n ω≤0 := Finset.sum_nonpos fun k _ => hUn k ω
  have huI (n : ℕ) : Integrable (fun ω => Real.exp (u n ω)) P := by
    apply (integrable_const (1:ℝ)).mono' (hu n).exp.aestronglyMeasurable
    exact .of_forall fun ω => by simp [abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff.mpr (hUn n ω)]
  have hSI (n : ℕ) : Integrable (fun ω => Real.exp (S n ω)) P := by
    apply (integrable_const (1:ℝ)).mono' (hS n).exp.aestronglyMeasurable
    exact .of_forall fun ω => by simp [abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff.mpr (hSn n ω)]
  have hCalc (n : ℕ) : (∫ ω,Real.exp (S (n+1) ω) ∂P) =
      Real.exp (∑ k ∈ Finset.range (n+1),c k) := by
    induction n with
    | zero =>
      simpa [S,u,c,g,μ] using Bridges.negativePoissonPieceLaplace hd f hf hneg 0
    | succ n ih =>
      have hi := (indepFun_partialPieceSum_pieceSum hd hf n).comp
        Real.continuous_exp.measurable Real.continuous_exp.measurable
      have HE : (∫ ω,Real.exp (S (n+1) ω)*Real.exp (u (n+1) ω) ∂P) =
          (∫ ω,Real.exp (S (n+1) ω) ∂P)*(∫ ω,Real.exp (u (n+1) ω) ∂P) :=
        hi.integral_mul_eq_mul_integral (hSI _).aestronglyMeasurable (huI _).aestronglyMeasurable
      have Hs (ω : Ω) : S (n+1+1) ω=S (n+1) ω+u (n+1) ω := Finset.sum_range_succ _ _
      change (∫ ω,Real.exp (S (n+1+1) ω) ∂P)=Real.exp (∑ k ∈ Finset.range (n+1+1),c k)
      have hP : (∫ ω,Real.exp (u (n+1) ω) ∂P) = Real.exp (c (n+1)) :=
        Bridges.negativePoissonPieceLaplace hd f hf hneg (n+1)
      calc
        _ = (∫ ω,Real.exp (S (n+1) ω)*Real.exp (u (n+1) ω) ∂P) := by
          exact integral_congr_ae (.of_forall fun ω => by simp only [Hs,Real.exp_add])
        _ = _ := by
          rw [HE,ih,hP,← Real.exp_add]
          exact congrArg Real.exp (Finset.sum_range_succ c (n+1)).symm
  have hC : HasSum c (∫ z,g z ∂μ) := by
    have hu : (⋃ k,prmPiece μ k)=univ := iUnion_prmPiece
    have H := hasSum_integral_iUnion (fun _ => measurableSet_prmPiece)
      (pairwise_disjoint_prmPiece (m := μ))
      (show IntegrableOn g (⋃ k,prmPiece μ k) μ by simpa only [hu,integrableOn_univ] using hI)
    simpa only [hu,setIntegral_univ] using H
  have hLeft : Tendsto (fun n => ∫ ω,Real.exp (S (n+1) ω) ∂P) atTop
      (𝓝 (∫ ω,Real.exp (∫ z,f z ∂poissonRandomMeasure K J ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => (hSI _).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall fun ω => by simp [abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff.mpr (hSn (n+1) ω)]
    · filter_upwards [hPf] with ω hw
      exact Real.continuous_exp.continuousAt.tendsto.comp
        ((Bridges.negativePoissonRawHasSum K J ω μ f hf hneg hw).tendsto_sum_nat.comp
          (tendsto_add_atTop_nat 1))
  have hRight := Real.continuous_exp.continuousAt.tendsto.comp
    (hC.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact tendsto_nhds_unique hLeft (hRight.congr fun n => (hCalc n).symm)
