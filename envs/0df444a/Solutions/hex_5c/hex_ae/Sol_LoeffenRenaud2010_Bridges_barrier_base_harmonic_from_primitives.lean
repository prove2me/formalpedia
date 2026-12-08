-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_base_harmonic_from_primitives
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:13:56.904044+00:00
-- url     : https://prove2.me/submissions/14b249e5-396c-44d4-8795-a001cb1d6bc5

import Theorems.hex_89.hex_c2.Thm_LoeffenRenaud2010_Bridges_actual_affine_generator_mean_rate
import Theorems.hex_35.hex_e6.Thm_LoeffenRenaud2010_Bridges_actual_generator_add_scaled
import Theorems.hex_cc.hex_cf.Thm_LoeffenRenaud2010_Bridges_barrier_base_global_primitive_expansion
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K x : ℝ) :
    let I := LoeffenRenaud2010.integratedScale W
    let J := fun y => ∫ z in (0 : ℝ)..y, I z
    DifferentiableAt ℝ I x → DifferentiableAt ℝ J x →
    (X.σ = 0 ∨ (ContDiffAt ℝ 2 I x ∧ ContDiffAt ℝ 2 J x)) →
    X.GeneratorIntegrable I x → X.GeneratorIntegrable J x →
    X.generator I x-q*I x=1 → X.generator J x-q*J x=x →
    X.GeneratorIntegrable (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x ∧
    X.generator (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x -
      q*(LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K x) = 0 := by
  dsimp only
  let I := LoeffenRenaud2010.integratedScale W
  let J := fun y => ∫ z in (0 : ℝ)..y, I z
  let m := LoeffenRenaud2010.meanRate X
  intro hi hj hσ hiI hjI hresI hresJ
  let A := fun y : ℝ => S+K*y
  let a := S*q-K*m
  let b := K*q
  let G := fun y => A y+a*I y
  let H := LoeffenRenaud2010.base W q m S K
  have hc : ContDiffAt ℝ 2 A x := by dsimp [A]; fun_prop
  have hG : DifferentiableAt ℝ G x := (hc.differentiableAt (by norm_num)).add (hi.const_mul a)
  have he : H = (fun y => G y+b*J y) :=
    LoeffenRenaud2010.Bridges.barrier_base_global_primitive_expansion W q m S K hW.2.2.1 hW.1
  obtain ⟨hAI,hAg⟩ := LoeffenRenaud2010.Bridges.actual_affine_generator_mean_rate X hmean S K x
  obtain ⟨hGI,hGg⟩ := LoeffenRenaud2010.Bridges.actual_generator_add_scaled X A I a x
    (hc.differentiableAt (by norm_num)) hi (hσ.imp_right (fun h => ⟨hc,h.1⟩)) hAI hiI
  obtain ⟨hHI,hHg⟩ := LoeffenRenaud2010.Bridges.actual_generator_add_scaled X G J b x hG hj
    (hσ.imp_right (fun h => ⟨hc.add (contDiffAt_const.mul h.1),h.2⟩)) hGI hjI
  change X.GeneratorIntegrable H x ∧ X.generator H x-q*H x=0
  rw [he]
  refine ⟨hHI,?_⟩
  rw [hHg,hGg,hAg,show X.generator I x = 1+q*I x by linarith,
    show X.generator J x = x+q*J x by linarith]
  dsimp [m,A,a,b,G]
  ring
