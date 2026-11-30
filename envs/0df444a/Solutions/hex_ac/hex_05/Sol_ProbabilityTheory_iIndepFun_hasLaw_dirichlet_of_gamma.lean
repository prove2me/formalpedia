-- Prove2me | solution 1 for ProbabilityTheory.iIndepFun.hasLaw_dirichlet_of_gamma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:25:36.918034+00:00
-- url     : https://prove2.me/submissions/3eb3914f-43cf-4c31-a318-9e8a1bf2be02

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
public import Theorems.hex_ee.hex_64.Thm_ProbabilityTheory_iIndepFun_hasLaw_sum_simplexNormalize_gamma
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}
namespace ProbabilityTheory
namespace iIndepFun
theorem _root_.solution
    (h : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (b i) r) P)
    (hb : b ∈ mvRealBetaDomain) (hr : 0 < r) :
    HasLaw (fun ω i => X i ω / ∑ j, X j ω) (dirichletMeasure b) P := by
  let : IsProbabilityMeasure (dirichletMeasure b) := isProbabilityMeasure_dirichletMeasure hb
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  let : IsProbabilityMeasure (gammaMeasure (∑ i, b i) r) :=
    isProbabilityMeasure_gammaMeasure hB hr
  exact measurePreserving_snd.fun_comp_hasLaw (h.hasLaw_sum_simplexNormalize_gamma hX hb hr)
end iIndepFun
end ProbabilityTheory
