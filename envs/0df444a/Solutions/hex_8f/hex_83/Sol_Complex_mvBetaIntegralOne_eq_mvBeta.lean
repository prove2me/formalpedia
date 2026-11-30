-- Prove2me | solution 1 for Complex.mvBetaIntegralOne_eq_mvBeta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:27:12.17876+00:00
-- url     : https://prove2.me/submissions/cb7695a8-b398-4e39-89bb-6ee3f7b82821

module
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Pi
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_47.hex_64.Def_Dirichlet_Beta_Complex_Integral
public import Theorems.hex_5f.hex_8f.Thm_Complex_mvBetaIntegral_eq_mvBeta
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply



set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
open MeasureTheory MeasurableEquiv
namespace Complex
theorem _root_.solution {n : ℕ} {b : Fin n → ℂ} (hb : ∀ i, 0 < (b i).re) :
    mvBetaIntegralOne b = mvBeta (Fin.cons 1 b) := by
  simpa [mvBetaIntegralOne, mvBetaIntegral] using
    (mvBetaIntegral_eq_mvBeta (b₀ := (1 : ℂ)) (b := b) (by norm_num) hb)
end Complex
