-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.sum_inner_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T17:08:16.495307+00:00
-- url     : https://prove2.me/submissions/b7072fd8-26ef-4ae7-9cc5-e806e559c46a

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTMul
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomialStatement
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSumInnerOfRangeLe
import Definitions.hex_e2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmoothStatement
import Definitions.hex_3a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerIntegralEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3

theorem solution {X U ι : Type} [MeasurableSpace X] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [Fintype ι] (ν : Measure X) (f : X → ℂ) (ρ : X → U →L[ℂ] U) (e : ι → U) (T : U →L[ℂ] U)
    (h : ∀ v, Integrable (fun x => f x • ρ x v) ν ∧ T v = ∫ x, f x • ρ x v ∂ν) :
    ∑ j, ⟪e j, T (e j)⟫_ℂ = ∫ x, f x * ∑ j, ⟪e j, ρ x (e j)⟫_ℂ ∂ν := by
  have h1 : ∀ j, ⟪e j, T (e j)⟫_ℂ = ∫ x, ⟪e j, f x • ρ x (e j)⟫_ℂ ∂ν := fun j => by
    rw [(h (e j)).2, integral_inner (h (e j)).1]
  simp only [h1]
  rw [← integral_finsetSum _ fun j _ => (h (e j)).1.const_inner (e j)]
  simp only [inner_smul_right, Finset.mul_sum]
