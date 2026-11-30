-- Prove2me | solution 1 for Kyprianou.Ch05.compactMomentWeightedUpperRay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:55:27.515697+00:00
-- url     : https://prove2.me/submissions/a473ae50-b40c-4d26-997e-bd358f035779

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_91.hex_9d.Thm_Kyprianou_Ch05_compactMomentContinuousTest
import Theorems.hex_5b.hex_3b.Thm_Kyprianou_Ch05_compactContinuousWeightedRay
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false
/-- Compact moments imply the weighted-ray limit through continuous tests. -/
theorem solution
    {I : Type} (l : Filter I) (N : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i, N i univ ≠ ⊤) (hfinR : R univ ≠ ⊤)
    (hs : ∀ i, ∀ᵐ z ∂(N i), z ∈ Icc (0 : Real) 1)
    (hsR : ∀ᵐ z ∂ R, z ∈ Icc (0 : Real) 1)
    (hi : ∀ (i : I) (n : Nat), Integrable (fun z : Real => z^n) (N i))
    (hiR : ∀ n : Nat, Integrable (fun z : Real => z^n) R)
    (hmom : ∀ n : Nat, Tendsto (fun i => ∫ z : Real, z^n ∂(N i)) l
      (nhds (∫ z : Real, z^n ∂ R)))
    (c : Real) (hc : 0 < c) (hAtom : R {c} = 0) :
    Tendsto (fun i => ((N i).withDensity
      (fun z : Real => ENNReal.ofReal ((max z c)⁻¹)) (Ici c)).toReal) l
      (nhds (((R.withDensity
        (fun z : Real => ENNReal.ofReal ((max z c)⁻¹))) (Ici c)).toReal)) := by
  exact compactContinuousWeightedRay l N R hfin hfinR hs hsR
    (compactMomentContinuousTest l N R hfin hfinR hs hsR hi hiR hmom)
    c hc hAtom
