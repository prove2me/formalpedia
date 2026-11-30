-- Prove2me | solution 1 for Kyprianou.Ch05.compactContinuousWeightedRay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:49.559346+00:00
-- url     : https://prove2.me/submissions/03e1d9ca-4420-4bd9-9fef-ca137f05a1a1

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_1d.hex_53.Thm_Kyprianou_Ch05_finiteMeasureContinuitySet
import Theorems.hex_3a.hex_7a.Thm_Kyprianou_Ch05_weightedFiniteMeasureWeak
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    {I : Type} (l : Filter I) (N : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i, N i univ ≠ ⊤) (hfinR : R univ ≠ ⊤)
    (hs : ∀ i, ∀ᵐ z ∂(N i), z ∈ Icc (0 : Real) 1)
    (hsR : ∀ᵐ z ∂ R, z ∈ Icc (0 : Real) 1)
    (hconv : ∀ f : Real → Real, Continuous f → Tendsto
      (fun i => ∫ z, f z ∂(N i)) l (nhds (∫ z, f z ∂ R)))
    (c : Real) (hc : 0 < c) (hAtom : R {c} = 0) :
    Tendsto (fun i => ((N i).withDensity
      (fun z : Real => ENNReal.ofReal ((max z c)⁻¹)) (Ici c)).toReal) l
      (nhds (((R.withDensity
        (fun z : Real => ENNReal.ofReal ((max z c)⁻¹))) (Ici c)).toReal)) := by
  obtain ⟨A,B,hA,hB,hlim⟩ := weightedFiniteMeasureWeak l N R hfin hfinR hconv c hc
  have hz : (B : Measure Real) (frontier (Ici c)) = 0 := by
    rw [frontier_Ici, hB]
    exact withDensity_absolutelyContinuous R _ hAtom
  have h := finiteMeasureContinuitySet l A B hlim (Ici c) hz
  rw [hB] at h
  apply h.congr'
  filter_upwards [] with i
  rw [hA i]
