-- Prove2me | solution 1 for Kyprianou.Ch04.finiteBandNestedCompensatedAddV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:59:41.446495+00:00
-- url     : https://prove2.me/submissions/121a858d-95dd-4770-9aac-756f9dbfd1dd

import Theorems.hex_5d.hex_3b.Thm_Kyprianou_Ch02_prmFiniteRegionMarkedIntegrableAllTimesAEV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Compensated Poisson integrals split over nested finite bands and their set differences. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : A ⊆ B)
    (hf : ν B < ⊤) (hi : Integrable (fun x : ℝ => x) (ν.restrict B))
    (t : NNReal) :
    let D (B : Set ℝ) (w : Ω) := (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    D B =ᵐ[P] D A + D (B \ A) := by
  intro D
  let C := B \ A
  have hC : MeasurableSet C := hB.diff hA
  have hu : A ∪ C = B := Set.union_diff_cancel hab
  have hd : Disjoint A C := Set.disjoint_sdiff_right
  have hc : C ⊆ B := Set.diff_subset
  have hiB : IntegrableOn (fun x : ℝ => x) B ν := hi
  have hsplit : (∫ x in B, x ∂ν) = (∫ x in A, x ∂ν) + ∫ x in C, x ∂ν := by
    rw [← hu]
    exact setIntegral_union hd hC (hiB.mono_set hab) (hiB.mono_set hc)
  filter_upwards [Kyprianou.Ch02.prmFiniteRegionMarkedIntegrableAllTimesAEV1 P ν N B hB hf]
    with w hw
  let I := Ioc (0:ℝ) (t:ℝ)
  have hu' : I ×ˢ A ∪ I ×ˢ C = I ×ˢ B := by rw [← Set.prod_union,hu]
  have hd' : Disjoint (I ×ˢ A) (I ×ˢ C) :=
    Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp hd hp.2 hq.2
  have hj := setIntegral_union hd' (measurableSet_Ioc.prod hC)
    ((hw t).mono_set (Set.prod_mono le_rfl hab))
    ((hw t).mono_set (Set.prod_mono le_rfl hc))
  rw [hu'] at hj
  change D B w = D A w + D C w
  dsimp [D]
  rw [hj,hsplit]
  ring
