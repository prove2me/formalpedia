-- Prove2me | solution 1 for OTSensitivity.Consist.eq_82
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:48:43.098914+00:00
-- url     : https://prove2.me/submissions/93c02a3c-3c2a-466e-88fd-a62d0340e9ae

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation
import Theorems.hex_3f.hex_a0.Thm_OTSensitivity_Consist_eq_83
import Theorems.hex_e3.hex_79.Thm_OTSensitivity_Consist_cell_convergence
import Theorems.hex_83.hex_84.Thm_OTSensitivity_Consist_eq_86
import Theorems.hex_86.hex_64.Thm_OTSensitivity_Consist_null_cell_limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSC82

open OTSensitivity.Consist

/-- The filtered sum of (83) equals the unfiltered sum, since null cells contribute `0`. -/
lemma sum_filter_eq_sum {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (π : Measure (𝒳 × 𝒴)) {n : ℕ} (C : Fin n → Set 𝒳) :
    ∑ h ∈ Finset.univ.filter (fun h => π.fst (C h) ≠ 0),
        π.fst (C h) * RWPI.SqrtLasso.transportCost k π.snd (cellLaw π (C h)) =
      ∑ h, π.fst (C h) * RWPI.SqrtLasso.transportCost k π.snd (cellLaw π (C h)) := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs with hh
  · rfl
  · push Not at hh; rw [hh, zero_mul]

end OTSC82

open OTSensitivity.Consist OTSC82 in
theorem solution {𝒳 𝒴 : Type*}
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : IsCost k)
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha : IsSeparateCostBound k a₁ a₂)
    (πs : ℕ → ProbabilityMeasure (𝒳 × 𝒴)) (π : ProbabilityMeasure (𝒳 × 𝒴))
    (hπ : Tendsto πs atTop (𝓝 π))
    (h73 : MomentConvergence a₁ a₂ (fun N => (πs N : Measure (𝒳 × 𝒴))) (π : Measure (𝒳 × 𝒴)))
    {n : ℕ} (C : Fin n → Set 𝒳) (hC : IsFinitePartition C)
    (hCπ : ∀ h, (π : Measure (𝒳 × 𝒴)).fst (frontier (C h)) = 0)
    (κs : ℕ → Kernel 𝒳 𝒴)
    (hκs : ∀ N, IsCondDistrib (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (cellSigma C) (κs N))
    (κ : Kernel 𝒳 𝒴) (hκ : IsCondDistrib (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (cellSigma C) κ) :
    Tendsto (fun N => xi k (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (κs N)) atTop
      (𝓝 (xi k (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd κ)) := by
  have hN : ∀ N, xi k (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (κs N) =
      ∑ h, (πs N : Measure (𝒳 × 𝒴)).fst (C h) *
        RWPI.SqrtLasso.transportCost k (πs N : Measure (𝒳 × 𝒴)).snd
          (cellLaw (πs N : Measure (𝒳 × 𝒴)) (C h)) := by
    intro N
    rw [OTSensitivity.Consist.eq_83 k hk _ C hC (κs N) (hκs N), sum_filter_eq_sum]
  have h0 : xi k (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd κ =
      ∑ h, (π : Measure (𝒳 × 𝒴)).fst (C h) *
        RWPI.SqrtLasso.transportCost k (π : Measure (𝒳 × 𝒴)).snd
          (cellLaw (π : Measure (𝒳 × 𝒴)) (C h)) := by
    rw [OTSensitivity.Consist.eq_83 k hk _ C hC κ hκ, sum_filter_eq_sum]
  simp_rw [hN, h0]
  refine tendsto_finsetSum _ fun h _ => ?_
  by_cases hz : (π : Measure (𝒳 × 𝒴)).fst (C h) = 0
  · rw [hz, zero_mul]
    exact OTSensitivity.Consist.null_cell_limit k hk a₁ a₂ ha πs π hπ h73 (C h) (hC.1 h)
      (hCπ h) hz
  · have hmass := (OTSensitivity.Consist.cell_convergence πs π hπ (C h) (hC.1 h) (hCπ h)).2.1
    have hK := OTSensitivity.Consist.eq_86 k hk a₁ a₂ ha πs π hπ h73 (C h) (hC.1 h) (hCπ h) hz
    exact ENNReal.Tendsto.mul hmass (Or.inl hz) hK (Or.inr (measure_ne_top _ _))
