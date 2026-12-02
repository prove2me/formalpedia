-- Prove2me | solution 1 for SeqPostedPricing.PartitionSPM.theorem_21_one_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:49.319013+00:00
-- url     : https://prove2.me/submissions/249709db-b793-4ebb-80ac-f68824144ec1

import Mathlib
import Definitions.hex_da.hex_9d.Def_SeqPostedPricing_PartitionSPM_uniformFeasible
import Definitions.hex_ca.hex_f4.Def_SeqPostedPricing_PartitionSPM_IsOptimal
import Definitions.hex_07.hex_8f.Def_SeqPostedPricing_PartitionSPM_IsRegular
import Definitions.hex_f0.hex_3f.Def_SeqPostedPricing_PartitionSPM_IsQuantilePrice
import Definitions.hex_45.hex_b7.Def_SeqPostedPricing_PartitionSPM_spmRevenue
import Definitions.hex_f0.hex_bd.Def_SeqPostedPricing_PartitionSPM_spmActive
import Definitions.hex_d3.hex_3a.Def_SeqPostedPricing_PartitionSPM_IsDecreasingOrder
import Definitions.hex_d4.hex_77.Def_SeqPostedPricing_PartitionSPM_partitionFeasible
import Theorems.hex_d5.hex_58.Thm_SeqPostedPricing_PartitionSPM_theorem_6_partition_matroid_spm
set_option autoImplicit false
open MeasureTheory Set SeqPostedPricing.PartitionSPM
theorem solution {n : ℕ}
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hreg : ∀ i, IsRegular (μ i))
    (M : Mechanism n) (hM : IsOptimal (uniformFeasible 1) μ M)
    (p : Fin n → ℝ) (hp : ∀ i ∈ spmActive μ M, IsQuantilePrice (μ i) (allocProb μ M i) (p i))
    (σ : Fin n ≃ Fin n) (hσ : IsDecreasingOrder p (spmActive μ M) σ) :
    revenue μ M ≤ Real.exp 1 / (Real.exp 1 - 1) *
      spmRevenue (uniformFeasible 1) μ p (spmActive μ M) σ := by
  classical
  have hFeas : (partitionFeasible (fun _ : Fin n => ()) (fun _ : Unit => 1)) =
      uniformFeasible 1 := by
    funext S
    apply propext
    simp [partitionFeasible, uniformFeasible]
  simpa only [hFeas] using
    (theorem_6_partition_matroid_spm (fun _ : Fin n => ()) (fun _ : Unit => 1) μ hreg M
      (by simpa only [hFeas] using hM) p hp σ hσ)
