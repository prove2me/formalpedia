-- Prove2me | solution 1 for coveringNumber_euclideanBall_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:49.044931+00:00
-- url     : https://prove2.me/submissions/9f3b1d69-e631-4055-85ba-911bc5ae557c

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_fc.hex_cb.Thm_isENet_of_maximal
import Theorems.hex_08.hex_64.Thm_WithTop_untop_of_lt_top
import Theorems.hex_64.hex_f8.Thm_packing_card_bound
import Theorems.hex_c0.hex_ef.Thm_exists_maximal_packing

set_option autoImplicit false
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem _root_.solution {R eps : ℝ} (hR : 0 ≤ R) (heps : 0 < eps) :
    ((coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι))).untop
        (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded heps
          (euclideanBall_totallyBounded R))) : ℝ) ≤
    (1 + 2 * R / eps) ^ Fintype.card ι := by
  have htb := euclideanBall_totallyBounded (ι := ι) R
  -- Get a maximal packing, which is also an ε-net
  obtain ⟨t, ht_pack, ht_max⟩ := exists_maximal_packing eps heps htb
  -- The maximal packing is an ε-net
  have ht_net : IsENet t eps (euclideanBall R) := isENet_of_maximal (le_of_lt heps) ht_max
  -- The covering number is at most t.card
  have hcov_le : coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι)) ≤ t.card :=
    coveringNumber_le_card ht_net
  -- By the packing bound, t.card ≤ (1 + 2R/ε)^d
  have hpack_bound : (t.card : ℝ) ≤ (1 + 2 * R / eps) ^ Fintype.card ι :=
    packing_card_bound hR heps ht_pack
  -- Extract the natural number from the covering number
  have htop : coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι)) < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded heps htb
  obtain ⟨n, hn⟩ := WithTop.untop_of_lt_top htop
  simp only [hn]
  -- n ≤ t.card from hcov_le, and t.card ≤ bound from hpack_bound
  have hn_le_card : n ≤ t.card := by
    rw [hn] at hcov_le
    exact WithTop.coe_le_coe.mp hcov_le
  calc (n : ℝ) ≤ t.card := by exact_mod_cast hn_le_card
    _ ≤ (1 + 2 * R / eps) ^ Fintype.card ι := hpack_bound
