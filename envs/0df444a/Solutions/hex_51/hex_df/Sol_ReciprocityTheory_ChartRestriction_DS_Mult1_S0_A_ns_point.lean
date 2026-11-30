-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ns_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:20.345588+00:00
-- url     : https://prove2.me/submissions/e5c64fd0-f121-4bcf-b605-d3275bd253d0

import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
import Definitions.hex_75.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NHeisInt
import Definitions.hex_51.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntStep
import Theorems.hex_cd.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_split
import Theorems.hex_99.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_gN_heis_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution (hGL : GNLower) (k r' : ℕ) {b d : ℝ} (hd : 0 ≤ d) (hdb : d ≤ b) (x : HPar k r')
    (n' : Mt k r') (hn : (Matrix.of n' : Mat k r') ∈ Nset k r') :
    ENNReal.ofReal (gN (Matrix.of (mulM ((heis0 k r' x : Mt k (1 + r')), levM k r' n')) : Mat k (1 + r')) ^ (-b)) ≤
      ENNReal.ofReal ((1 + ∑ i, Complex.normSq (x.1 i) + x.2 ^ 2) ^ (-(d / 2))) *
        ENNReal.ofReal (gN (Matrix.of n' : Mat k r') ^ (-(b - d))) := by
  have hS : 0 ≤ ∑ i, Complex.normSq (x.1 i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hm : (Matrix.of (mulM ((heis0 k r' x : Mt k (1 + r')), levM k r' n')) : Mat k (1 + r')) =
      heis0 k r' x * ιLev k 1 r' (Matrix.of n') := rfl
  rw [hm]
  have key := gN_heis_lev k r' x (Matrix.of n')
  have ha := hGL k r' _ hn.1
  exact ns_split ha (Real.sqrt_nonneg _) hS (sq_nonneg _) (by linarith) hd hdb
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
