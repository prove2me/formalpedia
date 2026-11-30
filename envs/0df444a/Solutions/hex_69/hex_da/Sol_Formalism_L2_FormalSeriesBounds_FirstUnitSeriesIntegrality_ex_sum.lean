-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:12.630004+00:00
-- url     : https://prove2.me/submissions/9782b789-2c6c-497c-a59f-d72926fefe29

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_18.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_add
import Theorems.hex_fd.hex_10.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_zero
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution {σ ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ C) (hf : ∀ i, constantCoeff (f i) = 0) :
    ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, Finset.prod_empty]
    exact ex_zero
  · intro i s hi ih
    have h0 : constantCoeff (∑ j ∈ s, f j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => hf j
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ex_add _ _ (hf i) h0, ih]
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
