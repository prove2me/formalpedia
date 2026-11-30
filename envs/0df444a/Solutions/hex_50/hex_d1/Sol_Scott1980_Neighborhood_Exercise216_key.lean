-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise216.key
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:07:45.160736+00:00
-- url     : https://prove2.me/submissions/6103949c-84d7-4bfb-bb65-bc7fee77ba3f

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_02.hex_57.Def_Scott1980_Neighborhood_Exercise216
import Theorems.hex_c4.hex_a4.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_mono
import Theorems.hex_c0.hex_5f.Thm_Scott1980_Neighborhood_Example23_eq_botElt_of_le
import Theorems.hex_45.hex_81.Thm_Scott1980_Neighborhood_Example23_scan_append_falseFalse
import Theorems.hex_c4.hex_d3.Thm_Scott1980_Neighborhood_Example23_scan_append_falseTrue
import Theorems.hex_3a.hex_44.Thm_Scott1980_Neighborhood_Example23_scan_append_true
import Theorems.hex_74.hex_15.Thm_Scott1980_Neighborhood_ExampleB_sigmaBot_le_iff
import Theorems.hex_58.hex_cb.Thm_Scott1980_Neighborhood_ExampleB_sigmaElt_append
import Theorems.hex_e1.hex_ec.Thm_Scott1980_Neighborhood_ExampleB_sigmaElt_bot
import Theorems.hex_47.hex_ce.Thm_Scott1980_Neighborhood_ExampleB_sigmaElt_nil
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise216
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise216
theorem _root_.solution (g : ApproximableMap B Example23.T) (hg : SatisfiesParityEquations g) :
    ∀ σ : Str, g.toElementMap (sigmaElt σ B.bot) = Example23.valElt (Example23.scan σ)
  | [] => by
      rw [sigmaElt_nil]
      have h1 : g.toElementMap B.bot ≤ Example23.trueElt := by
        have hm := g.toElementMap_mono (B.bot_le (sigmaElt [true] B.bot))
        rwa [hg.one] at hm
      have h2 : g.toElementMap B.bot ≤ Example23.falseElt := by
        have hm := g.toElementMap_mono (B.bot_le (sigmaElt [false, true] B.bot))
        rwa [hg.zeroOne] at hm
      exact Example23.eq_botElt_of_le h1 h2
  | [false] => by
      have hbase : g.toElementMap B.bot = Example23.botElt := by
        have h0 := solution g hg []
        rwa [sigmaElt_nil] at h0
      have hb : sigmaElt [false] B.bot ≤ sigmaElt [false, false] B.bot := by
        rw [sigmaElt_bot, sigmaElt_bot]
        exact (sigmaBot_le_iff _ _).mpr ⟨[false], rfl⟩
      have hm : g.toElementMap (sigmaElt [false] B.bot) ≤ Example23.botElt := by
        have := g.toElementMap_mono hb
        rwa [hg.zeroZero, hbase] at this
      have hm2 : Example23.botElt ≤ g.toElementMap (sigmaElt [false] B.bot) :=
        Example23.botElt_le _
      exact (le_antisymm hm hm2).trans rfl
  | (true :: t) => by
      rw [show (true :: t : Str) = [true] ++ t from rfl, sigmaElt_append, hg.one,
        Example23.scan_append_true]
      rfl
  | (false :: true :: t) => by
      rw [show (false :: true :: t : Str) = [false, true] ++ t from rfl, sigmaElt_append,
        hg.zeroOne, Example23.scan_append_falseTrue]
      rfl
  | (false :: false :: t) => by
      rw [show (false :: false :: t : Str) = [false, false] ++ t from rfl, sigmaElt_append,
        hg.zeroZero, solution g hg t, Example23.scan_append_falseFalse]
end Scott1980.Neighborhood.Exercise216
