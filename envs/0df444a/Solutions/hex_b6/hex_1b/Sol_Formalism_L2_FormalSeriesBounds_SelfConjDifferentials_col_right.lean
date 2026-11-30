-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.col_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:44.990134+00:00
-- url     : https://prove2.me/submissions/5be6b68d-74c5-4705-8b7d-92be037751ab

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_ab.hex_f7.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_exp_sum_range
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_47.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_VP_biadd_right
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_35.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_add
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_b1.hex_79.Thm_Formalism_L2_FormalSeriesBounds_rtj_mvExp_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
theorem _root_.solution (Y : FBChart C V O dd) {τ : Type} (n : ℕ) (a : ℕ → Fin dd → MvPowerSeries τ C)
    {s c : Fin dd → MvPowerSeries τ C} (ha : ∀ k, VP.GoodPt V (a k)) (hs : VP.GoodPt V s) (hc : VP.GoodPt V c)
    (hsum : s = VP.sumL Y ((List.range n).map a)) :
    IntS V (mvExp (∑ k ∈ Finset.range n, VP.hAt Y c (a k) - VP.hAt Y c s)) ∧
      MvPowerSeries.constantCoeff (∑ k ∈ Finset.range n, VP.hAt Y c (a k) - VP.hAt Y c s) = 0 := by
  obtain ⟨U, hU, e⟩ := VP.biadd_right Y hc ((List.range n).map a) (by
    intro b hb
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
    exact ha k)
  rw [← hsum, List.map_map] at e
  have c1 : ∀ k, MvPowerSeries.constantCoeff (VP.hAt Y c (a k)) = 0 := fun k => VP.cc_hAt Y hc.1 (ha k).1
  have c2 : MvPowerSeries.constantCoeff (VP.hAt Y c s) = 0 := VP.cc_hAt Y hc.1 hs.1
  have cS : MvPowerSeries.constantCoeff (∑ k ∈ Finset.range n, VP.hAt Y c (a k)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => c1 k
  have c2' : MvPowerSeries.constantCoeff (-VP.hAt Y c s) = 0 := by rw [map_neg, c2, neg_zero]
  have hU' : mvExp (∑ k ∈ Finset.range n, VP.hAt Y c (a k)) = mvExp (VP.hAt Y c s) * U := by
    rw [exp_sum_range (fun k => VP.hAt Y c (a k)) c1 n, e]
    rfl
  have inv : mvExp (VP.hAt Y c s) * mvExp (-VP.hAt Y c s) = 1 := by
    rw [← VP.exp_add c2 c2', add_neg_cancel, rtj_mvExp_zero]
  have key : mvExp (∑ k ∈ Finset.range n, VP.hAt Y c (a k) - VP.hAt Y c s) = U := by
    rw [sub_eq_add_neg, VP.exp_add cS c2', hU', mul_comm (mvExp (VP.hAt Y c s)) U, mul_assoc, inv, mul_one]
  refine ⟨?_, by rw [map_sub, cS, c2, sub_zero]⟩
  rw [key]
  exact hU.1
end Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
