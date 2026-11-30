-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.biInt_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:56:50.548721+00:00
-- url     : https://prove2.me/submissions/236a34d5-a2be-408a-bc44-37d9431d157a

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_0a.hex_b3.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_sum_range_list
import Theorems.hex_b7.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_lg_sumL
import Theorems.hex_e3.hex_10.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_pt_eq_of_lg
import Theorems.hex_00.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_hAt_self
import Theorems.hex_c9.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_col_left
import Theorems.hex_b6.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_col_right
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_1b.hex_11.Thm_Formalism_L2_FormalSeriesBounds_IsIU_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_35.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_add
import Theorems.hex_ce.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_VP_good_sumL
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_subst_inCol
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul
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
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
theorem _root_.solution (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0) :
    SelfConjCharts.BiInt (Y.rawSelf p) V := by
  intro τ _ n a s c ha hs hc hlg
  have gp : ∀ {b : Fin 2 × Fin dd → MvPowerSeries τ C}, SelfConjCharts.IsPt V b → ∀ col : Fin 2,
      VP.GoodPt V (fun x => b (col, x)) :=
    fun hb col => ⟨fun x => (hb (col, x)).1, fun x => (hb (col, x)).2⟩
  have cc0 : ∀ {b : Fin 2 × Fin dd → MvPowerSeries τ C}, SelfConjCharts.IsPt V b → ∀ q,
      MvPowerSeries.constantCoeff (b q) = 0 :=
    fun hb q => (hb q).1
  have hsum : ∀ col : Fin 2,
      (fun x => s (col, x)) = VP.sumL Y ((List.range n).map fun k x => a k (col, x)) := by
    intro col
    have hl : ∀ b ∈ (List.range n).map (fun k x => a k (col, x)), VP.GoodPt V b := by
      intro b hb
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
      exact gp (ha k) col
    apply pt_eq_of_lg Y (gp hs col).1 (VP.good_sumL Y _ hl).1
    intro i
    rw [lg_sumL Y i _ hl, List.map_map]
    have h := hlg (col, i)
    change MvPowerSeries.subst s (inCol col (un1 (Y.lg i))) =
      ∑ k ∈ Finset.range n, MvPowerSeries.subst (a k) (inCol col (un1 (Y.lg i))) at h
    have h2 : ∀ k, MvPowerSeries.subst (a k) (inCol col (un1 (Y.lg i))) =
        MvPowerSeries.subst (fun x => a k (col, x)) (un1 (Y.lg i)) :=
      fun k => subst_inCol (cc0 (ha k)) col _
    rw [subst_inCol (cc0 hs)] at h
    simp only [h2] at h
    rw [h, sum_range_list]
    rfl
  constructor
  · have e : ∑ k ∈ Finset.range n, SelfConjCharts.hAt (Y.rawSelf p) (a k) c - SelfConjCharts.hAt (Y.rawSelf p) s c =
        ∑ col : Fin 2, (∑ k ∈ Finset.range n, VP.hAt Y (fun x => a k (col, x)) (fun x => c (col, x)) -
          VP.hAt Y (fun x => s (col, x)) (fun x => c (col, x))) := by
      rw [Finset.sum_congr rfl fun k _ => hAt_self Y p (a k) c (cc0 (ha k)) (cc0 hc),
        hAt_self Y p s c (cc0 hs) (cc0 hc), Finset.sum_comm, ← Finset.sum_sub_distrib]
    have h0 := col_left Y n (fun k x => a k (0, x)) (fun k => gp (ha k) 0) (gp hs 0) (gp hc 0) (hsum 0)
    have h1 := col_left Y n (fun k x => a k (1, x)) (fun k => gp (ha k) 1) (gp hs 1) (gp hc 1) (hsum 1)
    rw [e, Fin.sum_univ_two, VP.exp_add h0.2 h1.2]
    exact h0.1.mul h1.1
  · have e : ∑ k ∈ Finset.range n, SelfConjCharts.hAt (Y.rawSelf p) c (a k) - SelfConjCharts.hAt (Y.rawSelf p) c s =
        ∑ col : Fin 2, (∑ k ∈ Finset.range n, VP.hAt Y (fun x => c (col, x)) (fun x => a k (col, x)) -
          VP.hAt Y (fun x => c (col, x)) (fun x => s (col, x))) := by
      rw [Finset.sum_congr rfl fun k _ => hAt_self Y p c (a k) (cc0 hc) (cc0 (ha k)),
        hAt_self Y p c s (cc0 hc) (cc0 hs), Finset.sum_comm, ← Finset.sum_sub_distrib]
    have h0 := col_right Y n (fun k x => a k (0, x)) (fun k => gp (ha k) 0) (gp hs 0) (gp hc 0) (hsum 0)
    have h1 := col_right Y n (fun k x => a k (1, x)) (fun k => gp (ha k) 1) (gp hs 1) (gp hc 1) (hsum 1)
    rw [e, Fin.sum_univ_two, VP.exp_add h0.2 h1.2]
    exact h0.1.mul h1.1
end Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
