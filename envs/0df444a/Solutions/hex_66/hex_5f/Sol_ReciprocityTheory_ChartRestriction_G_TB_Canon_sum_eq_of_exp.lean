-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.Canon.sum_eq_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:57:46.235339+00:00
-- url     : https://prove2.me/submissions/152f58da-a05b-4fba-b872-1d6e699f7c34

import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Definitions.hex_94.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_DofComm
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_57.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonB
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d4.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_nil
import Theorems.hex_39.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_inj
import Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_zero
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.Canon
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf
variable {k : Type} [CommRing k] {d n l : ℕ}
variable [Algebra ℚ k]
namespace ReciprocityTheory.ChartRestriction.G.TB.Canon
theorem _root_.solution (a b : List (PS k n d)) (ha : ∀ x ∈ a, constantCoeff x = 0) (hb : ∀ x ∈ b, constantCoeff x = 0)
    (h : (a.map (FB.expS k)).prod = (b.map (FB.expS k)).prod) : a.sum = b.sum := by
  have key : ∀ a : List (PS k n d), (∀ x ∈ a, constantCoeff x = 0) →
      constantCoeff a.sum = 0 ∧ FB.expS k a.sum = (a.map (FB.expS k)).prod := fun a ha => by
    induction a with
    | nil => exact ⟨map_zero _, WickVanishing.exp_zero⟩
    | cons x a ih =>
      obtain ⟨c, e⟩ := ih fun y hy => ha y (List.mem_cons_of_mem _ hy)
      have hx := ha x List.mem_cons_self
      exact ⟨by rw [List.sum_cons, map_add, hx, c, add_zero], by
        rw [List.sum_cons, WickVanishing.gt_expS_add _ _ hx c, e]; rfl⟩
  exact WickVanishing.exp_inj (key a ha).1 (key b hb).1 ((key a ha).2.trans (h.trans (key b hb).2.symm))
end ReciprocityTheory.ChartRestriction.G.TB.Canon
