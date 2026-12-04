-- Prove2me | solution 1 for GlobalTheory.PositivityModel.isPsEff_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:52:33.555497+00:00
-- url     : https://prove2.me/submissions/15dfcba2-69cc-4684-b1f1-0b7f2ca1d7cd

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_IsAmpleLB_exists_hasNonzeroSec
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_IsBig_of_cls_eq
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_IsPsEff_exists_hasNonzeroSec
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_1f.hex_8b.Thm_GlobalTheory_ProjCoh_subsingleton_coh_zero
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PositivityModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L N A : LB X}
open ProjSpace
variable (k) (D : ℕ)
namespace GlobalTheory.PositivityModel
theorem _root_.solution (n : ℤ) : IsPsEff (lbZPow (O1 k (D + 1)) n) ↔ 0 ≤ n := by
  have hO := O1_isLB k (D + 1)
  have hA := isAmple_projective_O_one k (D + 1)
  have := isNoetherian_of_isProjOver (isProjOver_str k (D + 1))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hn
    obtain ⟨r, hr, hs⟩ := h.exists_hasNonzeroSec hA (m := 2) one_le_two
    have hs' : HasNonzeroSec (lbZPow (O1 k (D + 1)) (r * (2 * n + 1))) :=
      hs.of_cls_eq (Twist.isLB_lbZPow hO _) (isLB_lbPow (isLB_tens (isLB_lbPow h.1 2) hO) r) (by
        rw [cls_lbPow_tens_lbPow h.1 hO, cls_lbZPow hO, cls_lbZPow hO]; module)
    have := ProjCoh.subsingleton_coh_zero k (N := D + 1) (by omega) (n := r * (2 * n + 1))
      (mul_neg_of_pos_of_neg (by exact_mod_cast hr) (by omega))
    exact not_nontrivial _ (hasNonzeroSec_iff_nontrivial.1 hs')
  · lift n to ℕ using h
    have : 0 < lbH0 k (lbPow (O1 k (D + 1)) n) := by
      rw [sectionDim_twistingSheaf_pow]; exact Nat.choose_pos (by omega)
    exact ((lineBundleHasNonzeroSection_of_globalSectionsDim_pos this).isPsEff (isLB_lbPow hO n) hA).of_cls_eq
      (Twist.isLB_lbZPow hO _) rfl
end GlobalTheory.PositivityModel
