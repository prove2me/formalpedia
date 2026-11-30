-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.maDens_cons_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T12:19:12.78114+00:00
-- url     : https://prove2.me/submissions/813d8cb8-1f7a-4d06-8d53-5d7d5026b3e4

import Definitions.hex_66.hex_7b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenOfPoincareLelongHyperplane
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_2d.hex_cb.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContDiffOfContDiffOnZeroOff
import Theorems.hex_64.hex_2f.Thm_ReciprocityTheory_AnForm_A_contDiff_of_contDiffOn_zero_off
import Theorems.hex_e4.hex_4d.Thm_ReciprocityTheory_AnForm_A_hessC_contDiffOn
import Theorems.hex_20.hex_74.Thm_ReciprocityTheory_AnForm_A_mdisc_contDiffOn
import Theorems.hex_a2.hex_1d.Thm_ReciprocityTheory_AnForm_A_maDens_cons_eq_zero
import Theorems.hex_14.hex_9a.Thm_ReciprocityTheory_AnForm_A_cdo_of_infty
import Theorems.hex_42.hex_41.Thm_ReciprocityTheory_AnForm_A_cdo_of_three
import Theorems.hex_16.hex_b7.Thm_P2M_ReciprocityTheory_AnForm_A_contDiffOn_re__3be3b0114f88

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution {U : Set (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    {f : (Fin (n + 1) → ℂ) → ℝ} (hf : ContDiff ℝ 3 f) (hfU : tsupport f ⊆ U)
    {φ : Fin n → (Fin (n + 1) → ℂ) → ℝ} (hφ : ∀ k, ContDiffOn ℝ ∞ (φ k) U) :
    Continuous (maDens (Fin.cons f φ)) := by
  have h : ContDiffOn ℝ (1 : ℕ) (maDens (Fin.cons f φ)) U := by
    unfold maDens
    refine contDiffOn_const.mul (contDiffOn_re' ?_)
    refine mdisc_contDiffOn (fun k z => hessC ((Fin.cons f φ : Fin (n + 1) → _) k) z)
      fun k i j => ?_
    cases k using Fin.cases with
    | zero => simpa using hessC_contDiffOn hU (cdo_of_three hf) i j
    | succ k => simpa using hessC_contDiffOn hU (cdo_of_infty (hφ k) 1) i j
  exact (contDiff_of_contDiffOn_zero_off hU (isClosed_tsupport f) hfU h
    (fun z hz => maDens_cons_eq_zero φ hz)).continuous
end ReciprocityTheory.AnForm.A
