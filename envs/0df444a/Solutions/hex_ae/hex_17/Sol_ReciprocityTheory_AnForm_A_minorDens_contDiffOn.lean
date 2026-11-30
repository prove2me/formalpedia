-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.minorDens_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T12:06:49.264181+00:00
-- url     : https://prove2.me/submissions/b4b96dc0-1110-454b-94af-efd37afac3e8

import Definitions.hex_66.hex_7b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenOfPoincareLelongHyperplane
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_2d.hex_cb.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContDiffOfContDiffOnZeroOff
import Theorems.hex_e4.hex_4d.Thm_ReciprocityTheory_AnForm_A_hessC_contDiffOn
import Theorems.hex_20.hex_74.Thm_ReciprocityTheory_AnForm_A_mdisc_contDiffOn
import Theorems.hex_14.hex_9a.Thm_ReciprocityTheory_AnForm_A_cdo_of_infty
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
theorem _root_.solution (i : Fin (n + 1)) {U : Set (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    {φ : Fin n → (Fin (n + 1) → ℂ) → ℝ} (hφ : ∀ k, ContDiffOn ℝ ∞ (φ k) U) (m : ℕ) :
    ContDiffOn ℝ m (minorDens i φ) U := by
  unfold minorDens
  refine contDiffOn_re' ?_
  refine mdisc_contDiffOn (fun k z => (hessC (φ k) z).submatrix i.succAbove i.succAbove)
    fun k a b => ?_
  exact hessC_contDiffOn hU (cdo_of_infty (hφ k) m) (i.succAbove a) (i.succAbove b)
end ReciprocityTheory.AnForm.A
