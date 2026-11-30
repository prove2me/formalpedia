-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.MI.normSq_jacU_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:43:24.99004+00:00
-- url     : https://prove2.me/submissions/ef443304-8a71-496c-8682-d6d1b6ca6719

import Definitions.hex_36.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfD
import Definitions.hex_47.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfE
import Theorems.hex_66.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_norm_le_of_Cy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open Matrix MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
theorem _root_.solution {y : UpI ι r → ℂ} (hy : y ∈ Cy ι r) :
    Complex.normSq (jacU y) ≤ 4 ^ Fintype.card (Ix ι r) := by
  unfold jacU
  rw [map_prod]
  calc _ ≤ ∏ _i : Ix ι r, (4 : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => Complex.normSq_nonneg _) fun i _ => ?_
        split_ifs
        · have h1 := norm_le_of_Cy hy (dI i.1 i.2.2)
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg (y (dI i.1 i.2.2))]
        · simp
    _ = 4 ^ Fintype.card (Ix ι r) := by rw [Finset.prod_const, Finset.card_univ]
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
