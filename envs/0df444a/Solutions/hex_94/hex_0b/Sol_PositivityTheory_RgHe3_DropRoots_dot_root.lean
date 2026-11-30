-- Prove2me | solution 1 for PositivityTheory.RgHe3.DropRoots.dot_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:05.927343+00:00
-- url     : https://prove2.me/submissions/783f420f-4889-425a-ba32-cd2e1c2beb5f

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_06.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RhoAbsoluteBounds_AbsRhoCLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.DropRoots
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3.DropRoots
theorem _root_.solution {n : ℕ} (x : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) : dot x (root a b) = x a - x b := by
  simp [dot, root, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
end PositivityTheory.RgHe3.DropRoots
