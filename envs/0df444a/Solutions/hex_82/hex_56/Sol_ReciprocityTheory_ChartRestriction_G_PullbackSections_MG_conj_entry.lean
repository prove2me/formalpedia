-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.conj_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:02.771937+00:00
-- url     : https://prove2.me/submissions/6f9a2729-24f8-4fc4-89b2-af88354b0652

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
import Theorems.hex_7a.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_mul_Eij
import Theorems.hex_8d.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_Eij_mul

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
theorem _root_.solution (H : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (hij : i ≠ j) (s : ℂ) :
    ((1 - Eij i j s) * H * (1 + Eij i j s)) i j = H i j + s * (H i i - H j j) - s ^ 2 * H j i := by
  have h : (1 - Eij i j s) * H * (1 + Eij i j s) =
      H + H * Eij i j s - Eij i j s * H - Eij i j s * (H * Eij i j s) := by
    noncomm_ring
  rw [h]
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_Eij, Eij_mul, if_true, ite_true, eq_self_iff_true]
  ring
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
