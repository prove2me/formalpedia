-- Prove2me | solution 1 for GlobalTheory.SplitConst.PB.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:27:00.790889+00:00
-- url     : https://prove2.me/submissions/4660f400-88b9-44b5-9531-a9bd2564a598

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
import Theorems.hex_12.hex_aa.Thm_GlobalTheory_SplitConst_PB_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.SplitConst
variable {X a b : ℝ} {i j : ℕ}
namespace GlobalTheory.SplitConst
namespace PB
theorem _root_.solution (h : PB X i a) (h' : PB X j b) : PB X (max i j + 1) (a + b) := by
  have h1 := (h.mono (le_max_left i j)).2.2
  have h2 := (h'.mono (le_max_right i j)).2.2
  have h3 : 0 ≤ X ^ max i j := pow_nonneg (by linarith [h.1]) _
  refine ⟨h.1, add_nonneg h.2.1 h'.2.1, ?_⟩
  rw [pow_succ]
  nlinarith [h.1]
end PB
end GlobalTheory.SplitConst
