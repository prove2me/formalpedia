-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.m_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:28.991573+00:00
-- url     : https://prove2.me/submissions/243bede9-f2f9-46ab-a8d6-c081e296b8b5

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_b6.hex_79.Thm_Formalism_MainNotions_GlobalTheoryTheory_exists_le_rpow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (K : ℝ) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, K ≤ ((Fm.D x i).R.m : ℝ) := by
  obtain ⟨x0, hx0, h⟩ := exists_le_rpow (1 / 4) (by norm_num) K
  refine ⟨x0, fun x hx hx1 i => ?_⟩
  obtain ⟨-, ⟨hM, -⟩, -⟩ := Fm.sizes x hx1 i
  have hs := (Fm.L x i).sc
  have hxx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have he0 := (Fm.L x i).sc.eps_pos
  have he1 := (Fm.L x i).sc.eps_lt
  have hx1' : 1 ≤ x := le_trans hx0 hx
  have hxpos : 0 < x := by linarith
  unfold szTh Scale.delta1 at hM
  rw [hxx] at hM
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hxpos.le (by linarith), ← Real.rpow_mul hxpos.le,
    ← Real.rpow_add hxpos] at hM
  refine le_trans (h x hx) (le_trans (Real.rpow_le_rpow_of_exponent_le hx1' ?_) hM)
  linarith
end Formalism.MainNotions.GlobalTheoryTheory
