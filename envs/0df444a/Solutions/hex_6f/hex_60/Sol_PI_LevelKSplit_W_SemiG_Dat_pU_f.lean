-- Prove2me | solution 1 for PI.LevelKSplit.W.SemiG.Dat.pU_f
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:37:16.448946+00:00
-- url     : https://prove2.me/submissions/b86521c0-9963-4d08-bdc5-a87daaf034bf

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_6c.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_SemiGen
import Theorems.hex_ce.hex_bf.Thm_PI_LevelKSplit_W_SemiG_Dat_zf
import Theorems.hex_b5.hex_2d.Thm_PI_LevelKSplit_W_SemiG_Dat_pX_apply
import Theorems.hex_9f.hex_71.Thm_PI_LevelKSplit_W_SemiG_Dat_pXv_apply
import Theorems.hex_c9.hex_0c.Thm_PI_LevelKSplit_W_SemiG_Dat_pz_apply
import Theorems.hex_6b.hex_11.Thm_PI_LevelKSplit_W_SemiG_Dat_pU_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.SemiG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.LevelKSplit.W.SemiG.Dat
variable (D : Dat A n r)
variable {D}
variable (D)
variable {D}
namespace PI.LevelKSplit.W.SemiG.Dat
theorem _root_.solution (H : D.Hyp) (b : Fin r) : D.pU (D.f b) = D.f b := by
  rw [pU_apply, pX_apply, pXv_apply, pz_apply]
  simp [H.ff, H.ef, zf H]
end PI.LevelKSplit.W.SemiG.Dat
