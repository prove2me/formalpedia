-- Prove2me | solution 1 for PI.VolSemiDirect.W.PG.Dat.pU_e
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:53:57.771136+00:00
-- url     : https://prove2.me/submissions/cb810638-5450-4f43-b891-2d76afc83910

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_76.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjGen
import Theorems.hex_42.hex_48.Thm_PI_VolSemiDirect_W_PG_Dat_fe
import Theorems.hex_e2.hex_85.Thm_PI_VolSemiDirect_W_PG_Dat_ze
import Theorems.hex_92.hex_a7.Thm_PI_VolSemiDirect_W_PG_Dat_pX_apply
import Theorems.hex_42.hex_04.Thm_PI_VolSemiDirect_W_PG_Dat_pXv_apply
import Theorems.hex_29.hex_e6.Thm_PI_VolSemiDirect_W_PG_Dat_pz_apply
import Theorems.hex_7b.hex_c5.Thm_PI_VolSemiDirect_W_PG_Dat_pU_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.VolSemiDirect.W.PG.Dat
variable (D : Dat A n r)
variable {D}
variable (D)
variable {D}
namespace PI.VolSemiDirect.W.PG.Dat
theorem _root_.solution (H : D.Hyp) (b : Fin r) : D.pU (D.e b) = D.e b := by
  simp [pU_apply, pX_apply, pXv_apply, pz_apply, fe H, H.ee, ze H, ite_smul]
end PI.VolSemiDirect.W.PG.Dat
