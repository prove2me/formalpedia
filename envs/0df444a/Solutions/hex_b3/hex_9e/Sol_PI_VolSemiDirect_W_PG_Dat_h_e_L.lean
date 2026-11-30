-- Prove2me | solution 1 for PI.VolSemiDirect.W.PG.Dat.h_e_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:22:58.986012+00:00
-- url     : https://prove2.me/submissions/5065a7f3-147d-4987-bc2a-6c3043b04499

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Theorems.hex_79.hex_87.Thm_PI_VolSemiDirect_W_PG_Dat_L_apply
import Theorems.hex_cd.hex_ad.Thm_PI_VolSemiDirect_W_PG_Dat_h_add_right
import Theorems.hex_b5.hex_4b.Thm_PI_VolSemiDirect_W_PG_Dat_h_smul_right
import Theorems.hex_83.hex_91.Thm_PI_VolSemiDirect_W_PG_Dat_h_sub_right
import Theorems.hex_2c.hex_c3.Thm_PI_VolSemiDirect_W_PG_Dat_h_sum_right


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
variable {D : Dat A n r}
namespace PI.VolSemiDirect.W.PG.Dat
theorem _root_.solution (H : D.Hyp) {w' : Fin r → n → A} (s' : Fin r → Fin r → A)
    (hw' : ∀ a, IsW D (w' a)) (v : n → A) (c : Fin r) :
    D.h (D.e c) (D.L w' s' v) = D.h (D.e c) v := by
  rw [L_apply, h_sub_right, h_add_right, h_sum_right, h_sum_right]
  simp only [h_smul_right, h_add_right, h_sum_right, H.ee, (hw' _).1, mul_zero, add_zero,
    Finset.sum_const_zero, sub_zero]
end PI.VolSemiDirect.W.PG.Dat
