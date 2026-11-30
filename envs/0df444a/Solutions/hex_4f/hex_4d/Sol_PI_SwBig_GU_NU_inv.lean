-- Prove2me | solution 1 for PI.SwBig.GU.NU.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:14.909636+00:00
-- url     : https://prove2.me/submissions/14f70c73-9116-4aff-87b8-1c90616e4bff

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_92.hex_a3.Thm_PI_SwBig_GU_sg_inj
import Theorems.hex_d6.hex_09.Thm_PI_SwBig_GU_lv_sg
import Theorems.hex_8a.hex_98.Thm_PI_SwBig_GU_sn_sg
import Theorems.hex_13.hex_4d.Thm_PI_SwBig_GU_sn_mul_self
import Theorems.hex_f1.hex_34.Thm_PI_SwBig_GU_M_mul_apply
import Theorems.hex_85.hex_c0.Thm_PI_SwBig_GU_mul_M_apply
import Theorems.hex_cc.hex_31.Thm_PI_SwBig_GU_Hpk_eq
import Theorems.hex_c5.hex_6b.Thm_PI_SwBig_GU_inv_of_UH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
namespace NU
theorem _root_.solution {g : Mat k r} (hg : g ∈ UH (Hpk k r)) (hN : NU g) : NU g⁻¹ := by
  intro x y hxy
  rw [(inv_of_UH hg).1, Hpk_eq, mul_M_apply, M_mul_apply, conjTranspose_apply]
  have h := hN (sg k r y) (sg k r x) (by rw [lv_sg, lv_sg]; omega)
  rw [h]
  by_cases hxy' : x = y
  · subst hxy'
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, star_one, mul_one, sn_sg, sn_mul_self]
  · have : sg k r y ≠ sg k r x := fun e => hxy' (sg_inj e).symm
    rw [Matrix.one_apply_ne this, Matrix.one_apply_ne hxy', star_zero, mul_zero, zero_mul]
end NU
end PI.SwBig.GU
