-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.affineTrace_runConsistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:59.674342+00:00
-- url     : https://prove2.me/submissions/0f830cf0-37fa-46dc-b659-ecad8d24d73a

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Theorems.hex_fd.hex_24.Thm_V7_Stage6StrictDeterministic_affineTrace_exact
import Theorems.hex_45.hex_68.Thm_V7_Stage6StrictDeterministic_affineTrace_take
import Theorems.hex_16.hex_27.Thm_V7_Stage6StrictDeterministic_affineTrace_get
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (method : StrictLocalMethod) (eps : ℝ) (n : ℕ) :
    StrictRunConsistent method (strictAffineOracle eps method.x0)
      (affineTrace method eps n) := by
  refine ⟨affineTrace_exact method eps n, ?_⟩
  intro t ht
  rw [affineTrace_length] at ht
  rw [affineTrace_get method eps n t ht]
  simp only [O3.PairOracle.observe]
  change causalQuery method t (affineTrace method eps t) = _
  rw [affineTrace_take method eps (Nat.le_of_lt ht)]
  rfl
end V7.Stage6StrictDeterministic
