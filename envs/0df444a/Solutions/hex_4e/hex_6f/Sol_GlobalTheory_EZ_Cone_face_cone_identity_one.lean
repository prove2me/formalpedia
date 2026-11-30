-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.face_cone_identity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:47.961692+00:00
-- url     : https://prove2.me/submissions/6d7f8716-9905-420e-bc69-c218d2c92edd

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid
import Theorems.hex_ae.hex_8c.Thm_GlobalTheory_EZ_Cone_homExt
import Theorems.hex_d7.hex_8f.Thm_GlobalTheory_EZ_Cone_cv_apply
import Theorems.hex_1e.hex_e9.Thm_GlobalTheory_EZ_Cone_fc_apply
import Theorems.hex_10.hex_a4.Thm_GlobalTheory_EZ_Cone_idc_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Cone
local notation "Δ" n => SimplexCategory.mk n
namespace GlobalTheory.EZ.Cone
theorem _root_.solution {a : ℕ} (f : (Δ 0) ⟶ (Δ a)) : fc 1 0 1 ≫ cv f = idc a 0 := by
  apply homExt; intro j
  rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, cv_apply, idc_apply]
  have hj := j.2
  have : ((fc 1 0 1).toOrderHom j : ℕ) = 0 := by
    rw [fc_apply]; unfold faceFun; split_ifs <;> omega
  rw [dif_pos this]; omega
end GlobalTheory.EZ.Cone
