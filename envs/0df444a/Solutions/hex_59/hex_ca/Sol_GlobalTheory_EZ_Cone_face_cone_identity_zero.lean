-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.face_cone_identity_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:31:01.525736+00:00
-- url     : https://prove2.me/submissions/d3ca1416-921d-45f3-b694-60aefd94655a

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid
import Theorems.hex_ae.hex_8c.Thm_GlobalTheory_EZ_Cone_homExt
import Theorems.hex_d7.hex_8f.Thm_GlobalTheory_EZ_Cone_cv_apply
import Theorems.hex_1e.hex_e9.Thm_GlobalTheory_EZ_Cone_fc_apply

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
theorem _root_.solution {m a : ℕ} (f : (Δ m) ⟶ (Δ a)) : fc (m + 1) m 0 ≫ cv f = f := by
  apply homExt; intro j
  rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, cv_apply]
  have h1 : ((fc (m + 1) m 0).toOrderHom j : ℕ) = j + 1 := by
    rw [fc_apply]; unfold faceFun; have := j.2; split_ifs <;> omega
  rw [dif_neg (by omega)]
  congr 2; apply Fin.ext; simp only [h1]; omega
end GlobalTheory.EZ.Cone
