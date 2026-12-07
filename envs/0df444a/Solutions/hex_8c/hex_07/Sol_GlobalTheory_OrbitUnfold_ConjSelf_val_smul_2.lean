-- Prove2me | solution 2 for GlobalTheory.OrbitUnfold.ConjSelf.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:02:32.162684+00:00
-- url     : https://prove2.me/submissions/6d695f88-efec-4f99-afde-7fd390344668

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open GlobalTheory.OrbitUnfold.ConjSelf
variable {Γ : Type} [Group Γ]
theorem solution (η : Γ) (γ : ConjSelf Γ) : val (η • γ) = η * val γ * η⁻¹ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
