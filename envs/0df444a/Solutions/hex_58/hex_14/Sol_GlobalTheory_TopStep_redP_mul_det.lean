-- Prove2me | solution 1 for GlobalTheory.TopStep.redP_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:07.914288+00:00
-- url     : https://prove2.me/submissions/582f8039-9dc6-477b-bb4a-fbfe6d4c6ce0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_db.hex_79.Thm_GlobalTheory_TopStep_reduction_mul_of_reduction_eq_one
import Theorems.hex_48.hex_6b.Thm_GlobalTheory_TopStep_redGL_val
import Theorems.hex_fa.hex_72.Thm_GlobalTheory_TopStep_det_glint
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopStep
theorem _root_.solution (k : GLint E n P) (hk : redGL n P k = 1) (a : E) :
    redP P (a * ((LinearEquiv.det k.1 : Eˣ) : E)) = redP P a := by
  refine reduction_mul_of_reduction_eq_one (Units.ne_zero _) (det_glint k).1 ?_ ?_ a
  · have := (det_glint k⁻¹).1
    rwa [InvMemClass.coe_inv, map_inv, Units.val_inv_eq_inv_val] at this
  · rw [(det_glint k).2, ← redGL_val, hk, Units.val_one, Matrix.det_one]
end GlobalTheory.TopStep
