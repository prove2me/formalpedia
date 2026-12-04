-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.vw_resChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:09:06.089701+00:00
-- url     : https://prove2.me/submissions/480eedb9-b56c-4c8d-9e29-80b9dc91c221

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Theorems.hex_e4.hex_18.Thm_Formalism_L2_G_ServJoint_VGeq_vw
import Theorems.hex_c5.hex_dc.Thm_Formalism_L2_G_ServJoint_vAdd_eq_vw
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
namespace Formalism.L2.G.ServJoint
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) :
    Formalism.DivisionValues.vw (D.plEq w) ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) = (D.what₂.places.ramIdx w : ℤ) := by
  have hp0 : ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ≠ 0 :=
    Nat.cast_ne_zero.mpr (D.what₂.places.resChar_prime w).ne_zero
  have h1 := D.what₂.places.val_resChar w
  rw [D.val_eq w _ hp0, vAdd_eq_vw _ _ hp0] at h1
  exact_mod_cast h1
end Formalism.L2.G.ServJoint
