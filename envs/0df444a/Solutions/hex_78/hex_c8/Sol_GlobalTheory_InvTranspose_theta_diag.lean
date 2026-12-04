-- Prove2me | solution 1 for GlobalTheory.InvTranspose.theta_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:49.330581+00:00
-- url     : https://prove2.me/submissions/01d427ea-af74-4a87-baee-c6fc535b31ff

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
import Theorems.hex_62.hex_59.Thm_GlobalTheory_InvTranspose_coe_theta
import Theorems.hex_41.hex_32.Thm_Formalism_UG_P_spherical_diag_mul
import Theorems.hex_dd.hex_52.Thm_Formalism_UG_P_spherical_upper_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.InvTranspose
theorem _root_.solution {b : GL (Fin n) L} (hb : (b : Matrix (Fin n) (Fin n) L).BlockTriangular id) (i : Fin n) :
    ((theta b : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i * (b : Matrix (Fin n) (Fin n) L) i.rev i.rev = 1 := by
  rw [coe_theta, flipM_apply, ← Formalism.UG.P.spherical_diag_mul _ _ (Formalism.UG.P.spherical_upper_inv b hb) hb,
    Units.inv_mul, Matrix.one_apply_eq]
end GlobalTheory.InvTranspose
