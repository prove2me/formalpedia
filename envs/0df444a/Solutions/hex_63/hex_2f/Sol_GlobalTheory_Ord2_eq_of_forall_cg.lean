-- Prove2me | solution 1 for GlobalTheory.Ord2.eq_of_forall_cg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T14:42:21.725854+00:00
-- url     : https://prove2.me/submissions/e6a2a3e0-4851-4974-b01c-79184e528daf

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_ec.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMemCoef
import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Theorems.hex_c2.hex_f8.Thm_GlobalTheory_Ord2_eq_zero_of_forall_norm_le
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2
theorem _root_.solution {a b : Qbar l} (h : ∀ n, Cg n a b) : a = b :=
  sub_eq_zero.1 (eq_zero_of_forall_norm_le _ h)
end GlobalTheory.Ord2
