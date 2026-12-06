-- Prove2me | solution 1 for GlobalTheory.BCT.MassU.norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:31:09.689543+00:00
-- url     : https://prove2.me/submissions/0e4ac4f2-69b8-4db9-a564-732e60e1eb60

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_57.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_TwistedGLMassFormulaStatement
import Definitions.hex_9a.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryMassFormula
import Theorems.hex_36.hex_96.Thm_GlobalTheory_BCT_MassU_theta_eq
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_BCT_MassU_tau_PhiU
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.MassU
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
namespace GlobalTheory.BCT.MassU
theorem _root_.solution (c : R →+* R) (B γ : GL (Fin n) R) (h : B * tau n c B = γ * (PhiU n R * PhiU n R)) :
    B * (PhiU n R)⁻¹ * thetaGL n c (B * (PhiU n R)⁻¹) = γ := by
  rw [theta_eq, map_mul, map_inv, tau_PhiU]
  calc _ = B * tau n c B * (PhiU n R * PhiU n R)⁻¹ := by group
    _ = γ := by rw [h, mul_inv_cancel_right]
end GlobalTheory.BCT.MassU
