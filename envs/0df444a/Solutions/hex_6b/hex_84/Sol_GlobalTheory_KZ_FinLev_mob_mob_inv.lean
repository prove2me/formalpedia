-- Prove2me | solution 1 for GlobalTheory.KZ.FinLev.mob_mob_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:24:45.914462+00:00
-- url     : https://prove2.me/submissions/ff438c27-5970-4797-b98f-bb27596e0923

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Theorems.hex_98.hex_89.Thm_GlobalTheory_KZ_FinLev_mob_mul
import Theorems.hex_ed.hex_59.Thm_GlobalTheory_KZ_FinLev_mob_ofSL_one
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_FNMob_mob_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
theorem _root_.solution (γ : SL(2, ℤ)) {z : ℂ} (hz : z ∈ Hs) : mob (ofSL γ) (mob (ofSL γ⁻¹) z) = z := by
  rw [← mob_mul _ _ hz, mul_inv_cancel, mob_ofSL_one]
end GlobalTheory.KZ.FinLev
