-- Prove2me | solution 1 for GlobalTheory.ZetaB.cR_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:15:29.205193+00:00
-- url     : https://prove2.me/submissions/1b6ec1b3-0d2e-4b9c-a439-f4a9c6b99c65

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsScalarTowerMdlOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.ZetaB
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl
attribute [local instance] isScalarTower_mdl_om
namespace GlobalTheory.ZetaB
theorem _root_.solution (l N : ℕ) [Fact l.Prime] (hN : (N : ZMod l) ≠ 0) (r₀ : ZMod l) : ((cR l N r₀ : ℤ) : ZMod l) = -r₀ := by
  simp only [cR, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [mul_comm (-r₀), ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
end GlobalTheory.ZetaB
