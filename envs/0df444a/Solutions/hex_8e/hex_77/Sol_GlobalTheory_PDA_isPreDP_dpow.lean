-- Prove2me | solution 1 for GlobalTheory.PDA.isPreDP_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:16:07.449824+00:00
-- url     : https://prove2.me/submissions/aad81cf9-f574-4139-aeac-a157af3693a0

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA
theorem _root_.solution (δ : DividedPowers J) : IsPreDP J δ.dpow :=
  ⟨fun _ _ h ↦ δ.dpow_null h, fun _ h ↦ δ.dpow_zero h, fun _ h ↦ δ.dpow_one h, fun _ hn _ h ↦ δ.dpow_mem hn h,
    fun _ _ hx _ hy ↦ δ.dpow_add hx hy, fun _ _ _ h ↦ δ.dpow_mul h, fun _ _ _ h ↦ δ.mul_dpow h⟩
end GlobalTheory.PDA
