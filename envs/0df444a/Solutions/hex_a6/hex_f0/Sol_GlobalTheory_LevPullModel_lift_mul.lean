-- Prove2me | solution 1 for GlobalTheory.LevPullModel.lift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:45.168768+00:00
-- url     : https://prove2.me/submissions/d61c3a97-22c5-4d18-95fb-282de6c93b8d

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_9f.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPullOfMoveInv
import Theorems.hex_50.hex_c6.Thm_GlobalTheory_LevPullModel_congMod_iff
import Theorems.hex_b3.hex_08.Thm_GlobalTheory_LevPullModel_lift_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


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
open GlobalTheory GlobalTheory.LevPullModel
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LevPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LevPullModel
theorem _root_.solution {lift : Gam Dw l → Dw.La →ₗ[𝓞 E] Dw.La} (h : IsLift lift) (γ γ' : Gam Dw l) :
    CongMod l.Mb (lift (γ * γ')) (lift γ ∘ₗ lift γ') := (congMod_iff _ _).2 fun a => by
  rw [lift_mk h, LinearMap.comp_apply, lift_mk h, lift_mk h]; rfl
end GlobalTheory.LevPullModel
