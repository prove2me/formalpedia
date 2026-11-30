-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.units_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:39.415121+00:00
-- url     : https://prove2.me/submissions/f476d88d-0376-45e5-983e-f0f84a81ac10

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
include he
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (ν : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Afˣ) :
    ue e ν ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHatUnits ↔ ν ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.ZhatUnits := by
  unfold IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHatUnits IndefiniteRowSideFullHecke.IdeleNormTraceForm.ZhatUnits
  rw [Submonoid.mem_units_iff, Submonoid.mem_units_iff, ← map_inv]
  exact and_congr (he _) (he _)
end GlobalTheory.NormLevelCompare
