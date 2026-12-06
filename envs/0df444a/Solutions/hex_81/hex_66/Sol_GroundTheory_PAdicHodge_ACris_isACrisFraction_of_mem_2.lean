-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.isACrisFraction_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:02.392838+00:00
-- url     : https://prove2.me/submissions/03ac907b-8f6e-4cd7-80c9-c2c2b8be1590

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_99.hex_4a.Thm_GroundTheory_PAdicHodge_ACris_exists_mul_pow_eq_of_away
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_fe.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_mem_algClInBCrisPlus
import Theorems.hex_ec.hex_72.Thm_GroundTheory_PAdicHodge_ACris_unramifiedClosure_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {u : PadicAlgCl p} (hu : u ∈ unramifiedClosure p) :
    IsACrisFraction u := by
  obtain ⟨x, hx⟩ := mem_algClInBCrisPlus.1 (unramifiedClosure_le hu)
  obtain ⟨w, n, hw⟩ := exists_mul_pow_eq_of_away (iota ℂ_[p] p) (iotaPlus ℂ_[p] p)
    (fun a => iotaPlus_algebraMap a) x
  refine ⟨w, (p : ACris ℂ_[p] p) ^ n, fun h0 => ?_, ?_⟩
  · have := congrArg (iota ℂ_[p] p) h0
    rw [map_pow, map_natCast, map_zero, ← map_natCast (algebraMap ℚ_[p] 𝔹) p, ← map_pow] at this
    exact pow_ne_zero n (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)
      ((algebraMap ℚ_[p] 𝔹).injective (by rw [this, map_zero]))
  · rw [← hw, hx, map_pow]
end GroundTheory.PAdicHodge.ACris
