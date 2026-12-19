-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaB_mem_range_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:58:53.010526+00:00
-- url     : https://prove2.me/submissions/5d5f9980-52ff-46f6-beb9-8ffe671498aa

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_ae.hex_c4.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_algebraMap_of_phiB_eq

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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : BCris hε} (hφ : phiB hε x = x) :
    iotaB hε hζ x ∈ (algebraMap 𝔹 𝔹dR).range ↔ ∃ q : ℚ_[p], x = algebraMap ℚ_[p] (BCris hε) q := by
  refine ⟨exists_eq_algebraMap_of_phiB_eq hε hζ hφ, ?_⟩
  rintro ⟨q, rfl⟩
  exact ⟨algebraMap ℚ_[p] 𝔹 q, ((iotaB_algebraMap_padic hε hζ q).trans
    (IsScalarTower.algebraMap_apply ℚ_[p] 𝔹 𝔹dR q)).symm⟩
end GroundTheory.PAdicHodge.ACris
