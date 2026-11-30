-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.matOp_p_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:37.513582+00:00
-- url     : https://prove2.me/submissions/94940ded-200b-4dc9-942e-2a579563169a

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Theorems.hex_22.hex_d2.Thm_GroundTheory_PAdicHodge_WittLift_matOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
omit [CharP k p]
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution (A : Matrix ι ι (𝕎 k)) (τ : 𝕎 k →+* 𝕎 k) (x : ι → 𝕎 k) :
    matOp A τ ((p : 𝕎 k) • x) = (p : 𝕎 k) • matOp A τ x := by
  rw [matOp_apply, matOp_apply, ← Matrix.mulVec_smul]
  congr 1
  funext i
  simp [map_natCast]
end GroundTheory.PAdicHodge.WittLift
