-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_bCrisPlus_iotaTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:00.627943+00:00
-- url     : https://prove2.me/submissions/9bc56e45-028a-46a8-a928-13048224019a

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_0d.hex_cf.Thm_GroundTheory_PAdicHodge_WABridge_exists_bCrisPlus
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {m : ℕ} (C : Matrix (Fin m) (Fin m) (AInf ℂ_[p] p))
    (y : Fin m → (𝓣).RobbaTilde)
    (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) =
      ∑ j, (p : (𝓣).RobbaTilde) * ainfTilde p (C i j) * y j) :
    (∀ i, y i ∈ tildeDom p) ∧ ∃ b : Fin m → BCrisPlus ℂ_[p] p,
      (∀ i, iotaPlus ℂ_[p] p (b i) = iotaTildeFun p (y i)) ∧
      ∀ i, phiPlus ℂ_[p] p (b i) = ∑ j, (p : BCrisPlus ℂ_[p] p) * ainfToBCrisPlus p (C i j) * b j := by
  obtain ⟨hext, b, hb, hφ⟩ := exists_bCrisPlus C y hy
  refine ⟨fun i => ?_, b, fun i => ?_, hφ⟩
  · obtain ⟨z, hz⟩ := hext i (rhoMid p)
    exact ⟨rhoMid p, inv_p_lt_rhoMid, z, hz⟩
  · obtain ⟨z, hz⟩ := hext i (rhoMid p)
    rw [hb i (rhoMid p) inv_p_lt_rhoMid z hz, ← hz, iotaTildeFun_ofRad]
end GroundTheory.PAdicHodge.WABridge
