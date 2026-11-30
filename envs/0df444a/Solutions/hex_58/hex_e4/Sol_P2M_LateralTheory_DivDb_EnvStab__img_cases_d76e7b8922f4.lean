-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_EnvStab__img_cases_d76e7b8922f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:23.230162+00:00
-- url     : https://prove2.me/submissions/08a8902e-038e-4c82-9dc2-de235e9b3448

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_c8.hex_75.Def_Development_EtaleCohomology_DivisorCycles_CoeMulInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.EnvStab₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N : ℕ}
namespace LateralTheory.DivDb.EnvStab₂
theorem _root_.solution (ρ : Γ →* GL (Fin N) C) {x : Mat C N} (hx : x ∈ (img ρ ⊤ : Set (Mat C N))) :
    ∃ h : Γ, ((ρ h : GL (Fin N) C) : Mat C N) = x := by
  simp only [img, SetLike.mem_coe, Submonoid.mem_map] at hx
  obtain ⟨h, _, rfl⟩ := hx
  exact ⟨h, rfl⟩
end LateralTheory.DivDb.EnvStab₂
