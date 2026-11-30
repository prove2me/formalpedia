-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_update_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:35.914567+00:00
-- url     : https://prove2.me/submissions/804a1bbd-9cbe-4eff-945e-62be36ab53a8

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
namespace GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
theorem _root_.solution {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {p : ℕ}
    (b : Fin p → E) (c : Fin p → Ω) (j : Fin p) :
    exteriorPower.ιMulti Ω p (Function.update b j (∑ k, c k • b k)) =
      c j • exteriorPower.ιMulti Ω p b := by
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single j]
  · rw [AlternatingMap.map_update_smul, Function.update_eq_self]
  · intro k _ hk
    rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hk.symm, smul_zero]
  · simp
end GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
