-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.filt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:57.572034+00:00
-- url     : https://prove2.me/submissions/88c3ae61-af3d-43ac-af96-063080813c45

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GenSpecProof
theorem _root_.solution (π : Equiv.Perm (Fin n)) {i k : Fin n} (h : π.SameCycle i k) :
    univ.filter (fun m => π.SameCycle i m) = univ.filter (fun m => π.SameCycle k m) := by
  ext m
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
end LateralTheory.DivDb.GenSpecProof
