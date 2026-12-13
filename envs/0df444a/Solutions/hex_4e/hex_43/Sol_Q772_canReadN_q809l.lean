-- Prove2me | solution 1 for Q772.canReadN_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:05.195452+00:00
-- url     : https://prove2.me/submissions/92371bdd-34fd-44e6-8ec4-8eb8ca0734e1

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q772.StrBase
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

/-! ## Loads and stores -/

/-! ## Address modes -/

variable {e : State} {Rr : RegFile} {Vv : VRegFile} {Mm : Memory} {p : BitVec 64} {q : PState}

/-! ## Reading permissions -/

theorem canReadN_q809l_oai {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  intro n a h
  unfold Mem.canRead
  have : m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    induction n generalizing a with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      obtain ⟨⟨q, hq, hr⟩, hm⟩ := h0
      have := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      unfold Mem.allPerm Mem.allMetaReadable
      rw [hq, this.1, this.2, hm]
      simp [hr]
  rw [this.1, this.2]; rfl

/-! ## Flags and arithmetic -/

/-! ## Memory written -/

end Q772
end

theorem solution : type_of% @Q772.canReadN_q809l_oai := @Q772.canReadN_q809l_oai
