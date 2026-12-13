-- Prove2me | solution 1 for Q794N.reach_zx8_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:35.428252+00:00
-- url     : https://prove2.me/submissions/9f42794b-eebe-43ac-bdae-c8c2450017ee

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_b4.hex_0d.Thm_Q794N_zx8_read_q809l

section
-- module Solutions.Q809L.Q794N.Ret2
/-!
# q794n: returns that keep only the low halves of `v8..v15`

The 512-byte path restores `d8..d15` with `ldp d`, which zero-extends: the high halves of `v8..v15`
come back zero. `AbiReturn` and `LowEq` (with `vhi` secret after the call) only look at the low
64 bits, so `Ret'` asks for those only, and `leaf_finish'` is `leaf_finish` for `Ret'`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000

namespace Q794N

theorem reach_mono' {k : State → State} {s₀ S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h : Reach k s₀ S Q) (hq : ∀ T, Q T → Q' T) : Reach k s₀ S Q' := fun hs => by
  obtain ⟨tr, S', a, c, d⟩ := h hs
  exact ⟨tr, S', a, c, hq _ d⟩

/-- Runs only see the entry state's `x30` and `sp`. -/
theorem reach_congr {k : State → State} {s₀ s₁ S : Bool → State} {Q : (Bool → State) → Prop}
    (hr : ∀ b, (s₁ b).regs = (s₀ b).regs) (hs : ∀ b, (s₁ b).sp = (s₀ b).sp)
    (h : Reach k s₁ S Q) : Reach k s₀ S Q := fun hsp => by
  obtain ⟨tr, S', a, c, d⟩ := h (fun b => by rw [hs b]; exact hsp b)
  refine ⟨tr, S', fun b => ?_, c, d⟩
  have e : CallStop (s₁ b) = CallStop (s₀ b) := by
    funext s; unfold CallStop; rw [hr b, hs b]
  have e' : NStop (s₁ b) = NStop (s₀ b) := by
    funext t; unfold NStop; rw [e, hs b]
  have := a b
  unfold Runs at this ⊢
  rw [e, e'] at this
  exact this

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Epi5
/-!
# q794n: the 512-byte path's epilogue (`0x100ab38`) and the zero-extended `d8..d15` view

After `ldp d8..d15` the high halves of `v8..v15` are zero. `zx8 E` is `E` with those halves zeroed;
runs from `zx8 E` are runs from `E` (`reach_congr`), and its `Fin` gives `Fin'` for `E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem fin_zx8 {key nonce P : Bool → List (BitVec 8)} {ctr : BitVec 32} {T : Bool → State}
    (h : Fin (fun b => zx8 (E b)) F lo out n key nonce P ctr T) : Fin' E F lo out n key nonce P ctr T := by
  intro b
  obtain ⟨R, hb⟩ := h b
  refine ⟨⟨R.pc, R.regs, R.sp, fun j h1 h2 => ?_, R.status, R.tp, R.fpsr, R.dit, R.excl, R.os, R.mem⟩, hb⟩
  rw [R.vregs j h1 h2, zx8_read_q809l _ j h1 h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  have := ((E b).vregs.read j).isLt
  rw [Nat.mod_eq_of_lt (a := ((E b).vregs.read j).toNat % 2 ^ 64) (by omega)]
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]

/-- From `zx8 E` to `E`. -/
theorem reach_zx8_q809l_oai {S : Bool → State} {key nonce P : Bool → List (BitVec 8)} {ctr : BitVec 32}
    (h : Reach k (fun b => zx8 (E b)) S (Fin (fun b => zx8 (E b)) F lo out n key nonce P ctr)) :
    Reach k E S (Fin' E F lo out n key nonce P ctr) :=
  reach_congr (fun _ => rfl) (fun _ => rfl) (reach_mono' h fun _ hT => fin_zx8 hT)

end

/-! ## The epilogue -/

/-! ## Flags and lanes -/

end Q794N
end

theorem solution : type_of% @Q794N.reach_zx8_q809l_oai := @Q794N.reach_zx8_q809l_oai
