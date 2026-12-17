-- Prove2me | solution 1 for ChachaPolyCt.Inst.kRet_of_mmap
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:58.70351+00:00
-- url     : https://prove2.me/submissions/c6ca6f06-6e98-43cc-9ae1-2346a56273ec

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

section
section
/-!
# Instance layer, part K: system calls under a deterministic kernel

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `svc #0`: its effects,
the kernel's result under `KernelOk` for `brk`, `munmap`, `mprotect`, `mmap`, `mremap`, normal
returns, the cross-run agreement of the non-placing calls, and one `svc #0` in lockstep. Lifted
from q812 (Svc, L2Kern).
-/

open Arm64 Arm64Ct

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## The `svc` instruction and its effects -/

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

theorem h_kret_x (s : State) (x : BitVec 64) : KRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.os, x, rfl⟩

theorem h_kret_m (s : State) (m : Memory) (x : BitVec 64) :
    KRet s (((s.setMem m).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, s.os, x, rfl⟩

theorem h_kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem h_kret_ite (s : State) (c : Prop) [Decidable c] (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s (((if c then s.setMem m else (s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h_kret_m _ _ _
  · rw [if_neg hc]; exact h_kret_mp _ _ _ _

theorem h_status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem h_ite_or {c : Prop} [Decidable c] {a b : Prop} (h : if c then a else b) : a ∨ b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem h_ite_eq_or {c : Prop} [Decidable c] {x a b : State} (h : x = if c then a else b) :
    x = a ∨ x = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem kRet_of_mmap_dev {s s' : State} (h : execMmapRel s s') (hr : s'.status = .Running) :
    KRet s s' := by
  unfold execMmapRel execMmapAt at h
  simp only at h
  repeat' (first
    | (refine Or.elim (h_ite_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim (h_ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim h (fun h => ?_) (fun h => ?_))
    | (refine Exists.elim h (fun _ h => ?_))
    | (refine And.elim (fun _ h => ?_) h)
    | (subst h
       first
        | exact h_kret_x _ _
        | exact h_kret_m _ _ _
        | exact h_kret_mp _ _ _ _
        | exact h_kret_ite _ _ _ _ _
        | exact absurd (h_status_setStatus _ _ hr) (by intro h; cases h)))

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem solution {s s' : State} (h : execMmapRel s s') (hr : s'.status = .Running) :
    KRet s s' := by
  apply ChachaPolyCt.Inst.kRet_of_mmap_dev <;> assumption

end
