-- Prove2me | solution 1 for Arm64Ct.perm_write8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:59.869934+00:00
-- url     : https://prove2.me/submissions/44bce9f5-a2c6-4963-9f23-ea902b764df3

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem perm_write8_dev : type_of% @Arm64Ct.PartD.perm_write8 := @Arm64Ct.PartD.perm_write8

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  apply Arm64Ct.DevD.perm_write8_dev <;> assumption

end
