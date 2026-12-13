-- Prove2me | solution 1 for Q770.rd_off_q807s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T18:38:54.709893+00:00
-- url     : https://prove2.me/submissions/f19caafc-50dc-4a2d-8bba-06a7190b0f7b

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys

section
-- module Solutions.Q807S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Mem.write8 Mem.read8
  by_cases h : b = a <;> simp [h]

/-! ## 64-bit loads after stores -/

theorem read8_write64_other (m : Memory) (b w x : BitVec 64)
    (h : ∀ j, j < 8 → x ≠ b + BitVec.ofNat 64 j) : (m.write64 b w).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (h 7 (by omega)), if_neg (h 6 (by omega)), if_neg (h 5 (by omega)),
    if_neg (h 4 (by omega)), if_neg (h 3 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 1 (by omega)), if_neg (h 0 (by omega))]

theorem read64_congr (m m' : Memory) (a : BitVec 64)
    (h : ∀ i, i < 8 → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a := by
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem read64_write64_disj (m : Memory) (a b w : BitVec 64)
    (h : ∀ i, i < 8 → ∀ j, j < 8 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.write64 b w).read64 a = m.read64 a :=
  read64_congr _ _ _ (fun i hi => read8_write64_other _ _ _ _ (h i hi))

/-- Distinct 8-byte slots at offsets `p`, `q` from `sp` (offsets as 64-bit words). -/
theorem slot_ne (sp p q : BitVec 64)
    (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
    ∀ i, i < 8 → ∀ j, j < 8 → sp + p + BitVec.ofNat 64 i ≠ sp + q + BitVec.ofNat 64 j := by
  intro i hi j hj e
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj] at e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

/-! ## States -/

/-! ## Instruction forms -/

end Q770
end

section
-- module Solutions.Q807S.Q770.ExitOk
/-!
# M5: `exit` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## More instruction forms -/

/-! ## Flags, extensions and little-endian reads -/

/-- A load of a slot that a later store at another offset from `sp` does not touch. -/
theorem rd_off_q807s_oai (m : Memory) (sp p q w : BitVec 64)
    (h : (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
      q.toNat + 8 ≤ 2 ^ 64) : (m.write64 (sp + q) w).read64 (sp + p) = m.read64 (sp + p) :=
  read64_write64_disj _ _ _ _ (slot_ne _ _ _ h.1 h.2.1 h.2.2)

/-! ## The path -/

/-! ## The contract -/

end Q770
end

theorem solution : type_of% @Q770.rd_off_q807s_oai := @Q770.rd_off_q807s_oai
