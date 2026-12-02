-- Prove2me | solution 1 for sudoku16_xor_84_normalized_weight_63_is_excluded
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T12:10:37.799384+00:00
-- url     : https://prove2.me/submissions/8ba82645-2ccf-4343-852d-34dd2b3edb4c

import Theorems.hex_b0.hex_d1.Thm_sudoku16_xor_fifteen_five_clue_panels_force_a_missed_short_change
import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Global Xor84PublicCases.Xor84Hitting
theorem normalizedFifteen (known :
    let xor4 := fun (a b : Fin 4) => (⟨(a.val ^^^ b.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let shift := fun t p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) => (xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let short : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
    ∀ e : Fin 4 × Fin 4, ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4),
      (∀ k : Fin 4 × Fin 4, k≠e →
        (Finset.univ.filter (fun t : Fin 4 × Fin 4 => (k.1,t.1,t.2,k.2) ∈ s)).card=5) →
      ¬ (∀ m ∈ short, ∀ t : (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ p ∈ s, m.testBit (index (shift t p))=true)) : sudoku16_xor_84_normalized_case 59 := by
  change ∀ s : Finset Cell, s.card=84 → Normalized 63 s → ¬Counterexample s
  intro s _ norm bad
  have count : ∀ k : Pair, k≠(0,0) → (marks 63).count k=0 := by decide +kernel
  have regular : ∀ k : Pair, k≠(0,0) → (selected s true k).card=5 := by
    intro k other
    simpa only [count k other,Nat.add_zero] using norm.1 k
  exact (known (0,0) s regular) bad.1
theorem solution : sudoku16_xor_84_normalized_case 59 := normalizedFifteen sudoku16_xor_fifteen_five_clue_panels_force_a_missed_short_change
