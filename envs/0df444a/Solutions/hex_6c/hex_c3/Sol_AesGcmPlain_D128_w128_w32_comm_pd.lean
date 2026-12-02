-- Prove2me | solution 1 for AesGcmPlain.D128.w128_w32_comm_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:47:01.610583+00:00
-- url     : https://prove2.me/submissions/802be952-699d-4414-b8e5-6b4543792e0d

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmDebianAllPlainD.PBase
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.EFin
/-! # The final stores of a plain kernel (shared by the encrypt and decrypt kernels)

The last segment stores the last output block at `out + 16 (N - 1)`, the counter word of `ivec`
(`str w12, [x16, #12]`) and `Xi`. From `MemAt (N - 1)`, `end_mem` gives every memory field of
`AtEnd`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Sp80038D

theorem w32_cells (m : Memory) (a b : BitVec 64) (v : BitVec 32)
    (h : ∀ j, j < 4 → b ≠ a + BitVec.ofNat 64 j) : (m.write32 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  simp only [Memory.write32, Memory.write8, BitVec.add_zero, h0, h1, h2, h3, if_false]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.TailFin
/-! # The last block of the dec-128 tail (`F1`, `shl`, `F2`) in closed form

With `x1 = 128 N` the masks are all ones: `F1` leaves `v5`, `x6`, `x7` as they are and the
merge words `x4`, `x5` (read from the output block) are zero, so `F2` stores the pending
plaintext `x7:x6`. `F2` writes the counter word, the output block and `Xi` in this order; the
first two commute (`w128_w32_comm`), giving the order of `end_mem`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

attribute [local irreducible] Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Sp80038D AesGcmPlain

/-! ## Masks -/

/-! ## Memory: the counter word and the output block commute -/

theorem w8_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 8) : (m.write8 x v).cells b = (m'.write8 x v).cells b := by
  unfold Memory.write8
  dsimp only
  by_cases e : b = x
  · subst e; simp only [if_true, Memory.rawPerm, h]
  · simp only [e, if_false, h]

theorem w64_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 64) : (m.write64 x v).cells b = (m'.write64 x v).cells b := by
  unfold Memory.write64
  dsimp only
  exact w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr h _ _)
    _ _) _ _) _ _) _ _) _ _) _ _) _ _

theorem w128_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 128) : (m.write128 x v).cells b = (m'.write128 x v).cells b := by
  unfold Memory.write128
  dsimp only
  exact w64_congr (w64_congr h _ _) _ _

theorem w32_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 32) : (m.write32 x v).cells b = (m'.write32 x v).cells b := by
  unfold Memory.write32
  dsimp only
  exact w8_congr (w8_congr (w8_congr (w8_congr h _ _) _ _) _ _) _ _

theorem w128_w32_comm_pd_oai (m : Memory) (a b : BitVec 64) (v : BitVec 128) (w : BitVec 32)
    (h : ∀ i, i < 16 → ∀ j, j < 4 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.write32 b w).write128 a v = (m.write128 a v).write32 b w := by
  apply Memory.ext
  funext c
  by_cases ha : ∃ i, i < 16 ∧ c = a + BitVec.ofNat 64 i
  · obtain ⟨i, hi, rfl⟩ := ha
    rw [w32_cells _ _ _ _ fun j hj => h i hi j hj]
    exact w128_congr (w32_cells _ _ _ _ fun j hj => h i hi j hj) _ _
  · have hc : ∀ j, j < 16 → c ≠ a + BitVec.ofNat 64 j := fun j hj e => ha ⟨j, hj, e⟩
    rw [w128_cells _ _ _ _ hc]
    exact w32_congr (w128_cells _ _ _ _ hc).symm _ _

/-! ## `F1` and `F2` -/

end AesGcmPlain.D128
end

theorem solution : type_of% @AesGcmPlain.D128.w128_w32_comm_pd_oai := @AesGcmPlain.D128.w128_w32_comm_pd_oai
