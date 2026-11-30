-- Prove2me | solution 1 for CountingLinExt33.ram_weighted_table_update
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T12:52:38.98024+00:00
-- url     : https://prove2.me/submissions/0fc0f2cd-c731-48c9-ac56-8b75bfc87e8a

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
open MinrankTW

section -- RAMExecComposition


namespace CountingLinExt33.RAMFootprint

open MinrankTW

theorem run_add (prog : List Instr) (c : Config) (t u : ℕ) :
    run prog c (t + u) = run prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, run, ih]

theorem runCost_add (prog : List Instr) (c : Config) (t u : ℕ) :
    runCost prog c (t + u) = runCost prog c t + runCost prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run, runCost]
  | succ t ih => rw [Nat.succ_add, runCost, ih, runCost, run, Nat.add_assoc]

end CountingLinExt33.RAMFootprint

end

section -- RAMWeightedTable


namespace CountingLinExt33.RAMWeightedTable

open MinrankTW CountingLinExt33.RAMFootprint

/-- Registers 0, 1 and 2 hold the source address, destination address and weight.
Registers 3 through 7 are scratch. The table begins at address 8.
The block falls through to the next instruction after recording the update. -/
def block (entry : ℕ) : List Instr :=
  [.load 3 0, .load 4 1, .const 5 1, .const 7 0, .add 6 2 7,
   .jz 6 (entry + 9), .add 4 4 3, .sub 6 6 5, .jz 7 (entry + 5), .store 1 4]

def program (head suffix : List Instr) : List Instr :=
  (head ++ block head.length) ++ suffix

private theorem fetch (head suffix : List Instr) (slot : ℕ) (hslot : slot < 10) :
    (program head suffix)[head.length + slot]? = (block head.length)[slot]? := by
  unfold program
  rw [List.getElem?_append_left (by simpa [block] using Nat.add_lt_add_left hslot head.length)]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private def scratch (m : ℕ → ℕ) (source acc left : ℕ) : ℕ → ℕ :=
  fun i => if i = 3 then source else if i = 4 then acc else if i = 5 then 1 else
    if i = 6 then left else if i = 7 then 0 else m i

private theorem scratch_high (m : ℕ → ℕ) (source acc left i : ℕ) (hi : 8 ≤ i) :
    scratch m source acc left i = m i := by
  have hd (j : ℕ) (hj : j < 8) : i ≠ j := by omega
  simp [scratch, hd 3 (by decide), hd 4 (by decide), hd 5 (by decide),
    hd 6 (by decide), hd 7 (by decide)]

private theorem exec_setup (head suffix : List Instr) (m : ℕ → ℕ)
    (hd : 8 ≤ m 1) :
    run (program head suffix) ⟨head.length, m⟩ 5 =
      ⟨head.length + 5, scratch m (m (m 0)) (m (m 1)) (m 2)⟩ := by
  have h0 := fetch head suffix 0 (by decide)
  simp only [Nat.add_zero] at h0
  have hd3 : m 1 ≠ 3 := by omega
  simp only [run, step, h0, fetch head suffix 1 (by decide),
    fetch head suffix 2 (by decide), fetch head suffix 3 (by decide),
    fetch head suffix 4 (by decide), block, List.getElem?_cons_zero, List.getElem?_cons_succ]
  congr 1
  funext i
  by_cases hi : i < 8
  · interval_cases i <;> simp [scratch, Function.update, hd3]
  · have hd (j : ℕ) (hj : j < 8) : i ≠ j := by omega
    simp [scratch, Function.update, hd 3 (by decide), hd 4 (by decide),
      hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]

private theorem exec_loop_step (head suffix : List Instr) (m : ℕ → ℕ)
    (source acc left : ℕ) :
    run (program head suffix) ⟨head.length + 5, scratch m source acc (left+1)⟩ 4 =
      ⟨head.length + 5, scratch m source (acc+source) left⟩ := by
  simp [run, step, fetch head suffix 5 (by decide), fetch head suffix 6 (by decide),
    fetch head suffix 7 (by decide), fetch head suffix 8 (by decide), block, scratch,
    Function.update]
  funext i
  by_cases hi : i < 8
  · interval_cases i <;> simp [scratch]
  · have hd (j : ℕ) (hj : j < 8) : i ≠ j := by omega
    simp [scratch, hd 3 (by decide), hd 4 (by decide), hd 5 (by decide),
      hd 6 (by decide), hd 7 (by decide)]

private theorem exec_loop (head suffix : List Instr) (m : ℕ → ℕ) (source acc left : ℕ) :
    run (program head suffix) ⟨head.length + 5, scratch m source acc left⟩ (4*left) =
      ⟨head.length + 5, scratch m source (acc+left*source) 0⟩ := by
  induction left generalizing acc with
  | zero => simp [run]
  | succ left ih =>
    rw [show 4*(left+1) = 4+4*left by omega, run_add, exec_loop_step, ih]
    rw [Nat.add_mul, one_mul]
    congr 2
    omega

private theorem exec_store (head suffix : List Instr) (m : ℕ → ℕ) (source acc : ℕ) :
    run (program head suffix) ⟨head.length+5, scratch m source acc 0⟩ 2 =
      ⟨head.length+10, Function.update (scratch m source acc 0) (m 1) acc⟩ := by
  simp [run, step, fetch head suffix 5 (by decide), fetch head suffix 9 (by decide), block, scratch]

/-- One exact weighted transition in the published instruction semantics.
The same block works with any instruction head and suffix. -/
theorem weighted_update_value (head suffix : List Instr) (m : ℕ → ℕ)
    (hdst : 8 ≤ m 1) :
    let S := run (program head suffix) ⟨head.length,m⟩ (7+4*m 2)
    S.pc = head.length+10 ∧
      S.mem (m 1) = m (m 1) + m 2 * m (m 0) ∧
      (∀ i < 3, S.mem i = m i) ∧
      (∀ i, 8 ≤ i → i ≠ m 1 → S.mem i = m i) := by
  dsimp only
  rw [show 7+4*m 2 = 5+(4*m 2+2) by omega,
    run_add, exec_setup head suffix m hdst, run_add, exec_loop, exec_store]
  refine ⟨rfl, by simp, ?_, ?_⟩
  · intro i hi
    have hne : i ≠ m 1 := by omega
    have hd (j : ℕ) (hj : 3 ≤ j) : i ≠ j := by omega
    simp [Function.update_of_ne hne, scratch, hd 3 (by decide), hd 4 (by decide),
      hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]
  · intro i hi hne
    change Function.update (scratch m _ _ 0) (m 1) _ i = m i
    rw [Function.update_of_ne hne]
    exact scratch_high _ _ _ _ _ hi

#print axioms weighted_update_value


private theorem bits_le {x B : ℕ} (h : x ≤ B) : logLen x ≤ logLen B :=
  Nat.add_le_add_right (Nat.size_le_size h) 1

private theorem four_le_bits (head : List Instr) {B : ℕ} (h : head.length + 10 ≤ B) :
    4 ≤ logLen B :=
  le_trans (show 4 ≤ logLen 7 by decide) (bits_le (by omega : 7 ≤ B))

private theorem cost_setup (head suffix : List Instr) (m : ℕ → ℕ) (B : ℕ)
    (hd : 8 ≤ m 1) (hB : head.length+10 ≤ B)
    (h0 : m 0 ≤ B) (h1 : m 1 ≤ B) (hw : m 2 ≤ B)
    (hs : m (m 0) ≤ B) (ha : m (m 1) ≤ B) :
    runCost (program head suffix) ⟨head.length, m⟩ 5 ≤ 35 * logLen B := by
  have hfetch0 := fetch head suffix 0 (by decide)
  simp only [Nat.add_zero] at hfetch0
  have hd3 : m 1 ≠ 3 := by omega
  have hMin := four_le_bits head hB
  have hl0 := bits_le h0
  have hl1 := bits_le h1
  have hlw := bits_le hw
  have hls := bits_le hs
  have hla := bits_le ha
  simp [runCost, stepCost, step, hfetch0, fetch head suffix 1 (by decide), fetch head suffix 2 (by decide),
    fetch head suffix 3 (by decide), fetch head suffix 4 (by decide), block, Function.update, hd3]
  norm_num [show logLen 0 = 1 by decide, show logLen 1 = 2 by decide, show logLen 2 = 3 by decide,
    show logLen 3 = 3 by decide, show logLen 4 = 4 by decide, show logLen 5 = 4 by decide,
    show logLen 6 = 4 by decide, show logLen 7 = 4 by decide]
  omega

private theorem cost_loop_step (head suffix : List Instr) (m : ℕ → ℕ)
    (source acc left B : ℕ) (hB : head.length+10 ≤ B) (hs : source ≤ B)
    (ha : acc+source ≤ B) (hw : left+1 ≤ B) :
    runCost (program head suffix) ⟨head.length+5, scratch m source acc (left+1)⟩ 4 ≤ 28*logLen B := by
  have hMin := four_le_bits head hB
  have hJ1 := bits_le (by omega : head.length + 9 ≤ B)
  have hJ2 := bits_le (by omega : head.length + 5 ≤ B)
  have hlS := bits_le hs
  have hlA := bits_le (by omega : acc ≤ B)
  have hlAp := bits_le ha
  have hlL := bits_le hw
  have hlL0 := bits_le (by omega : left ≤ B)
  simp [runCost, stepCost, step, fetch head suffix 5 (by decide), fetch head suffix 6 (by decide),
    fetch head suffix 7 (by decide), fetch head suffix 8 (by decide), block, scratch, Function.update]
  norm_num [show logLen 0 = 1 by decide, show logLen 1 = 2 by decide, show logLen 3 = 3 by decide,
    show logLen 4 = 4 by decide, show logLen 5 = 4 by decide, show logLen 6 = 4 by decide,
    show logLen 7 = 4 by decide]
  omega

private theorem cost_loop (head suffix : List Instr) (m : ℕ → ℕ) (source acc left B : ℕ)
    (hB : head.length+10 ≤ B) (hs : source ≤ B) (ha : acc+left*source ≤ B)
    (hw : left ≤ B) :
    runCost (program head suffix) ⟨head.length+5, scratch m source acc left⟩ (4*left) ≤
      left*(28*logLen B) := by
  induction left generalizing acc with
  | zero => simp [runCost]
  | succ left ih =>
    have hA : acc+source+left*source ≤ B := by
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha
    have hfirst : acc+source ≤ B := le_trans (Nat.le_add_right _ _) hA
    have hstep := cost_loop_step head suffix m source acc left B hB hs hfirst hw
    have hrest := ih (acc+source) hA (by omega)
    rw [show 4*(left+1) = 4+4*left by omega, runCost_add, exec_loop_step]
    have ht := Nat.add_le_add hstep hrest
    simpa [Nat.succ_mul, Nat.add_comm] using ht

private theorem cost_store (head suffix : List Instr) (m : ℕ → ℕ) (source acc B : ℕ)
    (hB : head.length+10 ≤ B) (hd : m 1 ≤ B) (ha : acc ≤ B) :
    runCost (program head suffix) ⟨head.length+5,scratch m source acc 0⟩ 2 ≤ 14*logLen B := by
  have hMin := four_le_bits head hB
  have hJ := bits_le (by omega : head.length+9 ≤ B)
  have hlD := bits_le hd
  have hlA := bits_le ha
  simp [runCost, stepCost, step, fetch head suffix 5 (by decide), fetch head suffix 9 (by decide),
    block, scratch]
  norm_num [show logLen 0 = 1 by decide, show logLen 1 = 2 by decide,
    show logLen 4 = 4 by decide, show logLen 6 = 4 by decide]
  omega

/-- One weighted transition takes at most (7+4w) steps and log cost at most
((49+28w)ell(B)). Only the touched table values and static addresses must
fit the word bound. -/
theorem weighted_update_cost (head suffix : List Instr) (m : ℕ → ℕ) (B : ℕ)
    (hdst : 8 ≤ m 1) (hB : head.length+10 ≤ B)
    (h0 : m 0 ≤ B) (h1 : m 1 ≤ B) (hw : m 2 ≤ B)
    (hsource : m (m 0) ≤ B) (hresult : m (m 1) + m 2 * m (m 0) ≤ B) :
    runCost (program head suffix) ⟨head.length,m⟩ (7+4*m 2) ≤
      (49+28*m 2)*logLen B := by
  have hold : m (m 1) ≤ B := le_trans (Nat.le_add_right _ _) hresult
  have hsetup := cost_setup head suffix m B hdst hB h0 h1 hw hsource hold
  have hloop := cost_loop head suffix m (m (m 0)) (m (m 1)) (m 2) B hB hsource hresult hw
  have hfinal := cost_store head suffix m (m (m 0)) (m (m 1)+m 2*m (m 0)) B hB h1 hresult
  rw [show 7+4*m 2 = 5+(4*m 2+2) by omega,
    runCost_add, exec_setup head suffix m hdst, runCost_add, exec_loop]
  calc
    _ ≤ 35*logLen B + (m 2*(28*logLen B) + 14*logLen B) :=
      Nat.add_le_add hsetup (Nat.add_le_add hloop hfinal)
    _ = _ := by ring

#print axioms weighted_update_cost

end CountingLinExt33.RAMWeightedTable

end

section -- RAMWeightedTableTarget


namespace CountingLinExt33

open MinrankTW

theorem weighted_table_checked :
    ∃ (update : ℕ → List Instr), (∀ entry, (update entry).length = 10) ∧
      ∀ (head tail : List Instr) (mem : ℕ → ℕ) (B : ℕ),
        8 ≤ mem 1 → head.length + 10 ≤ B → mem 0 ≤ B → mem 1 ≤ B → mem 2 ≤ B →
        mem (mem 0) ≤ B → mem (mem 1) + mem 2 * mem (mem 0) ≤ B →
        let P := (head ++ update head.length) ++ tail
        let c : Config := ⟨head.length, mem⟩
        let steps := 7 + 4 * mem 2
        let out := run P c steps
        out.pc = head.length + 10 ∧ out.mem (mem 1) = mem (mem 1) + mem 2 * mem (mem 0) ∧
          (∀ i < 3, out.mem i = mem i) ∧ (∀ i, 8 ≤ i → i ≠ mem 1 → out.mem i = mem i) ∧
          runCost P c steps ≤ (49 + 28 * mem 2) * logLen B := by
  refine ⟨RAMWeightedTable.block, fun _ => rfl, ?_⟩
  intro head tail mem B hd hb h0 h1 hw hs hr
  have he := RAMWeightedTable.weighted_update_value head tail mem hd
  have hc := RAMWeightedTable.weighted_update_cost head tail mem B hd hb h0 h1 hw hs hr
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, hc⟩

#print axioms weighted_table_checked

end CountingLinExt33

end

namespace CountingLinExt33

theorem _root_.solution :
    ∃ (update : ℕ → List Instr), (∀ entry, (update entry).length = 10) ∧
      ∀ (head tail : List Instr) (mem : ℕ → ℕ) (B : ℕ),
        8 ≤ mem 1 → head.length + 10 ≤ B → mem 0 ≤ B → mem 1 ≤ B → mem 2 ≤ B →
        mem (mem 0) ≤ B → mem (mem 1) + mem 2 * mem (mem 0) ≤ B →
        let P := (head ++ update head.length) ++ tail
        let c : Config := ⟨head.length, mem⟩
        let steps := 7 + 4 * mem 2
        let out := run P c steps
        out.pc = head.length + 10 ∧ out.mem (mem 1) = mem (mem 1) + mem 2 * mem (mem 0) ∧
          (∀ i < 3, out.mem i = mem i) ∧ (∀ i, 8 ≤ i → i ≠ mem 1 → out.mem i = mem i) ∧
          runCost P c steps ≤ (49 + 28 * mem 2) * logLen B := CountingLinExt33.weighted_table_checked

end CountingLinExt33
