-- Prove2me | solution 1 for DynStrings.Supplement.tree_retrieval_wordram
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:03:47.370879+00:00
-- url     : https://prove2.me/submissions/c72c402f-5f1c-488a-b6dd-0e33d2345d92

import Definitions.hex_9e.hex_f7.Def_DynStrings_Supplement_TreeRead
import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps

open DynStrings.Supplement

namespace DynStrings.Supplement

/-- A live block accounts for its contents and the allocation record. -/
def Mem.blockWords {w : ℕ} (m : Mem w) (b : ℕ) : ℕ :=
  match m.heap b with
  | none => 0
  | some B => B.size + 1

/-- Allocated addresses never get reused, and updating a cell does not
change the size of its block. -/
structure HeapEvolution {w : ℕ} (before after : Mem w) : Prop where
  nextMono : before.next ≤ after.next
  oldSizes : ∀ b < before.next, after.blockWords b = 0 ∨
    after.blockWords b = before.blockWords b
  futureSizes : ∀ b, after.next ≤ b → after.blockWords b ≤ before.blockWords b

theorem HeapEvolution.trans {w : ℕ} {m₀ m₁ m₂ : Mem w} (h₀ : HeapEvolution m₀ m₁)
    (h₁ : HeapEvolution m₁ m₂) : HeapEvolution m₀ m₂ := by
  refine ⟨h₀.nextMono.trans h₁.nextMono, ?_, ?_⟩
  · intro b hb
    rcases h₁.oldSizes b (hb.trans_le h₀.nextMono) with h | h
    · exact Or.inl h
    · rw [h]
      exact h₀.oldSizes b hb
  · intro b hb
    exact (h₁.futureSizes b hb).trans (h₀.futureSizes b (h₁.nextMono.trans hb))

private theorem heap_evolution_same_heap {w : ℕ} {m m' : Mem w}
    (hn : m.next ≤ m'.next) (hh : m'.heap = m.heap) : HeapEvolution m m' :=
  ⟨hn, fun _ _ => Or.inr (by simp [Mem.blockWords, hh]), fun _ _ => by simp [Mem.blockWords, hh]⟩

set_option maxHeartbeats 1800000 in
theorem step_heap_evolution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (c : Config w) : HeapEvolution c.mem (step junk P ω c).mem := by
  unfold step
  split
  · exact heap_evolution_same_heap le_rfl rfl
  · cases hi : P[c.pc]? with
    | none => exact heap_evolution_same_heap le_rfl rfl
    | some ins =>
      cases ins <;> simp only [hi]
      case store i j k =>
        cases hptr : c.mem.regs i with
        | word x =>
          simp only [hptr]
          exact heap_evolution_same_heap le_rfl rfl
        | ptr addr =>
          cases hoff : c.mem.regs j with
          | ptr other =>
            simp only [hptr, hoff]
            exact heap_evolution_same_heap le_rfl rfl
          | word offset =>
            simp only [hptr, hoff]
            cases he : c.mem.heap addr with
            | none =>
              simp only [he]
              exact heap_evolution_same_heap le_rfl rfl
            | some B =>
              simp only [he]
              split
              · let updated : Block w := { B with data := Function.update B.data offset.toNat (c.mem.regs k) }
                have hsize (b : ℕ) :
                    ({ c.mem with heap := Function.update c.mem.heap addr (some updated) }).blockWords b =
                      c.mem.blockWords b := by
                  by_cases hb : b = addr
                  · subst b
                    simp [Mem.blockWords, he, updated]
                  · simp [Mem.blockWords, Function.update_of_ne hb]
                exact ⟨le_rfl, fun b _ => Or.inr (hsize b), fun b _ => (hsize b).le⟩
              · exact heap_evolution_same_heap le_rfl rfl
      case alloc i j =>
        cases hs : c.mem.regs j with
        | ptr a =>
          simp only [hs]
          exact heap_evolution_same_heap le_rfl rfl
        | word x =>
          simp only [hs]
          refine ⟨Nat.le_succ _, ?_, ?_⟩
          · intro b hb
            right
            simp [Mem.blockWords, Function.update_of_ne (Nat.ne_of_lt hb)]
          · intro b hb
            have hn : b ≠ c.mem.next := (Nat.ne_of_lt (Nat.lt_of_succ_le hb)).symm
            simp [Mem.blockWords, Function.update_of_ne hn]
      case free i =>
        cases hs : c.mem.regs i with
        | word x =>
          simp only [hs]
          exact heap_evolution_same_heap le_rfl rfl
        | ptr addr =>
          simp only [hs]
          cases hf : c.mem.heap addr with
          | none =>
            simp only [hf]
            exact heap_evolution_same_heap le_rfl rfl
          | some B =>
            simp only [hf]
            split
            · have hsize (b : ℕ) : ({ c.mem with heap := Function.update c.mem.heap addr none }).blockWords b = 0 ∨
                  ({ c.mem with heap := Function.update c.mem.heap addr none }).blockWords b = c.mem.blockWords b := by
                by_cases hb : b = addr
                · subst b
                  left
                  simp [Mem.blockWords]
                · right
                  simp [Mem.blockWords, Function.update_of_ne hb]
              refine ⟨le_rfl, fun b _ => hsize b, ?_⟩
              intro b _
              rcases hsize b with he | he
              · rw [he]; exact Nat.zero_le _
              · exact he.le
            · exact heap_evolution_same_heap le_rfl rfl
      all_goals repeat first
        | exact heap_evolution_same_heap le_rfl rfl
        | (split <;> try simp_all)

theorem run_heap_evolution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (c : Config w) (n : ℕ) : HeapEvolution c.mem (run junk P ω c n).mem := by
  induction n with
  | zero => exact heap_evolution_same_heap le_rfl rfl
  | succ n ih =>
    rw [run, Function.iterate_succ_apply']
    exact ih.trans (step_heap_evolution junk P ω _)

theorem Mem.blockWords_le_of_old {w : ℕ} {m m' : Mem w} (h : HeapEvolution m m')
    {b : ℕ} (hb : b < m.next) : m'.blockWords b ≤ m.blockWords b := by
  rcases h.oldSizes b hb with h | h
  · simp [h]
  · exact h.le

/-- Current space of blocks allocated at or after the given frontier. -/
def Mem.freshWords {w : ℕ} (m : Mem w) (lo : ℕ) : ℕ :=
  ∑ b ∈ Finset.Ico lo m.next, m.blockWords b

theorem Mem.freshWords_growth {w : ℕ} {m m' : Mem w}
    (h : HeapEvolution m m') (lo : ℕ) (hl : lo ≤ m.next) :
    m'.freshWords lo ≤ m.freshWords lo + m'.freshWords m.next := by
  have hdis : Disjoint (Finset.Ico lo m.next) (Finset.Ico m.next m'.next) := by
    apply Finset.disjoint_left.mpr
    intro b h₁ h₂
    exact (Nat.not_le_of_lt (Finset.mem_Ico.mp h₁).2) (Finset.mem_Ico.mp h₂).1
  rw [Mem.freshWords, ← Finset.Ico_union_Ico_eq_Ico hl h.nextMono, Finset.sum_union hdis]
  exact Nat.add_le_add_right
    (Finset.sum_le_sum fun b hb => Mem.blockWords_le_of_old h (Finset.mem_Ico.mp hb).2) _

end DynStrings.Supplement

namespace DynStrings.Supplement

theorem Mem.freshWords_of_next_le {w : ℕ} (m : Mem w) {lo : ℕ} (h : m.next ≤ lo) :
    m.freshWords lo = 0 := by
  simp [Mem.freshWords, Finset.Ico_eq_empty_of_le h]

theorem Mem.freshWords_succ {w : ℕ} (m : Mem w) (lo : ℕ) (h : m.next = lo + 1) :
    m.freshWords lo = m.blockWords lo := by
  rw [Mem.freshWords, h, Nat.Ico_succ_singleton]
  exact Finset.sum_singleton _ _

theorem run_heap_evolution_interval {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (c : Config w) {i j : ℕ} (h : i ≤ j) :
    HeapEvolution (run junk P ω c i).mem (run junk P ω c j).mem := by
  have he : run junk P ω c j = run junk P ω (run junk P ω c i) (j - i) := by
    rw [run, run, run, ← Function.iterate_add_apply, Nat.sub_add_cancel h]
  rw [he]
  exact run_heap_evolution junk P ω _ _

theorem run_freshWords_no_alloc {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (c : Config w) {i j : ℕ} (h : i ≤ j)
    (hn : (run junk P ω c j).mem.next = c.mem.next) :
    (run junk P ω c i).mem.freshWords c.mem.next = 0 :=
  Mem.freshWords_of_next_le _ ((run_heap_evolution_interval junk P ω c h).nextMono.trans_eq hn)

theorem run_freshWords_one_alloc {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (c : Config w) {i j : ℕ} (h : i ≤ j)
    (hn : (run junk P ω c j).mem.next = c.mem.next + 1)
    (hpos : 0 < (run junk P ω c j).mem.blockWords c.mem.next) :
    (run junk P ω c i).mem.freshWords c.mem.next ≤
      (run junk P ω c j).mem.blockWords c.mem.next := by
  have he := run_heap_evolution_interval junk P ω c h
  have hl := (run_heap_evolution junk P ω c i).nextMono
  have hu := he.nextMono.trans_eq hn
  by_cases hsame : (run junk P ω c i).mem.next = c.mem.next
  · rw [Mem.freshWords_of_next_le _ hsame.le]
    exact Nat.zero_le _
  · have hsucc : (run junk P ω c i).mem.next = c.mem.next + 1 := by omega
    rw [Mem.freshWords_succ _ _ hsucc]
    rcases he.oldSizes c.mem.next (hsucc.symm ▸ Nat.lt_succ_self _) with hz | heq
    · exact (hpos.ne' hz).elim
    · exact heq.ge

/-- Between operations only addresses before the allocation frontier can be
live. This invariant is preserved by every instruction. -/
def Mem.FrontierClean {w : ℕ} (m : Mem w) : Prop := ∀ b, m.next ≤ b → m.heap b = none

theorem HeapEvolution.frontierClean {w : ℕ} {m m' : Mem w} (he : HeapEvolution m m')
    (hc : m.FrontierClean) : m'.FrontierClean := by
  intro b hb
  have h := he.futureSizes b hb
  have heq := hc b (he.nextMono.trans hb)
  unfold Mem.blockWords at h
  rw [heq] at h
  cases hr : m'.heap b with
  | none => rfl
  | some B => simp [hr] at h

end DynStrings.Supplement

namespace DynStrings.Supplement

theorem Mem.freshWords_split {w : ℕ} (m : Mem w) (lo middle : ℕ)
    (hl : lo ≤ middle) (hm : middle ≤ m.next) :
    m.freshWords lo = m.freshWords middle + ∑ b ∈ Finset.Ico lo middle, m.blockWords b := by
  have hdis : Disjoint (Finset.Ico lo middle) (Finset.Ico middle m.next) := by
    apply Finset.disjoint_left.mpr
    intro b hb hc
    exact (Nat.not_le_of_lt (Finset.mem_Ico.mp hb).2) (Finset.mem_Ico.mp hc).1
  unfold Mem.freshWords
  nth_rw 1 [← Finset.Ico_union_Ico_eq_Ico hl hm]
  rw [Finset.sum_union hdis, Nat.add_comm]

theorem run_steps_add {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  simp only [run, Function.iterate_add_apply, Nat.add_comm a b]

/-- A bound on the current size of newly allocated blocks throughout a
fixed trace. It counts all the steps inside every instruction fragment. -/
def FreshTraceBound {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (c : Config w) (ticks lo cap : ℕ) : Prop :=
  ∀ k ≤ ticks, (run junk P ω c k).mem.freshWords lo ≤ cap

theorem freshTraceBound_append {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c c' : Config w) (a b lo x y : ℕ) (hc : run junk P ω c a = c')
    (hlo : lo ≤ c'.mem.next) (hx : FreshTraceBound junk P ω c a lo x)
    (hy : FreshTraceBound junk P ω c' b c'.mem.next y) :
    FreshTraceBound junk P ω c (a + b) lo (max x (c'.mem.freshWords lo + y)) := by
  intro ticks h
  by_cases ht : ticks ≤ a
  · exact (hx ticks ht).trans (le_max_left _ _)
  · let r := ticks - a
    have hr : r ≤ b := by dsimp [r]; omega
    have he : ticks = a + r := by dsimp [r]; omega
    rw [he, run_steps_add, hc]
    have hg := Mem.freshWords_growth (run_heap_evolution junk P ω c' r) lo hlo
    exact hg.trans ((Nat.add_le_add_left (hy r hr) _).trans (le_max_right _ _))

end DynStrings.Supplement

namespace DynStrings.Supplement

/-- The result array is excluded from retrieval's transient space. Other
transient blocks are bounded by current occupancy above the array. -/
theorem get_transient_le_fresh_words {w : ℕ} (out : ℕ) (fin m : Mem w)
    (hfrontier : m.FrontierClean) (hnext : m.next ≤ fin.next) (houtput : fin.heap out ≠ none) :
    transientAt out fin m ≤ m.freshWords (out + 1) := by
  classical
  let val (b : ℕ) : ℕ := if fin.heap b = none then m.blockWords b else 0
  have hval : transientAt out fin m = ∑ b ∈ Finset.Ico out fin.next, val b := by
    unfold transientAt
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : fin.heap b = none
    · cases he : m.heap b <;> simp [val, Mem.blockWords, hb, he]
    · simp [val, hb]
  rw [hval, Mem.freshWords]
  have hsubset : Finset.Ico (out + 1) m.next ⊆ Finset.Ico out fin.next := by
    intro b hb
    have h := Finset.mem_Ico.mp hb
    exact Finset.mem_Ico.mpr ⟨(Nat.le_succ _).trans h.1, h.2.trans_le hnext⟩
  rw [← Finset.sum_subset hsubset]
  · exact Finset.sum_le_sum fun i _ => by unfold val; split <;> simp
  · intro b hb hsmall
    by_cases he : b = out
    · subst b
      simp [val, houtput]
    · have hle : out + 1 ≤ b := by
        have := (Finset.mem_Ico.mp hb).1
        omega
      have hn : m.next ≤ b := Nat.le_of_not_gt fun hlt => hsmall (Finset.mem_Ico.mpr ⟨hle, hlt⟩)
      simp [val, Mem.blockWords, hfrontier b hn]

end DynStrings.Supplement

open DynStrings.Supplement

set_option maxHeartbeats 1300000 in
theorem get_empty_exact {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (m : Mem w)
    (ω : Coins) (empty : ℕ) :
    let start : Config w := ⟨0, m.setReg 0 (.word (BitVec.ofNat w empty)), .running⟩
    let final := run junk (treeRead empty) ω start 11
    final.status = .halted ∧ final.mem.regs 0 = .ptr m.next ∧
      final.mem.heap m.next = some ⟨0, fun i => .word (junk m.next i), false⟩ ∧
      final.mem.next = m.next + 1 ∧ final.mem.coin = m.coin := by
  have hw₀ : w ≠ 0 := by omega
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, hw₀]

set_option maxHeartbeats 2200000 in
theorem get_terminal_exact {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (m : Mem w) (ω : Coins) (empty root b : ℕ) (R B : Block w) (a : BitVec w)
    (hrnew : root < m.next) (hbnew : b < m.next) (hr : m.heap root = some R) (hb : m.heap b = some B)
    (hrsize : 0 < R.size) (hbsize : 2 < B.size) (hroot : R.data 0 = .ptr b)
    (hz : B.data 0 = .word 0) (h₁ : B.data 1 = .word 1) (h₂ : B.data 2 = .word a) :
    let start : Config w := ⟨0, m.setReg 0 (.ptr root), .running⟩
    let final := run junk (treeRead empty) ω start 25
    final.status = .halted ∧ final.mem.regs 0 = .ptr m.next ∧
      (∃ out, final.mem.heap m.next = some out ∧ out.size = 1 ∧ out.data 0 = .word a) ∧
      final.mem.next = m.next + 1 ∧ final.mem.coin = m.coin := by
  have hw₀ : w ≠ 0 := by omega
  have hM : 2 < 2 ^ w :=
    (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₁ : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt hM
  have hbne : m.next ≠ b := (Nat.ne_of_lt hbnew).symm
  have hbne' : b ≠ m.next := Nat.ne_of_lt hbnew
  have hB₁ : 1 < B.size := by omega
  have hB₀ : 0 < B.size := by omega
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, BinOp.eval, hw₀, hm₁, hm₂, hr, hb, hrsize, hbsize, hroot,
    hz, h₁, h₂, hbne, hbne', hB₀, hB₁]

namespace DynStrings.Supplement

private structure ReadConstants {w : ℕ} (m : Mem w) : Prop where
  zero : m.regs 15 = .word 0
  one : m.regs 16 = .word 1
  two : m.regs 17 = .word 2
  three : m.regs 18 = .word 3

private def updateReadCell {w : ℕ} (m : Mem w) (b i : ℕ) (B : Block w) (v : Val w) : Mem w :=
  { m with heap := Function.update m.heap b (some { B with data := Function.update B.data i v }) }

set_option maxHeartbeats 1800000 in
/-- The terminal case of the traversal loop appends one character and
returns to the resume state. It changes no symbol block. -/
private theorem treeRead_terminal_step {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    (m : Mem w) (hc : ReadConstants m) (node output : ℕ)
    (S B : Block w) (a i : BitVec w)
    (hnode : m.regs 7 = .ptr node) (hout : m.regs 5 = .ptr output) (hi : m.regs 6 = .word i)
    (hs : m.heap node = some S) (hb : m.heap output = some B)
    (hsz : 2 < S.size) (hfit : i.toNat < B.size) (hown : B.callerOwned = false)
    (htag : S.data 0 = .word 0) (hchar : S.data 2 = .word a) :
    let m' := (updateReadCell (((m.setReg 9 (.word 0)).setReg 11 (.word 1)).setReg 10 (.word a))
      output i.toNat B (.word a)).setReg 6 (.word (i + 1))
    run junk (treeRead empty) ω ⟨12, m, .running⟩ 6 = ⟨31, m', .running⟩ := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 2 < 2 ^ w := (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hsz₀ : 0 < S.size := by omega
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt hp
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, BinOp.eval, updateReadCell, hc.zero, hc.one, hc.two,
    hnode, hout, hi, hs, hb, hsz, hfit, hown, htag, hchar, hw₀, hm₂, hsz₀]

set_option maxHeartbeats 1800000 in
/-- The empty continuation terminates the traversal and returns the
already filled output array. -/
private theorem treeRead_empty_continuation {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    (m : Mem w) (hc : ReadConstants m) (out : ℕ)
    (hs : m.regs 8 = .word 0) (ho : m.regs 5 = .ptr out) :
    run junk (treeRead empty) ω ⟨31, m, .running⟩ 4 =
      ⟨53, (m.setReg 11 (.word 1)).setReg 0 (.ptr out), .halted⟩ := by
  have hw₀ : w ≠ 0 := by omega
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, hc.zero, hs, ho, hw₀]

set_option maxHeartbeats 1800000 in
/-- The pop block frees the completed continuation and restores its predecessor. -/
private theorem treeRead_pop {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    (m : Mem w) (hc : ReadConstants m) (stack : ℕ) (B : Block w) (previous : Val w)
    (hs : m.regs 8 = .ptr stack) (hm : m.heap stack = some B)
    (hsize : 2 < B.size) (hprev : B.data 2 = previous) (hown : B.callerOwned = false) :
    let m' := (m.setReg 14 previous)
    let freed := { m' with heap := Function.update m'.heap stack none }
    run junk (treeRead empty) ω ⟨47, m, .running⟩ 4 =
      ⟨31, freed.setReg 8 previous, .running⟩ := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 2 < 2 ^ w := (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt hp
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, hc.one, hc.two, hs, hm, hsize, hprev, hown, hw₀, hm₂]

end DynStrings.Supplement

namespace DynStrings.Supplement

/-- A continuation installed when the traversal opens a nonterminal. -/
private def readFrame {w : ℕ} (junk : ℕ → ℕ → BitVec w) (b node : ℕ)
    (prev : Val w) : Block w :=
  ⟨3, Function.update (Function.update (Function.update (fun i => .word (junk b i))
    0 (.ptr node)) 2 prev) 1 (.word 1), false⟩

set_option maxHeartbeats 2800000 in
private theorem treeRead_open_run {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w) (hc : ReadConstants m)
    (node descriptor child : ℕ) (S R : Block w)
    (hnode : m.regs 7 = .ptr node) (hs : m.heap node = some S) (hr : m.heap descriptor = some R)
    (hbelowS : node < m.next) (hbelowR : descriptor < m.next)
    (hsizeS : 2 < S.size) (hsizeR : 0 < R.size)
    (htag : S.data 0 = .word 1) (hdesc : S.data 2 = .ptr descriptor)
    (hchild : R.data 0 = .ptr child) :
    let fin := run junk (treeRead empty) ω ⟨12, m, .running⟩ 14
    fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr child ∧
      fin.mem.regs 8 = .ptr m.next ∧ fin.mem.next = m.next + 1 ∧
      fin.mem.coin = m.coin ∧ fin.mem.heap m.next = some (readFrame junk m.next node (m.regs 8)) ∧
      fin.mem.regs 5 = m.regs 5 ∧ fin.mem.regs 6 = m.regs 6 ∧ ReadConstants fin.mem ∧
      (∀ b < m.next, fin.mem.heap b = m.heap b) := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 3 < 2 ^ w := (by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₁ : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt (by omega)
  have hm₃ : 3 % 2 ^ w = 3 := Nat.mod_eq_of_lt hp
  have hsizeS₀ : 0 < S.size := by omega
  have hneS : node ≠ m.next := Nat.ne_of_lt hbelowS
  have hneR : descriptor ≠ m.next := Nat.ne_of_lt hbelowR
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, hc.zero, hc.one, hc.two, hc.three, readFrame, hnode, hs, hr,
    hsizeS, hsizeS₀, hsizeR, htag, hdesc, hchild, hw₀, hm₁, hm₂, hm₃, hneS, hneR]
  constructor
  · constructor <;> simp [Function.update, hc.zero, hc.one, hc.two, hc.three]
  · intro b h
    simp [Nat.ne_of_lt h]

set_option maxHeartbeats 2800000 in
private theorem treeRead_open_tuple {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w) (hc : ReadConstants m)
    (node descriptor array child : ℕ) (S R C : Block w)
    (hnode : m.regs 7 = .ptr node) (hs : m.heap node = some S)
    (hr : m.heap descriptor = some R) (ha : m.heap array = some C)
    (hbelowS : node < m.next) (hbelowR : descriptor < m.next) (hbelowC : array < m.next)
    (hsizeS : 2 < S.size) (hsizeR : 0 < R.size) (hsizeC : 0 < C.size)
    (htag : S.data 0 = .word 2) (hdesc : S.data 2 = .ptr descriptor)
    (harray : R.data 0 = .ptr array) (hchild : C.data 0 = .ptr child) :
    let fin := run junk (treeRead empty) ω ⟨12, m, .running⟩ 14
    fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr child ∧
      fin.mem.regs 8 = .ptr m.next ∧ fin.mem.next = m.next + 1 ∧
      fin.mem.coin = m.coin ∧ fin.mem.heap m.next = some (readFrame junk m.next node (m.regs 8)) ∧
      fin.mem.regs 5 = m.regs 5 ∧ fin.mem.regs 6 = m.regs 6 ∧ ReadConstants fin.mem ∧
      (∀ b < m.next, fin.mem.heap b = m.heap b) := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 3 < 2 ^ w := (by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₁ : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt (by omega)
  have hm₃ : 3 % 2 ^ w = 3 := Nat.mod_eq_of_lt hp
  have htag₀ : BitVec.ofNat w 2 ≠ BitVec.ofNat w 0 := by
    intro h
    have h' := congrArg BitVec.toNat h
    simpa [hm₂] using h'
  have htag₁ : BitVec.ofNat w 2 ≠ BitVec.ofNat w 1 := by
    intro h
    have h' := congrArg BitVec.toNat h
    simpa [hm₂, hm₁] using h'
  have hsizeS₀ : 0 < S.size := by omega
  have hneS : node ≠ m.next := Nat.ne_of_lt hbelowS
  have hneR : descriptor ≠ m.next := Nat.ne_of_lt hbelowR
  have hneC : array ≠ m.next := Nat.ne_of_lt hbelowC
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, hc.zero, hc.one, hc.two, hc.three, readFrame, hnode, hs, hr, ha,
    hsizeS, hsizeS₀, hsizeR, hsizeC, htag, hdesc, harray, hchild, hw₀, hm₁, hm₂, hm₃, hneS, hneR,
    hneC, htag₀, htag₁]
  constructor
  · constructor <;> simp [Function.update, hc.zero, hc.one, hc.two, hc.three]
  · intro b h
    simp [Nat.ne_of_lt h]

end DynStrings.Supplement

namespace DynStrings.Supplement

set_option maxHeartbeats 2200000 in
private theorem treeRead_resume_complete {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w) (hc : ReadConstants m)
    (frame node descriptor : ℕ) (F S R : Block w) (count : BitVec w)
    (hstack : m.regs 8 = .ptr frame)
    (hf : m.heap frame = some F) (hs : m.heap node = some S) (hr : m.heap descriptor = some R)
    (hsizeF : 1 < F.size) (hsizeS : 2 < S.size) (hsizeR : 1 < R.size)
    (hnode : F.data 0 = .ptr node) (hcount : F.data 1 = .word count)
    (hdesc : S.data 2 = .ptr descriptor) (hcount' : R.data 1 = .word count) :
    let fin := run junk (treeRead empty) ω ⟨31, m, .running⟩ 8
    fin.pc = 47 ∧ fin.status = .running ∧ fin.mem.heap = m.heap ∧
      fin.mem.regs 8 = .ptr frame ∧ ReadConstants fin.mem ∧ fin.mem.next = m.next ∧
      fin.mem.coin = m.coin ∧ fin.mem.regs 5 = m.regs 5 ∧ fin.mem.regs 6 = m.regs 6 := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 2 < 2 ^ w := (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₁ : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt hp
  have hsizeF₀ : 0 < F.size := by omega
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, hc.zero, hc.one, hc.two, hc.three, hstack, hf, hs, hr, hsizeF,
    hsizeF₀, hsizeS, hsizeR, hnode, hcount, hdesc, hcount', hw₀, hm₁, hm₂]
  constructor <;> simp [Function.update, hc.zero, hc.one, hc.two, hc.three]

set_option maxHeartbeats 3000000 in
private theorem treeRead_resume_run_child {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w) (hc : ReadConstants m)
    (frame node descriptor child : ℕ) (F S R : Block w) (idx count : BitVec w)
    (hstack : m.regs 8 = .ptr frame)
    (hf : m.heap frame = some F) (hs : m.heap node = some S) (hr : m.heap descriptor = some R)
    (hns : node ≠ frame) (hnr : descriptor ≠ frame)
    (hsizeF : 1 < F.size) (hsizeS : 2 < S.size) (hsizeR : 1 < R.size)
    (hown : F.callerOwned = false) (hidx : idx ≠ count)
    (hnode : F.data 0 = .ptr node) (hnext : F.data 1 = .word idx)
    (htag : S.data 0 = .word 1) (hdesc : S.data 2 = .ptr descriptor)
    (hcount : R.data 1 = .word count) (hchild : R.data 0 = .ptr child) :
    let fin := run junk (treeRead empty) ω ⟨31, m, .running⟩ 16
    fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr child ∧
      fin.mem.regs 8 = .ptr frame ∧
      fin.mem.heap = (updateReadCell m frame 1 F (.word (idx + 1))).heap ∧
      ReadConstants fin.mem ∧ fin.mem.next = m.next ∧ fin.mem.coin = m.coin ∧
      fin.mem.regs 5 = m.regs 5 ∧ fin.mem.regs 6 = m.regs 6 := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 2 < 2 ^ w := (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₁ : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt hp
  have hsizeF₀ : 0 < F.size := by omega
  have hsizeS₀ : 0 < S.size := by omega
  have hsizeR₀ : 0 < R.size := by omega
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, BinOp.eval, updateReadCell, hc.zero, hc.one, hc.two, hc.three,
    hstack, hf, hs, hr, hns, hnr, hsizeF, hsizeF₀, hsizeS, hsizeS₀, hsizeR, hsizeR₀, hown,
    hidx, hnode, hnext, htag, hdesc, hcount, hchild, hw₀, hm₁, hm₂]
  constructor <;> simp [Function.update, hc.zero, hc.one, hc.two, hc.three]

set_option maxHeartbeats 3000000 in
private theorem treeRead_resume_tuple_child {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w) (hc : ReadConstants m)
    (frame node descriptor array child : ℕ) (F S R C : Block w) (idx count : BitVec w)
    (hstack : m.regs 8 = .ptr frame)
    (hf : m.heap frame = some F) (hs : m.heap node = some S) (hr : m.heap descriptor = some R)
    (ha : m.heap array = some C)
    (hns : node ≠ frame) (hnr : descriptor ≠ frame) (hnc : array ≠ frame)
    (hsizeF : 1 < F.size) (hsizeS : 2 < S.size) (hsizeR : 1 < R.size)
    (hown : F.callerOwned = false) (hidx : idx ≠ count) (hbound : idx.toNat < C.size)
    (hnode : F.data 0 = .ptr node) (hnext : F.data 1 = .word idx)
    (htag : S.data 0 = .word 2) (hdesc : S.data 2 = .ptr descriptor)
    (hcount : R.data 1 = .word count) (harray : R.data 0 = .ptr array)
    (hchild : C.data idx.toNat = .ptr child) :
    let fin := run junk (treeRead empty) ω ⟨31, m, .running⟩ 16
    fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr child ∧
      fin.mem.regs 8 = .ptr frame ∧
      fin.mem.heap = (updateReadCell m frame 1 F (.word (idx + 1))).heap ∧
      ReadConstants fin.mem ∧ fin.mem.next = m.next ∧ fin.mem.coin = m.coin ∧
      fin.mem.regs 5 = m.regs 5 ∧ fin.mem.regs 6 = m.regs 6 := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 2 < 2 ^ w := (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₁ : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hm₂ : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt hp
  have htag₁ : BitVec.ofNat w 2 ≠ BitVec.ofNat w 1 := by
    intro h
    have h' := congrArg BitVec.toNat h
    simpa [hm₂, hm₁] using h'
  have hsizeF₀ : 0 < F.size := by omega
  have hsizeS₀ : 0 < S.size := by omega
  have hsizeR₀ : 0 < R.size := by omega
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, BinOp.eval, updateReadCell, hc.zero, hc.one, hc.two, hc.three,
    hstack, hf, hs, hr, ha, hns, hnr, hnc, hsizeF, hsizeF₀, hsizeS, hsizeS₀, hsizeR, hsizeR₀, hown,
    hidx, hbound, hnode, hnext, htag, htag₁, hdesc, hcount, harray, hchild, hw₀, hm₁, hm₂]
  constructor <;> simp [Function.update, hc.zero, hc.one, hc.two, hc.three]

end DynStrings.Supplement

namespace DynStrings.Supplement

set_option maxHeartbeats 2200000 in
private theorem treeRead_begin_nonempty {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w)
    (root node : ℕ) (R S : Block w) (count : BitVec w)
    (hroot : m.regs 0 = .ptr root) (hr : m.heap root = some R) (hs : m.heap node = some S)
    (hsizeR : 0 < R.size) (hsizeS : 1 < S.size)
    (hnode : R.data 0 = .ptr node) (hlen : S.data 1 = .word count) :
    let fin := run junk (treeRead empty) ω ⟨0, m, .running⟩ 12
    fin.pc = 12 ∧ fin.status = .running ∧ ReadConstants fin.mem ∧
      fin.mem.regs 5 = .ptr m.next ∧ fin.mem.regs 6 = .word 0 ∧
      fin.mem.regs 7 = .ptr node ∧ fin.mem.regs 8 = .word 0 ∧
      fin.mem.next = m.next + 1 ∧ fin.mem.coin = m.coin ∧
      fin.mem.heap m.next = some ⟨count.toNat, fun i => .word (junk m.next i), false⟩ ∧
      (∀ b < m.next, fin.mem.heap b = m.heap b) := by
  have hw₀ : w ≠ 0 := by omega
  have hp : 3 < 2 ^ w := (by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hm₁ : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  simp [run, Function.iterate_succ_apply', step, treeRead, assemble, instructionWidth, labelPC,
    Mem.setReg, Function.update, hroot, hr, hs, hsizeR, hsizeS, hnode, hlen, hw₀, hm₁]
  constructor
  · constructor <;> rfl
  · intro b hb
    simp [Nat.ne_of_lt hb]

end DynStrings.Supplement

namespace DynStrings.Supplement

private structure ReadIO {w : ℕ} (frozen m : Mem w) (output capacity : ℕ)
    (written : List (BitVec w)) (stack : Val w) : Prop where
  frozenHeap : ∀ b < frozen.next, m.heap b = frozen.heap b
  oldOutput : frozen.next ≤ output
  liveOutput : output < m.next
  capacityFits : capacity < 2 ^ w
  prefixFits : written.length ≤ capacity
  constants : ReadConstants m
  outputReg : m.regs 5 = .ptr output
  cursorReg : m.regs 6 = .word (BitVec.ofNat w written.length)
  stackReg : m.regs 8 = stack
  contents : ∃ B, m.heap output = some B ∧ B.size = capacity ∧
    B.callerOwned = false ∧ ∀ i (hi : i < written.length), B.data i = .word written[i]

private structure ReadEffect {w : ℕ} (before after : Mem w)
    (except : ℕ → Prop) : Prop where
  unchanged : ∀ b < before.next, ¬ except b → after.heap b = before.heap b
  nextMono : before.next ≤ after.next
  sameCoin : after.coin = before.coin

private theorem ReadEffect.trans {w : ℕ} {begin mid finish : Mem w} {except : ℕ → Prop}
    (h₁ : ReadEffect begin mid except) (h₂ : ReadEffect mid finish except) :
    ReadEffect begin finish except :=
  ⟨fun b h hn => (h₂.unchanged b (h.trans_le h₁.nextMono) hn).trans (h₁.unchanged b h hn),
    h₁.nextMono.trans h₂.nextMono, h₂.sameCoin.trans h₁.sameCoin⟩

private theorem ReadEffect.weaken {w : ℕ} {m m' : Mem w} {p q : ℕ → Prop}
    (h : ReadEffect m m' p) (hp : ∀ b < m.next, p b → q b) : ReadEffect m m' q :=
  ⟨fun b hb hq => h.unchanged b hb (fun hpb => hq (hp b hb hpb)), h.nextMono, h.sameCoin⟩

/-- Shift register/heap invariants through a step that keeps the output
and the frozen heap. The traversal can update a continuation above them. -/
private theorem ReadIO.unchangedOutput {w : ℕ} {frozen m m' : Mem w}
    {out cap : ℕ} {buf : List (BitVec w)} {stack stack' : Val w}
    (h : ReadIO frozen m out cap buf stack)
    (hp : ∀ b < frozen.next, m'.heap b = m.heap b)
    (ho : m'.heap out = m.heap out) (hn : m.next ≤ m'.next)
    (hc : ReadConstants m')
    (h₅ : m'.regs 5 = m.regs 5) (h₆ : m'.regs 6 = m.regs 6)
    (hs : m'.regs 8 = stack') :
    ReadIO frozen m' out cap buf stack' := by
  refine ⟨fun b hb => (hp b hb).trans (h.frozenHeap b hb), h.oldOutput, h.liveOutput.trans_le hn,
    h.capacityFits, h.prefixFits, hc, h₅.trans h.outputReg, h₆.trans h.cursorReg, hs, ?_⟩
  rw [ho]
  exact h.contents

private theorem ReadIO.address_below {w : ℕ} {frozen m : Mem w} {out cap : ℕ}
    {buf : List (BitVec w)} {stack : Val w} {address : ℕ}
    (h : ReadIO frozen m out cap buf stack) (hb : address < frozen.next) :
    address < m.next := hb.trans_le (h.oldOutput.trans h.liveOutput.le)

private theorem read_run_add {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω : Coins) (s : Config w) (a b : ℕ) :
    run junk P ω s (a + b) = run junk P ω (run junk P ω s a) b := by
  simp only [run, Function.iterate_add_apply, Nat.add_comm a b]

end DynStrings.Supplement

namespace DynStrings.Supplement

attribute [local irreducible] run

private structure ReadFrame {w : ℕ} (m : Mem w) (frame node index : ℕ) (previous : Val w) : Prop where
  live : frame < m.next
  contents : ∃ F, m.heap frame = some F ∧ 2 < F.size ∧ F.callerOwned = false ∧
    F.data 0 = .ptr node ∧ F.data 1 = .word (BitVec.ofNat w index) ∧ F.data 2 = previous

private theorem ReadFrame.preserved {w : ℕ} {m m' : Mem w} {frame node index : ℕ}
    {previous : Val w} {out : ℕ} (h : ReadFrame m frame node index previous)
    (e : ReadEffect m m' (· = out)) (hn : frame ≠ out) :
    ReadFrame m' frame node index previous := by
  exact ⟨h.live.trans_le e.nextMono, by rw [e.unchanged frame h.live hn]; exact h.contents⟩

set_option maxHeartbeats 1600000 in
private theorem read_branch_open {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    {frozen m : Mem w} {out cap node n : ℕ} {written : List (BitVec w)} {stack : Val w}
    (h : ReadIO frozen m out cap written stack)
    (hnode : m.regs 7 = .ptr node) (children : Fin n → ℕ)
    (branch : ReadBranch frozen node children) :
    let first : Fin n := ⟨0, by have := branch.arity; omega⟩
    let fin := run junk (treeRead empty) ω ⟨12, m, .running⟩ 14
    fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr (children first) ∧
    ReadIO frozen fin.mem out cap written (.ptr m.next) ∧
    ReadFrame fin.mem m.next node 1 stack ∧ ReadEffect m fin.mem (fun _ => False) ∧
    fin.mem.next = m.next + 1 ∧ fin.mem.blockWords m.next = 4 := by
  intro first fin
  obtain ⟨d, S, R, hnode₀, hd₀, hs, hr, hszS, hszR, hdesc, _, hkind⟩ := branch.blocks
  have hhs := (h.frozenHeap node hnode₀).trans hs
  have hhr := (h.frozenHeap d hd₀).trans hr
  have hbn := h.address_below hnode₀
  have hbd := h.address_below hd₀
  have hraw : fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr (children first) ∧
      fin.mem.regs 8 = .ptr m.next ∧ fin.mem.next = m.next + 1 ∧
      fin.mem.coin = m.coin ∧ fin.mem.heap m.next = some (readFrame junk m.next node (m.regs 8)) ∧
      fin.mem.regs 5 = m.regs 5 ∧ fin.mem.regs 6 = m.regs 6 ∧ ReadConstants fin.mem ∧
      (∀ b < m.next, fin.mem.heap b = m.heap b) := by
    rcases hkind with ⟨htag, child, hc, he⟩ | ⟨htag, array, C, hbelow, hfound, hsize, hptr, hc⟩
    · rw [he first]
      exact treeRead_open_run hw junk ω empty m h.constants node d child S R hnode hhs hhr
        hbn hbd hszS (by omega) htag hdesc hc
    · exact treeRead_open_tuple hw junk ω empty m h.constants node d array (children first)
        S R C hnode hhs hhr ((h.frozenHeap array hbelow).trans hfound) hbn hbd (h.address_below hbelow)
        hszS (by omega) (by have := branch.arity; omega) htag hdesc hptr (hc first)
  obtain ⟨hpc, hstatus, hchild, hstack, hn, hcoin, hframe, h₅, h₆, hconst, hheap⟩ := hraw
  have hmore : m.next ≤ fin.mem.next := hn.symm ▸ Nat.le_succ _
  refine ⟨hpc, hstatus, hchild, ?_, ?_, ⟨fun b hb _ => hheap b hb, hmore, hcoin⟩, hn, ?_⟩
  · exact h.unchangedOutput (fun b hb => hheap b (h.address_below hb))
      (hheap out h.liveOutput) hmore hconst h₅ h₆ hstack
  · refine ⟨hn.symm ▸ Nat.lt_succ_self _, readFrame junk m.next node (m.regs 8), hframe, ?_⟩
    simp [readFrame, h.stackReg]
  · simp [Mem.blockWords, hframe, readFrame]

set_option maxHeartbeats 1600000 in
private theorem read_leaf_step {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    {frozen m : Mem w} {out cap node : ℕ} {written : List (BitVec w)} {stack : Val w}
    (h : ReadIO frozen m out cap written stack) (hfit : written.length < cap)
    (hnode : m.regs 7 = .ptr node) (S : Block w) (a : BitVec w)
    (hbelow : node < frozen.next) (hfound : frozen.heap node = some S)
    (hsz : 2 < S.size) (htag : S.data 0 = .word 0) (ha : S.data 2 = .word a) :
    let fin := run junk (treeRead empty) ω ⟨12, m, .running⟩ 6
    fin.pc = 31 ∧ fin.status = .running ∧ ReadIO frozen fin.mem out cap (written ++ [a]) stack ∧
      ReadEffect m fin.mem (· = out) ∧ fin.mem.next = m.next := by
  intro fin
  obtain ⟨B, hb, hbc, hown, hprefix⟩ := h.contents
  let i := BitVec.ofNat w written.length
  have hval : i.toNat = written.length := Nat.mod_eq_of_lt (hfit.trans h.capacityFits)
  have hraw := treeRead_terminal_step hw junk ω empty m h.constants node out S B a i hnode
    h.outputReg h.cursorReg ((h.frozenHeap node hbelow).trans hfound) hb hsz
    (by rwa [hval, hbc]) hown htag ha
  change fin = _ at hraw
  rw [hraw]
  have hne (b : ℕ) (hb : b < frozen.next) : b ≠ out := Nat.ne_of_lt (hb.trans_le h.oldOutput)
  have hi' : i + 1 = BitVec.ofNat w (written ++ [a]).length := by
    simp [i, BitVec.ofNat_add]
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · refine ⟨fun b hb => ?_, h.oldOutput, h.liveOutput, h.capacityFits, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Mem.setReg, updateReadCell, Function.update_of_ne (hne b hb)] using h.frozenHeap b hb
    · simp only [List.length_append, List.length_singleton]
      exact Nat.succ_le_of_lt hfit
    · constructor <;> simp [Mem.setReg, updateReadCell, h.constants.zero, h.constants.one,
        h.constants.two, h.constants.three]
    · simpa [Mem.setReg, updateReadCell] using h.outputReg
    · change Val.word (i + 1) = _
      rw [hi']
    · simpa [Mem.setReg, updateReadCell] using h.stackReg
    · refine ⟨{ B with data := Function.update B.data i.toNat (.word a) }, ?_, hbc, hown, ?_⟩
      · simp [Mem.setReg, updateReadCell]
      · intro j hj
        simp only [hval]
        by_cases hj' : j < written.length
        · rw [Function.update_of_ne (Nat.ne_of_lt hj'), List.getElem_append_left hj']
          exact hprefix j hj'
        · have he : j = written.length := by simp at hj; omega
          subst j
          simp
  · refine ⟨fun b _ hn => ?_, le_rfl, rfl⟩
    simp [Mem.setReg, updateReadCell, Function.update_of_ne hn]

set_option maxHeartbeats 1600000 in
private theorem read_branch_next {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    {frozen m : Mem w} {out cap node n frame : ℕ} {written : List (BitVec w)} {previous : Val w}
    (h : ReadIO frozen m out cap written (.ptr frame)) (hfresh : out < frame)
    (children : Fin n → ℕ) (branch : ReadBranch frozen node children) (i : Fin n)
    (frameOK : ReadFrame m frame node i.val previous) :
    let fin := run junk (treeRead empty) ω ⟨31, m, .running⟩ 16
    fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr (children i) ∧
    ReadIO frozen fin.mem out cap written (.ptr frame) ∧
    ReadFrame fin.mem frame node (i.val + 1) previous ∧ ReadEffect m fin.mem (· = frame) ∧
    fin.mem.next = m.next := by
  intro fin
  obtain ⟨d, S, R, hnode₀, hd₀, hs, hr, hszS, hszR, hdesc, hcount, hkind⟩ := branch.blocks
  obtain ⟨F, hf, hfsize, hfown, hfnode, hfidx, hfprev⟩ := frameOK.contents
  let idx := BitVec.ofNat w i.val
  let count := BitVec.ofNat w n
  have hval : idx.toNat = i.val := Nat.mod_eq_of_lt (i.isLt.trans branch.fits)
  have hcountval : count.toNat = n := Nat.mod_eq_of_lt branch.fits
  have hidx : idx ≠ count := by
    intro he
    have hh := congrArg BitVec.toNat he
    rw [hval, hcountval] at hh
    exact (Nat.ne_of_lt i.isLt) hh
  have hidx' : idx + 1 = BitVec.ofNat w (i.val + 1) := by simp [idx, BitVec.ofNat_add]
  have hhs := (h.frozenHeap node hnode₀).trans hs
  have hhr := (h.frozenHeap d hd₀).trans hr
  have hns : node ≠ frame := Nat.ne_of_lt ((hnode₀.trans_le h.oldOutput).trans hfresh)
  have hnd : d ≠ frame := Nat.ne_of_lt ((hd₀.trans_le h.oldOutput).trans hfresh)
  have hraw : fin.pc = 12 ∧ fin.status = .running ∧ fin.mem.regs 7 = .ptr (children i) ∧
      fin.mem.regs 8 = .ptr frame ∧ fin.mem.heap = (updateReadCell m frame 1 F (.word (idx + 1))).heap ∧
      ReadConstants fin.mem ∧ fin.mem.next = m.next ∧ fin.mem.coin = m.coin ∧
      fin.mem.regs 5 = m.regs 5 ∧ fin.mem.regs 6 = m.regs 6 := by
    rcases hkind with ⟨htag, child, hc, he⟩ | ⟨htag, array, C, hbelow, hfound, hsize, hptr, hc⟩
    · rw [he i]
      exact treeRead_resume_run_child hw junk ω empty m h.constants frame node d child F S R idx count
        h.stackReg hf hhs hhr hns hnd (by omega) hszS hszR hfown hidx hfnode hfidx htag hdesc hcount hc
    · have he : array ≠ frame := Nat.ne_of_lt ((hbelow.trans_le h.oldOutput).trans hfresh)
      exact treeRead_resume_tuple_child hw junk ω empty m h.constants frame node d array (children i)
        F S R C idx count h.stackReg hf hhs hhr ((h.frozenHeap array hbelow).trans hfound)
        hns hnd he (by omega) hszS hszR hfown hidx (by rw [hval]; exact i.isLt.trans_le hsize)
        hfnode hfidx htag hdesc hcount hptr (by rw [hval]; exact hc i)
  obtain ⟨hpc, hstatus, hchild, hstack, hheap, hconst, hn, hcoin, h₅, h₆⟩ := hraw
  have hstay (b : ℕ) (hb : b ≠ frame) : fin.mem.heap b = m.heap b := by
    rw [hheap]
    simp [updateReadCell, Function.update_of_ne hb]
  refine ⟨hpc, hstatus, hchild, ?_, ?_, ⟨fun b _ hb => hstay b hb, hn.ge, hcoin⟩, hn⟩
  · exact h.unchangedOutput
      (fun b hb => hstay b (Nat.ne_of_lt ((hb.trans_le h.oldOutput).trans hfresh)))
      (hstay out (Nat.ne_of_lt hfresh)) hn.ge hconst h₅ h₆ hstack
  · refine ⟨hn.symm ▸ frameOK.live, { F with data := Function.update F.data 1 (.word (idx + 1)) },
      ?_, hfsize, hfown, ?_, ?_, ?_⟩
    · rw [hheap]
      simp [updateReadCell]
    · simpa using hfnode
    · simpa only [Function.update_self] using congrArg Val.word hidx'
    · simpa using hfprev

set_option maxHeartbeats 1600000 in
private theorem read_branch_close {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    {frozen m : Mem w} {out cap node n frame : ℕ} {written : List (BitVec w)} {previous : Val w}
    (h : ReadIO frozen m out cap written (.ptr frame)) (hfresh : out < frame)
    (children : Fin n → ℕ) (branch : ReadBranch frozen node children)
    (frameOK : ReadFrame m frame node n previous) :
    let fin := run junk (treeRead empty) ω ⟨31, m, .running⟩ 12
    fin.pc = 31 ∧ fin.status = .running ∧ ReadIO frozen fin.mem out cap written previous ∧
      ReadEffect m fin.mem (· = frame) ∧ fin.mem.heap frame = none ∧ fin.mem.next = m.next := by
  intro fin
  obtain ⟨d, S, R, hnode₀, hd₀, hs, hr, hszS, hszR, hdesc, hcount, _⟩ := branch.blocks
  obtain ⟨F, hf, hfsize, hfown, hfnode, hfidx, hfprev⟩ := frameOK.contents
  let mid := run junk (treeRead empty) ω ⟨31, m, .running⟩ 8
  have hraw : mid.pc = 47 ∧ mid.status = .running ∧ mid.mem.heap = m.heap ∧
      mid.mem.regs 8 = .ptr frame ∧ ReadConstants mid.mem ∧ mid.mem.next = m.next ∧
      mid.mem.coin = m.coin ∧ mid.mem.regs 5 = m.regs 5 ∧ mid.mem.regs 6 = m.regs 6 :=
    treeRead_resume_complete hw junk ω empty m h.constants frame node d F S R (BitVec.ofNat w n)
      h.stackReg hf ((h.frozenHeap node hnode₀).trans hs) ((h.frozenHeap d hd₀).trans hr)
      (by omega) hszS hszR hfnode hfidx hdesc hcount
  obtain ⟨hpc, hstatus, hheap, hstack, hconst, hn, hcoin, h₅, h₆⟩ := hraw
  have hfh : mid.mem.heap frame = some F := by rwa [hheap]
  have hpop := treeRead_pop hw junk ω empty mid.mem hconst frame F previous hstack hfh hfsize hfprev hfown
  have hmid : mid = ⟨47, mid.mem, .running⟩ := calc
    mid = ⟨mid.pc, mid.mem, mid.status⟩ := rfl
    _ = _ := by rw [hpc, hstatus]
  have hfinal : fin = run junk (treeRead empty) ω mid 4 := read_run_add junk _ ω _ 8 4
  rw [hfinal, hmid, hpop]
  refine ⟨rfl, rfl, ?_, ?_, ?_, hn⟩
  · apply h.unchangedOutput
    · intro b hb
      have hne : b ≠ frame := Nat.ne_of_lt ((hb.trans_le h.oldOutput).trans hfresh)
      simp [Mem.setReg, Function.update_of_ne hne, hheap]
    · simp [Mem.setReg, Function.update_of_ne (Nat.ne_of_lt hfresh), hheap]
    · exact hn.ge
    · constructor <;> simp [Mem.setReg, hconst.zero, hconst.one, hconst.two, hconst.three]
    · simpa [Mem.setReg] using h₅
    · simpa [Mem.setReg] using h₆
    · simp [Mem.setReg]
  · refine ⟨fun b _ hn' => ?_, hn.ge, hcoin⟩
    simp [Mem.setReg, Function.update_of_ne hn', hheap]
  · simp [Mem.setReg]

end DynStrings.Supplement

namespace DynStrings.Supplement

attribute [local irreducible] run

private theorem at_read_pc {w : ℕ} {c : Config w} {pc : ℕ}
    (hp : c.pc = pc) (h : c.status = .running) : c = ⟨pc, c.mem, .running⟩ := by
  calc
    c = ⟨c.pc, c.mem, c.status⟩ := rfl
    _ = _ := by rw [hp, h]

private theorem child_text_step {α : Type} {n : ℕ} (texts : Fin n → List α) (i : Fin n) :
    childText texts i.val = texts i ++ childText texts (i.val + 1) := by
  unfold childText
  rw [List.drop_eq_getElem_cons (l := List.ofFn texts) (i := i.val) (by simpa using i.isLt)]
  simp

private theorem child_nodes_step {n : ℕ} (counts : Fin n → ℕ) (i : Fin n) :
    childNodes counts i.val = counts i + childNodes counts (i.val + 1) := by
  unfold childNodes
  rw [List.drop_eq_getElem_cons (l := List.ofFn counts) (i := i.val) (by simpa using i.isLt)]
  simp

/-- For a balanced traversal segment all frames it creates are freed before
it returns to the caller's existing continuation. -/
private structure CleanReadRun {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (empty : ℕ) (c : Config w) (ticks budget : ℕ) : Prop where
  bound : FreshTraceBound junk (treeRead empty) ω c ticks c.mem.next budget
  cleared : (run junk (treeRead empty) ω c ticks).mem.freshWords c.mem.next = 0

private theorem CleanReadRun.weaken {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {empty : ℕ} {c : Config w} {ticks budget newBudget : ℕ}
    (h : CleanReadRun junk ω empty c ticks budget) (hw : budget ≤ newBudget) :
    CleanReadRun junk ω empty c ticks newBudget :=
  ⟨fun q hq => (h.bound q hq).trans hw, h.cleared⟩

private theorem no_allocation_clean_read {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (empty : ℕ) (c : Config w) (ticks : ℕ)
    (hn : (run junk (treeRead empty) ω c ticks).mem.next = c.mem.next) :
    CleanReadRun junk ω empty c ticks 0 :=
  ⟨fun _ hq => (run_freshWords_no_alloc junk (treeRead empty) ω c hq hn).le,
    run_freshWords_no_alloc junk (treeRead empty) ω c le_rfl hn⟩

private theorem CleanReadRun.append {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {empty : ℕ} {c c' : Config w} {a b budget : ℕ}
    (hc : run junk (treeRead empty) ω c a = c')
    (h₁ : CleanReadRun junk ω empty c a budget)
    (h₂ : CleanReadRun junk ω empty c' b budget) :
    CleanReadRun junk ω empty c (a + b) budget := by
  have he := run_heap_evolution junk (treeRead empty) ω c a
  have hlo : c.mem.next ≤ c'.mem.next := hc ▸ he.nextMono
  have hf₁ : c'.mem.freshWords c.mem.next = 0 := hc ▸ h₁.cleared
  refine ⟨?_, ?_⟩
  · have hh := freshTraceBound_append junk (treeRead empty) ω c c' a b c.mem.next budget budget
      hc hlo h₁.bound h₂.bound
    simpa only [hf₁, zero_add, max_self] using hh
  · rw [read_run_add, hc]
    have hg := Mem.freshWords_growth (run_heap_evolution junk (treeRead empty) ω c' b) c.mem.next hlo
    rw [hf₁, h₂.cleared, zero_add] at hg
    exact Nat.eq_zero_of_le_zero hg

private abbrev NodeExecution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (empty : ℕ) (frozen : Mem w) (node : ℕ) (text : List (BitVec w)) (nodes depth : ℕ) : Prop :=
  ∀ (m : Mem w) (out cap : ℕ) (written : List (BitVec w)) (stack : Val w),
    ReadIO frozen m out cap written stack → m.regs 7 = .ptr node →
    (written ++ text).length ≤ cap →
    ∃ ticks : ℕ,
      let fin := run junk (treeRead empty) ω ⟨12, m, .running⟩ ticks
      ticks + 16 ≤ 48 * nodes ∧ fin.pc = 31 ∧ fin.status = .running ∧
      ReadIO frozen fin.mem out cap (written ++ text) stack ∧ ReadEffect m fin.mem (· = out) ∧
      CleanReadRun junk ω empty ⟨12, m, .running⟩ ticks (4 * depth)

private theorem NodeExecution.weaken {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {empty : ℕ} {frozen : Mem w} {node : ℕ} {text : List (BitVec w)} {nodes d D : ℕ}
    (h : NodeExecution junk ω empty frozen node text nodes d) (hD : d ≤ D) :
    NodeExecution junk ω empty frozen node text nodes D := by
  intro m out cap written stack hio hnode hfit
  obtain ⟨t, ht, hp, hs, ho, he, hc⟩ := h m out cap written stack hio hnode hfit
  exact ⟨t, ht, hp, hs, ho, he, hc.weaken (Nat.mul_le_mul_left _ hD)⟩

set_option maxHeartbeats 1800000 in
private theorem read_remaining_children {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    (frozen : Mem w) (node n : ℕ) (children : Fin n → ℕ)
    (texts : Fin n → List (BitVec w)) (nodes : Fin n → ℕ) (depth : ℕ)
    (branch : ReadBranch frozen node children)
    (perChild : ∀ i, NodeExecution junk ω empty frozen (children i) (texts i) (nodes i) depth) :
    ∀ (i : ℕ) (hi : i ≤ n) (m : Mem w) (out cap : ℕ) (written : List (BitVec w))
      (frame : ℕ) (previous : Val w),
      out < frame → ReadIO frozen m out cap written (.ptr frame) →
      ReadFrame m frame node i previous → (written ++ childText texts i).length ≤ cap →
      ∃ ticks : ℕ,
        let fin := run junk (treeRead empty) ω ⟨31, m, .running⟩ ticks
        ticks ≤ 12 + 48 * childNodes nodes i ∧ fin.pc = 31 ∧ fin.status = .running ∧
        ReadIO frozen fin.mem out cap (written ++ childText texts i) previous ∧
        ReadEffect m fin.mem (fun b => b = out ∨ b = frame) ∧
        CleanReadRun junk ω empty ⟨31, m, .running⟩ ticks (4 * depth) ∧
        fin.mem.heap frame = none := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro m out cap written frame previous hfresh hio hf hfit
    obtain ⟨hp, hs, hio', he, hcleared, hn⟩ :=
      read_branch_close hw junk ω empty hio hfresh children branch hf
    have hempty : childText texts n = [] := by
      unfold childText
      rw [List.drop_eq_nil_of_le (by simp)]
      rfl
    have hclean := no_allocation_clean_read junk ω empty ⟨31, m, .running⟩ 12 hn
    refine ⟨12, by omega, hp, hs, ?_, he.weaken (fun _ _ h => Or.inr h),
      hclean.weaken (Nat.zero_le _), hcleared⟩
    simpa [hempty] using hio'
  | of_succ i hil ih =>
    intro m out cap written frame previous hfresh hio hf hfit
    let idx : Fin n := ⟨i, hil⟩
    let c₀ : Config w := ⟨31, m, .running⟩
    let c₁ := run junk (treeRead empty) ω c₀ 16
    have hn₁ : c₁.pc = 12 ∧ c₁.status = .running ∧ c₁.mem.regs 7 = .ptr (children idx) ∧
        ReadIO frozen c₁.mem out cap written (.ptr frame) ∧
        ReadFrame c₁.mem frame node (i + 1) previous ∧
        ReadEffect m c₁.mem (· = frame) ∧ c₁.mem.next = m.next :=
      read_branch_next hw junk ω empty hio hfresh children branch idx hf
    obtain ⟨hp₁, hs₁, hreg, hio₁, hf₁, he₁, hn₁'⟩ := hn₁
    have hfit₁ : (written ++ texts idx).length ≤ cap := by
      have hh := child_text_step texts idx
      change childText texts i = _ at hh
      rw [hh] at hfit
      simp only [List.length_append] at hfit ⊢
      omega
    obtain ⟨t₂, ht₂, hp₂, hs₂, hio₂, he₂, hc₂⟩ := perChild idx c₁.mem out cap written (.ptr frame)
      hio₁ hreg hfit₁
    let c₂ := run junk (treeRead empty) ω ⟨12, c₁.mem, .running⟩ t₂
    have hf₂ := hf₁.preserved he₂ (Nat.ne_of_gt hfresh)
    have htext : written ++ childText texts i = (written ++ texts idx) ++ childText texts (i + 1) := by
      have he := child_text_step texts idx
      change childText texts i = _ at he
      rw [he, List.append_assoc]
    have hfit₂ : ((written ++ texts idx) ++ childText texts (i + 1)).length ≤ cap :=
      htext ▸ hfit
    obtain ⟨t₃, ht₃, hp₃, hs₃, hio₃, he₃, hc₃, hclear⟩ :=
      ih c₂.mem out cap (written ++ texts idx) frame previous hfresh hio₂ hf₂ hfit₂
    have heff₁ := he₁.weaken (q := fun b => b = out ∨ b = frame) (fun _ _ hh => Or.inr hh)
    have heff₂ := he₂.weaken (q := fun b => b = out ∨ b = frame) (fun _ _ hh => Or.inl hh)
    have hcount := child_nodes_step nodes idx
    change childNodes nodes i = nodes idx + childNodes nodes (i + 1) at hcount
    have h₁' : c₁ = ⟨12, c₁.mem, .running⟩ := at_read_pc hp₁ hs₁
    have h₂' : c₂ = ⟨31, c₂.mem, .running⟩ := at_read_pc hp₂ hs₂
    have hr : run junk (treeRead empty) ω c₀ (16 + t₂ + t₃) =
        run junk (treeRead empty) ω ⟨31, c₂.mem, .running⟩ t₃ := by
      rw [read_run_add, read_run_add]
      change run junk (treeRead empty) ω (run junk (treeRead empty) ω c₁ t₂) t₃ = _
      exact congrArg (fun st => run junk (treeRead empty) ω st t₃)
        ((congrArg (fun st => run junk (treeRead empty) ω st t₂) h₁').trans h₂')
    have hclean₁ := (no_allocation_clean_read junk ω empty c₀ 16 hn₁').weaken
      (newBudget := 4 * depth) (Nat.zero_le _)
    have hclean₂ : CleanReadRun junk ω empty c₁ t₂ (4 * depth) := h₁'.symm ▸ hc₂
    have hclean := hclean₁.append (rfl : run junk (treeRead empty) ω c₀ 16 = c₁)
      (hclean₂.append (by exact (congrArg (fun st => run junk (treeRead empty) ω st t₂) h₁').trans h₂') hc₃)
    refine ⟨16 + t₂ + t₃, ?_⟩
    dsimp only
    have hbudget : CleanReadRun junk ω empty c₀ (16 + t₂ + t₃) (4 * depth) := by
      simpa only [Nat.add_assoc] using hclean
    refine ⟨?_, ?_, ?_, ?_, ?_, hbudget, ?_⟩
    · rw [hcount, Nat.mul_add]
      omega
    · rw [hr]; exact hp₃
    · rw [hr]; exact hs₃
    · rw [hr, htext]; exact hio₃
    · rw [hr]; exact (heff₁.trans heff₂).trans he₃
    · rw [hr]; exact hclear

set_option maxHeartbeats 1800000 in
private theorem read_tree_execution {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    {frozen : Mem w} {node : ℕ} {text : List (BitVec w)} {nodes depth : ℕ}
    (cert : ReadableTree frozen node text nodes depth) :
    NodeExecution junk ω empty frozen node text nodes depth := by
  induction cert with
  | leaf node S a hb hs hsz htag hlen ha =>
    intro m out cap written stack h hnode hfit
    have hf : written.length < cap := by simpa using hfit
    obtain ⟨hp, hstatus, hio, he, hn⟩ := read_leaf_step hw junk ω empty h hf hnode S a hb hs hsz htag ha
    exact ⟨6, by decide, hp, hstatus, hio, he,
      no_allocation_clean_read junk ω empty ⟨12, m, .running⟩ 6 hn⟩
  | branch node S n children texts counts depths layout hs hl reads ih =>
    intro m out cap written stack h hnode hfit
    let c₀ : Config w := ⟨12, m, .running⟩
    let c₁ := run junk (treeRead empty) ω c₀ 14
    let idx : Fin n := ⟨0, by have := layout.arity; omega⟩
    obtain ⟨hp₁, hs₁, hreg, hio₁, hf₁, he₁, hn₁, hframeWords⟩ := read_branch_open hw junk ω empty h hnode children layout
    have htext : written ++ childText texts 0 = (written ++ texts idx) ++ childText texts 1 := by
      have hh := child_text_step texts idx
      change childText texts 0 = _ at hh
      rw [hh, List.append_assoc]
    have hfit₁ : (written ++ texts idx).length ≤ cap := by
      rw [htext] at hfit
      simp only [List.length_append] at hfit ⊢
      omega
    let bound := Finset.univ.sup depths
    have childBounds (i : Fin n) : NodeExecution junk ω empty frozen (children i) (texts i) (counts i) bound :=
      (ih i).weaken (Finset.le_sup (f := depths) (Finset.mem_univ i))
    obtain ⟨t₂, ht₂, hp₂, hs₂, hio₂, he₂, hc₂⟩ :=
      childBounds idx c₁.mem out cap written (.ptr m.next) hio₁ hreg hfit₁
    let c₂ := run junk (treeRead empty) ω ⟨12, c₁.mem, .running⟩ t₂
    have hf₂ := hf₁.preserved he₂ (Nat.ne_of_gt h.liveOutput)
    obtain ⟨t₃, ht₃, hp₃, hs₃, hio₃, he₃, hc₃, hclear⟩ := read_remaining_children hw junk ω empty
      frozen node n children texts counts bound layout childBounds 1 (by have := layout.arity; omega)
      c₂.mem out cap (written ++ texts idx) m.next stack h.liveOutput hio₂ hf₂ (htext ▸ hfit)
    have hcount := child_nodes_step counts idx
    change childNodes counts 0 = counts idx + childNodes counts 1 at hcount
    have h₁' : c₁ = ⟨12, c₁.mem, .running⟩ := at_read_pc hp₁ hs₁
    have h₂' : c₂ = ⟨31, c₂.mem, .running⟩ := at_read_pc hp₂ hs₂
    have hr : run junk (treeRead empty) ω c₀ (14 + t₂ + t₃) =
        run junk (treeRead empty) ω ⟨31, c₂.mem, .running⟩ t₃ := by
      rw [read_run_add, read_run_add]
      change run junk (treeRead empty) ω (run junk (treeRead empty) ω c₁ t₂) t₃ = _
      exact congrArg (fun st => run junk (treeRead empty) ω st t₃)
        ((congrArg (fun st => run junk (treeRead empty) ω st t₂) h₁').trans h₂')
    have hstart : CleanReadRun junk ω empty c₁ t₂ (4 * bound) := h₁'.symm ▸ hc₂
    have hh₂ : run junk (treeRead empty) ω c₁ t₂ = ⟨31, c₂.mem, .running⟩ :=
      (congrArg (fun st => run junk (treeRead empty) ω st t₂) h₁').trans h₂'
    have htail := hstart.append hh₂ hc₃
    have htailFinal : run junk (treeRead empty) ω c₁ (t₂ + t₃) =
        run junk (treeRead empty) ω ⟨31, c₂.mem, .running⟩ t₃ := by
      rw [read_run_add, hh₂]
    have hframeOnly : c₁.mem.freshWords m.next = 4 := by
      rw [Mem.freshWords_succ _ _ hn₁, hframeWords]
    have hfirst : FreshTraceBound junk (treeRead empty) ω c₀ 14 m.next 4 := by
      intro q hq
      exact (run_freshWords_one_alloc junk (treeRead empty) ω c₀ hq hn₁
        (by rw [hframeWords]; decide)).trans_eq hframeWords
    have hjoined := freshTraceBound_append junk (treeRead empty) ω c₀ c₁ 14 (t₂ + t₃)
      m.next 4 (4 * bound) rfl he₁.nextMono hfirst htail.bound
    have hbound : FreshTraceBound junk (treeRead empty) ω c₀ (14 + t₂ + t₃) m.next
        (4 * (1 + bound)) := by
      rw [hframeOnly] at hjoined
      have hm : max 4 (4 + 4 * bound) = 4 * (1 + bound) := by
        rw [max_eq_right (Nat.le_add_right 4 _), Nat.mul_add, Nat.mul_one]
      simpa only [hm, Nat.add_assoc] using hjoined
    let result := run junk (treeRead empty) ω ⟨31, c₂.mem, .running⟩ t₃
    have hcold : result.mem.freshWords c₁.mem.next = 0 := by
      have hh := htail.cleared
      rwa [htailFinal] at hh
    have hnext : c₁.mem.next ≤ result.mem.next := he₂.nextMono.trans he₃.nextMono
    have hnew : result.mem.freshWords m.next = 0 := by
      rw [Mem.freshWords_split _ _ _ he₁.nextMono hnext, hcold, hn₁, Nat.Ico_succ_singleton,
        Finset.sum_singleton]
      simp [result, Mem.blockWords, hclear]
    have hboth : CleanReadRun junk ω empty c₀ (14 + t₂ + t₃) (4 * (1 + bound)) := by
      refine ⟨hbound, ?_⟩
      rwa [hr]
    refine ⟨14 + t₂ + t₃, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, hboth⟩
    · rw [hcount, Nat.mul_add, Nat.mul_add]
      omega
    · rw [hr]; exact hp₃
    · rw [hr]; exact hs₃
    · rw [hr, htext]; exact hio₃
    · rw [hr]
      let c₃ := run junk (treeRead empty) ω ⟨31, c₂.mem, .running⟩ t₃
      refine ⟨?_, he₁.nextMono.trans (he₂.nextMono.trans he₃.nextMono),
        he₃.sameCoin.trans (he₂.sameCoin.trans he₁.sameCoin)⟩
      intro b hb hne
      have hne' : ¬(b = out ∨ b = m.next) := not_or.mpr ⟨hne, Nat.ne_of_lt hb⟩
      have h₁b := hb.trans_le he₁.nextMono
      have h₂b := h₁b.trans_le he₂.nextMono
      exact (he₃.unchanged b h₂b hne').trans
        ((he₂.unchanged b h₁b hne).trans (he₁.unchanged b hb (by simp)))

end DynStrings.Supplement

namespace DynStrings.Supplement

attribute [local irreducible] run

private theorem child_count_bound {w n : ℕ} (texts : Fin n → List (BitVec w))
    (counts : Fin n → ℕ) (perChild : ∀ i, counts i + 1 ≤ 2 * (texts i).length) :
    ∀ i ≤ n, childNodes counts i + (n - i) ≤ 2 * (childText texts i).length := by
  intro i hi
  by_cases hdone : i = n
  · subst i
    have h₁ : (List.ofFn counts).drop n = [] := List.drop_eq_nil_of_le (by simp)
    have h₂ : (List.ofFn texts).drop n = [] := List.drop_eq_nil_of_le (by simp)
    simp [childNodes, childText, h₁, h₂]
  · have hlt : i < n := lt_of_le_of_ne hi hdone
    let j : Fin n := ⟨i, hlt⟩
    have h₁ := child_count_bound texts counts perChild (i + 1) (by omega)
    have h₂ := perChild j
    have htext := child_text_step texts j
    have hcounts := child_nodes_step counts j
    change childText texts i = texts j ++ childText texts (i + 1) at htext
    change childNodes counts i = counts j + childNodes counts (i + 1) at hcounts
    rw [htext, hcounts, List.length_append]
    omega
termination_by i => n - i
decreasing_by omega

private theorem readable_node_count {w : ℕ} {frozen : Mem w} {node : ℕ}
    {text : List (BitVec w)} {nodes depth : ℕ} (h : ReadableTree frozen node text nodes depth) :
    nodes + 1 ≤ 2 * text.length := by
  induction h with
  | leaf => simp
  | branch node S n children texts costs depths layout hs hl reads ih =>
    have hh := child_count_bound texts costs ih 0 (Nat.zero_le _)
    have hn := layout.arity
    omega

private theorem ReadableTree.header {w : ℕ} {frozen : Mem w} {node : ℕ}
    {text : List (BitVec w)} {nodes depth : ℕ} (h : ReadableTree frozen node text nodes depth) :
    ∃ S, frozen.heap node = some S ∧ 1 < S.size ∧
      S.data 1 = .word (BitVec.ofNat w text.length) := by
  cases h with
  | leaf node S a hbelow hs hsz htag hlen ha =>
    exact ⟨S, hs, by omega, by simpa using hlen⟩
  | branch node S n children texts costs depths layout hs hl reads =>
    obtain ⟨_, S', _, _, _, hs', _, hsz, _⟩ := layout.blocks
    have he : S' = S := Option.some.inj (hs'.symm.trans hs)
    subst S'
    exact ⟨S, hs, by omega, hl⟩

/-- The concrete traversal returns the entire string for any readable
nonempty grammar, including grammars with shared records and repeated
children. Time and transient space are deterministic. -/
theorem tree_read_correct {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    (m : Mem w) (root node : ℕ) (R : Block w)
    (text : List (BitVec w)) (nodes depth : ℕ) (cert : ReadableTree m node text nodes depth)
    (hfit : text.length < 2 ^ w) (hr : m.heap root = some R) (hrsize : 0 < R.size)
    (hroot : R.data 0 = .ptr node) :
    ∃ ticks : ℕ,
      let fin := run junk (treeRead empty) ω ⟨0, m.setReg 0 (.ptr root), .running⟩ ticks
      ticks ≤ 96 * text.length ∧ fin.status = .halted ∧ fin.mem.regs 0 = .ptr m.next ∧
        fin.mem.coin = m.coin ∧ (∀ b < m.next, fin.mem.heap b = m.heap b) ∧
        (∃ B, fin.mem.heap m.next = some B ∧ B.size = text.length ∧ B.callerOwned = false ∧
          ∀ i (hi : i < text.length), B.data i = .word text[i]) ∧
        (m.FrontierClean → ∀ k ≤ ticks,
          transientAt m.next fin.mem (run junk (treeRead empty) ω
            ⟨0, m.setReg 0 (.ptr root), .running⟩ k).mem ≤ 4 * depth) := by
  obtain ⟨S, hs, hsz, hlen⟩ := cert.header
  let start : Config w := ⟨0, m.setReg 0 (.ptr root), .running⟩
  let c₁ := run junk (treeRead empty) ω start 12
  have hcount : (BitVec.ofNat w text.length).toNat = text.length := Nat.mod_eq_of_lt hfit
  obtain ⟨hp₁, hs₁, hc, h₅, h₆, h₇, h₈, hn, hcoin, hblock, hheap⟩ :=
    treeRead_begin_nonempty hw junk ω empty start.mem root node R S (BitVec.ofNat w text.length)
      (by simp [start, Mem.setReg]) hr hs hrsize hsz hroot hlen
  change c₁.mem.heap m.next = some ⟨(BitVec.ofNat w text.length).toNat,
    fun i => .word (junk m.next i), false⟩ at hblock
  have hIO : ReadIO m c₁.mem m.next text.length [] (.word 0) := by
    refine ⟨hheap, le_rfl, by rw [hn]; exact Nat.lt_succ_self _, hfit, Nat.zero_le _,
      hc, h₅, h₆, h₈, ?_⟩
    exact ⟨⟨text.length, fun i => .word (junk m.next i), false⟩, by simpa only [hcount] using hblock,
      rfl, rfl, fun _ hbad => (Nat.not_lt_zero _ hbad).elim⟩
  obtain ⟨ticks, ht, hp₂, hs₂, hio₂, he₂, hclean⟩ :=
    read_tree_execution hw junk ω empty cert c₁.mem m.next text.length [] (.word 0)
      hIO h₇ (by simp)
  let c₂ := run junk (treeRead empty) ω ⟨12, c₁.mem, .running⟩ ticks
  have hhalt := treeRead_empty_continuation hw junk ω empty c₂.mem
    hio₂.constants m.next hio₂.stackReg hio₂.outputReg
  have hnodes := readable_node_count cert
  have he₁ : c₁ = ⟨12, c₁.mem, .running⟩ := at_read_pc hp₁ hs₁
  have he₂' : c₂ = ⟨31, c₂.mem, .running⟩ := at_read_pc hp₂ hs₂
  have hruntime : run junk (treeRead empty) ω start (12 + ticks + 4) =
      run junk (treeRead empty) ω ⟨31, c₂.mem, .running⟩ 4 := by
    rw [read_run_add, read_run_add]
    change run junk (treeRead empty) ω (run junk (treeRead empty) ω c₁ ticks) 4 = _
    exact congrArg (fun st => run junk (treeRead empty) ω st 4)
      ((congrArg (fun st => run junk (treeRead empty) ω st ticks) he₁).trans he₂')
  have hc₁ : CleanReadRun junk ω empty c₁ ticks (4 * depth) := he₁.symm ▸ hclean
  have hprelude : FreshTraceBound junk (treeRead empty) ω start 12 (m.next + 1) 0 := by
    intro q hq
    have hh := (run_heap_evolution_interval junk (treeRead empty) ω start hq).nextMono
    exact (Mem.freshWords_of_next_le _ (hh.trans_eq hn)).le
  have hshift : c₁.mem.next = m.next + 1 := hn
  have hf₁ : c₁.mem.freshWords (m.next + 1) = 0 := Mem.freshWords_of_next_le _ hshift.le
  have hpre := freshTraceBound_append junk (treeRead empty) ω start c₁ 12 ticks (m.next + 1)
    0 (4 * depth) rfl hshift.ge hprelude hc₁.bound
  rw [hf₁, zero_add, zero_max] at hpre
  have hpart : run junk (treeRead empty) ω start (12 + ticks) = c₂ := by
    rw [read_run_add]
    change run junk (treeRead empty) ω c₁ ticks = c₂
    exact congrArg (fun st => run junk (treeRead empty) ω st ticks) he₁
  have hf₂ : c₂.mem.freshWords (m.next + 1) = 0 := by
    have he : run junk (treeRead empty) ω c₁ ticks = c₂ :=
      congrArg (fun st => run junk (treeRead empty) ω st ticks) he₁
    have h₀ := hc₁.cleared
    rwa [he, hshift] at h₀
  have hlast : (run junk (treeRead empty) ω c₂ 4).mem.next = c₂.mem.next := by
    rw [he₂', hhalt]
    rfl
  have hend := (no_allocation_clean_read junk ω empty c₂ 4 hlast).bound
  have htrace := freshTraceBound_append junk (treeRead empty) ω start c₂ (12 + ticks) 4
    (m.next + 1) (4 * depth) 0 hpart (hshift.ge.trans he₂.nextMono) hpre hend
  rw [hf₂, zero_add, max_zero] at htrace
  have htemp (hFront : m.FrontierClean) (k : ℕ) (hk : k ≤ 12 + ticks + 4) :
      transientAt m.next (run junk (treeRead empty) ω start (12 + ticks + 4)).mem
        (run junk (treeRead empty) ω start k).mem ≤ 4 * depth := by
    have ho : (run junk (treeRead empty) ω start (12 + ticks + 4)).mem.heap m.next ≠ none := by
      obtain ⟨B, hb, _⟩ := hio₂.contents
      change c₂.mem.heap m.next = some B at hb
      rw [hruntime, hhalt]
      change c₂.mem.heap m.next ≠ none
      exact fun h => Option.some_ne_none B (hb.symm.trans h)
    have hFront' : start.mem.FrontierClean := hFront
    exact (get_transient_le_fresh_words _ _ _
      ((run_heap_evolution junk (treeRead empty) ω start k).frontierClean hFront')
      (run_heap_evolution_interval junk (treeRead empty) ω start hk).nextMono ho).trans (htrace k hk)
  refine ⟨12 + ticks + 4, ?_⟩
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, htemp⟩
  · rw [hruntime, hhalt]
  · rw [hruntime, hhalt]
    simp [Mem.setReg]
  · rw [hruntime, hhalt]
    exact he₂.sameCoin.trans hcoin
  · rw [hruntime, hhalt]
    intro b hb
    exact he₂.unchanged b (by rw [hn]; exact hb.trans (Nat.lt_succ_self m.next)) (Nat.ne_of_lt hb) |>.trans
      (hheap b hb)
  · rw [hruntime, hhalt]
    simpa only [List.nil_append, Mem.setReg] using hio₂.contents

end DynStrings.Supplement

namespace DynStrings.Supplement

attribute [local irreducible] run

set_option maxHeartbeats 800000 in
/-- Retrieving the distinguished empty handle allocates only the answer
block and leaves its transient-space charge at zero. -/
theorem tree_read_empty_correct {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w) :
    let start : Config w := ⟨0, m.setReg 0 (.word (BitVec.ofNat w empty)), .running⟩
    let fin := run junk (treeRead empty) ω start 11
    fin.status = .halted ∧ fin.mem.regs 0 = .ptr m.next ∧
      (∃ B, fin.mem.heap m.next = some B ∧ B.size = 0 ∧ B.callerOwned = false) ∧
      (m.FrontierClean → ∀ k ≤ 11,
        transientAt m.next fin.mem (run junk (treeRead empty) ω start k).mem = 0) := by
  intro start fin
  obtain ⟨hs, hresult, hblock, hnext, _⟩ := get_empty_exact hw junk m ω empty
  refine ⟨hs, hresult, ⟨_, hblock, rfl, rfl⟩, ?_⟩
  intro hFront k hk
  have hg := run_heap_evolution junk (treeRead empty) ω start k
  have hq := run_heap_evolution_interval junk (treeRead empty) ω start hk
  have hFront' : start.mem.FrontierClean := hFront
  have he := get_transient_le_fresh_words m.next fin.mem _
    (hg.frontierClean hFront') hq.nextMono (by rw [hblock]; exact Option.some_ne_none _)
  have hzero := Mem.freshWords_of_next_le _ (hq.nextMono.trans_eq hnext)
  exact Nat.eq_zero_of_le_zero (he.trans_eq hzero)

end DynStrings.Supplement

theorem solution :
    (∀ {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w),
    let start : Config w := ⟨0, m.setReg 0 (.word (BitVec.ofNat w empty)), .running⟩
    let fin := run junk (treeRead empty) ω start 11
    fin.status = .halted ∧ fin.mem.regs 0 = .ptr m.next ∧
      (∃ B, fin.mem.heap m.next = some B ∧ B.size = 0 ∧ B.callerOwned = false) ∧
      ((∀ b, m.next ≤ b → m.heap b = none) → ∀ k ≤ 11,
        transientAt m.next fin.mem (run junk (treeRead empty) ω start k).mem = 0))
    ∧ (∀ {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    (m : Mem w) (root node : ℕ) (R : Block w)
    (text : List (BitVec w)) (nodes depth : ℕ) (cert : ReadableTree m node text nodes depth)
    (hfit : text.length < 2 ^ w) (hr : m.heap root = some R) (hrsize : 0 < R.size)
    (hroot : R.data 0 = .ptr node),
    ∃ ticks : ℕ,
      let fin := run junk (treeRead empty) ω ⟨0, m.setReg 0 (.ptr root), .running⟩ ticks
      ticks ≤ 96 * text.length ∧ fin.status = .halted ∧ fin.mem.regs 0 = .ptr m.next ∧
        fin.mem.coin = m.coin ∧ (∀ b < m.next, fin.mem.heap b = m.heap b) ∧
        (∃ B, fin.mem.heap m.next = some B ∧ B.size = text.length ∧ B.callerOwned = false ∧
          ∀ i (hi : i < text.length), B.data i = .word text[i]) ∧
        ((∀ b, m.next ≤ b → m.heap b = none) → ∀ k ≤ ticks,
          transientAt m.next fin.mem (run junk (treeRead empty) ω
            ⟨0, m.setReg 0 (.ptr root), .running⟩ k).mem ≤ 4 * depth)) := by
  exact ⟨tree_read_empty_correct, tree_read_correct⟩
