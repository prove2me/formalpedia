-- Prove2me | solution 1 for DynApproxIdx.Main.native_dyadic_reclaim_slot_slice
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:48:05.396894+00:00
-- url     : https://prove2.me/submissions/220648f4-36f8-4205-a5b1-b609972a887c

import Mathlib
import Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler
set_option autoImplicit false

namespace DynApproxIdx.Main.MachineLemmas

open DynBrooks

variable {w : ℕ}

theorem run_succ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P ω c (t+1) = run P ω (step P ω c) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _

theorem run_add_glue (P : Program) (ω : ℕ → BitVec w) (c : Config w) (m n : ℕ) :
    run P ω c (m + n) = run P ω (run P ω c n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _

/-! ### BitVec <-> Nat helpers (no-overflow side conditions are explicit) -/

theorem toNat_lt (x : BitVec w) : x.toNat < 2 ^ w := x.isLt

theorem toNat_add_of_lt (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_of_le (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ w = M at *
  have e : M - y.toNat + x.toNat = (x.toNat - y.toNat) + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem toNat_umod (x y : BitVec w) : (BitVec.umod x y).toNat = x.toNat % y.toNat := by
  simp [BitVec.toNat_umod]

theorem toNat_udiv (x y : BitVec w) : (BitVec.udiv x y).toNat = x.toNat / y.toNat := by
  simp [BitVec.toNat_udiv]

theorem toNat_one (hw : 1 < 2 ^ w) : (1 : BitVec w).toNat = 1 := by
  show (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw

theorem toNat_mul_of_lt (x y : BitVec w) (h : x.toNat * y.toNat < 2 ^ w) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_shl_one (l : BitVec w) (h : 2 ^ l.toNat < 2 ^ w) :
    ((1 : BitVec w) <<< l.toNat).toNat = 2 ^ l.toNat := by
  have hw : 1 < 2 ^ w := lt_of_le_of_lt (Nat.one_le_two_pow) h
  rw [BitVec.toNat_shiftLeft, toNat_one hw, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt h

theorem toNat_shr (x l : BitVec w) : (x >>> l.toNat).toNat = x.toNat / 2 ^ l.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem msb_sub_zero (x : BitVec w) (hx : x.toNat < 2 ^ (w-1)) (hpos : 0 < x.toNat) :
    ((0 : BitVec w) - x).msb = true := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hx; omega
    · omega⟩
  have e : ((0 : BitVec (v+1)) - x).toNat = 2 ^ (v+1) - x.toNat := by
    rw [BitVec.toNat_sub]
    change (2 ^ (v+1) - x.toNat + 0) % 2 ^ (v+1) = _
    rw [Nat.add_zero]
    apply Nat.mod_eq_of_lt
    omega
  have h2 : 2 ^ (v+1) = 2 * 2 ^ v := by ring
  simp only [Nat.add_sub_cancel] at hx
  rw [BitVec.msb_eq_decide, e]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  omega


theorem msb_false_of_lt (x : BitVec w) (h : x.toNat < 2 ^ (w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h

theorem zero_sub_zero_msb : ((0 : BitVec w) - 0).msb = false := by
  simp [BitVec.msb_eq_decide]

/-! ### Straight-line instructions and their memory effect -/

def IsStraight : Instr → Prop
  | .one _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .udiv _ _ _ | .umod _ _ _
  | .band _ _ _ | .bor _ _ _ | .bxor _ _ _ | .shl _ _ _ | .shr _ _ _
  | .load _ _ | .store _ _ => True
  | _ => False

/-- Memory effect of a straight-line instruction. -/
def memStep (ins : Instr) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  match ins with
  | .one i => Function.update m i 1
  | .add i j k => Function.update m i (m j + m k)
  | .sub i j k => Function.update m i (m j - m k)
  | .mul i j k => Function.update m i (m j * m k)
  | .udiv i j k => Function.update m i (BitVec.udiv (m j) (m k))
  | .umod i j k => Function.update m i (BitVec.umod (m j) (m k))
  | .band i j k => Function.update m i (m j &&& m k)
  | .bor i j k => Function.update m i (m j ||| m k)
  | .bxor i j k => Function.update m i (m j ^^^ m k)
  | .shl i j k => Function.update m i (m j <<< (m k).toNat)
  | .shr i j k => Function.update m i (m j >>> (m k).toNat)
  | .load i j => Function.update m i (m (m j).toNat)
  | .store i j => Function.update m (m i).toNat (m j)
  | _ => m

def memRun (L : List Instr) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  L.foldl (fun m i => memStep i m) m

theorem step_straight (P : Program) (ω : ℕ → BitVec w) (c : Config w) (ins : Instr)
    (h : P[c.pc]? = some ins) (hs : IsStraight ins) :
    (step P ω c).pc = c.pc + 1 ∧ (step P ω c).mem = memStep ins c.mem := by
  cases ins <;> simp_all [IsStraight, step, memStep, Config.assign]

/-- Program `P` contains the instruction list `L` starting at `base` (targets already relocated). -/
def At (P : Program) (base : ℕ) (L : List Instr) : Prop :=
  ∀ i (h : i < L.length), P[base + i]? = some L[i]

theorem run_straight (P : Program) (ω : ℕ → BitVec w) :
    ∀ (L : List Instr) (base : ℕ) (c : Config w), At P base L → (∀ ins ∈ L, IsStraight ins) →
      c.pc = base →
      (run P ω c L.length).pc = base + L.length ∧
      (run P ω c L.length).mem = memRun L c.mem := by
  intro L
  induction L with
  | nil => intro base c _ _ hpc; exact ⟨by simpa [run] using hpc, rfl⟩
  | cons ins L ih =>
    intro base c hAt hS hpc
    have h0 : P[c.pc]? = some ins := by
      have := hAt 0 (by simp)
      simpa [hpc] using this
    obtain ⟨hp, hm⟩ := step_straight P ω c ins h0 (hS ins (by simp))
    have hAt' : At P (base+1) L := by
      intro i hi
      have := hAt (i+1) (by simpa using Nat.succ_lt_succ hi)
      rw [show base+1+i=base+(i+1) by omega]
      simpa using this
    obtain ⟨ih1, ih2⟩ := ih (base+1) (step P ω c) hAt' (fun x hx => hS x (by simp [hx])) (by rw [hp, hpc])
    rw [List.length_cons, run_succ]
    refine ⟨by rw [ih1]; omega, ?_⟩
    rw [ih2, hm]; rfl

/-- Cell values: `Val m a n` means cell `a` holds the number `n`. -/
def Val (m : ℕ → BitVec w) (a n : ℕ) : Prop := (m a).toNat = n

theorem val_update_self (m : ℕ → BitVec w) (a : ℕ) (v : BitVec w) :
    (Function.update m a v) a = v := by simp

theorem val_update_ne (m : ℕ → BitVec w) {a b : ℕ} (v : BitVec w) (h : b ≠ a) :
    (Function.update m a v) b = m b := by simp [Function.update_apply, h]

/-- relocation of branch targets, same as `RangeTree.relocate`. -/
def reloc (base : ℕ) : Instr → Instr
  | .bltz i dst => .bltz i (base + dst)
  | .jmp dst => .jmp (base + dst)
  | instr => instr

theorem step_bltz_taken (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = true) :
    (step P ω c).pc = l ∧ (step P ω c).mem = c.mem := by
  simp [step, h, hm]

theorem step_bltz_fall (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = false) :
    (step P ω c).pc = c.pc + 1 ∧ (step P ω c).mem = c.mem := by
  simp [step, h, hm]

end DynApproxIdx.Main.MachineLemmas

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)

variable {w : ℕ}

/-! ### Basic memRun calculus -/

theorem memRun_nil (m : ℕ → BitVec w) : memRun ([] : List Instr) m = m := rfl

theorem memRun_cons (ins : Instr) (L : List Instr) (m : ℕ → BitVec w) :
    memRun (ins :: L) m = memRun L (memStep ins m) := rfl

theorem memRun_append (L1 L2 : List Instr) (m : ℕ → BitVec w) :
    memRun (L1 ++ L2) m = memRun L2 (memRun L1 m) := by
  simp [memRun, List.foldl_append]

theorem toNat_zero' : (0 : BitVec w).toNat = 0 := by
  first | rfl | simp

theorem ms_one_hit (i : ℕ) (m : ℕ → BitVec w) : memStep (Instr.one i) m i = 1 :=
  val_update_self m i 1
theorem ms_one_miss (i a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.one i) m a = m a := val_update_ne m _ h
theorem ms_add_hit (i j k : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.add i j k) m i = m j + m k := val_update_self m i _
theorem ms_add_miss (i j k a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.add i j k) m a = m a := val_update_ne m _ h
theorem ms_sub_hit (i j k : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.sub i j k) m i = m j - m k := val_update_self m i _
theorem ms_sub_miss (i j k a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.sub i j k) m a = m a := val_update_ne m _ h
theorem ms_mul_hit (i j k : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.mul i j k) m i = m j * m k := val_update_self m i _
theorem ms_mul_miss (i j k a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.mul i j k) m a = m a := val_update_ne m _ h
theorem ms_store_hit (i j : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.store i j) m (m i).toNat = m j := val_update_self m _ _
theorem ms_store_miss (i j a : ℕ) (m : ℕ → BitVec w) (h : a ≠ (m i).toNat) :
    memStep (Instr.store i j) m a = m a := val_update_ne m _ h

/-! ### Frame safety of straight-line lists -/

/-- One instruction leaves every cell `≥ 128` outside slot `k` unchanged. -/
def SafeStep (k : ℕ) (ins : Instr) (m : ℕ → BitVec w) : Prop :=
  ∀ a, 128 ≤ a → ¬ NativeDyadicScheduler.inSlot k a → memStep ins m a = m a

def SafeRun (k : ℕ) : List Instr → (ℕ → BitVec w) → Prop
  | [], _ => True
  | ins :: L, m => SafeStep k ins m ∧ SafeRun k L (memStep ins m)

theorem safeRun_frame (k : ℕ) : ∀ (L : List Instr) (m : ℕ → BitVec w), SafeRun k L m →
    ∀ a, 128 ≤ a → ¬ NativeDyadicScheduler.inSlot k a → memRun L m a = m a := by
  intro L
  induction L with
  | nil => intro m _ a _ _; rfl
  | cons ins L ih =>
    intro m h a ha hs
    rw [memRun_cons, ih _ h.2 a ha hs]
    exact h.1 a ha hs

theorem safeRun_take (k : ℕ) : ∀ (L : List Instr) (m : ℕ → BitVec w) (t : ℕ),
    SafeRun k L m → SafeRun k (L.take t) m := by
  intro L
  induction L with
  | nil => intro m t _; simp [SafeRun]
  | cons ins L ih =>
    intro m t h
    cases t with
    | zero => simp [SafeRun]
    | succ t =>
      simp only [List.take_succ_cons, SafeRun]
      exact ⟨h.1, ih _ t h.2⟩

theorem safeRun_append (k : ℕ) : ∀ (L1 L2 : List Instr) (m : ℕ → BitVec w),
    SafeRun k L1 m → SafeRun k L2 (memRun L1 m) → SafeRun k (L1 ++ L2) m := by
  intro L1
  induction L1 with
  | nil => intro L2 m _ h; simpa [memRun] using h
  | cons ins L1 ih =>
    intro L2 m h1 h2
    show SafeStep k ins m ∧ SafeRun k (L1 ++ L2) (memStep ins m)
    exact ⟨h1.1, ih L2 _ h1.2 (by simpa [memRun_cons] using h2)⟩

/-- Instructions that write only one fixed register cell below 128. -/
def RegIns (w : ℕ) (ins : Instr) : Prop :=
  ∃ i, i < 128 ∧ ∀ m : ℕ → BitVec w, ∃ v, memStep ins m = Function.update m i v

theorem safeStep_of_reg (k : ℕ) (ins : Instr) (h : RegIns w ins) (m : ℕ → BitVec w) :
    SafeStep k ins m := by
  obtain ⟨i, hi, hv⟩ := h
  obtain ⟨v, hv⟩ := hv m
  intro a ha _
  rw [hv, Function.update_apply, if_neg (by omega)]

theorem safeRun_of_reg (k : ℕ) : ∀ (L : List Instr), (∀ ins ∈ L, RegIns w ins) →
    ∀ m : ℕ → BitVec w, SafeRun k L m := by
  intro L
  induction L with
  | nil => intro _ m; simp [SafeRun]
  | cons ins L ih =>
    intro h m
    exact ⟨safeStep_of_reg k ins (h ins (by simp)) m,
      ih (fun x hx => h x (by simp [hx])) _⟩

theorem safeStep_store (k i j : ℕ) (m : ℕ → BitVec w)
    (h : (m i).toNat < 128 ∨ NativeDyadicScheduler.inSlot k (m i).toNat) :
    SafeStep k (Instr.store i j) m := by
  intro a ha hs
  show Function.update m (m i).toNat (m j) a = m a
  rw [Function.update_apply, if_neg]
  intro e
  rcases h with h | h
  · omega
  · exact hs (by rw [e]; exact h)

/-! ### Input/output preservation and the run of a straight list -/

theorem step_straight_io (P : Program) (ω : ℕ → BitVec w) (c : Config w) (ins : Instr)
    (h : P[c.pc]? = some ins) (hs : IsStraight ins) :
    (step P ω c).input = c.input ∧ (step P ω c).output = c.output ∧
      (step P ω c).coinPos = c.coinPos := by
  cases ins <;> simp_all [IsStraight, step, Config.assign]

theorem at_tail {P : Program} {base : ℕ} {ins : Instr} {L : List Instr}
    (h : MachineLemmas.At P base (ins :: L)) : MachineLemmas.At P (base+1) L := by
  intro i hi
  have := h (i+1) (by simpa using Nat.succ_lt_succ hi)
  rw [show base+1+i=base+(i+1) by omega]
  simpa using this

theorem at_take {P : Program} {base : ℕ} {L : List Instr} (h : MachineLemmas.At P base L)
    (t : ℕ) : MachineLemmas.At P base (L.take t) := by
  intro i hi
  have hi' : i < L.length := by simp at hi; omega
  have := h i hi'
  simpa using this

theorem run_straight_io (P : Program) (ω : ℕ → BitVec w) :
    ∀ (L : List Instr) (base : ℕ) (c : Config w), MachineLemmas.At P base L →
      (∀ ins ∈ L, IsStraight ins) → c.pc = base →
      (run P ω c L.length).input = c.input ∧ (run P ω c L.length).output = c.output ∧
      (run P ω c L.length).coinPos = c.coinPos := by
  intro L
  induction L with
  | nil => intro base c _ _ _; exact ⟨rfl, rfl, rfl⟩
  | cons ins L ih =>
    intro base c hAt hS hpc
    have h0 : P[c.pc]? = some ins := by
      have := hAt 0 (by simp)
      simpa [hpc] using this
    obtain ⟨hp, _⟩ := step_straight P ω c ins h0 (hS ins (by simp))
    obtain ⟨e1, e2, e3⟩ := step_straight_io P ω c ins h0 (hS ins (by simp))
    obtain ⟨i1, i2, i3⟩ := ih (base+1) (step P ω c) (at_tail hAt)
      (fun x hx => hS x (by simp [hx])) (by rw [hp, hpc])
    rw [List.length_cons, run_succ]
    exact ⟨i1.trans e1, i2.trans e2, i3.trans e3⟩

/-! ### Space: at most one new nonzero cell per straight instruction -/

theorem memStep_eq_update (ins : Instr) (m : ℕ → BitVec w) (hs : IsStraight ins) :
    ∃ x v, memStep ins m = Function.update m x v := by
  cases ins <;> first | exact ⟨_, _, rfl⟩ | exact hs.elim

theorem nz_update (m : ℕ → BitVec w) (x : ℕ) (v : BitVec w) :
    {a | Function.update m x v a ≠ 0} ⊆ insert x {a | m a ≠ 0} := by
  intro a ha
  by_cases h : a = x
  · exact Or.inl h
  · right
    have : Function.update m x v a = m a := val_update_ne m v h
    simpa [this] using ha

theorem memRun_encard : ∀ (L : List Instr) (m : ℕ → BitVec w), (∀ ins ∈ L, IsStraight ins) →
    {a | memRun L m a ≠ 0}.encard ≤ {a | m a ≠ 0}.encard + (L.length : ℕ∞) := by
  intro L
  induction L with
  | nil => intro m _; simp [memRun]
  | cons ins L ih =>
    intro m hS
    obtain ⟨x, v, hv⟩ := memStep_eq_update ins m (hS ins (by simp))
    have h1 := ih (memStep ins m) (fun y hy => hS y (by simp [hy]))
    have h2 : {a | memStep ins m a ≠ 0}.encard ≤ {a | m a ≠ 0}.encard + 1 := by
      calc {a | memStep ins m a ≠ 0}.encard
          ≤ (insert x {a | m a ≠ 0}).encard := by
            rw [hv]; exact Set.encard_le_encard (nz_update m x v)
        _ ≤ {a | m a ≠ 0}.encard + 1 := Set.encard_insert_le _ _
    rw [memRun_cons]
    calc {a | memRun L (memStep ins m) a ≠ 0}.encard
        ≤ {a | memStep ins m a ≠ 0}.encard + (L.length : ℕ∞) := h1
      _ ≤ ({a | m a ≠ 0}.encard + 1) + (L.length : ℕ∞) := by gcongr
      _ = {a | m a ≠ 0}.encard + ((ins :: L).length : ℕ∞) := by
          simp only [List.length_cons]; push_cast; ring

/-! ### The generic straight-line fragment theorem -/

theorem fragRun_intro (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (exit k budget cost : ℕ) (post : Config w → Prop) (hc : cost ≤ budget)
    (h1 : (run P ω s cost).pc = exit) (h2 : post (run P ω s cost))
    (h3 : ∀ t < cost, ¬ IsCompleted P (run P ω s t))
    (h4 : ∀ t ≤ cost, NativeDyadicScheduler.Frame k s (run P ω s t) ∧
      usedCells (run P ω s t) ≤ usedCells s + (t : ℕ∞)) :
    NativeDyadicScheduler.FragmentRun P ω s exit k budget post := by
  unfold NativeDyadicScheduler.FragmentRun NativeDyadicScheduler.FragmentRunWith
  exact ⟨cost, hc, h1, h2, h3, h4⟩

theorem fragment_of_straight (P : Program) (ω : ℕ → BitVec w) (s : Config w) (L : List Instr)
    (pc k exit budget : ℕ) (hAt : MachineLemmas.At P pc L) (hS : ∀ ins ∈ L, IsStraight ins)
    (hpc : s.pc = pc) (hsafe : SafeRun k L s.mem) (hexit : exit = pc + L.length)
    (hb : L.length ≤ budget) (post : Config w → Prop)
    (hpost : ∀ z : Config w, z.mem = memRun L s.mem → post z) :
    NativeDyadicScheduler.FragmentRun P ω s exit k budget post := by
  subst hexit
  obtain ⟨hpc1, hmem1⟩ := run_straight P ω L pc s hAt hS hpc
  refine fragRun_intro P ω s _ k budget L.length post hb hpc1 (hpost _ hmem1) ?_ ?_
  · intro t ht hc
    obtain ⟨⟨i, hi⟩, _⟩ := hc
    have hS1 : ∀ ins ∈ L.take t, IsStraight ins := fun ins h => hS ins (List.mem_of_mem_take h)
    obtain ⟨hp, _⟩ := run_straight P ω (L.take t) pc s (at_take hAt t) hS1 hpc
    have hlen : (L.take t).length = t := by simp; omega
    rw [hlen] at hp
    have hget := hAt t ht
    rw [hp, hget] at hi
    have h3 := hS L[t] (List.getElem_mem ht)
    rw [Option.some.inj hi] at h3
    exact h3
  · intro t ht
    have hS1 : ∀ ins ∈ L.take t, IsStraight ins := fun ins h => hS ins (List.mem_of_mem_take h)
    have hlen : (L.take t).length = t := by simp; omega
    obtain ⟨_, hmem⟩ := run_straight P ω (L.take t) pc s (at_take hAt t) hS1 hpc
    obtain ⟨hin, hout, hcoin⟩ := run_straight_io P ω (L.take t) pc s (at_take hAt t) hS1 hpc
    rw [hlen] at hmem hin hout hcoin
    refine ⟨⟨hin, hout, hcoin, ?_⟩, ?_⟩
    · intro a ha hs
      rw [hmem]
      exact safeRun_frame k (L.take t) s.mem (safeRun_take k L s.mem t hsafe) a ha hs
    · show {a | (run P ω s t).mem a ≠ 0}.encard ≤ {a | s.mem a ≠ 0}.encard + (t : ℕ∞)
      rw [hmem]
      have := memRun_encard (L.take t) s.mem hS1
      rw [hlen] at this
      exact this

/-! ### Prim blocks -/

def primBlock (ps : List Prim) : Block :=
  ps.foldr (fun p b => Block.seq (Block.prim p) b) Block.skip

theorem primBlock_size (ps : List Prim) : (primBlock ps).size = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show (Block.seq (Block.prim p) (primBlock ps)).size = (p :: ps).length
    simp only [Block.size, ih, List.length_cons]
    omega

theorem primBlock_code (ps : List Prim) : ∀ pc, (primBlock ps).code pc = ps.map Prim.instr := by
  induction ps with
  | nil => intro pc; rfl
  | cons p ps ih =>
    intro pc
    show (Block.seq (Block.prim p) (primBlock ps)).code pc = (p :: ps).map Prim.instr
    simp only [Block.code, Block.size, ih, List.map_cons]
    rfl

theorem at_conv {P : Program} {pc : ℕ} {L : List Instr}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc L) : MachineLemmas.At P pc L := by
  intro i hi
  rw [h i hi]
  exact List.getElem?_eq_getElem hi

/-- Primitives with a register destination below 128 (no store, read, write). -/
def PrimReg : Prim → Prop
  | .one d => d < 128
  | .copy d _ => d < 128
  | .add d _ _ => d < 128
  | .sub d _ _ => d < 128
  | .mul d _ _ => d < 128
  | .div d _ _ => d < 128
  | .mod d _ _ => d < 128
  | .shift d _ _ => d < 128
  | .load d _ => d < 128
  | _ => False

def PrimStr : Prim → Prop
  | .read _ => False
  | .write _ => False
  | _ => True

theorem primStr_of_reg (p : Prim) (h : PrimReg p) : PrimStr p := by
  cases p <;> first | exact trivial | exact h.elim

theorem isStraight_instr (p : Prim) (h : PrimStr p) : IsStraight p.instr := by
  cases p <;> first | exact trivial | exact h.elim

theorem regIns_of_primReg (p : Prim) (h : PrimReg p) : RegIns w p.instr := by
  cases p <;> first | exact h.elim | exact ⟨_, h, fun m => ⟨_, rfl⟩⟩

theorem regList (ps : List Prim) (h : ∀ p ∈ ps, PrimReg p) :
    ∀ ins ∈ ps.map Prim.instr, RegIns w ins := by
  intro ins hins
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hins
  exact regIns_of_primReg p (h p hp)

theorem strList (ps : List Prim) (h : ∀ p ∈ ps, PrimStr p) :
    ∀ ins ∈ ps.map Prim.instr, IsStraight ins := by
  intro ins hins
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hins
  exact isStraight_instr p (h p hp)

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)

variable {w : ℕ}

/-- Constant builder with structural fuel: `constF r f n` leaves `n` in register `r`
(scratch register `r+1`), correct whenever `n < 2^f`. -/
def constF (r : ℕ) : ℕ → ℕ → List Prim
  | 0, _ => [Prim.sub r r r]
  | f+1, n =>
    if n < 2 then (if n = 0 then [Prim.sub r r r] else [Prim.one r])
    else constF r f (n / 2) ++ [Prim.add r r r] ++
      (if n % 2 = 1 then [Prim.one (r+1), Prim.add r r (r+1)] else [])

theorem constF_zero_fuel (r n : ℕ) : constF r 0 n = [Prim.sub r r r] := rfl

theorem constF_small0 (r f : ℕ) : constF r (f+1) 0 = [Prim.sub r r r] := by
  simp [constF]

theorem constF_small1 (r f : ℕ) : constF r (f+1) 1 = [Prim.one r] := by
  simp [constF]

theorem constF_big (r f n : ℕ) (h : ¬ n < 2) :
    constF r (f+1) n = constF r f (n / 2) ++ [Prim.add r r r] ++
      (if n % 2 = 1 then [Prim.one (r+1), Prim.add r r (r+1)] else []) := by
  simp only [constF]
  rw [if_neg h]

theorem spec_sub (r : ℕ) (m : ℕ → BitVec w) :
    (memRun ([Prim.sub r r r].map Prim.instr) m r).toNat = 0 ∧
    ∀ a, a ≠ r → a ≠ r + 1 → memRun ([Prim.sub r r r].map Prim.instr) m a = m a := by
  have e : memRun ([Prim.sub r r r].map Prim.instr) m = Function.update m r (m r - m r) := rfl
  rw [e]
  refine ⟨?_, fun a h1 _ => val_update_ne m _ h1⟩
  rw [val_update_self]
  have h0 : m r - m r = 0 := by first | exact BitVec.sub_self _ | simp
  rw [h0]
  exact toNat_zero'

theorem spec_sub_eq (r : ℕ) (m : ℕ → BitVec w) :
    memRun ([Prim.sub r r r].map Prim.instr) m r = 0 := by
  have e : memRun ([Prim.sub r r r].map Prim.instr) m = Function.update m r (m r - m r) := rfl
  rw [e, val_update_self]
  first | exact BitVec.sub_self _ | simp

theorem spec_one (r : ℕ) (hw : 1 < 2 ^ w) (m : ℕ → BitVec w) :
    (memRun ([Prim.one r].map Prim.instr) m r).toNat = 1 ∧
    ∀ a, a ≠ r → a ≠ r + 1 → memRun ([Prim.one r].map Prim.instr) m a = m a := by
  have e : memRun ([Prim.one r].map Prim.instr) m = Function.update m r 1 := rfl
  rw [e]
  refine ⟨?_, fun a h1 _ => val_update_ne m _ h1⟩
  rw [val_update_self]
  exact toNat_one hw

theorem constF_spec (r : ℕ) (hw : 1 < 2 ^ w) :
    ∀ (f n : ℕ) (m : ℕ → BitVec w), n < 2 ^ f → n < 2 ^ w →
      (memRun ((constF r f n).map Prim.instr) m r).toNat = n ∧
      ∀ a, a ≠ r → a ≠ r + 1 → memRun ((constF r f n).map Prim.instr) m a = m a := by
  intro f
  induction f with
  | zero =>
    intro n m hn _
    have h0 : n = 0 := by simpa using hn
    subst h0
    rw [constF_zero_fuel]
    exact spec_sub r m
  | succ f ih =>
    intro n m hn hnw
    by_cases h1 : n < 2
    · by_cases h0 : n = 0
      · subst h0
        rw [constF_small0]
        exact spec_sub r m
      · have hn1 : n = 1 := by omega
        subst hn1
        rw [constF_small1]
        exact spec_one r hw m
    · have h2 : 2 ≤ n := by omega
      have hpow : 2 ^ (f+1) = 2 * 2 ^ f := by ring
      have hlt : n / 2 < 2 ^ f := by omega
      obtain ⟨hv1, hf1⟩ := ih (n / 2) m hlt (by omega)
      rw [constF_big r f n h1, List.map_append, List.map_append, memRun_append, memRun_append]
      generalize memRun ((constF r f (n / 2)).map Prim.instr) m = m1 at hv1 hf1 ⊢
      have eadd : memRun ([Prim.add r r r].map Prim.instr) m1
          = Function.update m1 r (m1 r + m1 r) := rfl
      have hs : (m1 r + m1 r).toNat = n / 2 + n / 2 :=
        by rw [toNat_add_of_lt (m1 r) (m1 r) (by rw [hv1]; omega), hv1]
      rw [eadd]
      have hm2r : Function.update m1 r (m1 r + m1 r) r = m1 r + m1 r := val_update_self _ _ _
      have hm2f : ∀ a, a ≠ r → Function.update m1 r (m1 r + m1 r) a = m1 a :=
        fun a h => val_update_ne _ _ h
      generalize Function.update m1 r (m1 r + m1 r) = m2 at hm2r hm2f ⊢
      by_cases hp : n % 2 = 1
      · rw [if_pos hp]
        have eone : memRun ([Prim.one (r+1), Prim.add r r (r+1)].map Prim.instr) m2 =
            Function.update (Function.update m2 (r+1) 1) r
              (Function.update m2 (r+1) 1 r + Function.update m2 (r+1) 1 (r+1)) := rfl
        rw [eone]
        have hx : Function.update m2 (r+1) 1 r = m1 r + m1 r := by
          rw [val_update_ne m2 _ (by omega : r ≠ r + 1)]; exact hm2r
        have hy : Function.update m2 (r+1) 1 (r+1) = 1 := val_update_self m2 (r+1) 1
        rw [hx, hy]
        have hs1 : (m1 r + m1 r + 1).toNat = n := by
          rw [toNat_add_of_lt (m1 r + m1 r) 1 (by rw [hs, toNat_one hw]; omega), hs, toNat_one hw]
          omega
        refine ⟨?_, ?_⟩
        · rw [val_update_self]; exact hs1
        · intro a h1' h2'
          rw [val_update_ne _ _ h1', val_update_ne _ _ h2', hm2f a h1']
          exact hf1 a h1' h2'
      · rw [if_neg hp]
        refine ⟨?_, ?_⟩
        · show (m2 r).toNat = n
          rw [hm2r, hs]; omega
        · intro a h1' h2'
          show m2 a = _
          rw [hm2f a h1']; exact hf1 a h1' h2'

theorem constF_forms (r : ℕ) : ∀ (f n : ℕ) (p : Prim), p ∈ constF r f n →
    (p = Prim.sub r r r ∨ p = Prim.one r ∨ p = Prim.add r r r ∨ p = Prim.one (r+1) ∨
      p = Prim.add r r (r+1)) := by
  intro f
  induction f with
  | zero =>
    intro n p hp
    rw [constF_zero_fuel] at hp
    exact Or.inl (List.mem_singleton.mp hp)
  | succ f ih =>
    intro n p hp
    by_cases h1 : n < 2
    · by_cases h0 : n = 0
      · subst h0
        rw [constF_small0] at hp
        exact Or.inl (List.mem_singleton.mp hp)
      · have hn1 : n = 1 := by omega
        subst hn1
        rw [constF_small1] at hp
        exact Or.inr (Or.inl (List.mem_singleton.mp hp))
    · rw [constF_big r f n h1] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact ih _ _ hp
        · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hp)))
      · by_cases h2 : n % 2 = 1
        · rw [if_pos h2] at hp
          simp at hp
          rcases hp with hp | hp
          · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
        · rw [if_neg h2] at hp
          simp at hp

theorem constF_reg (r : ℕ) (hr : r + 1 < 128) :
    ∀ (f n : ℕ) (p : Prim), p ∈ constF r f n → PrimReg p := by
  intro f n p hp
  rcases constF_forms r f n p hp with h | h | h | h | h <;> subst h <;>
    first | (simp [PrimReg]; done) | (simp [PrimReg]; omega)

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)

variable {w : ℕ}

/-! ### Pairing arithmetic for the fixed slot-header addresses -/

theorem pair_00 : Nat.pair 0 0 = 0 := by decide
theorem pair_08 : Nat.pair 0 8 = 64 := by decide
theorem pair_09 : Nat.pair 0 9 = 81 := by decide

theorem pair_k0 (k : ℕ) : Nat.pair k 0 = k * k + k := by
  simp [Nat.pair]

theorem pair_k_lt (k c : ℕ) (h : k < c) : Nat.pair k c = c * c + k := by
  unfold Nat.pair
  rw [if_pos h]

theorem addr_00 (k : ℕ) : NativeDyadicScheduler.addr k 0 0 = 128 + (k * k + k) := by
  unfold NativeDyadicScheduler.addr
  rw [pair_00, pair_k0]

theorem addr_08 (k : ℕ) (hk : k < 64) : NativeDyadicScheduler.addr k 0 8 = 4224 + k := by
  unfold NativeDyadicScheduler.addr
  rw [pair_08, pair_k_lt k 64 hk]
  omega

theorem addr_09 (k : ℕ) (hk : k < 81) : NativeDyadicScheduler.addr k 0 9 = 6689 + k := by
  unfold NativeDyadicScheduler.addr
  rw [pair_09, pair_k_lt k 81 hk]
  omega

theorem addr_ge (k f i : ℕ) : 128 ≤ NativeDyadicScheduler.addr k f i := by
  unfold NativeDyadicScheduler.addr
  omega

theorem addr_inj {k f i f' i' : ℕ}
    (h : NativeDyadicScheduler.addr k f i = NativeDyadicScheduler.addr k f' i') :
    f = f' ∧ i = i' := by
  unfold NativeDyadicScheduler.addr at h
  have h1 : Nat.pair k (Nat.pair f i) = Nat.pair k (Nat.pair f' i') := by omega
  have h2 := (Nat.pair_eq_pair.mp h1).2
  exact Nat.pair_eq_pair.mp h2

theorem inSlot_addr (k f i : ℕ) (hf : f ≤ 7) :
    NativeDyadicScheduler.inSlot k (NativeDyadicScheduler.addr k f i) :=
  ⟨f, hf, i, rfl⟩

theorem slot_le (ord : ℕ) : NativeDyadicScheduler.slot (0, ord) ≤ 49 := by
  have h : ord % 8 < 8 := Nat.mod_lt _ (by norm_num)
  unfold NativeDyadicScheduler.slot
  show Nat.pair 0 (ord % 8) ≤ 49
  generalize ord % 8 = j at h ⊢
  interval_cases j <;> first | decide | norm_num [Nat.pair]

theorem one_lt_pow_of_ge8 (hw : w ≥ 8) : 1 < 2 ^ w :=
  lt_of_lt_of_le (by norm_num : 1 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) hw)

theorem fit_bounds (k addressBound : ℕ) (hk : k ≤ 49) (h9 : 9 < addressBound)
    (hfit : NativeDyadicScheduler.addressFits w k addressBound) :
    128 + (k * k + k) < 2 ^ w ∧ 4224 + k < 2 ^ w ∧ 6689 + k < 2 ^ w := by
  have hfit' : ∀ field ≤ 8, ∀ i < addressBound, NativeDyadicScheduler.addr k field i < 2 ^ w :=
    hfit
  have a0 := hfit' 0 (by norm_num) 0 (by omega)
  have a8 := hfit' 0 (by norm_num) 8 (by omega)
  have a9 := hfit' 0 (by norm_num) 9 (by omega)
  rw [addr_00] at a0
  rw [addr_08 k (by omega)] at a8
  rw [addr_09 k (by omega)] at a9
  exact ⟨a0, a8, a9⟩

/-! ### Address computation: r5 = addr k 0 0, r6 = addr k 0 8, r7 = addr k 0 9 -/

def addrPrims : List Prim :=
  constF 3 16 128 ++ [Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3] ++
  constF 6 16 4224 ++ [Prim.add 6 6 0] ++
  constF 7 16 6689 ++ [Prim.add 7 7 0]

theorem stageB (mA : ℕ → BitVec w) (k : ℕ) (hmA0 : (mA 0).toNat = k)
    (hmA3 : (mA 3).toNat = 128) (h0 : 128 + (k * k + k) < 2 ^ w) :
    (memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA 5).toNat
        = 128 + (k * k + k) ∧
    ∀ a, a ≠ 5 →
      memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA a = mA a := by
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = memStep (Instr.mul 5 0 0) mA := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = memStep (Instr.add 5 5 0) m1 := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = memStep (Instr.add 5 5 3) m2 := ⟨_, rfl⟩
  have eB : memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA = m3 := by
    rw [hm3, hm2, hm1]; rfl
  rw [eB]
  have e1 : m1 5 = mA 0 * mA 0 := by rw [hm1]; exact ms_mul_hit 5 0 0 mA
  have f1 : ∀ a, a ≠ 5 → m1 a = mA a := fun a h => by rw [hm1]; exact ms_mul_miss 5 0 0 a mA h
  have e2 : m2 5 = m1 5 + m1 0 := by rw [hm2]; exact ms_add_hit 5 5 0 m1
  have f2 : ∀ a, a ≠ 5 → m2 a = m1 a := fun a h => by rw [hm2]; exact ms_add_miss 5 5 0 a m1 h
  have e3 : m3 5 = m2 5 + m2 3 := by rw [hm3]; exact ms_add_hit 5 5 3 m2
  have f3 : ∀ a, a ≠ 5 → m3 a = m2 a := fun a h => by rw [hm3]; exact ms_add_miss 5 5 3 a m2 h
  refine ⟨?_, fun a h => by rw [f3 a h, f2 a h, f1 a h]⟩
  have t1 : (m1 5).toNat = k * k := by
    rw [e1, toNat_mul_of_lt (mA 0) (mA 0) (by rw [hmA0]; omega), hmA0]
  have t2 : (m2 5).toNat = k * k + k := by
    rw [e2, f1 0 (by omega), toNat_add_of_lt (m1 5) (mA 0) (by rw [t1, hmA0]; omega), t1, hmA0]
  rw [e3, f2 3 (by omega), f1 3 (by omega),
    toNat_add_of_lt (m2 5) (mA 3) (by rw [t2, hmA3]; omega), t2, hmA3]
  omega

theorem stageAdd (r : ℕ) (mC : ℕ → BitVec w) (c k : ℕ) (hr : (mC r).toNat = c)
    (hm0 : (mC 0).toNat = k) (hlt : c + k < 2 ^ w) :
    (memRun ([Prim.add r r 0].map Prim.instr) mC r).toNat = c + k ∧
    ∀ a, a ≠ r → memRun ([Prim.add r r 0].map Prim.instr) mC a = mC a := by
  have e : memRun ([Prim.add r r 0].map Prim.instr) mC = memStep (Instr.add r r 0) mC := rfl
  rw [e]
  refine ⟨?_, fun a h => ms_add_miss r r 0 a mC h⟩
  rw [ms_add_hit, toNat_add_of_lt (mC r) (mC 0) (by rw [hr, hm0]; exact hlt), hr, hm0]

theorem addrPrims_spec (hw : 1 < 2 ^ w) (m : ℕ → BitVec w) (k : ℕ) (hk : k ≤ 49)
    (hm0 : (m 0).toNat = k)
    (h0 : 128 + (k * k + k) < 2 ^ w) (h8 : 4224 + k < 2 ^ w) (h9 : 6689 + k < 2 ^ w) :
    (memRun (addrPrims.map Prim.instr) m 5).toNat = 128 + (k * k + k) ∧
    (memRun (addrPrims.map Prim.instr) m 6).toNat = 4224 + k ∧
    (memRun (addrPrims.map Prim.instr) m 7).toNat = 6689 + k ∧
    ∀ a, a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 →
      memRun (addrPrims.map Prim.instr) m a = m a := by
  unfold addrPrims
  simp only [List.map_append, memRun_append]
  obtain ⟨hA3, hAf⟩ := constF_spec 3 hw 16 128 m (by norm_num) (by omega)
  generalize memRun ((constF 3 16 128).map Prim.instr) m = mA at hA3 hAf ⊢
  have hmA0 : (mA 0).toNat = k := by rw [hAf 0 (by omega) (by omega)]; exact hm0
  obtain ⟨hB5, hBf⟩ := stageB mA k hmA0 hA3 h0
  generalize memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA = mB
    at hB5 hBf ⊢
  have hmB0 : (mB 0).toNat = k := by rw [hBf 0 (by omega)]; exact hmA0
  obtain ⟨hC6, hCf⟩ := constF_spec 6 hw 16 4224 mB (by norm_num) (by omega)
  generalize memRun ((constF 6 16 4224).map Prim.instr) mB = mC at hC6 hCf ⊢
  have hmC0 : (mC 0).toNat = k := by rw [hCf 0 (by omega) (by omega)]; exact hmB0
  obtain ⟨hD6, hDf⟩ := stageAdd 6 mC 4224 k hC6 hmC0 h8
  generalize memRun ([Prim.add 6 6 0].map Prim.instr) mC = mD at hD6 hDf ⊢
  have hmD0 : (mD 0).toNat = k := by rw [hDf 0 (by omega)]; exact hmC0
  obtain ⟨hE7, hEf⟩ := constF_spec 7 hw 16 6689 mD (by norm_num) (by omega)
  generalize memRun ((constF 7 16 6689).map Prim.instr) mD = mE at hE7 hEf ⊢
  have hmE0 : (mE 0).toNat = k := by rw [hEf 0 (by omega) (by omega)]; exact hmD0
  obtain ⟨hF7, hFf⟩ := stageAdd 7 mE 6689 k hE7 hmE0 h9
  generalize memRun ([Prim.add 7 7 0].map Prim.instr) mE = mF at hF7 hFf ⊢
  refine ⟨?_, ?_, hF7, ?_⟩
  · rw [hFf 5 (by omega), hEf 5 (by omega) (by omega), hDf 5 (by omega),
      hCf 5 (by omega) (by omega)]
    exact hB5
  · rw [hFf 6 (by omega), hEf 6 (by omega) (by omega)]
    exact hD6
  · intro a h3 h4 h5 h6 h7 h8'
    rw [hFf a h7, hEf a h7 h8', hDf a h6, hCf a h6 h7, hBf a h5, hAf a h3 h4]

/-! ### Three stores to three distinct in-slot addresses -/

theorem stores3 (m : ℕ → BitVec w) (pa pb pc va vb vc A B C k : ℕ)
    (hpa : (m pa).toNat = A) (hpb : (m pb).toNat = B) (hpc : (m pc).toNat = C)
    (hpa' : pa < 128) (hpb' : pb < 128) (hpc' : pc < 128)
    (hva : va < 128) (hvb : vb < 128) (hvc : vc < 128)
    (hA : 128 ≤ A) (hB : 128 ≤ B) (hC : 128 ≤ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (sA : NativeDyadicScheduler.inSlot k A) (sB : NativeDyadicScheduler.inSlot k B)
    (sC : NativeDyadicScheduler.inSlot k C) :
    SafeRun k [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m ∧
    memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m A = m va ∧
    memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m B = m vb ∧
    memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m C = m vc ∧
    ∀ a, a ≠ A → a ≠ B → a ≠ C →
      memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m a = m a := by
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = memStep (Instr.store pa va) m := ⟨_, rfl⟩
  have s1 : m1 = Function.update m A (m va) := by
    rw [hm1]
    show Function.update m (m pa).toNat (m va) = _
    rw [hpa]
  have m1_pb : m1 pb = m pb := by rw [s1]; exact val_update_ne m _ (by omega)
  have m1_pc : m1 pc = m pc := by rw [s1]; exact val_update_ne m _ (by omega)
  have m1_vb : m1 vb = m vb := by rw [s1]; exact val_update_ne m _ (by omega)
  have m1_vc : m1 vc = m vc := by rw [s1]; exact val_update_ne m _ (by omega)
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = memStep (Instr.store pb vb) m1 := ⟨_, rfl⟩
  have s2 : m2 = Function.update m1 B (m vb) := by
    rw [hm2]
    show Function.update m1 (m1 pb).toNat (m1 vb) = _
    rw [m1_pb, m1_vb, hpb]
  have m2_pc : m2 pc = m pc := by
    rw [s2, val_update_ne m1 _ (by omega : pc ≠ B)]; exact m1_pc
  have m2_vc : m2 vc = m vc := by
    rw [s2, val_update_ne m1 _ (by omega : vc ≠ B)]; exact m1_vc
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = memStep (Instr.store pc vc) m2 := ⟨_, rfl⟩
  have s3 : m3 = Function.update m2 C (m vc) := by
    rw [hm3]
    show Function.update m2 (m2 pc).toNat (m2 vc) = _
    rw [m2_pc, m2_vc, hpc]
  have eR : memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m = m3 := by
    rw [hm3, hm2, hm1]; rfl
  have sf1 : SafeStep k (Instr.store pa va) m :=
    safeStep_store k pa va m (Or.inr (by rw [hpa]; exact sA))
  have sf2 : SafeStep k (Instr.store pb vb) m1 :=
    safeStep_store k pb vb m1 (Or.inr (by rw [m1_pb, hpb]; exact sB))
  have sf3 : SafeStep k (Instr.store pc vc) m2 :=
    safeStep_store k pc vc m2 (Or.inr (by rw [m2_pc, hpc]; exact sC))
  have hSafe : SafeRun k [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m := by
    show SafeStep k (Instr.store pa va) m ∧
      SafeStep k (Instr.store pb vb) (memStep (Instr.store pa va) m) ∧
      SafeStep k (Instr.store pc vc) (memStep (Instr.store pb vb) (memStep (Instr.store pa va) m))
        ∧ True
    rw [← hm1, ← hm2]
    exact ⟨sf1, sf2, sf3, trivial⟩
  have fA : m3 A = m va := by
    rw [s3, val_update_ne m2 _ hAC, s2, val_update_ne m1 _ hAB, s1]
    exact val_update_self m A _
  have fB : m3 B = m vb := by
    rw [s3, val_update_ne m2 _ hBC, s2]
    exact val_update_self m1 B _
  have fC : m3 C = m vc := by
    rw [s3]
    exact val_update_self m2 C _
  have fo : ∀ a, a ≠ A → a ≠ B → a ≠ C → m3 a = m a := by
    intro a h1 h2 h3
    rw [s3, val_update_ne m2 _ h3, s2, val_update_ne m1 _ h2, s1, val_update_ne m _ h1]
  rw [eR]
  exact ⟨hSafe, fA, fB, fC, fo⟩

theorem store1 (m : ℕ → BitVec w) (p v A k : ℕ) (hp : (m p).toNat = A) (hp' : p < 128)
    (hv : v < 128) (hA : 128 ≤ A) (sA : NativeDyadicScheduler.inSlot k A) :
    SafeRun k [Instr.store p v] m ∧ memRun [Instr.store p v] m A = m v ∧
    ∀ a, a ≠ A → memRun [Instr.store p v] m a = m a := by
  have e : memRun [Instr.store p v] m = Function.update m A (m v) := by
    show Function.update m (m p).toNat (m v) = _
    rw [hp]
  have sf : SafeStep k (Instr.store p v) m :=
    safeStep_store k p v m (Or.inr (by rw [hp]; exact sA))
  refine ⟨?_, ?_, ?_⟩
  · show SafeStep k (Instr.store p v) m ∧ True
    exact ⟨sf, trivial⟩
  · rw [e]; exact val_update_self m A _
  · intro a h; rw [e]; exact val_update_ne m _ h

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}

/-! ## Frame algebra -/

theorem frame_refl (k : ℕ) (c : Config w) : NativeDyadicScheduler.Frame k c c :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem frame_trans {k : ℕ} {a b c : Config w}
    (h1 : NativeDyadicScheduler.Frame k a b) (h2 : NativeDyadicScheduler.Frame k b c) :
    NativeDyadicScheduler.Frame k a c := by
  obtain ⟨i1, o1, c1, m1⟩ := h1
  obtain ⟨i2, o2, c2, m2⟩ := h2
  exact ⟨i2.trans i1, o2.trans o1, c2.trans c1,
    fun x hx hs => (m2 x hx hs).trans (m1 x hx hs)⟩

/-! ## Run arithmetic -/

theorem run_add' (P : Program) (ω : ℕ → BitVec w) (c : Config w) (m n : ℕ) :
    run P ω c (m + n) = run P ω (run P ω c m) n := by
  rw [Nat.add_comm]; exact run_add_glue P ω c n m

theorem run_succ_right (P : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P ω c (t + 1) = step P ω (run P ω c t) := by
  simp only [run]; exact Function.iterate_succ_apply' _ _ _

theorem run_one_then (P : Program) (ω : ℕ → BitVec w) (c : Config w) (n : ℕ) :
    run P ω c (1 + n) = run P ω (step P ω c) n := by
  rw [show 1 + n = n + 1 from Nat.add_comm 1 n]
  exact run_succ P ω c n

/-! ## Control-flow steps -/

theorem step_bltz_true (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = true) :
    step P ω c = { c with pc := l } := by
  simp [step, h, hm]

theorem step_bltz_false (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = false) :
    step P ω c = { c with pc := c.pc + 1 } := by
  simp [step, h, hm]

theorem step_jmp (P : Program) (ω : ℕ → BitVec w) (c : Config w) {l : ℕ}
    (h : P[c.pc]? = some (Instr.jmp l)) : step P ω c = { c with pc := l } := by
  simp [step, h]

/-- A configuration step that only changes the program counter is a frame step. -/
theorem frame_pc {k : ℕ} (c : Config w) (l : ℕ) :
    NativeDyadicScheduler.Frame k c { c with pc := l } :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-! ## Code and index lemmas for blocks -/

theorem code_length : ∀ (b : Block) (pc : ℕ), (b.code pc).length = b.size := by
  intro b
  induction b with
  | skip => intro pc; rfl
  | prim op => intro pc; rfl
  | seq x y ihx ihy =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, ihx, ihy]
  | branch r x y ihx ihy =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil,
      ihx, ihy]
    try omega
  | loop r body ih =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil, ih]
    try omega

theorem rat_left {P : Program} {pc : ℕ} {A B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (A ++ B)) :
    DynApproxIdx.Main.RangeTree.RAM.At P pc A := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rw [this]
  exact List.getElem?_append_left hi

theorem rat_right {P : Program} {pc : ℕ} {A B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (A ++ B)) :
    DynApproxIdx.Main.RangeTree.RAM.At P (pc + A.length) B := by
  intro i hi
  have := h (A.length + i) (by rw [List.length_append]; omega)
  rw [show pc + A.length + i = pc + (A.length + i) by omega, this]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem rat_head {P : Program} {pc : ℕ} {ins : Instr} {B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (ins :: B)) : P[pc]? = some ins := by
  have := h 0 (by simp)
  simpa using this

theorem rat_tail {P : Program} {pc : ℕ} {ins : Instr} {L : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (ins :: L)) :
    DynApproxIdx.Main.RangeTree.RAM.At P (pc + 1) L := by
  intro i hi
  have := h (i + 1) (by simp; omega)
  rw [show pc + 1 + i = pc + (i + 1) by omega, this]
  simp

/-! ## Evaluation of non-IO primitives -/

def PrimSafe (k : ℕ) : Prim → State w → Prop
  | .one d, _ => d < 128
  | .copy d _, _ => d < 128
  | .add d _ _, _ => d < 128
  | .sub d _ _, _ => d < 128
  | .mul d _ _, _ => d < 128
  | .div d _ _, _ => d < 128
  | .mod d _ _, _ => d < 128
  | .shift d _ _, _ => d < 128
  | .load d _, _ => d < 128
  | .store p _, s => (s.mem p).toNat < 128 ∨ NativeDyadicScheduler.inSlot k (s.mem p).toNat
  | .read _, _ => False
  | .write _, _ => False

theorem eval_eq (op : Prim) (h : PrimStr op) (s : State w) :
    op.eval s = some ⟨memStep op.instr s.mem, s.input, s.output⟩ := by
  cases op <;> first | rfl | exact h.elim | simp [Prim.eval, put, Prim.instr, memStep]

theorem primStr_of_safe (k : ℕ) (op : Prim) (s : State w) (h : PrimSafe k op s) : PrimStr op := by
  cases op <;> first | exact trivial | exact h.elim

theorem safeStep_of_primSafe (k : ℕ) (op : Prim) (s : State w) (h : PrimSafe k op s) :
    SafeStep k op.instr s.mem := by
  cases op <;> first
    | (apply safeStep_of_reg; apply regIns_of_primReg; exact h)
    | exact safeStep_store k _ _ _ h
    | exact h.elim

/-! ## The safe big-step semantics -/

inductive SExec (w k : ℕ) : Block → State w → ℕ → State w → Prop where
  | skip (s : State w) : SExec w k Block.skip s 0 s
  | prim {op : Prim} {s t : State w} (safe : PrimSafe k op s) (ok : op.eval s = some t) :
      SExec w k (Block.prim op) s 1 t
  | seq {x y : Block} {s u t : State w} {m n : ℕ}
      (left : SExec w k x s m u) (right : SExec w k y u n t) :
      SExec w k (Block.seq x y) s (m + n) t
  | yes {r : ℕ} {x y : Block} {s t : State w} {n : ℕ} (test : (s.mem r).msb = true)
      (next : SExec w k x s n t) : SExec w k (Block.branch r x y) s (1 + n) t
  | no {r : ℕ} {x y : Block} {s t : State w} {n : ℕ} (test : (s.mem r).msb = false)
      (next : SExec w k y s n t) : SExec w k (Block.branch r x y) s (1 + n + 1) t
  | stop {r : ℕ} {x : Block} {s : State w} (test : (s.mem r).msb = false) :
      SExec w k (Block.loop r x) s 2 s
  | more {r : ℕ} {x : Block} {s u t : State w} {m n : ℕ} (test : (s.mem r).msb = true)
      (body : SExec w k x s m u) (rest : SExec w k (Block.loop r x) u n t) :
      SExec w k (Block.loop r x) s (1 + m + 1 + n) t

/-! ## Soundness: a safe derivation is realised by the machine -/

theorem sexec_run {k : ℕ} {b : Block} {s : State w} {n : ℕ} {t : State w}
    (h : SExec w k b s n t) :
    ∀ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (pc : ℕ),
      DynApproxIdx.Main.RangeTree.RAM.At P pc (b.code pc) → c.pc = pc → view c = s →
      (run P ω c n).pc = pc + b.size ∧ view (run P ω c n) = t ∧
      (run P ω c n).coinPos = c.coinPos ∧
      ∀ j ≤ n, NativeDyadicScheduler.Frame k c (run P ω c j) ∧
        (j < n → ∀ i, P[(run P ω c j).pc]? ≠ some (Instr.read i)) := by
  induction h with
  | skip s =>
    intro P ω c pc hAt hpc hv
    refine ⟨by simpa [run, Block.size] using hpc, by simpa [run] using hv, rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨frame_refl k c, fun h => absurd h (by omega)⟩
  | @prim op s t hsafe hok =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.prim op).code pc = [op.instr] := rfl
    rw [hcode] at hAt
    have hget : P[c.pc]? = some op.instr := by rw [hpc]; exact rat_head hAt
    have hstr : PrimStr op := primStr_of_safe k op _ hsafe
    have hst : IsStraight op.instr := isStraight_instr op hstr
    have ht : t = ⟨memStep op.instr c.mem, c.input, c.output⟩ := by
      rw [eval_eq op hstr] at hok
      exact (Option.some.inj hok).symm
    obtain ⟨hp, hm⟩ := step_straight P ω c op.instr hget hst
    obtain ⟨e1, e2, e3⟩ := step_straight_io P ω c op.instr hget hst
    have hr : run P ω c 1 = step P ω c := rfl
    have hnr : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi
      rw [hget] at hi
      have hh := Option.some.inj hi
      rw [hh] at hst
      exact hst
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, hp, hpc]; rfl
    · rw [hr, ht]
      show (⟨(step P ω c).mem, (step P ω c).input, (step P ω c).output⟩ : State w) = _
      rw [hm, e1, e2]
    · rw [hr]; exact e3
    · intro j hj
      rcases Nat.lt_or_ge j 1 with hj0 | hj1
      · have : j = 0 := by omega
        subst this
        exact ⟨frame_refl k c, fun _ => hnr⟩
      · have : j = 1 := by omega
        subst this
        refine ⟨⟨e1, e2, e3, ?_⟩, fun h => absurd h (by omega)⟩
        intro a ha hs
        rw [hr, hm]
        exact safeStep_of_primSafe k op _ hsafe a ha hs
  | @seq x y s u t m n left right ihl ihr =>
    intro P ω c pc hAt hpc hv
    have hcode : (Block.seq x y).code pc = x.code pc ++ y.code (pc + x.size) := rfl
    rw [hcode] at hAt
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P pc (x.code pc) := rat_left hAt
    have hAty : DynApproxIdx.Main.RangeTree.RAM.At P (pc + x.size) (y.code (pc + x.size)) := by
      have := rat_right hAt
      rwa [code_length] at this
    obtain ⟨p1, v1, c1, f1⟩ := ihl P ω c pc hAtx hpc hv
    obtain ⟨p2, v2, c2, f2⟩ := ihr P ω (run P ω c m) (pc + x.size) hAty p1 v1
    rw [run_add' P ω c m n]
    refine ⟨?_, v2, by rw [c2, c1], ?_⟩
    · rw [p2]; simp only [Block.size]; omega
    · intro j hj
      by_cases hjm : j < m
      · obtain ⟨hf, hnr⟩ := f1 j hjm.le
        exact ⟨hf, fun _ => hnr hjm⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = m + j' := ⟨j - m, by omega⟩
        obtain ⟨hf2, hnr2⟩ := f2 j' (by omega)
        rw [run_add' P ω c m j']
        exact ⟨frame_trans (f1 m le_rfl).1 hf2, fun hlt => hnr2 (by omega)⟩
  | @yes r x y s t n test next ih =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.branch r x y).code pc =
        [Instr.bltz r (pc+2+y.size)] ++ (y.code (pc+1) ++
          ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size))) := by simp only [Block.code,List.append_assoc]
    rw [hcode] at hAt
    have hAtc : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2+y.size) ::
        (y.code (pc+1) ++ ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size)))) := hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2+y.size)) := by
      rw [hpc]; exact rat_head hAtc
    have h1 := rat_right hAt
    have h2 := rat_right h1
    have h3 := rat_right h2
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P (pc+2+y.size) (x.code (pc+2+y.size)) := by
      have e : pc + [Instr.bltz r (pc+2+y.size)].length + (y.code (pc+1)).length +
          [Instr.jmp (pc+(2+x.size+y.size))].length = pc + 2 + y.size := by
        simp only [List.length_singleton, code_length]; omega
      rwa [e] at h3
    have hstep : step P ω c = { c with pc := pc+2+y.size } :=
      step_bltz_true P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ih P ω { c with pc := pc+2+y.size } (pc+2+y.size) hAtx rfl rfl
    rw [run_one_then, hstep]
    refine ⟨?_, v1, c1, ?_⟩
    · rw [p1]; simp only [Block.size]; omega
    · intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        exact ⟨frame_refl k c, fun _ => hnr0⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
        obtain ⟨hf, hnr⟩ := f1 j' (by omega)
        rw [run_one_then, hstep]
        exact ⟨frame_trans (frame_pc c _) hf, fun hlt => hnr (by omega)⟩
  | @no r x y s t n test next ih =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.branch r x y).code pc =
        [Instr.bltz r (pc+2+y.size)] ++ (y.code (pc+1) ++
          ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size))) := by simp only [Block.code,List.append_assoc]
    rw [hcode] at hAt
    have hAtc : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2+y.size) ::
        (y.code (pc+1) ++ ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size)))) := hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2+y.size)) := by
      rw [hpc]; exact rat_head hAtc
    have h1 := rat_right hAt
    have hAty : DynApproxIdx.Main.RangeTree.RAM.At P (pc+1) (y.code (pc+1)) := by
      have := rat_left h1
      simpa using this
    have h2 := rat_right h1
    have hjmp : P[pc + 1 + y.size]? = some (Instr.jmp (pc+(2+x.size+y.size))) := by
      have := rat_head h2
      simpa [code_length] using this
    have hstep : step P ω c = { c with pc := c.pc + 1 } := step_bltz_false P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ih P ω { c with pc := c.pc + 1 } (pc+1) hAty
      (by show c.pc + 1 = pc + 1; rw [hpc]) rfl
    have hjpc : P[(run P ω { c with pc := c.pc + 1 } n).pc]? =
        some (Instr.jmp (pc+(2+x.size+y.size))) := by
      rw [p1]; exact hjmp
    have hjstep : step P ω (run P ω { c with pc := c.pc + 1 } n) =
        { run P ω { c with pc := c.pc + 1 } n with pc := pc+(2+x.size+y.size) } :=
      step_jmp P ω _ hjpc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [run_succ_right, run_one_then, hstep, hjstep]; rfl
    · rw [run_succ_right, run_one_then, hstep, hjstep]; exact v1
    · rw [run_succ_right, run_one_then, hstep, hjstep]; exact c1
    · intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        exact ⟨frame_refl k c, fun _ => hnr0⟩
      · by_cases hjn : j ≤ 1 + n
        · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
          obtain ⟨hf, hnr⟩ := f1 j' (by omega)
          rw [run_one_then, hstep]
          refine ⟨frame_trans (frame_pc c _) hf, fun _ => ?_⟩
          by_cases hjj : j' < n
          · exact hnr hjj
          · have hjn' : j' = n := by omega
            rw [hjn']
            intro i hi
            rw [hjpc] at hi
            cases hi
        · have hj' : j = 1 + n + 1 := by omega
          subst hj'
          rw [run_succ_right, run_one_then, hstep, hjstep]
          exact ⟨frame_trans (frame_trans (frame_pc c _) (f1 n le_rfl).1) (frame_pc _ _),
            fun hlt => absurd hlt (by omega)⟩
  | @stop r x s test =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.loop r x).code pc =
        Instr.bltz r (pc+2) :: Instr.jmp (pc+(3+x.size)) ::
          (x.code (pc+2) ++ [Instr.jmp pc]) := rfl
    rw [hcode] at hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2)) := by
      rw [hpc]; exact rat_head hAt
    have hjmp : P[pc+1]? = some (Instr.jmp (pc+(3+x.size))) := by
      have := rat_head (rat_tail hAt)
      simpa using this
    have hstep : step P ω c = { c with pc := c.pc + 1 } := step_bltz_false P ω c hget test
    have hjpc : P[(step P ω c).pc]? = some (Instr.jmp (pc+(3+x.size))) := by
      rw [hstep]
      show P[c.pc + 1]? = _
      rw [hpc]; exact hjmp
    have hstep2 : step P ω (step P ω c) = { step P ω c with pc := pc+(3+x.size) } :=
      step_jmp P ω _ hjpc
    have hr : run P ω c 2 = step P ω (step P ω c) := rfl
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    have hnr1 : ∀ i, P[(step P ω c).pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hjpc] at hi; cases hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, hstep2]; rfl
    · rw [hr, hstep2, hstep]; rfl
    · rw [hr, hstep2, hstep]
    · intro j hj
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact ⟨frame_refl k c, fun _ => hnr0⟩
      · refine ⟨?_, fun _ => hnr1⟩
        show NativeDyadicScheduler.Frame k c (step P ω c)
        rw [hstep]; exact frame_pc c _
      · refine ⟨?_, fun h => absurd h (by omega)⟩
        rw [hr, hstep2, hstep]
        exact frame_trans (frame_pc c _) (frame_pc _ _)
  | @more r x s u t m n test body rest ihb ihr =>
    intro P ω c pc hAt0 hpc hv
    subst hv
    have hcode : (Block.loop r x).code pc =
        Instr.bltz r (pc+2) :: Instr.jmp (pc+(3+x.size)) ::
          (x.code (pc+2) ++ [Instr.jmp pc]) := rfl
    have hAt : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2) ::
        Instr.jmp (pc+(3+x.size)) :: (x.code (pc+2) ++ [Instr.jmp pc])) := by
      rw [← hcode]; exact hAt0
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2)) := by
      rw [hpc]; exact rat_head hAt
    have h2 := rat_tail (rat_tail hAt)
    have e2 : pc + 1 + 1 = pc + 2 := by omega
    rw [e2] at h2
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P (pc+2) (x.code (pc+2)) := rat_left h2
    have hback : P[pc + 2 + x.size]? = some (Instr.jmp pc) := by
      have := rat_head (rat_right h2)
      simpa [code_length] using this
    have hstep : step P ω c = { c with pc := pc + 2 } := step_bltz_true P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ihb P ω { c with pc := pc + 2 } (pc+2) hAtx rfl rfl
    have hjpc : P[(run P ω { c with pc := pc + 2 } m).pc]? = some (Instr.jmp pc) := by
      rw [p1]; exact hback
    have hjstep : step P ω (run P ω { c with pc := pc + 2 } m) =
        { run P ω { c with pc := pc + 2 } m with pc := pc } := step_jmp P ω _ hjpc
    obtain ⟨p2, v2, c2, f2⟩ := ihr P ω { run P ω { c with pc := pc + 2 } m with pc := pc } pc hAt0
      rfl (by show view (run P ω { c with pc := pc + 2 } m) = u; exact v1)
    have hfr : NativeDyadicScheduler.Frame k c
        { run P ω { c with pc := pc + 2 } m with pc := pc } :=
      frame_trans (frame_trans (frame_pc c _) (f1 m le_rfl).1) (frame_pc _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact p2
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact v2
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact c2.trans c1
    · intro j hj
      rcases Nat.lt_or_ge j (1 + m + 1) with hjA | hjC
      · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · subst hj0
          exact ⟨frame_refl k c, fun _ => hnr0⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
          obtain ⟨hf, hnr⟩ := f1 j' (by omega)
          rw [run_one_then, hstep]
          refine ⟨frame_trans (frame_pc c _) hf, fun _ => ?_⟩
          by_cases hjj : j' < m
          · exact hnr hjj
          · have hjm : j' = m := by omega
            rw [hjm]
            intro i hi
            rw [hjpc] at hi
            cases hi
      · obtain ⟨j', rfl⟩ : ∃ j', j = (1 + m + 1) + j' := ⟨j - (1 + m + 1), by omega⟩
        obtain ⟨hf, hnr⟩ := f2 j' (by omega)
        rw [run_add', run_succ_right, run_one_then, hstep, hjstep]
        exact ⟨frame_trans hfr hf, fun hlt => hnr (by omega)⟩

/-! ## Space and fragments from a derivation -/

theorem step_mem_cases (P : Program) (ω : ℕ → BitVec w) (c : Config w)
    (hnr : ∀ i, P[c.pc]? ≠ some (Instr.read i)) :
    (step P ω c).mem = c.mem ∨ ∃ x v, (step P ω c).mem = Function.update c.mem x v := by
  unfold step
  cases hP : P[c.pc]? with
  | none => exact Or.inl rfl
  | some ins =>
    cases ins with
    | bltz i l => exact Or.inl (by cases he : (c.mem i).msb <;> simp [he])
    | jmp l => exact Or.inl rfl
    | halt => exact Or.inl rfl
    | write i => exact Or.inl rfl
    | read i => exact absurd hP (hnr i)
    | _ => exact Or.inr ⟨_, _, rfl⟩

theorem used_step (P : Program) (ω : ℕ → BitVec w) (c : Config w)
    (hnr : ∀ i, P[c.pc]? ≠ some (Instr.read i)) :
    usedCells (step P ω c) ≤ usedCells c + 1 := by
  show {a | (step P ω c).mem a ≠ 0}.encard ≤ {a | c.mem a ≠ 0}.encard + 1
  rcases step_mem_cases P ω c hnr with h | ⟨x, v, h⟩
  · rw [h]; exact le_self_add
  · rw [h]
    calc {a | Function.update c.mem x v a ≠ 0}.encard
        ≤ (insert x {a | c.mem a ≠ 0}).encard := Set.encard_le_encard (nz_update c.mem x v)
      _ ≤ {a | c.mem a ≠ 0}.encard + 1 := Set.encard_insert_le _ _

theorem used_run_of_nonread (P : Program) (ω : ℕ → BitVec w) (c : Config w) (n : ℕ)
    (hnr : ∀ j < n, ∀ i, P[(run P ω c j).pc]? ≠ some (Instr.read i)) :
    ∀ j ≤ n, usedCells (run P ω c j) ≤ usedCells c + (j : ℕ∞) := by
  intro j
  induction j with
  | zero => intro _; simp [run]
  | succ j ih =>
    intro hj
    rw [run_succ_right]
    have h1 := used_step P ω (run P ω c j) (hnr j (by omega))
    have h2 := ih (by omega)
    calc usedCells (step P ω (run P ω c j)) ≤ usedCells (run P ω c j) + 1 := h1
      _ ≤ (usedCells c + (j : ℕ∞)) + 1 := by gcongr
      _ = usedCells c + ((j + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- From a safe derivation, the machine realises a framed fragment run. -/
theorem sexec_fragment {k : ℕ} {b : Block} {s t : State w} {n : ℕ}
    (h : SExec w k b s n t) (P : Program) (ω : ℕ → BitVec w) (c : Config w) (pc : ℕ)
    (hAt : DynApproxIdx.Main.RangeTree.RAM.At P pc (b.code pc)) (hpc : c.pc = pc)
    (hv : view c = s) (exit budget : ℕ) (hexit : exit = pc + b.size) (hn : n ≤ budget)
    (post : Config w → Prop) (hpost : ∀ z : Config w, view z = t → post z) :
    NativeDyadicScheduler.FragmentRun P ω c exit k budget post := by
  obtain ⟨p, v, _, f⟩ := sexec_run h P ω c pc hAt hpc hv
  refine fragRun_intro P ω c exit k budget n post hn (by rw [p, hexit]) (hpost _ v) ?_ ?_
  · intro j hj hc
    obtain ⟨⟨i, hi⟩, _⟩ := hc
    exact ((f j hj.le).2 hj i) hi
  · intro j hj
    refine ⟨(f j hj).1, used_run_of_nonread P ω c n (fun j' hj' i => ((f j' hj'.le).2 hj') i) j hj⟩

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}

/-! UNVERIFIED.  Generic loop rule for `SExec` and mem-only views of configurations. -/

/-- Loop rule: if `Inv j` decides the loop test (`msb` of `r` iff `j < stop`) and each body
iteration advances `Inv j → Inv (j+1)` within cost `B`, then the loop runs `stop - j`
iterations in at most `d*(B+2)+2` machine steps. -/
theorem sexec_loop {k r : ℕ} {body : Block} (Inv : ℕ → State w → Prop) (B stop : ℕ)
    (hmsb : ∀ j s, Inv j s → j ≤ stop → ((s.mem r).msb = true ↔ j < stop))
    (hbody : ∀ j s, Inv j s → j < stop →
      ∃ t m, SExec w k body s m t ∧ m ≤ B ∧ Inv (j+1) t) :
    ∀ (d j : ℕ) (s : State w), Inv j s → j + d = stop →
      ∃ t n, SExec w k (Block.loop r body) s n t ∧ n ≤ d * (B + 2) + 2 ∧ Inv stop t := by
  intro d
  induction d with
  | zero =>
    intro j s hI hj
    have hj' : j = stop := by omega
    subst hj'
    have hm : (s.mem r).msb = false := by
      have := hmsb j s hI le_rfl
      cases h : (s.mem r).msb
      · rfl
      · have := this.mp h; omega
    exact ⟨s, 2, SExec.stop hm, by omega, hI⟩
  | succ d ih =>
    intro j s hI hj
    have hlt : j < stop := by omega
    have hm : (s.mem r).msb = true := (hmsb j s hI (by omega)).mpr hlt
    obtain ⟨u, m, hb, hmB, hIu⟩ := hbody j s hI hlt
    obtain ⟨t, n, hr, hnB, hIt⟩ := ih (j+1) u hIu (by omega)
    refine ⟨t, 1 + m + 1 + n, SExec.more hm hb hr, ?_, hIt⟩
    have e : (d+1) * (B+2) = d * (B+2) + (B+2) := by ring
    omega

/-- A `State` viewed as a configuration (only `mem` matters for sweep predicates). -/
def cfgOf (s : State w) : Config w := ⟨0, s.mem, s.input, 0, s.output, ∅⟩

theorem cfgOf_mem (s : State w) : (cfgOf s).mem = s.mem := rfl

theorem mem_of_view {z : Config w} {t : State w} (h : view z = t) : z.mem = t.mem := by
  have := congrArg State.mem h
  simpa [view] using this

theorem sweepHeader_congr {z z' : Config w} (h : z.mem = z'.mem) (b : ℕ × ℕ) :
    NativeDyadicScheduler.sweepHeader z b ↔ NativeDyadicScheduler.sweepHeader z' b := by
  simp only [NativeDyadicScheduler.sweepHeader, h]

theorem free_congr {z z' : Config w} (h : z.mem = z'.mem) (b : ℕ × ℕ) :
    NativeDyadicScheduler.free z b ↔ NativeDyadicScheduler.free z' b := by
  simp only [NativeDyadicScheduler.free, h]

theorem sweepState_congr {z z' : Config w} (h : z.mem = z'.mem) (b : ℕ × ℕ) (d : ℕ)
    (L : List (ℕ × ℕ)) :
    NativeDyadicScheduler.sweepState z b d L ↔ NativeDyadicScheduler.sweepState z' b d L := by
  simp only [NativeDyadicScheduler.sweepState, NativeDyadicScheduler.owner,
    NativeDyadicScheduler.word, h]

/-- Halving: if `Nat.pair a b < 2^w` (w ≥ 2), both components are below `2^(w-1)`.
This justifies signed (`bltz`) comparisons of `a` and `b`. -/
theorem pair_half {a b : ℕ} (hw : 2 ≤ w) (h : Nat.pair a b < 2 ^ w) :
    a < 2 ^ (w - 1) ∧ b < 2 ^ (w - 1) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (w - 1) := by positivity
  have sq : ∀ x : ℕ, x * x < 2 * 2 ^ (w - 1) → x < 2 ^ (w - 1) := by
    intro x hx
    by_contra hge
    push_neg at hge
    have : 2 ^ (w - 1) * 2 ^ (w - 1) ≤ x * x := Nat.mul_le_mul hge hge
    have h2 : 2 ≤ 2 ^ (w - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  unfold Nat.pair at h
  split_ifs at h with hab
  · have := sq b (by nlinarith); omega
  · have := sq a (by nlinarith); omega

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}

/-! UNVERIFIED.  Macro blocks and their `SExec` specifications. -/

def pb (ps : List Prim) : Block := primBlock ps

def constB (r n f : ℕ) : Block := pb (constF r f n)

/-- `out := Nat.pair a b` (registers `a b` are read, `t` is scratch, `out ∉ {a,b}`).
Signed test on `a - b` is exact because both are `< 2^(w-1)` (see `pair_half`). -/
def pairP (out a b t : ℕ) : Block :=
  Block.seq (pb [Prim.sub t a b])
    (Block.branch t (pb [Prim.mul out b b, Prim.add out out a])
      (pb [Prim.mul out a a, Prim.add out out a, Prim.add out out b]))

/-- `out := addr K f i = 128 + pair K (pair f i)` with `f` in register `fr`, `i` in `ir`. -/
def cellAddrB (out fr ir t1 t2 : ℕ) : Block :=
  Block.seq (pairP t1 fr ir t2) (Block.seq (pairP out 0 t1 t2) (pb [Prim.add out out 6]))

def seqs : List Block → Block
  | [] => Block.skip
  | b :: bs => Block.seq b (seqs bs)


/-! ### Straight-line prim lists as `SExec` -/

def stP (p : Prim) (s : State w) : State w := ⟨memStep p.instr s.mem, s.input, s.output⟩

def PRun : List Prim → State w → State w
  | [], s => s
  | p :: ps, s => PRun ps (stP p s)

def PSafe (k : ℕ) : List Prim → State w → Prop
  | [], _ => True
  | p :: ps, s => PrimSafe k p s ∧ PSafe k ps (stP p s)

theorem sexec_pb (k : ℕ) : ∀ (ps : List Prim) (s : State w), PSafe k ps s →
    SExec w k (pb ps) s ps.length (PRun ps s) := by
  intro ps
  induction ps with
  | nil => intro s _; exact SExec.skip s
  | cons p ps ih =>
    intro s h
    have e1 : SExec w k (Block.prim p) s 1 (stP p s) :=
      SExec.prim h.1 (eval_eq p (primStr_of_safe k p s h.1) s)
    have e2 := ih (stP p s) h.2
    have := SExec.seq e1 e2
    rw [List.length_cons, Nat.add_comm]
    exact this

theorem primSafe_of_reg (k : ℕ) (p : Prim) (h : PrimReg p) (s : State w) : PrimSafe k p s := by
  cases p <;> first | exact h | exact h.elim

theorem psafe_reg (k : ℕ) : ∀ (ps : List Prim), (∀ p ∈ ps, PrimReg p) → ∀ s : State w, PSafe k ps s := by
  intro ps
  induction ps with
  | nil => intro _ s; trivial
  | cons p ps ih =>
    intro h s
    exact ⟨primSafe_of_reg k p (h p (by simp)) s, ih (fun q hq => h q (by simp [hq])) _⟩

theorem PRun_io : ∀ (ps : List Prim) (s : State w),
    (PRun ps s).input = s.input ∧ (PRun ps s).output = s.output := by
  intro ps
  induction ps with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons p ps ih => intro s; exact ih (stP p s)

/-! ### Signed comparison and `Nat.pair` -/

theorem msb_sub_lt (hw : 1 ≤ w) (x y : BitVec w) (hx : x.toNat < 2 ^ (w - 1))
    (hy : y.toNat < 2 ^ (w - 1)) : (x - y).msb = decide (x.toNat < y.toNat) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hx' := x.isLt
  have hy' := y.isLt
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub]
  apply decide_eq_decide.mpr
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega
  · have e : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega

theorem pairP_sexec {k out a b t : ℕ} (hout : out < 128) (ht : t < 128)
    (hoa : out ≠ a) (hob : out ≠ b) (hta : t ≠ a) (htb : t ≠ b) (hw : 2 ≤ w)
    (s : State w) {x y : ℕ} (ha : (s.mem a).toNat = x) (hb : (s.mem b).toNat = y)
    (hp : Nat.pair x y < 2 ^ w) :
    ∃ (s' : State w) (n : ℕ), SExec w k (pairP out a b t) s n s' ∧ n ≤ 6 ∧
      (s'.mem out).toNat = Nat.pair x y ∧
      (∀ c, c ≠ out → c ≠ t → s'.mem c = s.mem c) ∧ s'.input = s.input ∧ s'.output = s.output := by
  obtain ⟨hxh, hyh⟩ := pair_half hw hp
  have hx : (s.mem a).toNat < 2 ^ (w - 1) := by rw [ha]; exact hxh
  have hy : (s.mem b).toNat < 2 ^ (w - 1) := by rw [hb]; exact hyh
  have e1 : SExec w k (pb [Prim.sub t a b]) s 1 (PRun [Prim.sub t a b] s) :=
    sexec_pb k _ s (psafe_reg k _ (by intro p hp; simp at hp; subst hp; exact ht) s)
  set s1 := PRun [Prim.sub t a b] s with hs1def
  have hs1 : s1.mem = Function.update s.mem t (s.mem a - s.mem b) := rfl
  have hs1io : s1.input = s.input ∧ s1.output = s.output := ⟨rfl, rfl⟩
  have hmsb : (s1.mem t).msb = decide (x < y) := by
    rw [hs1, val_update_self, msb_sub_lt (by omega) _ _ hx hy, ha, hb]
  have s1a : s1.mem a = s.mem a := by rw [hs1]; exact val_update_ne _ _ (Ne.symm hta)
  have s1b : s1.mem b = s.mem b := by rw [hs1]; exact val_update_ne _ _ (Ne.symm htb)
  by_cases hxy : x < y
  · have hpair : Nat.pair x y = y * y + x := pair_k_lt x y hxy
    have e2 : SExec w k (pb [Prim.mul out b b, Prim.add out out a]) s1 2
        (PRun [Prim.mul out b b, Prim.add out out a] s1) :=
      sexec_pb k _ s1 (psafe_reg k _ (by
        intro p hp; simp at hp; rcases hp with rfl | rfl <;> exact hout) s1)
    have hm : (PRun [Prim.mul out b b, Prim.add out out a] s1).mem =
        Function.update (Function.update s1.mem out (s1.mem b * s1.mem b)) out
          (s1.mem b * s1.mem b + s1.mem a) := by
      funext c
      simp [PRun, stP, Prim.instr, memStep, Function.update_apply, Ne.symm hoa, Ne.symm hob]; split_ifs <;> rfl
    have hmm : (s1.mem b * s1.mem b).toNat = y * y := by
      rw [toNat_mul_of_lt _ _ (by rw [s1b, hb]; rw [hpair] at hp; nlinarith), s1b, hb]
    have hsum : (s1.mem b * s1.mem b + s1.mem a).toNat = y * y + x := by
      rw [toNat_add_of_lt _ _ (by rw [hmm, s1a, ha]; rw [hpair] at hp; omega), hmm, s1a, ha]
    refine ⟨_, 1 + (1 + 2), SExec.seq e1 (SExec.yes (by rw [hmsb]; simpa using hxy) e2),
      by omega, ?_, ?_, ?_, ?_⟩
    · rw [hm, val_update_self, hsum, hpair]
    · intro c hc1 hc2
      rw [hm, val_update_ne _ _ hc1, val_update_ne _ _ hc1, hs1]
      exact val_update_ne _ _ hc2
    · exact (PRun_io _ s1).1
    · exact (PRun_io _ s1).2
  · have hyx : y ≤ x := by omega
    have hpair : Nat.pair x y = x * x + x + y := by unfold Nat.pair; rw [if_neg hxy]
    have e2 : SExec w k (pb [Prim.mul out a a, Prim.add out out a, Prim.add out out b]) s1 3
        (PRun [Prim.mul out a a, Prim.add out out a, Prim.add out out b] s1) :=
      sexec_pb k _ s1 (psafe_reg k _ (by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> exact hout) s1)
    have hm : (PRun [Prim.mul out a a, Prim.add out out a, Prim.add out out b] s1).mem =
        Function.update (Function.update (Function.update s1.mem out (s1.mem a * s1.mem a)) out
          (s1.mem a * s1.mem a + s1.mem a)) out
          (s1.mem a * s1.mem a + s1.mem a + s1.mem b) := by
      funext c
      simp [PRun, stP, Prim.instr, memStep, Function.update_apply, Ne.symm hoa, Ne.symm hob]; split_ifs <;> rfl
    have hmm : (s1.mem a * s1.mem a).toNat = x * x := by
      rw [toNat_mul_of_lt _ _ (by rw [s1a, ha]; rw [hpair] at hp; nlinarith), s1a, ha]
    have hma : (s1.mem a * s1.mem a + s1.mem a).toNat = x * x + x := by
      rw [toNat_add_of_lt _ _ (by rw [hmm, s1a, ha]; rw [hpair] at hp; omega), hmm, s1a, ha]
    refine ⟨_, 1 + (1 + 3 + 1), SExec.seq e1 (SExec.no (by rw [hmsb]; simpa using hxy) e2),
      by omega, ?_, ?_, ?_, ?_⟩
    · have hfin : (s1.mem a * s1.mem a + s1.mem a + s1.mem b).toNat = x * x + x + y := by
        rw [toNat_add_of_lt _ _ (by rw [hma, s1b, hb]; rw [hpair] at hp; omega), hma, s1b, hb]
      rw [hm, val_update_self, hfin, hpair]
    · intro c hc1 hc2
      rw [hm, val_update_ne _ _ hc1, val_update_ne _ _ hc1, val_update_ne _ _ hc1, hs1]
      exact val_update_ne _ _ hc2
    · exact (PRun_io _ s1).1
    · exact (PRun_io _ s1).2

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}

/-! UNVERIFIED.  The reclaim fragment, its loop invariant, three explicit smaller
obligations (setup / one iteration / finish) and the checked assembly from them to the
exact statement of `native_dyadic_reclaim_slot_slice`.

Registers (all < 128; cells 0,1 hold the arguments `slot b`, `quota`):
 r0=K=slot b  r1=quota→m  r2=N  r3=j  r4=stop  r5=j-stop (msb iff j<stop)  r6=128
 r13=addr K 0 6  r14=1  r7..r12,r15..r21 scratch. -/

def setupB : Block := seqs [
  constB 6 128 8, pb [Prim.one 14],
  constB 15 36 6, pairP 13 0 15 7, pb [Prim.add 13 13 6],        -- r13 = addr K 0 6
  constB 15 49 6, pairP 9 0 15 7,
  pb [Prim.add 9 9 6, Prim.load 2 9, Prim.load 3 13, Prim.sub 8 2 3], -- N, j=done, R=N-done
  Block.branch 1 (pb [Prim.copy 1 8])
    (Block.seq (pb [Prim.sub 7 1 8]) (Block.branch 7 Block.skip (pb [Prim.copy 1 8]))),
  pb [Prim.add 4 3 1, Prim.sub 5 3 4]]                           -- stop = j+m, r5 = j-stop

def bodyB : Block := seqs [
  pb [Prim.add 7 3 3], constB 15 6 4, cellAddrB 9 15 7 16 17,    -- r9 = addr K 6 (2j)
  pb [Prim.load 11 9, Prim.add 7 7 14], cellAddrB 10 15 7 16 17, -- r10 = addr K 6 (2j+1)
  pb [Prim.load 12 10],                                           -- r11 = f, r12 = i
  cellAddrB 18 11 12 16 17, pb [Prim.sub 19 19 19, Prim.store 18 19],  -- payload cell := 0
  pairP 20 11 12 16, constB 15 7 4, cellAddrB 21 15 20 16 17,    -- addr K 7 (pair f i)
  pb [Prim.store 21 19, Prim.store 9 19, Prim.store 10 19,
      Prim.add 3 3 14, Prim.store 13 3, Prim.sub 5 3 4]]          -- cursor := j+1

def clearOne (c : ℕ) : Block :=
  seqs [constB 15 (c * c) 6, pairP 9 0 15 16, pb [Prim.add 9 9 6, Prim.store 9 19]]

def clearH : Block :=
  Block.seq (pb [Prim.sub 19 19 19]) (seqs ((List.range 8).map clearOne))

/-- `N - stop = 0` test: `z = d / d` is `1` if `d ≠ 0` and `0` otherwise (`udiv x 0 = 0`);
`z - 1` has msb set exactly when `d = 0`. -/
def finishB : Block :=
  Block.seq (pb [Prim.sub 7 2 4, Prim.div 8 7 7, Prim.sub 8 8 14])
    (Block.branch 8 clearH Block.skip)

def fullB : Block := Block.seq setupB (Block.seq (Block.loop 5 bodyB) finishB)

/-! ## Invariant and obligations -/

def RegInv (K N stop j : ℕ) (m : ℕ → BitVec w) : Prop :=
  (m 0).toNat = K ∧ (m 2).toNat = N ∧ (m 3).toNat = j ∧ (m 4).toNat = stop ∧
  (m 5).msb = decide (j < stop) ∧ (m 6).toNat = 128 ∧
  (m 13).toNat = addr K 0 6 ∧ (m 14).toNat = 1

/-- Loop invariant: registers, header (`sweepHeader`) and `sweepState` at cursor `j`
(the body writes the cursor cell each iteration, so the invariant is literally `sweepState`). -/
def LoopInv (b : ℕ × ℕ) (locs : List (ℕ × ℕ)) (stop j : ℕ) (s : State w) : Prop :=
  RegInv (slot b) locs.length stop j s.mem ∧ sweepHeader (cfgOf s) b ∧
  sweepState (cfgOf s) b j locs ∧ j ≤ stop

/-- Ambient hypotheses of the target theorem (arithmetic of addresses). -/
structure Amb (w : ℕ) (b : ℕ × ℕ) (locs : List (ℕ × ℕ)) (aB : ℕ) : Prop where
  hw : w ≥ 8
  hb : b.1 ≠ 0
  hfit : addressFits w (slot b) aB
  hlen : 2 * locs.length + 8 < aB
  hloc : ∀ f i, (f, i) ∈ locs → i < aB ∧ Nat.pair f i < aB

def PostOf (b : ℕ × ℕ) (locs : List (ℕ × ℕ)) (stop : ℕ) (t : State w) : Prop :=
  if stop = locs.length then free (cfgOf t) b
  else sweepHeader (cfgOf t) b ∧ sweepState (cfgOf t) b stop locs

/-- OBLIGATION 1 (open): `setupB` establishes the invariant at `j = done`. -/
def SetupOb (C0 : ℕ) : Prop :=
  ∀ {w : ℕ} (b : ℕ × ℕ) (locs : List (ℕ × ℕ)) (aB done quota stop : ℕ) (s : State w),
    Amb w b locs aB → stop = min (done + quota) locs.length →
    (s.mem 0).toNat = slot b → (s.mem 1).toNat = quota →
    sweepHeader (cfgOf s) b → sweepState (cfgOf s) b done locs →
    ∃ t m, SExec w (slot b) setupB s m t ∧ m ≤ C0 ∧ LoopInv b locs stop done t

/-- OBLIGATION 2 (open): one body iteration (clears payload cell, cells (6,2j),(6,2j+1),
(7,pair f i), advances the cursor) preserves the invariant. -/
def BodyOb (CB : ℕ) : Prop :=
  ∀ {w : ℕ} (b : ℕ × ℕ) (locs : List (ℕ × ℕ)) (aB stop j : ℕ) (s : State w),
    Amb w b locs aB → stop ≤ locs.length → j < stop → LoopInv b locs stop j s →
    ∃ t m, SExec w (slot b) bodyB s m t ∧ m ≤ CB ∧ LoopInv b locs stop (j+1) t

/-- OBLIGATION 3 (open): `finishB` clears header cells (0,0..7) iff `stop = N`. -/
def FinOb (CF : ℕ) : Prop :=
  ∀ {w : ℕ} (b : ℕ × ℕ) (locs : List (ℕ × ℕ)) (aB stop : ℕ) (s : State w),
    Amb w b locs aB → LoopInv b locs stop stop s →
    ∃ t m, SExec w (slot b) finishB s m t ∧ m ≤ CF ∧ PostOf b locs stop t

theorem loopInv_msb (b : ℕ × ℕ) (locs : List (ℕ × ℕ)) (stop : ℕ) :
    ∀ j (s : State w), LoopInv b locs stop j s → j ≤ stop →
      ((s.mem 5).msb = true ↔ j < stop) := by
  intro j s h _
  have := h.1.2.2.2.2.1
  rw [this]; simp

/-- Assembly: the three obligations yield the exact conclusion of the target theorem
(with `frag = fullB`, `C = C0 + CB + CF + 4`). -/
theorem reclaim_of_obligations {C0 CB CF : ℕ}
    (h0 : SetupOb C0) (h1 : BodyOb CB) (h2 : FinOb CF) :
    ∃ (frag : Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n done quota addressBound : ℕ}
        (b : ℕ × ℕ) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → b.2 < DelayedDyadicCover.startRank n b.1 →
      s.pc = pc → DynApproxIdx.Main.RangeTree.RAM.At P pc (frag.code pc) →
      args s [slot b, quota] →
      addressFits w (slot b) addressBound →
      2*locations.length+8 < addressBound →
      (∀ f i, (f,i) ∈ locations → i < addressBound ∧ Nat.pair f i < addressBound) →
      sweepHeader s b → sweepState s b done locations →
      let stop := min (done+quota) locations.length
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (1 + (stop - done))) fun z =>
        if stop = locations.length then free z b
        else sweepHeader z b ∧ sweepState z b stop locations := by
  refine ⟨fullB, C0 + CB + CF + 4, by omega, ?_⟩
  intro w pc n done quota aB b locs P ω s hw hb1 _hrank hpc hAt hargs hfit hlen hloc hhdr hsw stop
  have amb : Amb w b locs aB := ⟨hw, hb1, hfit, hlen, hloc⟩
  have hst : stop = min (done + quota) locs.length := rfl
  have a0 : (s.mem 0).toNat = slot b := hargs 0 (slot b) rfl
  have a1 : (s.mem 1).toNat = quota := hargs 1 quota rfl
  have hc : (cfgOf (view s)).mem = s.mem := rfl
  have hhdr' : sweepHeader (cfgOf (view s)) b := (sweepHeader_congr hc b).mpr hhdr
  have hsw' : sweepState (cfgOf (view s)) b done locs := (sweepState_congr hc b done locs).mpr hsw
  obtain ⟨t0, m0, e0, c0, i0⟩ := h0 b locs aB done quota stop (view s) amb hst a0 a1 hhdr' hsw'
  have hds : done ≤ stop := i0.2.2.2
  obtain ⟨t1, n1, e1, c1, i1⟩ :=
    sexec_loop (k := slot b) (r := 5) (body := bodyB) (LoopInv b locs stop) CB stop
      (loopInv_msb b locs stop)
      (fun j s hI hj => h1 b locs aB stop j s amb (Nat.min_le_right _ _) hj hI) (stop - done) done t0 i0 (by omega)
  obtain ⟨t2, m2, e2, c2, i2⟩ := h2 b locs aB stop t1 amb i1
  have hall : SExec w (slot b) fullB (view s) (m0 + (n1 + m2)) t2 :=
    SExec.seq e0 (SExec.seq e1 e2)
  have hd : (stop - done) * (CB + 2) ≤ (C0 + CB + CF + 4) * (stop - done) := by
    rw [Nat.mul_comm (stop - done)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmul : (C0 + CB + CF + 4) * (1 + (stop - done)) =
      (C0 + CB + CF + 4) + (C0 + CB + CF + 4) * (stop - done) := by ring
  refine sexec_fragment hall P ω s pc hAt hpc rfl (pc + fullB.size) _ rfl (by omega) _ ?_
  intro z hz
  have hzm : z.mem = (cfgOf t2).mem := mem_of_view hz
  unfold PostOf at i2
  by_cases hse : stop = locs.length
  · rw [if_pos hse] at i2 ⊢
    exact (free_congr hzm b).mpr i2
  · rw [if_neg hse] at i2 ⊢
    exact ⟨(sweepHeader_congr hzm b).mpr i2.1, (sweepState_congr hzm b stop locs).mpr i2.2⟩

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}

theorem pRun_mem (ps : List Prim) (s : State w) :
    (PRun ps s).mem = memRun (ps.map Prim.instr) s.mem := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (stP p s)

theorem constB_spec {k r n f : ℕ} (hr : r + 1 < 128) (hw : 1 < 2 ^ w)
    (hf : n < 2 ^ f) (hn : n < 2 ^ w) (s : State w) :
    ∃ t : State w, SExec w k (constB r n f) s (constF r f n).length t ∧
      (t.mem r).toNat = n ∧ (∀ a, a ≠ r → a ≠ r + 1 → t.mem a = s.mem a) ∧
      t.input = s.input ∧ t.output = s.output := by
  refine ⟨_, sexec_pb k _ s (psafe_reg k _ (constF_reg r hr f n) s),?_,?_,PRun_io _ s⟩
  · rw [pRun_mem]; exact (constF_spec r hw f n s.mem hf hn).1
  · rw [pRun_mem]; exact (constF_spec r hw f n s.mem hf hn).2

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib
open DynBrooks NativeDyadicScheduler
variable {w : ℕ}

/-- Once every logged payload is reclaimed, zeroing the eight header words
suffices to release the entire slot. -/
theorem release_swept {s t : Config w} {b : ℕ × ℕ} {locs : List (ℕ × ℕ)}
    (sw : sweepState s b locs.length locs) (head : sweepHeader s b)
    (zero : ∀ j < 8, t.mem (addr (slot b) 0 j) = 0)
    (frame : ∀ f i, f ≠ 0 ∨ 8 ≤ i → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) :
    free t b := by
  obtain ⟨_,_,_,_,_,entries,cover,tailBound,marks⟩ := sw
  have cleared (j f i : ℕ) (hj : locs[j]? = some (f,i)) := by
    have lt : j < locs.length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at hj
      contradiction
    have c := (entries j f i hj).2.2
    rw [if_pos lt] at c
    exact c
  intro f hf i
  by_cases h0 : f = 0
  · subst f
    by_cases hi : i < 8
    · exact zero i hi
    rw [frame 0 i (Or.inr (by omega))]
    exact head i (by omega)
  rw [frame f i (Or.inl h0)]
  by_cases h5 : f ≤ 5
  · by_contra ne
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (cover f i (by omega) h5 ne)
    exact ne (cleared j f i hj).1
  by_cases h6 : f = 6
  · subst f
    by_cases big : 2*locs.length ≤ i
    · exact tailBound i big
    have hj : i/2 < locs.length := by omega
    obtain ⟨a,c,eq⟩ : ∃ a c, locs[i/2]? = some (a,c) := by
      rw [List.getElem?_eq_getElem hj]
      exact ⟨_,_,rfl⟩
    have h := (cleared _ _ _ eq).2
    rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with e | e
    · rw [e]; exact h.1
    · rw [e]; exact h.2.1
  have : f = 7 := by omega
  subst f
  by_contra ne
  obtain ⟨a,c,mem,rfl⟩ := marks i ne
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  exact ne (cleared j a c hj).2.2.2
end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib
open DynBrooks MachineLemmas NativeDyadicScheduler
open DynApproxIdx.Main.RangeTree.RAM (Prim State)
variable {w K : ℕ}

theorem constF_budget (r f n : ℕ) : (constF r f n).length ≤ 3*f+1 := by
  induction f generalizing n with
  | zero => simp [constF]
  | succ f ih =>
    rw [constF]
    specialize ih (n / 2)
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

def Ready (K : ℕ) (s : State w) := (s.mem 0).toNat = K ∧ (s.mem 6).toNat = 128 ∧ s.mem 19 = 0

theorem clearOne_spec {c : ℕ} (hw : w ≥ 8) (hc : c < 8) (fit : addr K 0 c < 2^w)
    (s : State w) (hs : Ready K s) :
    ∃ t n, SExec w K (clearOne c) s n t ∧ n ≤ 27 ∧ Ready K t ∧
      ∀ f i, t.mem (addr K f i) = if f = 0 ∧ i = c then 0 else s.mem (addr K f i) := by
  have hw' : 256 ≤ 2 ^ w := Nat.pow_le_pow_right (show 2 > 0 by decide) hw
  have hc' : c*c < 2^6 := by norm_num; nlinarith
  have pc : Nat.pair 0 c = c*c := by
    by_cases hc0 : c = 0
    · simp [Nat.pair,hc0]
    simp [Nat.pair,show 0 < c by omega]
  unfold addr at fit
  rw [pc] at fit
  obtain ⟨u,eu,hu,fu,_⟩ := constB_spec (k := K) (r := 15) (by decide) (by omega) hc' (by omega) s
  obtain ⟨v,n,ev,hn,hv,fv,_⟩ := pairP_sexec (k := K) (out := 9) (t := 16) (a := 0) (b := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) u
    (show (u.mem 0).toNat = K by rw [fu 0 (by decide) (by decide), hs.1]) hu (by omega)
  have keep (a : ℕ) (p : a ≠ 9) (q : a ≠ 15) (r : a ≠ 16) : v.mem a = s.mem a := by
    rw [fv a p r, fu a q r]
  have h6 := keep 6 (by decide) (by decide) (by decide)
  have ha : (v.mem 9 + v.mem 6).toNat = addr K 0 c := by
    rw [toNat_add_of_lt _ _ (by rw [hv,h6,hs.2.1]; omega),hv,h6,hs.2.1,addr,pc,Nat.add_comm]
  let z := stP (Prim.add 9 9 6) v
  have hz : (z.mem 9).toNat = addr K 0 c := by
    change ((Function.update v.mem 9 (v.mem 9 + v.mem 6)) 9).toNat = _
    rw [val_update_self,ha]
  have fz (a : ℕ) (p : a ≠ 9) (q : a ≠ 15) (r : a ≠ 16) : z.mem a = s.mem a := by
    exact (val_update_ne _ (v.mem 9 + v.mem 6) p).trans (keep a p q r)
  have e := sexec_pb K [Prim.add 9 9 6, Prim.store 9 19] v
    ⟨by simp [PrimSafe],Or.inr ⟨0,by decide,c,hz⟩, trivial⟩
  refine ⟨_,_,SExec.seq eu (SExec.seq ev (SExec.seq e (SExec.skip _))),?_,?_,?_⟩
  · have := constF_budget 15 6 (c*c)
    simp only [List.length_cons,List.length_nil]; omega
  · change Ready K (stP (Prim.store 9 19) z)
    have hge := addr_ge K 0 c
    unfold Ready
    simp only [stP, Prim.instr, memStep, hz, Function.update_apply]
    simp [show 0 ≠ addr K 0 c by omega, show 6 ≠ addr K 0 c by omega, show 19 ≠ addr K 0 c by omega,
      fz 0 (by decide) (by decide) (by decide),fz 6 (by decide) (by decide) (by decide),
      fz 19 (by decide) (by decide) (by decide),hs.1,hs.2.1,hs.2.2]
  · intro f i
    change (Function.update z.mem (z.mem 9).toNat (z.mem 19)) (addr K f i) = _
    have hge := addr_ge K f i
    rw [hz,Function.update_apply,fz 19 (by decide) (by decide) (by decide),hs.2.2,
        fz (addr K f i) (by omega) (by omega) (by omega)]
    split_ifs with eq eq' eq'
    · rfl
    · exact False.elim (eq' (addr_inj eq))
    · exact False.elim (eq (by rw [eq'.1, eq'.2]))
    · rfl
end DynApproxIdx.Main.SchedLib
namespace DynApproxIdx.Main.SchedLib
open DynBrooks MachineLemmas NativeDyadicScheduler
open DynApproxIdx.Main.RangeTree.RAM (Prim State)
variable {w K : ℕ}

theorem clear_many (hw : w ≥ 8) (fit : ∀ c < 8, addr K 0 c < 2^w)
    (cs : List ℕ) (hc : ∀ c ∈ cs, c < 8) (s : State w) (hs : Ready K s) :
    ∃ t n, SExec w K (seqs (cs.map clearOne)) s n t ∧ n ≤ cs.length * 27 ∧ Ready K t ∧
      ∀ f i, t.mem (addr K f i) = if f = 0 ∧ i ∈ cs then 0 else s.mem (addr K f i) := by
  induction cs generalizing s with
  | nil => exact ⟨s,0,SExec.skip s,by simp,hs,by simp⟩
  | cons c cs ih =>
    have lt := hc c (by simp)
    obtain ⟨u,n,eu,hn,hu,fu⟩ := clearOne_spec hw lt (fit c lt) s hs
    obtain ⟨v,m,ev,hm,hv,fv⟩ := ih (by intro i hi; exact hc i (by simp [hi])) u hu
    refine ⟨v,_,SExec.seq eu ev,by rw [List.length_cons]; omega,hv,?_⟩
    intro f i
    simp only [fv,fu,List.mem_cons]
    split_ifs <;> first | rfl | tauto

theorem same_slot {s t : State w} {b : ℕ × ℕ} {j : ℕ} {locs : List (ℕ × ℕ)}
    (frame : ∀ f i, t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i))
    (head : sweepHeader (cfgOf s) b) (sw : sweepState (cfgOf s) b j locs) :
    sweepHeader (cfgOf t) b ∧ sweepState (cfgOf t) b j locs := by
  simp only [sweepHeader,sweepState,owner,word,cfgOf,frame] at *
  exact ⟨head,sw⟩
end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib
open DynBrooks MachineLemmas NativeDyadicScheduler
open DynApproxIdx.Main.RangeTree.RAM (Prim State)
variable {w : ℕ}

theorem finish_test (hw : w ≥ 8) (x y one : BitVec w)
    (hy : y.toNat ≤ x.toNat) (ho : one.toNat = 1) :
    (BitVec.udiv (x-y) (x-y) - one).msb = decide (y.toNat = x.toNat) := by
  have big : 128 ≤ 2^(w-1) := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 7 ≤ w-1 by omega)
  have h : (BitVec.udiv (x-y) (x-y)).toNat = if y.toNat = x.toNat then 0 else 1 := by
    rw [toNat_udiv, toNat_sub_of_le x y hy]
    split
    · rename_i eq; simp [eq]
    · exact Nat.div_self (by omega)
  rw [msb_sub_lt (by omega) _ _ (by rw [h]; split <;> omega) (by omega),h,ho]
  split <;> simp_all

theorem fin_verified : FinOb 221 := by
  intro w b locs aB stop s amb inv
  obtain ⟨⟨h0,h2,_,h4,_,h6,_,h14⟩,head,sw,_⟩ := inv
  have hle := sw.2.2.2.1
  have e := sexec_pb (slot b) [Prim.sub 7 2 4,Prim.div 8 7 7,Prim.sub 8 8 14] s
    ⟨by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],trivial⟩
  let u := PRun [Prim.sub 7 2 4,Prim.div 8 7 7,Prim.sub 8 8 14] s
  have test : (u.mem 8).msb = decide (stop = locs.length) := by
    simp only [u, PRun, stP, Prim.instr, memStep,Function.update_apply]
    simp only [if_true, if_neg (show (14 : ℕ) ≠ 8 by decide), if_neg (show (14 : ℕ) ≠ 7 by decide)]
    rw [finish_test amb.hw (s.mem 2) (s.mem 4) _ (by omega) h14,h2,h4]
  have fu (i : ℕ) (a : i ≠ 7) (d : i ≠ 8) : u.mem i = s.mem i := by
    simp [u,PRun,stP,Prim.instr,memStep,Function.update_apply,a,d]
  have frame (f i : ℕ) : u.mem (addr (slot b) f i) = s.mem (addr (slot b) f i) := by
    have := addr_ge (slot b) f i
    exact fu _ (by omega) (by omega)
  by_cases done : stop = locs.length
  · have ez := sexec_pb (slot b) [Prim.sub 19 19 19] u ⟨by simp [PrimSafe],trivial⟩
    let z := PRun [Prim.sub 19 19 19] u
    have ready : Ready (slot b) z := by
      simp [Ready,z,PRun,stP,Prim.instr,memStep,Function.update_apply,
        fu 0 (by decide) (by decide),fu 6 (by decide) (by decide),h0,h6]
    obtain ⟨t,n,et,hn,_,ft⟩ := clear_many amb.hw
      (fun c hc => amb.hfit 0 (by decide) c (by have := amb.hlen; omega))
      (List.range 8) (by simp) z ready
    refine ⟨t,_,SExec.seq e (SExec.yes (show (u.mem 8).msb = true by simp [test,done]) (SExec.seq ez et)),?_,?_⟩
    · rw [List.length_range] at hn
      simp only [List.length_cons,List.length_nil]; omega
    rw [PostOf,if_pos done]
    rw [done] at sw
    apply release_swept sw head
    · intro j hj
      change t.mem _ = _
      rw [ft];simp [hj]
    · intro f i hi
      change t.mem _ = s.mem _
      rw [ft,if_neg (by simp; omega)]
      have := addr_ge (slot b) f i
      simp [z,PRun,stP,Prim.instr,memStep,Function.update_apply,show addr (slot b) f i ≠ 19 by omega,frame]
  · refine ⟨u,_,SExec.seq e (SExec.no (show (u.mem 8).msb = false by simp [test,done]) (SExec.skip u)),by decide,?_⟩
    rw [PostOf,if_neg done]
    exact same_slot frame head sw

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}
set_option maxHeartbeats 1600000
theorem setupClamp {k : ℕ} (s : State w) (hw : 8 ≤ w)
    (h : (s.mem 8).toNat < 2^(w-1)) :
    ∃ t n, SExec w k (Block.branch 1 (pb [Prim.copy 1 8])
      (Block.seq (pb [Prim.sub 7 1 8]) (Block.branch 7 Block.skip (pb [Prim.copy 1 8])))) s n t ∧
      n ≤ 6 ∧ (t.mem 1).toNat = min (s.mem 1).toNat (s.mem 8).toNat ∧
      ∀ i, i ≠ 1 → i ≠ 7 → t.mem i = s.mem i := by
  have cp (u : State w) : SExec w k (pb [Prim.copy 1 8]) u 1 (PRun [Prim.copy 1 8] u) :=
    sexec_pb k _ u (psafe_reg k _ (by intro p hp; simp at hp; subst hp; simp [PrimReg]) u)
  have copy (u : State w) : (PRun [Prim.copy 1 8] u).mem = Function.update u.mem 1 (u.mem 8) := by
    change Function.update u.mem 1 (u.mem 8 ||| u.mem 8) = _
    simp
  have twice : 2^w = 2 * 2^(w-1) := by rw [← pow_succ']; congr 1; omega
  cases e : (s.mem 1).msb with
  | true =>
    refine ⟨_,_,.yes e (cp s),by decide,?_,?_⟩
    · rw [BitVec.msb_eq_decide,decide_eq_true_eq] at e
      rw [copy,val_update_self,min_eq_right (by omega)]
    · intro i hi _; rw [copy, val_update_ne _ _ hi]
  | false =>
    have l : (s.mem 1).toNat < 2^(w-1) := by
      have g := e
      rw [BitVec.msb_eq_decide,decide_eq_false_iff_not] at g
      omega
    set u := PRun [Prim.sub 7 1 8] s
    have ex : SExec w k (pb [Prim.sub 7 1 8]) s 1 u :=
      sexec_pb k _ s (psafe_reg k _ (by intro p hp; simp at hp; subst hp; simp [PrimReg]) s)
    have um : u.mem = Function.update s.mem 7 (s.mem 1 - s.mem 8) := rfl
    have q : (u.mem 7).msb = decide ((s.mem 1).toNat < (s.mem 8).toNat) := by
      rw [um,val_update_self,msb_sub_lt (by omega) _ _ l h]
    by_cases hq : (s.mem 1).toNat < (s.mem 8).toNat
    · refine ⟨_,_,.no e (.seq ex (.yes (by simpa [hq] using q) (.skip u))),by decide,?_,?_⟩
      · rw [um,val_update_ne _ _ (by decide),min_eq_left hq.le]
      · intro i _ hi; rw [um,val_update_ne _ _ hi]
    · refine ⟨_,_,.no e (.seq ex (.no (by simpa [hq] using q) (cp u))),by decide,?_,?_⟩
      · rw [copy,val_update_self,um,val_update_ne _ _ (by decide),min_eq_right (le_of_not_gt hq)]
      · intro i hi hj; rw [copy,val_update_ne _ _ hi,um,val_update_ne _ _ hj]

theorem setup_verified : SetupOb 120 := by
  intro w b locs aB done quota stop s0 amb hstop hk hq head sw
  have hw := amb.hw
  have big : 256 ≤ 2^w := Nat.pow_le_pow_right (show 2 > 0 by decide) hw
  have twice : 2^w = 2 * 2^(w-1) := by rw [← pow_succ']; congr 1; omega
  have len := amb.hlen
  have half : locs.length < 2^(w-1) := by
    have h := amb.hfit 0 (by decide) (2*locs.length) (by omega)
    have g := (Nat.right_le_pair 0 (2*locs.length)).trans (Nat.right_le_pair (slot b) _)
    unfold addr at h
    omega
  have fit6 := amb.hfit 0 (by decide) 6 (by omega)
  have fit7 := amb.hfit 0 (by decide) 7 (by omega)
  have hd : (s0.mem (addr (slot b) 0 6)).toNat = done := sw.2.1
  have hn : (s0.mem (addr (slot b) 0 7)).toNat = locs.length := sw.2.2.1
  have hdn := sw.2.2.2.1
  have hj : done ≤ stop := by omega
  have hl : stop ≤ locs.length := by omega
  have hs : done + min quota (locs.length-done) = stop := by omega
  obtain ⟨s1,e1,a1,f1,_⟩ := constB_spec (k:=slot b) (r:=6) (n:=128) (f:=8)
    (by decide) (by omega) (by decide) (by omega) s0
  set s2 := PRun [Prim.one 14] s1
  have e2 : SExec w (slot b) (pb [Prim.one 14]) s1 1 s2 :=
    sexec_pb _ _ _ (psafe_reg _ _ (by intro p hp; simp at hp; rcases hp with rfl <;> simp [PrimReg]) _)
  have f2 (i : ℕ) (h14 : i ≠ 14) : s2.mem i = s1.mem i := by
    simp [s2, PRun, stP, Prim.instr, memStep, Function.update, h14]
  have a2 : (s2.mem 14).toNat = 1 := by change (Function.update s1.mem 14 1 14).toNat = _; rw [val_update_self, MachineLemmas.toNat_one (by omega)]
  obtain ⟨s3,e3,a3,f3,_⟩ := constB_spec (k:=slot b) (r:=15) (n:=36) (f:=6)
    (by decide) (by omega) (by decide) (by omega) s2
  have k4 : (s3.mem 0).toNat = slot b := by rw [f3 0 (by decide) (by decide), f2 0 (by decide), f1 0 (by decide) (by decide),hk]
  have p4 : 128 + Nat.pair (slot b) 36 < 2^w := by
    have g := fit6
    unfold addr at g
    rw [show Nat.pair 0 6 = 36 by decide] at g
    exact g
  obtain ⟨s4,m4,e4,c4,a4,f4,_⟩ := pairP_sexec (k:=slot b) (out:=13) (a:=0) (b:=15) (t:=7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    s3 k4 a3 (by omega)
  have b4 : (s4.mem 13 + s4.mem 6).toNat = addr (slot b) 0 6 := by
    have u : (s4.mem 6).toNat = 128 := by rw [f4 6 (by decide) (by decide), f3 6 (by decide) (by decide), f2 6 (by decide),a1]
    rw [toNat_add_of_lt _ _ (by rw [a4,u]; omega),a4,u,addr,show Nat.pair 0 6 = 36 by decide,Nat.add_comm]
  set s5 := PRun [Prim.add 13 13 6] s4
  have e5 : SExec w (slot b) (pb [Prim.add 13 13 6]) s4 1 s5 :=
    sexec_pb _ _ _ (psafe_reg _ _ (by intro p hp; simp at hp; rcases hp with rfl <;> simp [PrimReg]) _)
  have f5 (i : ℕ) (h13 : i ≠ 13) : s5.mem i = s4.mem i := by
    simp [s5, PRun, stP, Prim.instr, memStep, Function.update, h13]
  have a5 : (s5.mem 13).toNat = addr (slot b) 0 6 := by simpa [s5,PRun,stP,Prim.instr,memStep] using b4
  obtain ⟨s6,e6,a6,f6,_⟩ := constB_spec (k:=slot b) (r:=15) (n:=49) (f:=6)
    (by decide) (by omega) (by decide) (by omega) s5
  have k7 : (s6.mem 0).toNat = slot b := by rw [f6 0 (by decide) (by decide), f5 0 (by decide), f4 0 (by decide) (by decide), f3 0 (by decide) (by decide), f2 0 (by decide), f1 0 (by decide) (by decide),hk]
  have p7 : 128 + Nat.pair (slot b) 49 < 2^w := by
    have g := fit7
    unfold addr at g
    rw [show Nat.pair 0 7 = 49 by decide] at g
    exact g
  obtain ⟨s7,m7,e7,c7,a7,f7,_⟩ := pairP_sexec (k:=slot b) (out:=9) (a:=0) (b:=15) (t:=7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    s6 k7 a6 (by omega)
  have b7 : (s7.mem 9 + s7.mem 6).toNat = addr (slot b) 0 7 := by
    have u : (s7.mem 6).toNat = 128 := by rw [f7 6 (by decide) (by decide), f6 6 (by decide) (by decide), f5 6 (by decide), f4 6 (by decide) (by decide), f3 6 (by decide) (by decide), f2 6 (by decide),a1]
    rw [toNat_add_of_lt _ _ (by rw [a7,u]; omega),a7,u,addr,show Nat.pair 0 7 = 49 by decide,Nat.add_comm]
  have hi7 (v : ℕ) : s7.mem (addr (slot b) 0 v) = s0.mem (addr (slot b) 0 v) := by
    have lb := addr_ge (slot b) 0 v
    rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega), f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega), f1 _ (by omega) (by omega)]
  set s8 := PRun [Prim.add 9 9 6, Prim.load 2 9, Prim.load 3 13, Prim.sub 8 2 3] s7
  have e8 : SExec w (slot b) (pb [Prim.add 9 9 6, Prim.load 2 9, Prim.load 3 13, Prim.sub 8 2 3]) s7 4 s8 :=
    sexec_pb _ _ _ (psafe_reg _ _ (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [PrimReg]) _)
  have f8 (i : ℕ) (h9 : i ≠ 9) (h2 : i ≠ 2) (h3 : i ≠ 3) (h8 : i ≠ 8) : s8.mem i = s7.mem i := by
    simp [s8, PRun, stP, Prim.instr, memStep, Function.update, h9, h2, h3, h8]
  have a7' : (s7.mem 13).toNat = addr (slot b) 0 6 := by rw [f7 13 (by decide) (by decide), f6 13 (by decide) (by decide),a5]
  have a8n : (s8.mem 2).toNat = locs.length := by
    have hu : addr (slot b) 0 7 ≠ 9 := by have := addr_ge (slot b) 0 7; omega
    simp [s8,PRun,stP,Prim.instr,memStep,b7,hu,hi7,hn]
  have a8d : (s8.mem 3).toNat = done := by
    have h : addr (slot b) 0 6 ≠ 9 := by have := addr_ge (slot b) 0 6; omega
    have g : addr (slot b) 0 6 ≠ 2 := by have := addr_ge (slot b) 0 6; omega
    simp [s8,PRun,stP,Prim.instr,memStep,a7',h,g,hi7,hd]
  have a8 : (s8.mem 8).toNat = locs.length - done := by
    have u : s8.mem 8 = s8.mem 2 - s8.mem 3 := by simp [s8,PRun,stP,Prim.instr,memStep]
    rw [u,toNat_sub_of_le _ _ (by omega),a8n,a8d]
  obtain ⟨s9,m9,e9,c9,a9,f9⟩ := setupClamp (k:=slot b) s8 hw (by omega)
  rw [f8 1 (by decide) (by decide) (by decide) (by decide), f7 1 (by decide) (by decide), f6 1 (by decide) (by decide), f5 1 (by decide), f4 1 (by decide) (by decide), f3 1 (by decide) (by decide), f2 1 (by decide), f1 1 (by decide) (by decide),hq,a8] at a9
  set s10 := PRun [Prim.add 4 3 1, Prim.sub 5 3 4] s9
  have e10 : SExec w (slot b) (pb [Prim.add 4 3 1, Prim.sub 5 3 4]) s9 2 s10 :=
    sexec_pb _ _ _ (psafe_reg _ _ (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [PrimReg]) _)
  have f10 (i : ℕ) (h4 : i ≠ 4) (h5 : i ≠ 5) : s10.mem i = s9.mem i := by
    simp [s10, PRun, stP, Prim.instr, memStep, Function.update, h4, h5]
  have dj : (s9.mem 3).toNat = done := by rw [f9 3 (by decide) (by decide),a8d]
  have a10 : (s10.mem 4).toNat = stop := by
    have u : s10.mem 4 = s9.mem 3 + s9.mem 1 := by simp [s10,PRun,stP,Prim.instr,memStep]
    rw [u,toNat_add_of_lt _ _ (by omega),dj,a9,hs]
  have d10 : (s10.mem 3).toNat = done := by rw [f10 3 (by decide) (by decide),dj]
  have t10 : (s10.mem 5).msb = decide (done < stop) := by
    have u : s10.mem 5 = s10.mem 3 - s10.mem 4 := by simp [s10,PRun,stP,Prim.instr,memStep]
    rw [u,msb_sub_lt (by omega) _ _ (by omega) (by omega),d10,a10]
  have ff (f i : ℕ) : s10.mem (addr (slot b) f i) = s0.mem (addr (slot b) f i) := by
    have lb := addr_ge (slot b) f i
    rw [f10 _ (by omega) (by omega), f9 _ (by omega) (by omega), f8 _ (by omega) (by omega) (by omega) (by omega), f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega), f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega), f1 _ (by omega) (by omega)]
  have kept : sweepHeader (cfgOf s10) b ∧ sweepState (cfgOf s10) b done locs := by
    simp only [sweepHeader,sweepState,owner,word,cfgOf,ff] at *
    exact ⟨head,sw⟩
  refine ⟨s10,_,.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 (.seq e9 (.seq e10 (.skip s10)))))))))),?_,?_,kept.1,kept.2,hj⟩
  · have l1 : (constF 6 8 128).length ≤ 26 := by decide
    have l2 : (constF 15 6 36).length ≤ 20 := by decide
    have l3 : (constF 15 6 49).length ≤ 20 := by decide
    omega
  · refine ⟨?_,?_,d10,a10,t10,?_,?_,?_⟩
    · rw [f10 0 (by decide) (by decide), f9 0 (by decide) (by decide), f8 0 (by decide) (by decide) (by decide) (by decide), f7 0 (by decide) (by decide), f6 0 (by decide) (by decide), f5 0 (by decide), f4 0 (by decide) (by decide), f3 0 (by decide) (by decide), f2 0 (by decide), f1 0 (by decide) (by decide),hk]
    · rw [f10 2 (by decide) (by decide), f9 2 (by decide) (by decide),a8n]
    · rw [f10 6 (by decide) (by decide), f9 6 (by decide) (by decide), f8 6 (by decide) (by decide) (by decide) (by decide), f7 6 (by decide) (by decide), f6 6 (by decide) (by decide), f5 6 (by decide), f4 6 (by decide) (by decide), f3 6 (by decide) (by decide), f2 6 (by decide),a1]
    · rw [f10 13 (by decide) (by decide), f9 13 (by decide) (by decide), f8 13 (by decide) (by decide) (by decide) (by decide), f7 13 (by decide) (by decide), f6 13 (by decide) (by decide),a5]
    · rw [f10 14 (by decide) (by decide), f9 14 (by decide) (by decide), f8 14 (by decide) (by decide) (by decide) (by decide), f7 14 (by decide) (by decide), f6 14 (by decide) (by decide), f5 14 (by decide), f4 14 (by decide) (by decide), f3 14 (by decide) (by decide),a2]
end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}

theorem cellAddrB_spec {K out fr ir f i : ℕ} (hout : out < 128)
    (ho0 : out ≠ 0) (ho6 : out ≠ 6) (ho16 : out ≠ 16)
    (hf : fr < 16) (hi : ir ≠ 16 ∧ ir ≠ 17) (hw : 2 ≤ w)
    (s : State w) (hK : (s.mem 0).toNat = K) (h6 : (s.mem 6).toNat = 128)
    (hfr : (s.mem fr).toNat = f) (hir : (s.mem ir).toNat = i)
    (hfit : addr K f i < 2^w) :
    ∃ t m, SExec w K (cellAddrB out fr ir 16 17) s m t ∧ m ≤ 13 ∧
      (t.mem out).toNat = addr K f i ∧
      (∀ a, a ≠ out → a ≠ 16 → a ≠ 17 → t.mem a = s.mem a) ∧
      t.input = s.input ∧ t.output = s.output := by
  change 128 + Nat.pair K (Nat.pair f i) < 2^w at hfit
  have hp : Nat.pair K (Nat.pair f i) < 2^w := by omega
  have hi' := (pair_half hw hp).2.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1))
  obtain ⟨a,m,ea,ma,av,af,ai,ao⟩ := pairP_sexec (k:=K) (out:=16) (t:=17)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) hw s hfr hir hi'
  have ak : (a.mem 0).toNat = K := by rw [af 0 (by decide) (by decide),hK]
  obtain ⟨b,n,eb,mb,bv,bf,bi,bo⟩ := pairP_sexec (k:=K) (t:=17)
    hout (by decide) ho0 ho16 (by decide) (by decide) hw a ak av hp
  have b6 : (b.mem 6).toNat = 128 := by
    rw [bf 6 ho6.symm (by decide),af 6 (by decide) (by decide),h6]
  have ec := sexec_pb K [Prim.add out out 6] b
    (psafe_reg K _ (by intro p h; simp at h; subst p; exact hout) b)
  refine ⟨_,_,SExec.seq ea (SExec.seq eb ec),by simp;omega,?_,?_,bi.trans ai,bo.trans ao⟩
  · change (Function.update b.mem out (b.mem out + b.mem 6) out).toNat = 128 + Nat.pair K (Nat.pair f i)
    rw [val_update_self,toNat_add_of_lt _ _ (by rw [bv,b6];omega),bv,b6,Nat.add_comm]
  · intro c co ct cu
    change Function.update b.mem out (b.mem out + b.mem 6) c = s.mem c
    rw [val_update_ne _ _ co,bf c co cu,af c ct cu]

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}

structure Cleared (s t : Config w) (K j f i : ℕ) : Prop where
  cursor : word t K 0 6 = j+1
  hdr : ∀ a, a ≠ 6 → t.mem (addr K 0 a) = s.mem (addr K 0 a)
  data : ∀ g a, 1 ≤ g → g ≤ 5 → t.mem (addr K g a) =
    if (g,a) = (f,i) then 0 else s.mem (addr K g a)
  log : ∀ a, t.mem (addr K 6 a) =
    if a = 2*j ∨ a = 2*j+1 then 0 else s.mem (addr K 6 a)
  inv : ∀ a, t.mem (addr K 7 a) =
    if a = Nat.pair f i then 0 else s.mem (addr K 7 a)

theorem cleared_sweep {s t : Config w} {b : ℕ × ℕ} {locs : List (ℕ × ℕ)} {j f i : ℕ}
    (hs : sweepState s b j locs) (hh : sweepHeader s b)
    (hj : locs[j]? = some (f,i)) (h : Cleared s t (slot b) j f i) :
    sweepHeader t b ∧ sweepState t b (j+1) locs := by
  obtain ⟨own,_,len,_,nd,info,phys,tail,idx⟩ := hs
  obtain ⟨jl,jg⟩ := List.getElem?_eq_some_iff.mp hj
  refine ⟨fun a ha => (h.hdr a (by omega)).trans (hh a ha),?_,h.cursor,?_,by omega,nd,?_,?_,?_,?_⟩
  · unfold owner word at own ⊢
    rw [h.hdr 0 (by decide)];exact own
  · unfold word
    rw [h.hdr 7 (by decide)];exact len
  · intro q g a hq
    obtain ⟨lo,hi,old⟩ := info q g a hq
    refine ⟨lo,hi,?_⟩
    by_cases eq : q = j
    · subst q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans hj))
      simp [h.data _ _ lo hi,h.log,h.inv]
    obtain ⟨ql,qg⟩ := List.getElem?_eq_some_iff.mp hq
    have diff : (g,a) ≠ (f,i) := fun e =>
      eq ((List.Nodup.getElem_inj_iff nd).mp (qg.trans (e.trans jg.symm)))
    have pd : Nat.pair g a ≠ Nat.pair f i := by
      intro e;obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp e;exact diff rfl
    have eq1 : ¬(2*q = 2*j ∨ 2*q = 2*j+1) := by omega
    have eq2 : ¬(2*q+1 = 2*j ∨ 2*q+1 = 2*j+1) := by omega
    by_cases small : q < j
    · rw [if_pos small] at old
      rw [if_pos (by omega : q < j+1),h.data _ _ lo hi,h.log,h.log,h.inv,if_neg diff,if_neg pd,if_neg eq1,if_neg eq2];exact old
    · rw [if_neg small] at old
      rw [if_neg (by omega : ¬q < j+1)]
      unfold word at old ⊢
      rw [h.log,h.log,h.inv,if_neg pd,if_neg eq1,if_neg eq2];exact old
  · intro g a lo hi hn
    rw [h.data g a lo hi] at hn
    split at hn
    · exact (hn rfl).elim
    · exact phys g a lo hi hn
  · intro a ha
    rw [h.log,if_neg (by omega),tail a ha]
  · intro a hn
    rw [h.inv] at hn
    split at hn
    · exact (hn rfl).elim
    · exact idx a hn
end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}

def writeSweep (m : ℕ → BitVec w) (K j f i : ℕ) (x : BitVec w) :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update m (addr K f i) 0) (addr K 7 (Nat.pair f i)) 0)
      (addr K 6 (2*j)) 0) (addr K 6 (2*j+1)) 0) (addr K 0 6) x

theorem writes_cleared {s t : Config w} {K j f i : ℕ} {x : BitVec w}
    (lo : 1 ≤ f) (hi : f ≤ 5) (val : x.toNat = j+1)
    (h : ∀ a ≥ 128, t.mem a = writeSweep s.mem K j f i x a) :
    Cleared s t K j f i := by
  have eq := fun g a => h (addr K g a) (by unfold addr;omega)
  have n0 : 0 ≠ f := by omega
  have n6 : 6 ≠ f := by omega
  have n7 : 7 ≠ f := by omega
  constructor
  · unfold word;rw [eq];simp [writeSweep,val]
  · intro a ha;rw [eq];simp [writeSweep,Function.update_apply,addr,Nat.pair_eq_pair,n0,ha]
  · intro g a gl gh;rw [eq]
    simp [writeSweep,Function.update_apply,addr,Nat.pair_eq_pair,
      show g ≠ 0 by omega,show g ≠ 6 by omega,show g ≠ 7 by omega]
  · intro a;rw [eq]
    simp [writeSweep,Function.update_apply,addr,Nat.pair_eq_pair,n6]
    split_ifs <;> first | rfl | omega
  · intro a;rw [eq]
    simp [writeSweep,Function.update_apply,addr,Nat.pair_eq_pair,n7]
end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}

theorem badd {K d a b x y : ℕ} (s : State w) (hd : d < 128)
    (ha : (s.mem a).toNat = x) (hb : (s.mem b).toNat = y) (h : x+y < 2^w) :
    ∃ t, SExec w K (.prim (.add d a b)) s 1 t ∧ (t.mem d).toNat = x+y ∧
      ∀ c, c ≠ d → t.mem c = s.mem c := by
  have ok : PrimSafe K (.add d a b) s := hd
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · change (Function.update s.mem d (s.mem a+s.mem b) d).toNat = _
    rw [val_update_self,toNat_add_of_lt _ _ (by rw [ha,hb];exact h),ha,hb]
  · intro c ne;exact val_update_ne _ _ ne

theorem bload {K d a x y : ℕ} (s : State w) (hd : d < 128)
    (ha : (s.mem a).toNat = x) (hb : (s.mem x).toNat = y) :
    ∃ t, SExec w K (.prim (.load d a)) s 1 t ∧ (t.mem d).toNat = y ∧
      ∀ c, c ≠ d → t.mem c = s.mem c := by
  have ok : PrimSafe K (.load d a) s := hd
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · change (Function.update s.mem d (s.mem (s.mem a).toNat) d).toNat = _
    rw [val_update_self,ha,hb]
  · intro c ne;exact val_update_ne _ _ ne

theorem bsub {K d a b : ℕ} (s : State w) (hd : d < 128) :
    ∃ t, SExec w K (.prim (.sub d a b)) s 1 t ∧ t.mem d = s.mem a - s.mem b ∧
      ∀ c, c ≠ d → t.mem c = s.mem c := by
  have ok : PrimSafe K (.sub d a b) s := hd
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · exact val_update_self _ _ _
  · intro c ne;exact val_update_ne _ _ ne

theorem bstore {K a b f i : ℕ} (s : State w) (hf : f ≤ 7)
    (ha : (s.mem a).toNat = addr K f i) :
    ∃ t, SExec w K (.prim (.store a b)) s 1 t ∧
      t.mem = Function.update s.mem (addr K f i) (s.mem b) ∧
      ∀ c, c < 128 → t.mem c = s.mem c := by
  have ok : PrimSafe K (.store a b) s := Or.inr ⟨f,hf,i,ha⟩
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · change Function.update s.mem (s.mem a).toNat (s.mem b) = _
    rw [ha]
  · intro c lt
    change Function.update s.mem (s.mem a).toNat (s.mem b) c = _
    rw [ha,val_update_ne _ _ (by unfold addr;omega : c ≠ addr K f i)]

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem reclaim_body : BodyOb 100 := by
  intro w b locs aB stop j s0 amb bound lt inv
  obtain ⟨regs,hh,ss,_⟩ := inv
  obtain ⟨v0,v2,v3,v4,_,v6,v13,v14⟩ := regs
  have jl := lt.trans_le bound
  obtain ⟨f,i,hj⟩ : ∃ f i, locs[j]? = some (f,i) := by
    obtain ⟨f,i,e⟩ : ∃ f i, locs[j] = (f,i) := ⟨_,_,Prod.mk.eta.symm⟩
    exact ⟨f,i,List.getElem?_eq_some_iff.mpr ⟨jl,e⟩⟩
  obtain ⟨lo,hi,old⟩ := ss.2.2.2.2.2.1 j f i hj
  rw [if_neg (lt_irrefl j)] at old
  obtain ⟨vf,vi,_⟩ := old
  unfold word at vf vi
  rw [cfgOf_mem] at vf vi
  have hw := amb.hw
  have hw2 : 2 ≤ w := by omega
  have hw8 := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have big : 128 < 2^w := by omega
  have len := amb.hlen
  have A := amb.hfit 6 (by decide) (2*j) (by omega)
  have B := amb.hfit 6 (by decide) (2*j+1) (by omega)
  obtain ⟨ia,pa⟩ := amb.hloc f i (List.mem_iff_getElem?.mpr ⟨j,hj⟩)
  have C := amb.hfit f (by omega) i ia
  have D := amb.hfit 7 (by decide) (Nat.pair f i) pa
  have fit : ∀ g n, addr (slot b) g n < 2^w → n < 2^(w-1) := by
    intro g n h
    unfold addr at h
    have p := (pair_half hw2 (show Nat.pair (slot b) (Nat.pair g n) < 2^w by omega)).2
    exact (pair_half hw2 (p.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1)))).2
  have half := fit _ _ (amb.hfit 0 (by decide) locs.length (by omega))
  have small := fit _ _ B
  have pairfit := fit _ _ D
  have pw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1)

  have u1_3 : (s0.mem 3).toNat = j := v3
  obtain ⟨s1,e1,vB1,r1⟩ := badd (K:=slot b) (d:=7) s0 (by decide) u1_3 u1_3 (by omega)
  rw [← two_mul] at vB1
  have ex1 (a : ℕ) (ha : 128 ≤ a) : s1.mem a = s0.mem a := by
    rw [r1 a (by omega)]
  obtain ⟨s2,e2,vB2,r2,_,_⟩ := constB_spec (k:=slot b) (r:=15) (n:=6) (f:=4) (by decide) (by omega) (by decide) (by omega) s1
  have ex2 (a : ℕ) (ha : 128 ≤ a) : s2.mem a = s0.mem a := by
    rw [r2 a (by omega) (by omega),ex1 a ha]
  have u3_15 : (s2.mem 15).toNat = 6 := vB2
  have u3_7 : (s2.mem 7).toNat = 2*j := (by rw [r2 7 (by decide) (by decide), vB1])
  have u3_0 : (s2.mem 0).toNat = slot b := (by rw [r2 0 (by decide) (by decide), r1 0 (by decide), v0])
  have u3_6 : (s2.mem 6).toNat = 128 := (by rw [r2 6 (by decide) (by decide), r1 6 (by decide), v6])
  obtain ⟨s3,m3,e3,c3,vB3,r3,_,_⟩ := cellAddrB_spec (out:=9) (by decide) (by decide) (by decide) (by decide) (fr:=15) (ir:=7) (by decide) (by decide) hw2 s2 u3_0 u3_6 u3_15 u3_7 A
  have ex3 (a : ℕ) (ha : 128 ≤ a) : s3.mem a = s0.mem a := by
    rw [r3 a (by omega) (by omega) (by omega),ex2 a ha]
  have u4_9 : (s3.mem 9).toNat = addr (slot b) (6) (2*j) := vB3
  obtain ⟨s4,e4,vB4,r4⟩ := bload (K:=slot b) (d:=11) s3 (by decide) u4_9 (y:=f) (by rw [ex3 _ (by unfold addr;omega),vf])
  have ex4 (a : ℕ) (ha : 128 ≤ a) : s4.mem a = s0.mem a := by
    rw [r4 a (by omega),ex3 a ha]
  have u5_7 : (s4.mem 7).toNat = 2*j := (by rw [r4 7 (by decide), r3 7 (by decide) (by decide) (by decide), r2 7 (by decide) (by decide), vB1])
  have u5_14 : (s4.mem 14).toNat = 1 := (by rw [r4 14 (by decide), r3 14 (by decide) (by decide) (by decide), r2 14 (by decide) (by decide), r1 14 (by decide), v14])
  obtain ⟨s5,e5,vB5,r5⟩ := badd (K:=slot b) (d:=7) s4 (by decide) u5_7 u5_14 (by omega)
  have ex5 (a : ℕ) (ha : 128 ≤ a) : s5.mem a = s0.mem a := by
    rw [r5 a (by omega),ex4 a ha]
  have u6_15 : (s5.mem 15).toNat = 6 := (by rw [r5 15 (by decide), r4 15 (by decide), r3 15 (by decide) (by decide) (by decide), vB2])
  have u6_7 : (s5.mem 7).toNat = 2*j+1 := vB5
  have u6_0 : (s5.mem 0).toNat = slot b := (by rw [r5 0 (by decide), r4 0 (by decide), r3 0 (by decide) (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide), v0])
  have u6_6 : (s5.mem 6).toNat = 128 := (by rw [r5 6 (by decide), r4 6 (by decide), r3 6 (by decide) (by decide) (by decide), r2 6 (by decide) (by decide), r1 6 (by decide), v6])
  obtain ⟨s6,m6,e6,c6,vB6,r6,_,_⟩ := cellAddrB_spec (out:=10) (by decide) (by decide) (by decide) (by decide) (fr:=15) (ir:=7) (by decide) (by decide) hw2 s5 u6_0 u6_6 u6_15 u6_7 B
  have ex6 (a : ℕ) (ha : 128 ≤ a) : s6.mem a = s0.mem a := by
    rw [r6 a (by omega) (by omega) (by omega),ex5 a ha]
  have u7_10 : (s6.mem 10).toNat = addr (slot b) (6) (2*j+1) := vB6
  obtain ⟨s7,e7,vB7,r7⟩ := bload (K:=slot b) (d:=12) s6 (by decide) u7_10 (y:=i) (by rw [ex6 _ (by unfold addr;omega),vi])
  have ex7 (a : ℕ) (ha : 128 ≤ a) : s7.mem a = s0.mem a := by
    rw [r7 a (by omega),ex6 a ha]
  have u8_11 : (s7.mem 11).toNat = f := (by rw [r7 11 (by decide), r6 11 (by decide) (by decide) (by decide), r5 11 (by decide), vB4])
  have u8_12 : (s7.mem 12).toNat = i := vB7
  have u8_0 : (s7.mem 0).toNat = slot b := (by rw [r7 0 (by decide), r6 0 (by decide) (by decide) (by decide), r5 0 (by decide), r4 0 (by decide), r3 0 (by decide) (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide), v0])
  have u8_6 : (s7.mem 6).toNat = 128 := (by rw [r7 6 (by decide), r6 6 (by decide) (by decide) (by decide), r5 6 (by decide), r4 6 (by decide), r3 6 (by decide) (by decide) (by decide), r2 6 (by decide) (by decide), r1 6 (by decide), v6])
  obtain ⟨s8,m8,e8,c8,vB8,r8,_,_⟩ := cellAddrB_spec (out:=18) (by decide) (by decide) (by decide) (by decide) (fr:=11) (ir:=12) (by decide) (by decide) hw2 s7 u8_0 u8_6 u8_11 u8_12 C
  have ex8 (a : ℕ) (ha : 128 ≤ a) : s8.mem a = s0.mem a := by
    rw [r8 a (by omega) (by omega) (by omega),ex7 a ha]
  obtain ⟨s9,e9,vB9,r9⟩ := bsub (K:=slot b) (d:=19) (a:=19) (b:=19) s8 (by decide)
  rw [BitVec.sub_self] at vB9
  have ex9 (a : ℕ) (ha : 128 ≤ a) : s9.mem a = s0.mem a := by
    rw [r9 a (by omega),ex8 a ha]
  have u10_18 : (s9.mem 18).toNat = addr (slot b) (f) (i) := (by rw [r9 18 (by decide), vB8])
  have zero10 : s9.mem 19 = 0 := vB9
  obtain ⟨s10,e10,vB10,r10⟩ := bstore (K:=slot b) (b:=19) s9 (f:=f) (by omega) u10_18
  rw [zero10] at vB10
  have ex10 (a : ℕ) (ha : 128 ≤ a) : s10.mem a = (Function.update s0.mem (addr (slot b) (f) (i)) 0) a := by
    rw [vB10,Function.update_apply,ex9 a ha] <;> simp only [Function.update_apply]
  have u11_11 : (s10.mem 11).toNat = f := (by rw [r10 11 (by decide), r9 11 (by decide), r8 11 (by decide) (by decide) (by decide), r7 11 (by decide), r6 11 (by decide) (by decide) (by decide), r5 11 (by decide), vB4])
  have u11_12 : (s10.mem 12).toNat = i := (by rw [r10 12 (by decide), r9 12 (by decide), r8 12 (by decide) (by decide) (by decide), vB7])
  obtain ⟨s11,m11,e11,c11,vB11,r11,_,_⟩ := pairP_sexec (k:=slot b) (out:=20) (t:=16) (a:=11) (b:=12) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw2 s10 u11_11 u11_12 (by omega)
  have ex11 (a : ℕ) (ha : 128 ≤ a) : s11.mem a = (Function.update s0.mem (addr (slot b) (f) (i)) 0) a := by
    rw [r11 a (by omega) (by omega),ex10 a ha]
  obtain ⟨s12,e12,vB12,r12,_,_⟩ := constB_spec (k:=slot b) (r:=15) (n:=7) (f:=4) (by decide) (by omega) (by decide) (by omega) s11
  have ex12 (a : ℕ) (ha : 128 ≤ a) : s12.mem a = (Function.update s0.mem (addr (slot b) (f) (i)) 0) a := by
    rw [r12 a (by omega) (by omega),ex11 a ha]
  have u13_15 : (s12.mem 15).toNat = 7 := vB12
  have u13_20 : (s12.mem 20).toNat = Nat.pair f i := (by rw [r12 20 (by decide) (by decide), vB11])
  have u13_0 : (s12.mem 0).toNat = slot b := (by rw [r12 0 (by decide) (by decide), r11 0 (by decide) (by decide), r10 0 (by decide), r9 0 (by decide), r8 0 (by decide) (by decide) (by decide), r7 0 (by decide), r6 0 (by decide) (by decide) (by decide), r5 0 (by decide), r4 0 (by decide), r3 0 (by decide) (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide), v0])
  have u13_6 : (s12.mem 6).toNat = 128 := (by rw [r12 6 (by decide) (by decide), r11 6 (by decide) (by decide), r10 6 (by decide), r9 6 (by decide), r8 6 (by decide) (by decide) (by decide), r7 6 (by decide), r6 6 (by decide) (by decide) (by decide), r5 6 (by decide), r4 6 (by decide), r3 6 (by decide) (by decide) (by decide), r2 6 (by decide) (by decide), r1 6 (by decide), v6])
  obtain ⟨s13,m13,e13,c13,vB13,r13,_,_⟩ := cellAddrB_spec (out:=21) (by decide) (by decide) (by decide) (by decide) (fr:=15) (ir:=20) (by decide) (by decide) hw2 s12 u13_0 u13_6 u13_15 u13_20 D
  have ex13 (a : ℕ) (ha : 128 ≤ a) : s13.mem a = (Function.update s0.mem (addr (slot b) (f) (i)) 0) a := by
    rw [r13 a (by omega) (by omega) (by omega),ex12 a ha]
  have u14_21 : (s13.mem 21).toNat = addr (slot b) (7) (Nat.pair f i) := vB13
  have zero14 : s13.mem 19 = 0 := (by rw [r13 19 (by decide) (by decide) (by decide), r12 19 (by decide) (by decide), r11 19 (by decide) (by decide), r10 19 (by decide), vB9] <;> rfl)
  obtain ⟨s14,e14,vB14,r14⟩ := bstore (K:=slot b) (b:=19) s13 (f:=7) (by omega) u14_21
  rw [zero14] at vB14
  have ex14 (a : ℕ) (ha : 128 ≤ a) : s14.mem a = (Function.update (Function.update s0.mem (addr (slot b) (f) (i)) 0) (addr (slot b) (7) (Nat.pair f i)) 0) a := by
    rw [vB14,Function.update_apply,ex13 a ha] <;> simp only [Function.update_apply]
  have u15_9 : (s14.mem 9).toNat = addr (slot b) (6) (2*j) := (by rw [r14 9 (by decide), r13 9 (by decide) (by decide) (by decide), r12 9 (by decide) (by decide), r11 9 (by decide) (by decide), r10 9 (by decide), r9 9 (by decide), r8 9 (by decide) (by decide) (by decide), r7 9 (by decide), r6 9 (by decide) (by decide) (by decide), r5 9 (by decide), r4 9 (by decide), vB3])
  have zero15 : s14.mem 19 = 0 := (by rw [r14 19 (by decide), r13 19 (by decide) (by decide) (by decide), r12 19 (by decide) (by decide), r11 19 (by decide) (by decide), r10 19 (by decide), vB9] <;> rfl)
  obtain ⟨s15,e15,vB15,r15⟩ := bstore (K:=slot b) (b:=19) s14 (f:=6) (by omega) u15_9
  rw [zero15] at vB15
  have ex15 (a : ℕ) (ha : 128 ≤ a) : s15.mem a = (Function.update (Function.update (Function.update s0.mem (addr (slot b) (f) (i)) 0) (addr (slot b) (7) (Nat.pair f i)) 0) (addr (slot b) (6) (2*j)) 0) a := by
    rw [vB15,Function.update_apply,ex14 a ha] <;> simp only [Function.update_apply]
  have u16_10 : (s15.mem 10).toNat = addr (slot b) (6) (2*j+1) := (by rw [r15 10 (by decide), r14 10 (by decide), r13 10 (by decide) (by decide) (by decide), r12 10 (by decide) (by decide), r11 10 (by decide) (by decide), r10 10 (by decide), r9 10 (by decide), r8 10 (by decide) (by decide) (by decide), r7 10 (by decide), vB6])
  have zero16 : s15.mem 19 = 0 := (by rw [r15 19 (by decide), r14 19 (by decide), r13 19 (by decide) (by decide) (by decide), r12 19 (by decide) (by decide), r11 19 (by decide) (by decide), r10 19 (by decide), vB9] <;> rfl)
  obtain ⟨s16,e16,vB16,r16⟩ := bstore (K:=slot b) (b:=19) s15 (f:=6) (by omega) u16_10
  rw [zero16] at vB16
  have ex16 (a : ℕ) (ha : 128 ≤ a) : s16.mem a = (Function.update (Function.update (Function.update (Function.update s0.mem (addr (slot b) (f) (i)) 0) (addr (slot b) (7) (Nat.pair f i)) 0) (addr (slot b) (6) (2*j)) 0) (addr (slot b) (6) (2*j+1)) 0) a := by
    rw [vB16,Function.update_apply,ex15 a ha] <;> simp only [Function.update_apply]
  have u17_3 : (s16.mem 3).toNat = j := (by rw [r16 3 (by decide), r15 3 (by decide), r14 3 (by decide), r13 3 (by decide) (by decide) (by decide), r12 3 (by decide) (by decide), r11 3 (by decide) (by decide), r10 3 (by decide), r9 3 (by decide), r8 3 (by decide) (by decide) (by decide), r7 3 (by decide), r6 3 (by decide) (by decide) (by decide), r5 3 (by decide), r4 3 (by decide), r3 3 (by decide) (by decide) (by decide), r2 3 (by decide) (by decide), r1 3 (by decide), v3])
  have u17_14 : (s16.mem 14).toNat = 1 := (by rw [r16 14 (by decide), r15 14 (by decide), r14 14 (by decide), r13 14 (by decide) (by decide) (by decide), r12 14 (by decide) (by decide), r11 14 (by decide) (by decide), r10 14 (by decide), r9 14 (by decide), r8 14 (by decide) (by decide) (by decide), r7 14 (by decide), r6 14 (by decide) (by decide) (by decide), r5 14 (by decide), r4 14 (by decide), r3 14 (by decide) (by decide) (by decide), r2 14 (by decide) (by decide), r1 14 (by decide), v14])
  obtain ⟨s17,e17,vB17,r17⟩ := badd (K:=slot b) (d:=3) s16 (by decide) u17_3 u17_14 (by omega)
  have ex17 (a : ℕ) (ha : 128 ≤ a) : s17.mem a = (Function.update (Function.update (Function.update (Function.update s0.mem (addr (slot b) (f) (i)) 0) (addr (slot b) (7) (Nat.pair f i)) 0) (addr (slot b) (6) (2*j)) 0) (addr (slot b) (6) (2*j+1)) 0) a := by
    rw [r17 a (by omega),ex16 a ha]
  have u18_13 : (s17.mem 13).toNat = addr (slot b) 0 6 := (by rw [r17 13 (by decide), r16 13 (by decide), r15 13 (by decide), r14 13 (by decide), r13 13 (by decide) (by decide) (by decide), r12 13 (by decide) (by decide), r11 13 (by decide) (by decide), r10 13 (by decide), r9 13 (by decide), r8 13 (by decide) (by decide) (by decide), r7 13 (by decide), r6 13 (by decide) (by decide) (by decide), r5 13 (by decide), r4 13 (by decide), r3 13 (by decide) (by decide) (by decide), r2 13 (by decide) (by decide), r1 13 (by decide), v13])
  obtain ⟨s18,e18,vB18,r18⟩ := bstore (K:=slot b) (b:=3) s17 (f:=0) (by omega) u18_13
  have ex18 (a : ℕ) (ha : 128 ≤ a) : s18.mem a = (Function.update (Function.update (Function.update (Function.update (Function.update s0.mem (addr (slot b) (f) (i)) 0) (addr (slot b) (7) (Nat.pair f i)) 0) (addr (slot b) (6) (2*j)) 0) (addr (slot b) (6) (2*j+1)) 0) (addr (slot b) 0 6) (s17.mem 3)) a := by
    rw [vB18,Function.update_apply,ex17 a ha] <;> simp only [Function.update_apply]
  obtain ⟨s19,e19,vB19,r19⟩ := bsub (K:=slot b) (d:=5) (a:=3) (b:=4) s18 (by decide)
  have ex19 (a : ℕ) (ha : 128 ≤ a) : s19.mem a = (Function.update (Function.update (Function.update (Function.update (Function.update s0.mem (addr (slot b) (f) (i)) 0) (addr (slot b) (7) (Nat.pair f i)) 0) (addr (slot b) (6) (2*j)) 0) (addr (slot b) (6) (2*j+1)) 0) (addr (slot b) 0 6) (s17.mem 3)) a := by
    rw [r19 a (by omega),ex18 a ha]
  have trace := (SExec.seq (SExec.seq e1 (SExec.skip _)) (SExec.seq e2 (SExec.seq e3 (SExec.seq (SExec.seq e4 (SExec.seq e5 (SExec.skip _))) (SExec.seq e6 (SExec.seq (SExec.seq e7 (SExec.skip _)) (SExec.seq e8 (SExec.seq (SExec.seq e9 (SExec.seq e10 (SExec.skip _))) (SExec.seq e11 (SExec.seq e12 (SExec.seq e13 (SExec.seq (SExec.seq e14 (SExec.seq e15 (SExec.seq e16 (SExec.seq e17 (SExec.seq e18 (SExec.seq e19 (SExec.skip _))))))) (SExec.skip _)))))))))))))
  have sz6 : (constF 15 4 6).length = 5 := by decide
  have sz7 : (constF 15 4 7).length = 7 := by decide
  refine ⟨s19,_,trace,by rw [sz6,sz7];omega,?_⟩
  have cu : (s17.mem 3).toNat = j+1 := vB17
  have clr : Cleared (cfgOf s0) (cfgOf s19) (slot b) j f i := writes_cleared lo hi cu ex19
  obtain ⟨hh2,ss2⟩ := cleared_sweep ss hh hj clr
  refine ⟨?_,hh2,ss2,by omega⟩
  refine ⟨(by rw [r19 0 (by decide), r18 0 (by decide), r17 0 (by decide), r16 0 (by decide), r15 0 (by decide), r14 0 (by decide), r13 0 (by decide) (by decide) (by decide), r12 0 (by decide) (by decide), r11 0 (by decide) (by decide), r10 0 (by decide), r9 0 (by decide), r8 0 (by decide) (by decide) (by decide), r7 0 (by decide), r6 0 (by decide) (by decide) (by decide), r5 0 (by decide), r4 0 (by decide), r3 0 (by decide) (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide), v0]),(by rw [r19 2 (by decide), r18 2 (by decide), r17 2 (by decide), r16 2 (by decide), r15 2 (by decide), r14 2 (by decide), r13 2 (by decide) (by decide) (by decide), r12 2 (by decide) (by decide), r11 2 (by decide) (by decide), r10 2 (by decide), r9 2 (by decide), r8 2 (by decide) (by decide) (by decide), r7 2 (by decide), r6 2 (by decide) (by decide) (by decide), r5 2 (by decide), r4 2 (by decide), r3 2 (by decide) (by decide) (by decide), r2 2 (by decide) (by decide), r1 2 (by decide), v2]),(by rw [r19 3 (by decide), r18 3 (by decide), vB17]),(by rw [r19 4 (by decide), r18 4 (by decide), r17 4 (by decide), r16 4 (by decide), r15 4 (by decide), r14 4 (by decide), r13 4 (by decide) (by decide) (by decide), r12 4 (by decide) (by decide), r11 4 (by decide) (by decide), r10 4 (by decide), r9 4 (by decide), r8 4 (by decide) (by decide) (by decide), r7 4 (by decide), r6 4 (by decide) (by decide) (by decide), r5 4 (by decide), r4 4 (by decide), r3 4 (by decide) (by decide) (by decide), r2 4 (by decide) (by decide), r1 4 (by decide), v4]),?_,(by rw [r19 6 (by decide), r18 6 (by decide), r17 6 (by decide), r16 6 (by decide), r15 6 (by decide), r14 6 (by decide), r13 6 (by decide) (by decide) (by decide), r12 6 (by decide) (by decide), r11 6 (by decide) (by decide), r10 6 (by decide), r9 6 (by decide), r8 6 (by decide) (by decide) (by decide), r7 6 (by decide), r6 6 (by decide) (by decide) (by decide), r5 6 (by decide), r4 6 (by decide), r3 6 (by decide) (by decide) (by decide), r2 6 (by decide) (by decide), r1 6 (by decide), v6]),(by rw [r19 13 (by decide), r18 13 (by decide), r17 13 (by decide), r16 13 (by decide), r15 13 (by decide), r14 13 (by decide), r13 13 (by decide) (by decide) (by decide), r12 13 (by decide) (by decide), r11 13 (by decide) (by decide), r10 13 (by decide), r9 13 (by decide), r8 13 (by decide) (by decide) (by decide), r7 13 (by decide), r6 13 (by decide) (by decide) (by decide), r5 13 (by decide), r4 13 (by decide), r3 13 (by decide) (by decide) (by decide), r2 13 (by decide) (by decide), r1 13 (by decide), v13]),(by rw [r19 14 (by decide), r18 14 (by decide), r17 14 (by decide), r16 14 (by decide), r15 14 (by decide), r14 14 (by decide), r13 14 (by decide) (by decide) (by decide), r12 14 (by decide) (by decide), r11 14 (by decide) (by decide), r10 14 (by decide), r9 14 (by decide), r8 14 (by decide) (by decide) (by decide), r7 14 (by decide), r6 14 (by decide) (by decide) (by decide), r5 14 (by decide), r4 14 (by decide), r3 14 (by decide) (by decide) (by decide), r2 14 (by decide) (by decide), r1 14 (by decide), v14])⟩
  have q3 : (s18.mem 3).toNat = j+1 := (by rw [r18 3 (by decide), vB17])
  have q4 : (s18.mem 4).toNat = stop := (by rw [r18 4 (by decide), r17 4 (by decide), r16 4 (by decide), r15 4 (by decide), r14 4 (by decide), r13 4 (by decide) (by decide) (by decide), r12 4 (by decide) (by decide), r11 4 (by decide) (by decide), r10 4 (by decide), r9 4 (by decide), r8 4 (by decide) (by decide) (by decide), r7 4 (by decide), r6 4 (by decide) (by decide) (by decide), r5 4 (by decide), r4 4 (by decide), r3 4 (by decide) (by decide) (by decide), r2 4 (by decide) (by decide), r1 4 (by decide), v4])
  rw [vB19,msb_sub_lt (by omega) _ _ (by rw [q3];omega) (by rw [q4];omega),q3,q4]
end DynApproxIdx.Main.SchedLib


open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

theorem solution :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n done quota addressBound : ℕ}
        (b : Block) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → b.2 < startRank n b.1 →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) → args s [slot b, quota] →
      addressFits w (slot b) addressBound →
      2*locations.length+8 < addressBound →
      (∀ f i, (f,i) ∈ locations → i < addressBound ∧ Nat.pair f i < addressBound) →
      sweepHeader s b → sweepState s b done locations →
      let stop := min (done+quota) locations.length
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (1 + (stop - done))) fun z =>
        if stop = locations.length then free z b
        else sweepHeader z b ∧ sweepState z b stop locations := by
  exact SchedLib.reclaim_of_obligations SchedLib.setup_verified SchedLib.reclaim_body SchedLib.fin_verified

