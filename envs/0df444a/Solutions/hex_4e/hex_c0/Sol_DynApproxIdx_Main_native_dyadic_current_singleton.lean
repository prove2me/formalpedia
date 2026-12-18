-- Prove2me | solution 1 for DynApproxIdx.Main.native_dyadic_current_singleton
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:47:15.23737+00:00
-- url     : https://prove2.me/submissions/9612a0e6-c7fa-45ad-ac8d-f2873d9fcc4d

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
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)
open DynApproxIdx.Main.NativeDyadicScheduler (slot addr word owner singleton free args
  addressFits inSlot)

variable {w : ℕ}

theorem addrPrims_reg : ∀ p ∈ addrPrims, PrimReg p := by
  intro p hp
  unfold addrPrims at hp
  simp only [List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · exact constF_reg 3 (by norm_num) 16 128 p hp
  · simp at hp; rcases hp with h | h | h <;> subst h <;> simp [PrimReg]
  · exact constF_reg 6 (by norm_num) 16 4224 p hp
  · simp at hp; subst hp; simp [PrimReg]
  · exact constF_reg 7 (by norm_num) 16 6689 p hp
  · simp at hp; subst hp; simp [PrimReg]

/-- Generic fragment: register prims followed by prims with a safe-store suffix. -/
theorem rs_frag (P : Program) (ω : ℕ → BitVec w) (s : Config w) (regs sts : List Prim)
    (hreg : ∀ p ∈ regs, PrimReg p) (hst : ∀ p ∈ sts, PrimStr p) (pc k budget : ℕ)
    (hAt : MachineLemmas.At P pc ((regs ++ sts).map Prim.instr)) (hpc : s.pc = pc)
    (hsafe : SafeRun k (sts.map Prim.instr) (memRun (regs.map Prim.instr) s.mem))
    (hb : (regs ++ sts).length ≤ budget) (post : Config w → Prop)
    (hpost : ∀ z : Config w,
      z.mem = memRun (sts.map Prim.instr) (memRun (regs.map Prim.instr) s.mem) → post z) :
    NativeDyadicScheduler.FragmentRun P ω s (pc + (regs ++ sts).length) k budget post := by
  have hS : ∀ ins ∈ (regs ++ sts).map Prim.instr, IsStraight ins :=
    strList _ (by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact primStr_of_reg p (hreg p h)
      · exact hst p h)
  refine fragment_of_straight P ω s _ pc k _ budget hAt hS hpc ?_ ?_ ?_ post ?_
  · rw [List.map_append]
    exact safeRun_append k _ _ _ (safeRun_of_reg k _ (regList regs hreg) _) hsafe
  · simp
  · simpa using hb
  · intro z hz
    apply hpost
    rw [hz, List.map_append, memRun_append]

/-! ### Install -/

def midI : List Prim := [Prim.one 10, Prim.add 9 1 10]
def stI : List Prim := [Prim.store 5 9, Prim.store 6 2, Prim.store 7 10]
def installPrims : List Prim := (addrPrims ++ midI) ++ stI
def midR : List Prim := [Prim.sub 9 9 9]
def stR : List Prim := [Prim.store 5 9, Prim.store 6 9, Prim.store 7 9]
def releasePrims : List Prim := (addrPrims ++ midR) ++ stR
def preM : List Prim := constF 6 16 6689 ++ [Prim.add 6 6 0]
def midM : List Prim := [Prim.sub 8 8 8]
def stM : List Prim := [Prim.store 6 8]
def markPrims : List Prim := (preM ++ midM) ++ stM
def Csing : ℕ := installPrims.length + markPrims.length + releasePrims.length

theorem Csing_pos : 0 < Csing := by
  have h : installPrims.length = (addrPrims ++ midI).length + stI.length := List.length_append
  have h3 : stI.length = 3 := rfl
  unfold Csing
  omega

theorem install_le : installPrims.length ≤ Csing := by unfold Csing; omega
theorem mark_le : markPrims.length ≤ Csing := by unfold Csing; omega
theorem release_le : releasePrims.length ≤ Csing := by unfold Csing; omega

theorem midI_reg : ∀ p ∈ midI, PrimReg p := by
  intro p hp; simp [midI] at hp; rcases hp with h | h <;> subst h <;> simp [PrimReg]
theorem midR_reg : ∀ p ∈ midR, PrimReg p := by
  intro p hp; simp [midR] at hp; subst hp; simp [PrimReg]
theorem midM_reg : ∀ p ∈ midM, PrimReg p := by
  intro p hp; simp [midM] at hp; subst hp; simp [PrimReg]
theorem preM_reg : ∀ p ∈ preM, PrimReg p := by
  intro p hp
  unfold preM at hp
  rcases List.mem_append.mp hp with h | h
  · exact constF_reg 6 (by norm_num) 16 6689 p h
  · simp at h; subst h; simp [PrimReg]
theorem stI_str : ∀ p ∈ stI, PrimStr p := by
  intro p hp; simp [stI] at hp; rcases hp with h | h | h <;> subst h <;> simp [PrimStr]
theorem stR_str : ∀ p ∈ stR, PrimStr p := by
  intro p hp; simp [stR] at hp; rcases hp with h | h | h <;> subst h <;> simp [PrimStr]
theorem stM_str : ∀ p ∈ stM, PrimStr p := by
  intro p hp; simp [stM] at hp; subst hp; simp [PrimStr]

theorem ne_of_addr {k f i f' i' : ℕ} (h : ¬ (f = f' ∧ i = i')) :
    NativeDyadicScheduler.addr k f i ≠ NativeDyadicScheduler.addr k f' i' :=
  fun e => h (addr_inj e)

/-- Memory effect of the install fragment. -/
theorem install_mem (hw : 1 < 2 ^ w) (m : ℕ → BitVec w) (k ord id : ℕ) (hk : k ≤ 49)
    (hm0 : (m 0).toNat = k) (hm1 : (m 1).toNat = ord) (hm2 : (m 2).toNat = id)
    (hord : ord + 1 < 2 ^ w)
    (h0 : 128 + (k * k + k) < 2 ^ w) (h8 : 4224 + k < 2 ^ w) (h9 : 6689 + k < 2 ^ w) :
    let M := memRun (stI.map Prim.instr) (memRun ((addrPrims ++ midI).map Prim.instr) m)
    SafeRun k (stI.map Prim.instr) (memRun ((addrPrims ++ midI).map Prim.instr) m) ∧
    (M (addr k 0 0)).toNat = ord + 1 ∧ (M (addr k 0 8)).toNat = id ∧
    (M (addr k 0 9)).toNat = 1 ∧
    ∀ a, 128 ≤ a → a ≠ addr k 0 0 → a ≠ addr k 0 8 → a ≠ addr k 0 9 → M a = m a := by
  intro M
  obtain ⟨s5, s6, s7, sf⟩ := addrPrims_spec hw m k hk hm0 h0 h8 h9
  have e1 : memRun ((addrPrims ++ midI).map Prim.instr) m =
      memStep (Instr.add 9 1 10) (memStep (Instr.one 10) (memRun (addrPrims.map Prim.instr) m)) := by
    rw [List.map_append, memRun_append]; rfl
  generalize memRun (addrPrims.map Prim.instr) m = m' at s5 s6 s7 sf e1
  have m'0 : m' 0 = m 0 := sf 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have m'1 : m' 1 = m 1 := sf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have m'2 : m' 2 = m 2 := sf 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m1, hm1e⟩ : ∃ m1, m1 = memStep (Instr.one 10) m' := ⟨_, rfl⟩
  obtain ⟨m2, hm2e⟩ : ∃ m2, m2 = memStep (Instr.add 9 1 10) m1 := ⟨_, rfl⟩
  rw [← hm1e, ← hm2e] at e1
  have a10 : m1 10 = 1 := by rw [hm1e]; exact ms_one_hit 10 m'
  have a1 : ∀ a, a ≠ 10 → m1 a = m' a := fun a h => by rw [hm1e]; exact ms_one_miss 10 a m' h
  have b9 : m2 9 = m1 1 + m1 10 := by rw [hm2e]; exact ms_add_hit 9 1 10 m1
  have b1 : ∀ a, a ≠ 9 → m2 a = m1 a := fun a h => by rw [hm2e]; exact ms_add_miss 9 1 10 a m1 h
  have m2_9 : (m2 9).toNat = ord + 1 := by
    rw [b9, a10, a1 1 (by omega), m'1]
    rw [toNat_add_of_lt (m 1) 1 (by rw [hm1, toNat_one hw]; exact hord), hm1, toNat_one hw]
  have m2_10 : (m2 10).toNat = 1 := by rw [b1 10 (by omega), a10]; exact toNat_one hw
  have m2_5 : (m2 5).toNat = 128 + (k * k + k) := by
    rw [b1 5 (by omega), a1 5 (by omega)]; exact s5
  have m2_6 : (m2 6).toNat = 4224 + k := by
    rw [b1 6 (by omega), a1 6 (by omega)]; exact s6
  have m2_7 : (m2 7).toNat = 6689 + k := by
    rw [b1 7 (by omega), a1 7 (by omega)]; exact s7
  have m2_2 : m2 2 = m 2 := by rw [b1 2 (by omega), a1 2 (by omega), m'2]
  have hA0 := addr_00 k
  have hA8 := addr_08 k (by omega)
  have hA9 := addr_09 k (by omega)
  have hAB : addr k 0 0 ≠ addr k 0 8 := ne_of_addr (by omega)
  have hAC : addr k 0 0 ≠ addr k 0 9 := ne_of_addr (by omega)
  have hBC : addr k 0 8 ≠ addr k 0 9 := ne_of_addr (by omega)
  obtain ⟨hsafe, fA, fB, fC, fo⟩ := stores3 m2 5 6 7 9 2 10 (addr k 0 0) (addr k 0 8) (addr k 0 9) k
    (by rw [m2_5, hA0]) (by rw [m2_6, hA8]) (by rw [m2_7, hA9])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (addr_ge _ _ _) (addr_ge _ _ _) (addr_ge _ _ _) hAB hAC hBC
    (inSlot_addr _ _ _ (by norm_num)) (inSlot_addr _ _ _ (by norm_num))
    (inSlot_addr _ _ _ (by norm_num))
  have eM : M = memRun [Instr.store 5 9, Instr.store 6 2, Instr.store 7 10] m2 := by
    show memRun (stI.map Prim.instr) (memRun ((addrPrims ++ midI).map Prim.instr) m) = _
    rw [e1]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hsafe
  · rw [eM, fA]; exact m2_9
  · rw [eM, fB, m2_2]; exact hm2
  · rw [eM, fC]; exact m2_10
  · intro a ha h1 h2 h3
    rw [eM, fo a h1 h2 h3]
    rw [b1 a (by omega), a1 a (by omega), sf a (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]

/-- Memory effect of the release fragment. -/
theorem release_mem (hw : 1 < 2 ^ w) (m : ℕ → BitVec w) (k : ℕ) (hk : k ≤ 49)
    (hm0 : (m 0).toNat = k)
    (h0 : 128 + (k * k + k) < 2 ^ w) (h8 : 4224 + k < 2 ^ w) (h9 : 6689 + k < 2 ^ w) :
    let M := memRun (stR.map Prim.instr) (memRun ((addrPrims ++ midR).map Prim.instr) m)
    SafeRun k (stR.map Prim.instr) (memRun ((addrPrims ++ midR).map Prim.instr) m) ∧
    M (addr k 0 0) = 0 ∧ M (addr k 0 8) = 0 ∧ M (addr k 0 9) = 0 ∧
    ∀ a, 128 ≤ a → a ≠ addr k 0 0 → a ≠ addr k 0 8 → a ≠ addr k 0 9 → M a = m a := by
  intro M
  obtain ⟨s5, s6, s7, sf⟩ := addrPrims_spec hw m k hk hm0 h0 h8 h9
  have e1 : memRun ((addrPrims ++ midR).map Prim.instr) m =
      memStep (Instr.sub 9 9 9) (memRun (addrPrims.map Prim.instr) m) := by
    rw [List.map_append, memRun_append]; rfl
  generalize memRun (addrPrims.map Prim.instr) m = m' at s5 s6 s7 sf e1
  obtain ⟨m1, hm1e⟩ : ∃ m1, m1 = memStep (Instr.sub 9 9 9) m' := ⟨_, rfl⟩
  rw [← hm1e] at e1
  have b9 : m1 9 = 0 := by
    rw [hm1e, ms_sub_hit]; exact BitVec.sub_self _
  have b1 : ∀ a, a ≠ 9 → m1 a = m' a := fun a h => by rw [hm1e]; exact ms_sub_miss 9 9 9 a m' h
  have m1_5 : (m1 5).toNat = 128 + (k * k + k) := by rw [b1 5 (by omega)]; exact s5
  have m1_6 : (m1 6).toNat = 4224 + k := by rw [b1 6 (by omega)]; exact s6
  have m1_7 : (m1 7).toNat = 6689 + k := by rw [b1 7 (by omega)]; exact s7
  have hA0 := addr_00 k
  have hA8 := addr_08 k (by omega)
  have hA9 := addr_09 k (by omega)
  have hAB : addr k 0 0 ≠ addr k 0 8 := ne_of_addr (by omega)
  have hAC : addr k 0 0 ≠ addr k 0 9 := ne_of_addr (by omega)
  have hBC : addr k 0 8 ≠ addr k 0 9 := ne_of_addr (by omega)
  obtain ⟨hsafe, fA, fB, fC, fo⟩ := stores3 m1 5 6 7 9 9 9 (addr k 0 0) (addr k 0 8) (addr k 0 9) k
    (by rw [m1_5, hA0]) (by rw [m1_6, hA8]) (by rw [m1_7, hA9])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (addr_ge _ _ _) (addr_ge _ _ _) (addr_ge _ _ _) hAB hAC hBC
    (inSlot_addr _ _ _ (by norm_num)) (inSlot_addr _ _ _ (by norm_num))
    (inSlot_addr _ _ _ (by norm_num))
  have eM : M = memRun [Instr.store 5 9, Instr.store 6 9, Instr.store 7 9] m1 := by
    show memRun (stR.map Prim.instr) (memRun ((addrPrims ++ midR).map Prim.instr) m) = _
    rw [e1]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hsafe
  · rw [eM, fA, b9]
  · rw [eM, fB, b9]
  · rw [eM, fC, b9]
  · intro a ha h1 h2 h3
    rw [eM, fo a h1 h2 h3, b1 a (by omega), sf a (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]

/-- Memory effect of the markDead fragment. -/
theorem mark_mem (hw : 1 < 2 ^ w) (m : ℕ → BitVec w) (k : ℕ) (hk : k ≤ 49)
    (hm0 : (m 0).toNat = k) (h9 : 6689 + k < 2 ^ w) :
    let M := memRun (stM.map Prim.instr) (memRun ((preM ++ midM).map Prim.instr) m)
    SafeRun k (stM.map Prim.instr) (memRun ((preM ++ midM).map Prim.instr) m) ∧
    M (addr k 0 9) = 0 ∧
    ∀ a, 128 ≤ a → a ≠ addr k 0 9 → M a = m a := by
  intro M
  obtain ⟨c6, cf⟩ := constF_spec 6 hw 16 6689 m (by norm_num) (by omega)
  have e1 : memRun ((preM ++ midM).map Prim.instr) m =
      memStep (Instr.sub 8 8 8) (memRun ([Prim.add 6 6 0].map Prim.instr)
        (memRun ((constF 6 16 6689).map Prim.instr) m)) := by
    unfold preM
    rw [List.map_append, List.map_append, memRun_append, memRun_append]; rfl
  generalize memRun ((constF 6 16 6689).map Prim.instr) m = mC at c6 cf e1
  have mC0 : (mC 0).toNat = k := by rw [cf 0 (by omega) (by omega)]; exact hm0
  obtain ⟨d6, df⟩ := stageAdd 6 mC 6689 k c6 mC0 h9
  generalize memRun ([Prim.add 6 6 0].map Prim.instr) mC = mD at d6 df e1
  obtain ⟨m1, hm1e⟩ : ∃ m1, m1 = memStep (Instr.sub 8 8 8) mD := ⟨_, rfl⟩
  rw [← hm1e] at e1
  have b8 : m1 8 = 0 := by rw [hm1e, ms_sub_hit]; exact BitVec.sub_self _
  have b1 : ∀ a, a ≠ 8 → m1 a = mD a := fun a h => by rw [hm1e]; exact ms_sub_miss 8 8 8 a mD h
  have m1_6 : (m1 6).toNat = 6689 + k := by rw [b1 6 (by omega)]; exact d6
  have hA9 := addr_09 k (by omega)
  obtain ⟨hsafe, fA, fo⟩ := store1 m1 6 8 (addr k 0 9) k (by rw [m1_6, hA9]) (by norm_num)
    (by norm_num) (addr_ge _ _ _) (inSlot_addr _ _ _ (by norm_num))
  have eM : M = memRun [Instr.store 6 8] m1 := by
    show memRun (stM.map Prim.instr) (memRun ((preM ++ midM).map Prim.instr) m) = _
    rw [e1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact hsafe
  · rw [eM, fA, b8]
  · intro a ha h1
    rw [eM, fo a h1, b1 a (by omega), df a (by omega), cf a (by omega) (by omega)]

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)
open DynApproxIdx.Main.NativeDyadicScheduler (slot addr word owner singleton free args
  addressFits inSlot)

variable {w : ℕ}

theorem ord_slot_le (ord : ℕ) : slot (0, ord) ≤ 49 := slot_le ord

theorem install_run (P : Program) (ω : ℕ → BitVec w) (s : Config w) (pc addressBound ord id : ℕ)
    (hw : w ≥ 8) (hfit : addressFits w (slot (0, ord)) addressBound) (h9 : 9 < addressBound)
    (hord : ord + 1 < 2 ^ w) (hpc : s.pc = pc)
    (hargs : args s [slot (0, ord), ord, id])
    (hAt : MachineLemmas.At P pc (installPrims.map Prim.instr)) :
    NativeDyadicScheduler.FragmentRun P ω s (pc + installPrims.length) (slot (0, ord)) Csing
      (fun z => singleton z ord id true ∧
        ∀ f i, (f, i) ∉ ([(0, 0), (0, 8), (0, 9)] : List (ℕ × ℕ)) →
          z.mem (addr (slot (0, ord)) f i) = s.mem (addr (slot (0, ord)) f i)) := by
  have hw1 : 1 < 2 ^ w := one_lt_pow_of_ge8 hw
  obtain ⟨h0, h8, h9'⟩ := fit_bounds (slot (0, ord)) addressBound (slot_le ord) h9 hfit
  have hm0 : (s.mem 0).toNat = slot (0, ord) := hargs 0 _ (by simp)
  have hm1 : (s.mem 1).toNat = ord := hargs 1 _ (by simp)
  have hm2 : (s.mem 2).toNat = id := hargs 2 _ (by simp)
  obtain ⟨hsafe, r0, r8, r9, rf⟩ :=
    install_mem hw1 s.mem (slot (0, ord)) ord id (slot_le ord) hm0 hm1 hm2 hord h0 h8 h9'
  have hAt' : MachineLemmas.At P pc (((addrPrims ++ midI) ++ stI).map Prim.instr) := hAt
  refine rs_frag P ω s (addrPrims ++ midI) stI
    (by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact addrPrims_reg p h
      · exact midI_reg p h)
    stI_str pc (slot (0, ord)) Csing hAt' hpc hsafe install_le _ ?_
  · intro z hz
    have hk := slot_le ord
    have hA9 := addr_09 (slot (0, ord)) (by omega)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show (z.mem (addr (slot (0, ord)) 0 0)).toNat = ord + 1
      rw [hz]; exact r0
    · show (z.mem (addr (slot (0, ord)) 0 8)).toNat = id
      rw [hz]; exact r8
    · show (z.mem (addr (slot (0, ord)) 0 9)).toNat = 1
      rw [hz]; exact r9
    · intro f i hfi
      have h1 : addr (slot (0, ord)) f i ≠ addr (slot (0, ord)) 0 0 :=
        ne_of_addr (fun h => hfi (by simp [h.1, h.2]))
      have h2 : addr (slot (0, ord)) f i ≠ addr (slot (0, ord)) 0 8 :=
        ne_of_addr (fun h => hfi (by simp [h.1, h.2]))
      have h3 : addr (slot (0, ord)) f i ≠ addr (slot (0, ord)) 0 9 :=
        ne_of_addr (fun h => hfi (by simp [h.1, h.2]))
      rw [hz]
      exact rf _ (addr_ge _ _ _) h1 h2 h3

theorem markDead_run (P : Program) (ω : ℕ → BitVec w) (s : Config w) (pc addressBound ord id : ℕ)
    (hw : w ≥ 8) (hfit : addressFits w (slot (0, ord)) addressBound) (h9 : 9 < addressBound)
    (hpc : s.pc = pc) (hs : singleton s ord id true) (hargs : args s [slot (0, ord)])
    (hAt : MachineLemmas.At P pc (markPrims.map Prim.instr)) :
    NativeDyadicScheduler.FragmentRun P ω s (pc + markPrims.length) (slot (0, ord)) Csing
      (fun z => singleton z ord id false ∧
        ∀ f i, (f, i) ≠ (0, 9) →
          z.mem (addr (slot (0, ord)) f i) = s.mem (addr (slot (0, ord)) f i)) := by
  have hw1 : 1 < 2 ^ w := one_lt_pow_of_ge8 hw
  obtain ⟨h0, h8, h9'⟩ := fit_bounds (slot (0, ord)) addressBound (slot_le ord) h9 hfit
  have hm0 : (s.mem 0).toNat = slot (0, ord) := hargs 0 _ (by simp)
  obtain ⟨hsafe, r9, rf⟩ := mark_mem hw1 s.mem (slot (0, ord)) (slot_le ord) hm0 h9'
  have hAt' : MachineLemmas.At P pc (((preM ++ midM) ++ stM).map Prim.instr) := hAt
  refine rs_frag P ω s (preM ++ midM) stM
    (by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact preM_reg p h
      · exact midM_reg p h)
    stM_str pc (slot (0, ord)) Csing hAt' hpc hsafe mark_le _ ?_
  · intro z hz
    have hk := slot_le ord
    have hA9 := addr_09 (slot (0, ord)) (by omega)
    have hne0 : addr (slot (0, ord)) 0 0 ≠ addr (slot (0, ord)) 0 9 := ne_of_addr (by omega)
    have hne8 : addr (slot (0, ord)) 0 8 ≠ addr (slot (0, ord)) 0 9 := ne_of_addr (by omega)
    obtain ⟨ho, h8s, _⟩ := hs
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have := rf _ (addr_ge _ _ _) hne0
      show (z.mem (addr (slot (0, ord)) 0 0)).toNat = ord + 1
      rw [hz, this]; exact ho
    · have := rf _ (addr_ge _ _ _) hne8
      show (z.mem (addr (slot (0, ord)) 0 8)).toNat = id
      rw [hz, this]; exact h8s
    · show (z.mem (addr (slot (0, ord)) 0 9)).toNat = if false then 1 else 0
      rw [hz, r9]; simp
    · intro f i hfi
      have h3 : addr (slot (0, ord)) f i ≠ addr (slot (0, ord)) 0 9 :=
        ne_of_addr (fun h => hfi (by simp [h.1, h.2]))
      rw [hz]
      exact rf _ (addr_ge _ _ _) h3

theorem release_run (P : Program) (ω : ℕ → BitVec w) (s : Config w) (pc addressBound ord : ℕ)
    (hw : w ≥ 8) (hfit : addressFits w (slot (0, ord)) addressBound) (h9 : 9 < addressBound)
    (hpc : s.pc = pc)
    (hzero : ∀ f ≤ 7, ∀ i, (f, i) ∉ ([(0, 0), (0, 8), (0, 9)] : List (ℕ × ℕ)) →
      s.mem (addr (slot (0, ord)) f i) = 0)
    (hargs : args s [slot (0, ord)])
    (hAt : MachineLemmas.At P pc (releasePrims.map Prim.instr)) :
    NativeDyadicScheduler.FragmentRun P ω s (pc + releasePrims.length) (slot (0, ord)) Csing
      (fun z => ∀ f ≤ 7, ∀ i, z.mem (addr (slot (0, ord)) f i) = 0) := by
  have hw1 : 1 < 2 ^ w := one_lt_pow_of_ge8 hw
  obtain ⟨h0, h8, h9'⟩ := fit_bounds (slot (0, ord)) addressBound (slot_le ord) h9 hfit
  have hm0 : (s.mem 0).toNat = slot (0, ord) := hargs 0 _ (by simp)
  obtain ⟨hsafe, r0, r8, r9, rf⟩ := release_mem hw1 s.mem (slot (0, ord)) (slot_le ord) hm0 h0 h8 h9'
  have hAt' : MachineLemmas.At P pc (((addrPrims ++ midR) ++ stR).map Prim.instr) := hAt
  refine rs_frag P ω s (addrPrims ++ midR) stR
    (by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact addrPrims_reg p h
      · exact midR_reg p h)
    stR_str pc (slot (0, ord)) Csing hAt' hpc hsafe release_le _ ?_
  · intro z hz f hf i
    by_cases hmem : (f, i) ∈ ([(0, 0), (0, 8), (0, 9)] : List (ℕ × ℕ))
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> rw [hz]
      · exact r0
      · exact r8
      · exact r9
    · have h1 : addr (slot (0, ord)) f i ≠ addr (slot (0, ord)) 0 0 :=
        ne_of_addr (fun h => hmem (by simp [h.1, h.2]))
      have h2 : addr (slot (0, ord)) f i ≠ addr (slot (0, ord)) 0 8 :=
        ne_of_addr (fun h => hmem (by simp [h.1, h.2]))
      have h3 : addr (slot (0, ord)) f i ≠ addr (slot (0, ord)) 0 9 :=
        ne_of_addr (fun h => hmem (by simp [h.1, h.2]))
      rw [hz, rf _ (addr_ge _ _ _) h1 h2 h3]
      exact hzero f hf i hmem

end DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

theorem solution :
    ∃ (install markDead release : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc addressBound : ℕ} (n ord id : ℕ) (P : Program)
        (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → addressFits w (slot (0,ord)) addressBound → 9 < addressBound →
      ord + 1 < 2^w → id < 2^w → s.pc = pc →
      (ord = n → free s (0,ord) → args s [slot (0,ord), ord, id] →
        RangeTree.RAM.At P pc (install.code pc) →
        FragmentRun P ω s (pc + install.size) (slot (0,ord)) C fun z =>
          singleton z ord id true ∧
          ∀ f i, (f,i) ∉ ([(0,0),(0,8),(0,9)] : List (ℕ × ℕ)) →
            z.mem (addr (slot (0,ord)) f i) = s.mem (addr (slot (0,ord)) f i)) ∧
      ((0,ord) ∈ cover n → singleton s ord id true → args s [slot (0,ord)] →
        RangeTree.RAM.At P pc (markDead.code pc) →
        FragmentRun P ω s (pc + markDead.size) (slot (0,ord)) C fun z =>
          singleton z ord id false ∧
          ∀ f i, (f,i) ≠ (0,9) →
            z.mem (addr (slot (0,ord)) f i) = s.mem (addr (slot (0,ord)) f i)) ∧
      (ord < startRank n 0 → (singleton s ord id true ∨ singleton s ord id false) →
        (∀ f ≤ 7, ∀ i, (f,i) ∉ ([(0,0),(0,8),(0,9)] : List (ℕ × ℕ)) →
          s.mem (addr (slot (0,ord)) f i) = 0) →
        args s [slot (0,ord)] → RangeTree.RAM.At P pc (release.code pc) →
        FragmentRun P ω s (pc + release.size) (slot (0,ord)) C fun z => free z (0,ord)) := by
  refine ⟨SchedLib.primBlock SchedLib.installPrims, SchedLib.primBlock SchedLib.markPrims,
    SchedLib.primBlock SchedLib.releasePrims, SchedLib.Csing, SchedLib.Csing_pos, ?_⟩
  intro w pc addressBound n ord id P ω s hw hfit h9 hord hid hpc
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ hargs hAt
    rw [SchedLib.primBlock_code] at hAt
    rw [SchedLib.primBlock_size]
    exact SchedLib.install_run P ω s pc addressBound ord id hw hfit h9 hord hpc hargs
      (SchedLib.at_conv hAt)
  · intro _ hs hargs hAt
    rw [SchedLib.primBlock_code] at hAt
    rw [SchedLib.primBlock_size]
    exact SchedLib.markDead_run P ω s pc addressBound ord id hw hfit h9 hpc hs hargs
      (SchedLib.at_conv hAt)
  · intro _ _ hzero hargs hAt
    rw [SchedLib.primBlock_code] at hAt
    rw [SchedLib.primBlock_size]
    exact SchedLib.release_run P ω s pc addressBound ord hw hfit h9 hpc hzero hargs
      (SchedLib.at_conv hAt)
