-- Prove2me | solution 1 for CountingLinExt33.order_ideal_dp
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T08:58:41.061178+00:00
-- url     : https://prove2.me/submissions/7da9e6fa-bf89-4ebf-a29a-8a2532b2d9f2

import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine
import Theorems.hex_d9.hex_43.Thm_CountingLinExt33_order_ideal_recurrence

set_option autoImplicit false

namespace CountingLinExt33.RAM

open MinrankTW

abbrev Memory := ℕ → ℕ

/-- A RAM instruction that falls through to the next instruction. -/
inductive Operation where
  | const (dst value : ℕ)
  | add (dst left right : ℕ)
  | sub (dst left right : ℕ)
  | half (dst src : ℕ)
  | load (dst address : ℕ)
  | store (address src : ℕ)

def Operation.instruction : Operation → Instr
  | .const dst value => .const dst value
  | .add dst left right => .add dst left right
  | .sub dst left right => .sub dst left right
  | .half dst src => .half dst src
  | .load dst address => .load dst address
  | .store address src => .store address src

def Operation.apply (mem : Memory) : Operation → Memory
  | .const dst value => Function.update mem dst value
  | .add dst left right => Function.update mem dst (mem left + mem right)
  | .sub dst left right => Function.update mem dst (mem left - mem right)
  | .half dst src => Function.update mem dst (mem src / 2)
  | .load dst address => Function.update mem dst (mem (mem address))
  | .store address src => Function.update mem (mem address) (mem src)

/-- Structured RAM code with zero tests and just one reserved register for unconditional jumps. -/
inductive Code where
  | skip
  | op (instruction : Operation)
  | seq (first second : Code)
  | ifZero (reg : ℕ) (whenZero otherwise : Code)
  | whileNonzero (reg : ℕ) (body : Code)

def Code.size : Code → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq first second => first.size + second.size
  | .ifZero _ whenZero otherwise => 1 + otherwise.size + 1 + whenZero.size
  | .whileNonzero _ body => 1 + body.size + 1

def Code.compile (jumpReg pc : ℕ) : Code → List Instr
  | .skip => []
  | .op instr => [instr.instruction]
  | .seq first second =>
    first.compile jumpReg pc ++ second.compile jumpReg (pc + first.size)
  | .ifZero reg whenZero otherwise =>
    [.jz reg (pc + 1 + otherwise.size + 1)] ++
      otherwise.compile jumpReg (pc + 1) ++
      [.jz jumpReg (pc + 1 + otherwise.size + 1 + whenZero.size)] ++
      whenZero.compile jumpReg (pc + 1 + otherwise.size + 1)
  | .whileNonzero reg body =>
    [.jz reg (pc + 1 + body.size + 1)] ++ body.compile jumpReg (pc + 1) ++ [.jz jumpReg pc]

@[simp] theorem Code.compile_length (c : Code) (jumpReg pc : ℕ) :
    (c.compile jumpReg pc).length = c.size := by
  induction c generalizing pc <;> simp_all [Code.compile, Code.size] <;> omega

/-- The structured execution counts emitted instructions, including all jumps. -/
inductive Executes (jumpReg : ℕ) : Code → Memory → Memory → ℕ → Prop where
  | skip (mem : Memory) : Executes jumpReg .skip mem mem 0
  | op (instr : Operation) (mem : Memory) : Executes jumpReg (.op instr) mem (instr.apply mem) 1
  | seq {a b : Code} {start mid finish : Memory} {t u : ℕ}
      (first : Executes jumpReg a start mid t) (second : Executes jumpReg b mid finish u) :
      Executes jumpReg (.seq a b) start finish (t + u)
  | ifYes {reg : ℕ} {yes no : Code} {start finish : Memory} {t : ℕ}
      (condition : start reg = 0) (branch : Executes jumpReg yes start finish t) :
      Executes jumpReg (.ifZero reg yes no) start finish (1 + t)
  | ifNo {reg : ℕ} {yes no : Code} {start finish : Memory} {t : ℕ}
      (condition : start reg ≠ 0) (branch : Executes jumpReg no start finish t)
      (jump : finish jumpReg = 0) :
      Executes jumpReg (.ifZero reg yes no) start finish (1 + (t + 1))
  | done {reg : ℕ} {body : Code} {mem : Memory}
      (condition : mem reg = 0) :
      Executes jumpReg (.whileNonzero reg body) mem mem 1
  | iterate {reg : ℕ} {body : Code} {start mid finish : Memory} {t u : ℕ}
      (condition : start reg ≠ 0) (one : Executes jumpReg body start mid t)
      (jump : mid jumpReg = 0) (rest : Executes jumpReg (.whileNonzero reg body) mid finish u) :
      Executes jumpReg (.whileNonzero reg body) start finish (1 + (t + (1 + u)))


/-- A block of operations with no control-flow instructions. -/
def Code.linear (ops : List Operation) : Code :=
  ops.foldr (fun instr rest => .seq (.op instr) rest) .skip

theorem Executes.linear (jumpReg : ℕ) (ops : List Operation) (mem : Memory) :
    Executes jumpReg (Code.linear ops) mem (ops.foldl Operation.apply mem) ops.length := by
  induction ops generalizing mem with
  | nil => exact .skip mem
  | cons op ops ih =>
    have h := Executes.seq (.op op mem) (ih (op.apply mem))
    simpa [Code.linear, Nat.add_comm] using h


/-- A decreasing natural-number measure bounds a loop's emitted instruction count. -/
theorem Executes.while_bounded (jumpReg reg : ℕ) (body : Code)
    (Inv : Memory → Prop) (measure : Memory → ℕ) (maxBodySteps : ℕ)
    (hbody : ∀ mem, Inv mem → mem reg ≠ 0 →
      ∃ next t, Executes jumpReg body mem next t ∧ Inv next ∧ next jumpReg = 0 ∧
        measure next < measure mem ∧ t ≤ maxBodySteps)
    (start : Memory) (hstart : Inv start) :
    ∃ finish t, Executes jumpReg (.whileNonzero reg body) start finish t ∧
      Inv finish ∧ finish reg = 0 ∧ t ≤ measure start * (maxBodySteps + 2) + 1 := by
  have loop (k : ℕ) : ∀ mem, measure mem = k → Inv mem →
      ∃ finish t, Executes jumpReg (.whileNonzero reg body) mem finish t ∧
        Inv finish ∧ finish reg = 0 ∧ t ≤ k * (maxBodySteps + 2) + 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro mem hk hmem
      by_cases hz : mem reg = 0
      · exact ⟨mem, 1, .done hz, hmem, hz, Nat.le_add_left 1 _⟩
      · obtain ⟨next, t, hstep, hnext, hjump, hsmall, ht⟩ := hbody mem hmem hz
        rw [hk] at hsmall
        obtain ⟨last, u, hrest, hlast, hreg, hu⟩ := ih _ hsmall next rfl hnext
        refine ⟨last, 1 + (t + (1 + u)), .iterate hz hstep hjump hrest, hlast, hreg, ?_⟩
        calc
          1 + (t + (1 + u)) ≤ (measure next + 1) * (maxBodySteps + 2) + 1 := by
            rw [Nat.succ_mul]
            omega
          _ ≤ k * (maxBodySteps + 2) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsmall)) 1
  exact loop _ start rfl hstart

/-- Execute a countdown loop and retain its invariant at the final index. -/
theorem Executes.counted (jumpReg guard limit cost : ℕ) (body : Code)
    (Inv : ℕ → Memory → Prop)
    (guardValue : ∀ k s, Inv k s → s guard = limit - k)
    (advanceOne : ∀ k s, k < limit → Inv k s →
      ∃ out t, Executes jumpReg body s out t ∧
        Inv (k + 1) out ∧ out jumpReg = 0 ∧ t ≤ cost)
    (k : ℕ) (s : Memory) (hk : k ≤ limit) (hInv : Inv k s) :
    ∃ out t, Executes jumpReg (.whileNonzero guard body) s out t ∧
      Inv limit out ∧ t ≤ (limit - k) * (cost + 2) + 1 := by
  let stable (s : Memory) := ∃ i ≤ limit, Inv i s
  have step (mem : Memory) (hm : stable mem) (hne : mem guard ≠ 0) :
      ∃ out t, Executes jumpReg body mem out t ∧ stable out ∧ out jumpReg = 0 ∧
        out guard < mem guard ∧ t ≤ cost := by
    obtain ⟨i, hi, h⟩ := hm
    have hg := guardValue i mem h
    have hlt : i < limit := by omega
    obtain ⟨out, t, he, hout, hz, ht⟩ := advanceOne i mem hlt h
    refine ⟨out, t, he, ⟨i + 1, by omega, hout⟩, hz, ?_, ht⟩
    rw [guardValue _ _ hout, hg]
    omega
  obtain ⟨out, t, he, ⟨i, hi, h⟩, hz, ht⟩ :=
    Executes.while_bounded jumpReg guard body stable (fun m => m guard) cost step
      s ⟨k, hk, hInv⟩
  rw [guardValue _ _ h] at hz
  have hlast : i = limit := by omega
  exact ⟨out, t, he, hlast ▸ h, by simpa only [guardValue _ _ hInv] using ht⟩

def Occupies (program : List Instr) (pc : ℕ) (block : List Instr) : Prop :=
  ∃ pre post, pre.length = pc ∧ program = pre ++ block ++ post

theorem Occupies.left {program : List Instr} {pc : ℕ} {a b : List Instr}
    (h : Occupies program pc (a ++ b)) : Occupies program pc a := by
  obtain ⟨pre, post, hpre, hprogram⟩ := h
  exact ⟨pre, b ++ post, hpre, by simpa only [List.append_assoc] using hprogram⟩

theorem Occupies.right {program : List Instr} {pc : ℕ} {a b : List Instr}
    (h : Occupies program pc (a ++ b)) : Occupies program (pc + a.length) b := by
  obtain ⟨pre, post, hpre, hprogram⟩ := h
  exact ⟨pre ++ a, post, by simp [hpre], by simpa only [List.append_assoc] using hprogram⟩

theorem Occupies.single {program : List Instr} {pc : ℕ} {instr : Instr}
    (h : Occupies program pc [instr]) : program[pc]? = some instr := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem run_add_steps (program : List Instr) (cfg : Config) (t u : ℕ) :
    run program cfg (t + u) = run program (run program cfg t) u := by
  induction t generalizing cfg with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, run, ih]

private theorem run_op {program : List Instr} {pc : ℕ} {instr : Operation} {mem : Memory}
    (h : Occupies program pc [instr.instruction]) :
    run program ⟨pc, mem⟩ 1 = ⟨pc + 1, instr.apply mem⟩ := by
  have hi := h.single
  cases instr <;> simp [run, step, hi, Operation.apply, Operation.instruction]

private theorem run_jump_zero {program : List Instr} {pc reg dest : ℕ} {mem : Memory}
    (h : Occupies program pc [.jz reg dest]) (hz : mem reg = 0) :
    run program ⟨pc, mem⟩ 1 = ⟨dest, mem⟩ := by
  simp [run, step, h.single, hz]

private theorem run_jump_nonzero {program : List Instr} {pc reg dest : ℕ} {mem : Memory}
    (h : Occupies program pc [.jz reg dest]) (hz : mem reg ≠ 0) :
    run program ⟨pc, mem⟩ 1 = ⟨pc + 1, mem⟩ := by
  simp [run, step, h.single, hz]

theorem Executes.compiled {jumpReg : ℕ} {code : Code} {start finish : Memory} {steps : ℕ}
    (execution : Executes jumpReg code start finish steps) (program : List Instr) (pc : ℕ)
    (placement : Occupies program pc (code.compile jumpReg pc)) :
    run program ⟨pc, start⟩ steps = ⟨pc + code.size, finish⟩ := by
  induction execution generalizing pc with
  | skip => simp [run, Code.size]
  | op instr mem => exact run_op placement
  | seq first second ih₁ ih₂ =>
    rw [run_add_steps]
    rw [ih₁ _ placement.left]
    have ht := placement.right
    simp only [Code.compile_length] at ht
    rw [ih₂ _ ht]
    simp [Code.size, Nat.add_assoc]
  | @ifYes reg yes no start finish t condition branch ih =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + no.size + 1)] ++
        no.compile jumpReg (pc + 1) ++
        [.jz jumpReg (pc + 1 + no.size + 1 + yes.size)] ++
        yes.compile jumpReg (pc + 1 + no.size + 1)) at h
    simp only [List.append_assoc] at h
    rw [run_add_steps, run_jump_zero h.left condition]
    have hy := h.right.right.right
    simp only [List.length_cons, List.length_nil, Code.compile_length] at hy
    rw [ih _ hy]
    simp [Code.size, Nat.add_assoc]
  | @ifNo reg yes no start finish t condition branch jump ih =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + no.size + 1)] ++
        no.compile jumpReg (pc + 1) ++
        [.jz jumpReg (pc + 1 + no.size + 1 + yes.size)] ++
        yes.compile jumpReg (pc + 1 + no.size + 1)) at h
    simp only [List.append_assoc] at h
    rw [run_add_steps, run_jump_nonzero h.left condition, run_add_steps]
    rw [ih (pc + 1) h.right.left]
    have hj := h.right.right.left
    simp only [List.length_cons, List.length_nil, Code.compile_length] at hj
    rw [run_jump_zero hj jump]
    simp [Code.size, Nat.add_assoc]
  | @done reg body mem condition =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + body.size + 1)] ++ body.compile jumpReg (pc + 1) ++ [.jz jumpReg pc]) at h
    simp only [List.append_assoc] at h
    rw [run_jump_zero h.left condition]
    simp [Code.size, Nat.add_assoc]
  | @iterate reg body start mid finish t u condition one jump rest ih₁ ih₂ =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + body.size + 1)] ++ body.compile jumpReg (pc + 1) ++ [.jz jumpReg pc]) at h
    simp only [List.append_assoc] at h
    rw [run_add_steps, run_jump_nonzero h.left condition, run_add_steps]
    rw [ih₁ (pc + 1) h.right.left, run_add_steps]
    have hj := h.right.right
    simp only [List.length_cons, List.length_nil, Code.compile_length] at hj
    rw [run_jump_zero hj jump]
    exact ih₂ _ placement

theorem Executes.halts {jumpReg : ℕ} {code : Code} {start finish : Memory} {steps : ℕ}
    (execution : Executes jumpReg code start finish steps) :
    run (code.compile jumpReg 0) ⟨0, start⟩ steps = ⟨code.size, finish⟩ ∧
      IsHalted (code.compile jumpReg 0) ⟨code.size, finish⟩ := by
  refine ⟨?_, ?_⟩
  · simpa using execution.compiled (code.compile jumpReg 0) 0 ⟨[], [], rfl, by simp⟩
  · right
    apply List.getElem?_eq_none
    simp


/-- A uniform bound on the addresses, jump destinations, and immediates in one instruction. -/
def OperandsWithin (limit : ℕ) : Instr → Prop
  | .const i c => i ≤ limit ∧ c ≤ limit
  | .add i j k | .sub i j k => i ≤ limit ∧ j ≤ limit ∧ k ≤ limit
  | .half i j | .load i j | .store i j | .jz i j => i ≤ limit ∧ j ≤ limit
  | .halt => True

private theorem step_cost_of_bounds (program : List Instr) (cfg : Config) (limit : ℕ)
    (hprogram : ∀ instr ∈ program, OperandsWithin limit instr)
    (hmem : ∀ i, cfg.mem i ≤ limit) :
    stepCost program cfg ≤ 1 + 6 * logLen (2 * limit) := by
  have log_bound (v : ℕ) (hv : v ≤ 2 * limit) : logLen v ≤ logLen (2 * limit) :=
    Nat.add_le_add_right (Nat.size_le_size hv) 1
  have log_single (v : ℕ) (hv : v ≤ limit) : logLen v ≤ logLen (2 * limit) :=
    log_bound v (by omega)
  have log_mem (i : ℕ) : logLen (cfg.mem i) ≤ logLen (2 * limit) :=
    log_single _ (hmem i)
  cases h : program[cfg.pc]? with
  | none =>
    simp [stepCost, h]
  | some instr =>
    have hi := hprogram instr (List.mem_of_getElem? h)
    cases instr with
    | const i c =>
      obtain ⟨hi, hc⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single c hc
      simp only [stepCost, h]
      omega
    | add i j k =>
      obtain ⟨hi, hj, hk⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_single k hk
      have h₄ := log_mem j
      have h₅ := log_mem k
      have h₆ := log_bound (cfg.mem j + cfg.mem k) (by have := hmem j; have := hmem k; omega)
      simp only [stepCost, h]
      omega
    | sub i j k =>
      obtain ⟨hi, hj, hk⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_single k hk
      have h₄ := log_mem j
      have h₅ := log_mem k
      have h₆ := log_single (cfg.mem j - cfg.mem k) ((Nat.sub_le _ _).trans (hmem j))
      simp only [stepCost, h]
      omega
    | half i j =>
      obtain ⟨hi, hj⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_mem j
      have h₄ := log_single (cfg.mem j / 2) ((Nat.div_le_self _ _).trans (hmem j))
      simp only [stepCost, h]
      omega
    | load i j =>
      obtain ⟨hi, hj⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_mem j
      have h₄ := log_mem (cfg.mem j)
      simp only [stepCost, h]
      omega
    | store i j =>
      obtain ⟨hi, hj⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_mem i
      have h₄ := log_mem j
      simp only [stepCost, h]
      omega
    | jz i l =>
      obtain ⟨hi, hl⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single l hl
      have h₃ := log_mem i
      simp only [stepCost, h]
      omega
    | halt =>
      simp [stepCost, h]

theorem run_cost_of_bounds (program : List Instr) (cfg : Config) (steps limit : ℕ)
    (hprogram : ∀ instr ∈ program, OperandsWithin limit instr)
    (hmem : ∀ t < steps, ∀ i, (run program cfg t).mem i ≤ limit) :
    runCost program cfg steps ≤ steps * (1 + 6 * logLen (2 * limit)) := by
  induction steps generalizing cfg with
  | zero => simp [runCost]
  | succ steps ih =>
    have hhead := step_cost_of_bounds program cfg limit hprogram (hmem 0 (Nat.zero_lt_succ _))
    have htail := ih (step program cfg) (fun t ht i => hmem (t + 1) (Nat.succ_lt_succ ht) i)
    rw [runCost, Nat.succ_mul]
    exact (Nat.add_le_add hhead htail).trans_eq (Nat.add_comm _ _)


theorem operandsWithin_mono {a b : ℕ} (hle : a ≤ b) (instr : Instr)
    (h : OperandsWithin a instr) : OperandsWithin b instr := by
  cases instr <;> simp only [OperandsWithin] at * <;> omega

private theorem step_mem_bound (program : List Instr) (cfg : Config) (limit : ℕ)
    (hcode : ∀ instr ∈ program, OperandsWithin limit instr)
    (hmem : ∀ i, cfg.mem i ≤ limit) :
    ∀ i, (step program cfg).mem i ≤ 2 * limit := by
  have held (i : ℕ) : cfg.mem i ≤ 2 * limit := by have := hmem i; omega
  have updated (dst v : ℕ) (hv : v ≤ 2 * limit) (i : ℕ) :
      Function.update cfg.mem dst v i ≤ 2 * limit := by
    rw [Function.update_apply]
    split
    · exact hv
    · exact held i
  intro i
  cases h : program[cfg.pc]? with
  | none => simpa [step, h] using held i
  | some instr =>
    have hb := hcode instr (List.mem_of_getElem? h)
    cases instr with
    | const dst val =>
      simp only [step, h]
      exact updated dst val (by have := hb.2; omega) i
    | add dst l r =>
      simp only [step, h]
      exact updated dst _ (by have := hmem l; have := hmem r; omega) i
    | sub dst l r =>
      simp only [step, h]
      exact updated dst _ ((Nat.sub_le _ _).trans (held l)) i
    | half dst src =>
      simp only [step, h]
      exact updated dst _ ((Nat.div_le_self _ _).trans (held src)) i
    | load dst src =>
      simp only [step, h]
      exact updated dst _ (held (cfg.mem src)) i
    | store dst src =>
      simp only [step, h]
      exact updated _ _ (held src) i
    | jz reg _ =>
      by_cases hz : cfg.mem reg = 0 <;> simpa [step, h, hz] using held i
    | halt => simpa [step, h] using held i

theorem run_mem_pow_bound (program : List Instr) (cfg : Config) (steps bits : ℕ)
    (hcode : ∀ instr ∈ program, OperandsWithin (2^bits) instr)
    (hmem : ∀ i, cfg.mem i ≤ 2^bits) :
    ∀ i, (run program cfg steps).mem i ≤ 2^(bits + steps) := by
  induction steps generalizing cfg bits with
  | zero => simpa [run] using hmem
  | succ steps ih =>
    have hnext : ∀ i, (step program cfg).mem i ≤ 2^(bits + 1) := by
      rw [pow_succ']
      exact step_mem_bound program cfg _ hcode hmem
    have hle : 2 ^ bits ≤ (2 : ℕ) ^ (bits + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hs := ih (step program cfg) (bits + 1)
      (fun instr hin => operandsWithin_mono hle instr (hcode instr hin)) hnext
    have he : bits + 1 + steps = bits + (steps + 1) := by omega
    simpa only [run, he] using hs

/-- Any run with a polynomial instruction bound has polynomial logarithmic time when its initial
memory and the program operands have polynomial bit bounds. An addition can at most double the
maximum value in each step. -/
theorem run_cost_of_steps (program : List Instr) (cfg : Config) (steps bits : ℕ)
    (hcode : ∀ instr ∈ program, OperandsWithin (2^bits) instr)
    (hmem : ∀ i, cfg.mem i ≤ 2^bits) :
    runCost program cfg steps ≤ steps * (1 + 6 * (bits + steps + 3)) := by
  have hle : 2 ^ bits ≤ (2 : ℕ) ^ (bits + steps) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hg (t : ℕ) (ht : t < steps) (i : ℕ) :
      (run program cfg t).mem i ≤ 2^(bits + steps) :=
    (run_mem_pow_bound program cfg t bits hcode hmem i).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := run_cost_of_bounds program cfg steps (2^(bits + steps))
    (fun instr hin => operandsWithin_mono hle instr (hcode instr hin)) hg
  rwa [← pow_succ', logLen, Nat.size_pow] at hc


theorem runCost_add_steps (program : List Instr) (cfg : Config) (t u : ℕ) :
    runCost program cfg (t + u) =
      runCost program cfg t + runCost program (run program cfg t) u := by
  induction t generalizing cfg with
  | zero => simp [run, runCost]
  | succ t ih => simp only [Nat.succ_add, runCost, run, ih, Nat.add_assoc]

/-- Starting each iteration with bounded words makes the logarithmic cost proportional to
the number of iterations, even when the loop's measure is exponential. -/
theorem Executes.while_with_cost {program : List Instr} {pc jumpReg reg bits maxSteps : ℕ}
    {body : Code} (placement : Occupies program pc ((Code.whileNonzero reg body).compile jumpReg pc))
    (hcode : ∀ instr ∈ program, OperandsWithin (2^bits) instr)
    (Inv : Memory → Prop) (measure : Memory → ℕ)
    (hword : ∀ mem, Inv mem → ∀ i, mem i ≤ 2^bits)
    (hbody : ∀ mem, Inv mem → mem reg ≠ 0 →
      ∃ next t, Executes jumpReg body mem next t ∧ Inv next ∧ next jumpReg = 0 ∧
        measure next < measure mem ∧ t ≤ maxSteps)
    (start : Memory) (hstart : Inv start) :
    let allowance := 1 + 6*(bits+maxSteps+5)
    ∃ finish t, Executes jumpReg (.whileNonzero reg body) start finish t ∧
      Inv finish ∧ finish reg = 0 ∧
      runCost program ⟨pc, start⟩ t ≤ (measure start * (maxSteps+2) + 1) * allowance := by
  let allowance := 1 + 6*(bits+maxSteps+5)
  change ∃ finish t, Executes jumpReg (.whileNonzero reg body) start finish t ∧
    Inv finish ∧ finish reg = 0 ∧
    runCost program ⟨pc, start⟩ t ≤ (measure start * (maxSteps+2) + 1) * allowance
  have segment (mem : Memory) (hm : Inv mem) (t : ℕ) (ht : t ≤ maxSteps+2) :
      runCost program ⟨pc, mem⟩ t ≤ t*allowance := by
    have h := run_cost_of_steps program ⟨pc, mem⟩ t bits hcode (hword mem hm)
    exact h.trans (Nat.mul_le_mul_left t (by dsimp [allowance]; omega))
  have placed := placement
  change Occupies program pc
    ([.jz reg (pc+1+body.size+1)] ++ body.compile jumpReg (pc+1) ++ [.jz jumpReg pc]) at placed
  simp only [List.append_assoc] at placed
  have bodyPlacement : Occupies program (pc+1) (body.compile jumpReg (pc+1)) := placed.right.left
  have back : Occupies program (pc+1+body.size) [.jz jumpReg pc] := by
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Code.compile_length] using placed.right.right
  have loop (k : ℕ) : ∀ mem, measure mem = k → Inv mem →
      ∃ finish t, Executes jumpReg (.whileNonzero reg body) mem finish t ∧
        Inv finish ∧ finish reg = 0 ∧
        runCost program ⟨pc, mem⟩ t ≤ (k*(maxSteps+2)+1)*allowance := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro mem hmeasure hm
      by_cases hz : mem reg = 0
      · refine ⟨mem, 1, .done hz, hm, hz, (segment mem hm 1 (by omega)).trans ?_⟩
        exact Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)
      · obtain ⟨next, t, hb, hnext, hjump, hsmall, ht⟩ := hbody mem hm hz
        rw [hmeasure] at hsmall
        obtain ⟨last, u, hrest, hlast, hguard, hu⟩ := ih _ hsmall next rfl hnext
        have cycle : run program ⟨pc, mem⟩ (1+(t+1)) = ⟨pc, next⟩ := by
          rw [run_add_steps, run_jump_nonzero placed.left hz, run_add_steps,
            hb.compiled _ (pc+1) bodyPlacement, run_jump_zero back hjump]
        refine ⟨last, 1+(t+(1+u)), .iterate hz hb hjump hrest, hlast, hguard, ?_⟩
        rw [show 1+(t+(1+u)) = (1+(t+1))+u by omega, runCost_add_steps, cycle]
        have hs : 1+(t+1) ≤ maxSteps+2 := by omega
        calc
          _ ≤ (maxSteps+2)*allowance + (measure next*(maxSteps+2)+1)*allowance :=
            Nat.add_le_add ((segment _ hm _ hs).trans (Nat.mul_le_mul_right _ hs)) hu
          _ = ((measure next+1)*(maxSteps+2)+1)*allowance := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsmall)) _)
  exact loop _ start rfl hstart

end CountingLinExt33.RAM

namespace CountingLinExt33.RAM

open MinrankTW

private structure MemoryBound where
  addresses : Finset ℕ
  values : ℕ → ℕ
  zero_off : ∀ i, i ∉ addresses → values i = 0

private def MemoryBound.bits (b : MemoryBound) : ℕ :=
  ∑ i ∈ b.addresses, (logLen i + logLen (b.values i))

private def MemoryBound.write (b : MemoryBound) (a v : ℕ) : MemoryBound where
  addresses := insert a b.addresses
  values := Function.update b.values a (max (b.values a) v)
  zero_off i hi := by
    simp only [Finset.mem_insert, not_or] at hi
    rw [Function.update_of_ne hi.1]
    exact b.zero_off i hi.2

private theorem MemoryBound.le_write (b : MemoryBound) (a v i : ℕ) :
    b.values i ≤ (b.write a v).values i := by
  by_cases h : i = a
  · subst i
    simp [MemoryBound.write]
  · simp [MemoryBound.write, Function.update_of_ne h]

private theorem MemoryBound.write_covers (b : MemoryBound) (mem : ℕ → ℕ)
    (hmem : ∀ i, mem i ≤ b.values i) (a v i : ℕ) :
    Function.update mem a v i ≤ (b.write a v).values i := by
  by_cases h : i = a
  · subst i
    simp [MemoryBound.write]
  · simpa [MemoryBound.write, Function.update_of_ne h] using hmem i

private theorem MemoryBound.write_bits (b : MemoryBound) (a v : ℕ) :
    (b.write a v).bits ≤ b.bits + (logLen a + logLen v) := by
  classical
  let old (i : ℕ) := logLen i + logLen (b.values i)
  let new (i : ℕ) := logLen i + logLen ((b.write a v).values i)
  have hoff (i : ℕ) (hi : i ≠ a) : new i = old i := by
    simp [new, old, MemoryBound.write, Function.update_of_ne hi]
  have hon : new a = logLen a + logLen (max (b.values a) v) := by
    simp [new, MemoryBound.write]
  change (∑ i ∈ insert a b.addresses, new i) ≤ (∑ i ∈ b.addresses, old i) + _
  by_cases ha : a ∈ b.addresses
  · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ new ha,
      ← Finset.add_sum_erase _ old ha]
    have hs : (∑ i ∈ b.addresses.erase a, new i) =
        ∑ i ∈ b.addresses.erase a, old i :=
      Finset.sum_congr rfl (fun i hi => hoff i (Finset.ne_of_mem_erase hi))
    rw [hs, hon]
    have hm : logLen (max (b.values a) v) ≤ logLen (b.values a) + logLen v := by
      rcases le_total (b.values a) v with h | h
      · rw [max_eq_right h]
        omega
      · rw [max_eq_left h]
        omega
    dsimp [old]
    omega
  · rw [Finset.sum_insert ha, hon, b.zero_off a ha, zero_max]
    have hs : (∑ i ∈ b.addresses, new i) = ∑ i ∈ b.addresses, old i :=
      Finset.sum_congr rfl (fun i hi => hoff i (fun h => ha (h ▸ hi)))
    rw [hs, Nat.add_comm]

private theorem step_memory_bound (prog : List Instr) (cfg : Config) (b : MemoryBound)
    (hb : ∀ i, cfg.mem i ≤ b.values i) :
    ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
      (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
      b'.bits ≤ b.bits + stepCost prog cfg := by
  have fixed (hs : step prog cfg = cfg) :
      ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
        (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
        b'.bits ≤ b.bits + stepCost prog cfg :=
    ⟨b, fun _ => le_rfl, hs.symm ▸ hb, Nat.le_add_right _ _⟩
  have same (hs : (step prog cfg).mem = cfg.mem) :
      ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
        (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
        b'.bits ≤ b.bits + stepCost prog cfg :=
    ⟨b, fun _ => le_rfl, hs.symm ▸ hb, Nat.le_add_right _ _⟩
  have changed (a v : ℕ) (hs : (step prog cfg).mem = Function.update cfg.mem a v)
      (hc : logLen a + logLen v ≤ stepCost prog cfg) :
      ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
        (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
        b'.bits ≤ b.bits + stepCost prog cfg :=
    ⟨b.write a v, b.le_write a v, hs.symm ▸ b.write_covers cfg.mem hb a v,
      (b.write_bits a v).trans (Nat.add_le_add_left hc _)⟩
  cases h : prog[cfg.pc]? with
  | none => exact fixed (by simp [step, h])
  | some instr =>
    cases instr with
    | const a v =>
      exact changed a v (by simp [step, h]) (by simp [stepCost, h])
    | add a i j =>
      exact changed a (cfg.mem i + cfg.mem j)
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | sub a i j =>
      exact changed a (cfg.mem i - cfg.mem j)
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | half a i =>
      exact changed a (cfg.mem i / 2)
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | load a i =>
      exact changed a (cfg.mem (cfg.mem i))
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | store a i =>
      exact changed (cfg.mem a) (cfg.mem i) (by simp [step, h]) (by simp [stepCost, h])
    | jz i dest => exact same (by by_cases hi : cfg.mem i = 0 <;> simp [step, h, hi])
    | halt => exact fixed (by simp [step, h])

private theorem run_memory_bound (prog : List Instr) (steps : ℕ) (cfg : Config)
    (b : MemoryBound) (hb : ∀ i, cfg.mem i ≤ b.values i) :
    ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
      (∀ t ≤ steps, ∀ i, (run prog cfg t).mem i ≤ b'.values i) ∧
      b'.bits ≤ b.bits + runCost prog cfg steps := by
  induction steps generalizing cfg b with
  | zero =>
    refine ⟨b, fun _ => le_rfl, ?_, by simp [runCost]⟩
    intro t ht
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    exact hb
  | succ steps ih =>
    obtain ⟨b₁, hle₁, hb₁, hbits₁⟩ := step_memory_bound prog cfg b hb
    obtain ⟨b₂, hle₂, hb₂, hbits₂⟩ := ih (step prog cfg) b₁ hb₁
    refine ⟨b₂, fun i => (hle₁ i).trans (hle₂ i), ?_, ?_⟩
    · intro t ht i
      cases t with
      | zero => exact (hb i).trans ((hle₁ i).trans (hle₂ i))
      | succ t => exact hb₂ t (Nat.le_of_succ_le_succ ht) i
    · simp only [runCost]
      omega

private theorem run_stays_halted (prog : List Instr) (cfg : Config)
    (h : IsHalted prog cfg) (t : ℕ) : run prog cfg t = cfg := by
  have hs : step prog cfg = cfg := by
    rcases h with h | h <;> simp [step, h]
  induction t with
  | zero => rfl
  | succ t ih => rw [run, hs, ih]

private theorem space_from_run_cost (prog : List Instr) (mem : ℕ → ℕ) (t : ℕ)
    (b : MemoryBound) (hb : ∀ i, mem i ≤ b.values i)
    (halted : IsHalted prog (run prog ⟨0, mem⟩ t)) :
    SpaceWithin prog mem (b.bits + runCost prog ⟨0, mem⟩ t) := by
  obtain ⟨b', _, hrange, hbits⟩ := run_memory_bound prog t ⟨0, mem⟩ b hb
  have hall (k i : ℕ) : (run prog ⟨0, mem⟩ k).mem i ≤ b'.values i := by
    by_cases h : k ≤ t
    · exact hrange k h i
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
      rw [hd, run_add_steps, run_stays_halted prog _ halted]
      exact hrange t le_rfl i
  refine ⟨b'.addresses, b'.values, ?_, hall, hbits⟩
  intro k i hmem
  by_contra hi
  exact hmem (Nat.eq_zero_of_le_zero (b'.zero_off i hi ▸ hall k i))

private def inputMemoryBound (input : List ℕ) : MemoryBound where
  addresses := Finset.range input.length
  values := inputMem input
  zero_off _i hi :=
    List.getD_eq_default _ _ (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.2 h)))

/-- The input's initial memory representation, before any instruction is executed. -/
def initialBits (input : List ℕ) : ℕ := (inputMemoryBound input).bits

theorem initialBits_le (input : List ℕ) (len bound : ℕ) (hlen : input.length ≤ len)
    (hval : ∀ i, inputMem input i ≤ bound) :
    initialBits input ≤ input.length * (logLen len + logLen bound) := by
  unfold initialBits inputMemoryBound MemoryBound.bits
  calc
    _ ≤ ∑ _i ∈ Finset.range input.length, (logLen len + logLen bound) := by
      apply Finset.sum_le_sum
      intro i hi
      have haddr : i ≤ len := (Nat.le_of_lt (Finset.mem_range.1 hi)).trans hlen
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.size_le_size haddr) 1)
        (Nat.add_le_add_right (Nat.size_le_size (hval i)) 1)
    _ = _ := by simp

/-- The time account also covers workspace once the initial input bits are charged. -/
theorem runsWithin_of_budget (program : List Instr) (input : List ℕ) (limit : ℝ)
    (Q : Memory → Prop) (t : ℕ)
    (hhalt : IsHalted program (run program ⟨0, inputMem input⟩ t))
    (hout : Q (run program ⟨0, inputMem input⟩ t).mem)
    (hbudget : ((initialBits input + runCost program ⟨0, inputMem input⟩ t : ℕ) : ℝ) ≤ limit) :
    RunsWithin program input limit Q := by
  have hfloor : initialBits input + runCost program ⟨0, inputMem input⟩ t ≤ ⌊limit⌋₊ :=
    Nat.le_floor hbudget
  refine ⟨⟨t, hhalt, by omega, hout⟩, ?_⟩
  obtain ⟨s, b, hsupport, hvalues, hspace⟩ :=
    space_from_run_cost program (inputMem input) t (inputMemoryBound input) (fun _ => le_rfl) hhalt
  exact ⟨s, b, hsupport, hvalues, hspace.trans hfloor⟩

theorem Executes.runsWithin {jumpReg : ℕ} {code : Code} {input : List ℕ}
    {out : Memory} {t : ℕ} (h : Executes jumpReg code (inputMem input) out t)
    (limit : ℝ) (Q : Memory → Prop) (hout : Q out)
    (hb : ((initialBits input + runCost (code.compile jumpReg 0) ⟨0, inputMem input⟩ t : ℕ) : ℝ)
      ≤ limit) : RunsWithin (code.compile jumpReg 0) input limit Q := by
  obtain ⟨hrun, hhalt⟩ := h.halts
  exact runsWithin_of_budget _ _ _ _ t (hrun.symm ▸ hhalt) (hrun.symm ▸ hout) hb

private def operandTotal : Instr → ℕ
  | .const a b | .half a b | .load a b | .store a b | .jz a b => a+b
  | .add a b c | .sub a b c => a+b+c
  | .halt => 0

theorem operand_bound_exists (program : List Instr) :
    ∃ k, ∀ instr ∈ program, OperandsWithin k instr := by
  induction program with
  | nil => exact ⟨0, by simp⟩
  | cons instr tail ih =>
    obtain ⟨k, hk⟩ := ih
    have hInstr : OperandsWithin (operandTotal instr) instr := by
      cases instr <;> simp only [operandTotal, OperandsWithin] <;> omega
    refine ⟨max (operandTotal instr) k, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | h
    · exact operandsWithin_mono (le_max_left _ _) _ hInstr
    · exact operandsWithin_mono (le_max_right _ _) _ (hk _ h)

theorem logLen_le_succ (n : ℕ) : logLen n ≤ n+1 :=
  Nat.add_le_add_right ((Nat.size_le).2 n.lt_two_pow_self) 1

/-- For fixed code, a polynomial instruction count gives polynomial time and space on
quadratically sized inputs whose entries are at most (n+1). -/
theorem polynomial_runsWithin_of_steps (program : List Instr) (c d : ℕ) :
    ∃ c' d', ∀ n (input : List ℕ) (Q : Memory → Prop) t,
      input.length ≤ 2 * (n+1)^2 → (∀ i, inputMem input i ≤ n+1) →
      t ≤ c * (n+1)^d → IsHalted program (run program ⟨0, inputMem input⟩ t) →
      Q (run program ⟨0, inputMem input⟩ t).mem →
      RunsWithin program input (polyBound c' d' n) Q := by
  obtain ⟨k, hcode⟩ := operand_bound_exists program
  let e := max d 1
  let C := 1 + 6*(k+c+4)
  let D := max 4 (e+e)
  refine ⟨10+c*C, D, ?_⟩
  intro n input Q t hlen hval ht hhalt hout
  let a := n+1
  let p := a^e
  let bits := k+a
  have ha : 0 < a := Nat.succ_pos _
  have ha2 : a ≤ a^2 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right ha (show 1 ≤ 2 by decide))
  have oneA2 : 1 ≤ a^2 := (Nat.succ_le_of_lt ha).trans ha2
  have haP : a ≤ p := by
    simpa only [p, pow_one] using (Nat.pow_le_pow_right ha (le_max_right d 1))
  have oneP : 1 ≤ p := (Nat.succ_le_of_lt ha).trans haP
  have htp : t ≤ c*p := ht.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right ha (le_max_left d 1)))
  have hK : k ≤ 2^bits := (Nat.le_add_right k a).trans bits.lt_two_pow_self.le
  have hA : a ≤ 2^bits := (Nat.le_add_left a k).trans bits.lt_two_pow_self.le
  have hcost := run_cost_of_steps program ⟨0, inputMem input⟩ t bits
    (fun instr hi => operandsWithin_mono hK _ (hcode instr hi)) (fun i => (hval i).trans hA)
  have hinput : initialBits input ≤ 10*a^4 := calc
    _ ≤ input.length * (logLen (2*a^2) + logLen a) := initialBits_le input _ _ hlen hval
    _ ≤ 2*a^2 * ((2*a^2+1) + (a+1)) :=
      Nat.mul_le_mul hlen (Nat.add_le_add (logLen_le_succ _) (logLen_le_succ _))
    _ ≤ 2*a^2 * (5*a^2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hkP : k ≤ k*p := by simpa using Nat.mul_le_mul_left k oneP
  have h3P : 3 ≤ 3*p := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 3 oneP
  have hsum : bits + t + 3 ≤ (k+c+4)*p := by
    dsimp [bits]
    rw [Nat.add_mul, Nat.add_mul, show 4*p = p + 3*p by ring]
    omega
  have hf : 1 + 6*(bits+t+3) ≤ C*p := calc
    _ ≤ p + 6*((k+c+4)*p) := Nat.add_le_add oneP (Nat.mul_le_mul_left _ hsum)
    _ = C*p := by dsimp [C]; ring
  have htime : runCost program ⟨0, inputMem input⟩ t ≤ c*C*a^(e+e) := calc
    _ ≤ t * (1 + 6*(bits+t+3)) := hcost
    _ ≤ (c*p)*(C*p) := Nat.mul_le_mul htp hf
    _ = _ := by simp only [p, pow_add]; ring
  apply runsWithin_of_budget program input _ Q t hhalt hout
  have hfull : initialBits input + runCost program ⟨0, inputMem input⟩ t ≤
      (10+c*C)*a^D := calc
    _ ≤ 10*a^4 + c*C*a^(e+e) := Nat.add_le_add hinput htime
    _ ≤ 10*a^D + c*C*a^D := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (le_max_left _ _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (le_max_right _ _)))
    _ = _ := by ring
  unfold polyBound
  dsimp [a] at hfull
  exact_mod_cast hfull

end CountingLinExt33.RAM

namespace CountingLinExt33.IdealMachine

open RAM CountingLinExt33.Main

namespace Reg

abbrev input := 0
abbrev vertices := 1
abbrev one := 2
abbrev jump := 3
abbrev inputLength := 4
abbrev matrix := 5
abbrev buffer := 6
abbrev counts := 7
abbrev queue := 8
abbrev remaining := 9
abbrev index := 10
abbrev pointer := 11
abbrev value := 12
abbrev quotient := 13
abbrev twice := 14
abbrev stride := 15
abbrev pivot := 16
abbrev pivotLeft := 17
abbrev rowLeft := 18
abbrev rowOffset := 19
abbrev pivotOffset := 20
abbrev toPivot := 21
abbrev fromPivot := 22
abbrev oldEdge := 23
abbrev head := 24
abbrev tail := 25
abbrev mask := 26
abbrev count := 27
abbrev bit := 28
abbrev power := 29
abbrev restMask := 30
abbrev child := 31
abbrev permitted := 32
abbrev trial := 33
abbrev maskLimit := 34
abbrev closed := 35
abbrev childCount := 36
abbrev queued := 37

end Reg

def registerCount : ℕ := 38

def block (commands : List Code) : Code := commands.foldr Code.seq .skip

abbrev set (dst value : ℕ) : Code := .op (.const dst value)
abbrev add (dst left right : ℕ) : Code := .op (.add dst left right)
abbrev sub (dst left right : ℕ) : Code := .op (.sub dst left right)
abbrev load (dst address : ℕ) : Code := .op (.load dst address)
abbrev store (address src : ℕ) : Code := .op (.store address src)

def copy (dst src : ℕ) : Code := add dst src Reg.jump
def advance (reg : ℕ) : Code := add reg reg Reg.one
def decrease (reg : ℕ) : Code := sub reg reg Reg.one

def readBit (src dst : ℕ) : Code := .linear [
  .half Reg.quotient src,
  .add Reg.twice Reg.quotient Reg.quotient,
  .sub dst src Reg.twice,
  .add src Reg.quotient Reg.jump
]


/-- Splitting a word exposes its low bit and leaves the remaining bits in the source. -/
theorem readBit_correct (mem : Memory) (src dst : ℕ)
    (hsrc : src ≠ Reg.quotient ∧ src ≠ Reg.twice ∧ src ≠ Reg.jump ∧ src ≠ dst)
    (hdst : dst ≠ Reg.quotient ∧ dst ≠ Reg.twice ∧ dst ≠ Reg.jump)
    (hz : mem Reg.jump = 0) :
    ∃ out : Memory, Executes Reg.jump (readBit src dst) mem out 4 ∧
      out src = mem src / 2 ∧ out dst = mem src % 2 ∧
      ∀ i, i ≠ src → i ≠ dst → i ≠ Reg.quotient → i ≠ Reg.twice → out i = mem i := by
  unfold readBit
  refine ⟨_, Executes.linear _ _ _, ?_⟩
  simp only [List.foldl_cons, List.foldl_nil, Operation.apply]
  have hsd : dst ≠ src := Ne.symm hsrc.2.2.2
  have hqd : Reg.quotient ≠ dst := Ne.symm hdst.1
  have hjd : Reg.jump ≠ dst := Ne.symm hdst.2.2
  simp [Function.update_of_ne, hz, hsrc.1, hsrc.2.1, hsd, hqd, hjd]
  refine ⟨by omega, ?_⟩
  intro i hs hd hq ht
  simp [Function.update_of_ne, hs, hd, hq, ht]


private def packOps (registers : List ℕ) : List Operation :=
  registers.flatMap fun reg => [
    .add Reg.input Reg.input Reg.input,
    .add Reg.input Reg.input reg
  ]

private def packedValue (mem : Memory) (registers : List ℕ) : ℕ :=
  (registers.map mem).foldl (fun word bit => word + word + bit) (mem Reg.input)

private theorem pack_effect (reg : List ℕ) (mem : Memory) (h : Reg.input ∉ reg) :
    (packOps reg).foldl Operation.apply mem =
      Function.update mem Reg.input (packedValue mem reg) := by
  induction reg generalizing mem with
  | nil => simp [packOps, packedValue]
  | cons i rest ih =>
    have hi : i ≠ Reg.input := fun e => h (e ▸ List.mem_cons_self)
    have hrest : Reg.input ∉ rest := fun hmem => h (List.mem_cons_of_mem _ hmem)
    let word := mem Reg.input + mem Reg.input + mem i
    let mid := Function.update mem Reg.input word
    have hmap : rest.map mid = rest.map mem := by
      apply List.map_congr_left
      intro j hj
      have hj' : j ≠ Reg.input := fun e => hrest (e ▸ hj)
      simp [mid, Function.update_of_ne hj']
    simp only [packOps, List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, Operation.apply, Function.update_self, Function.update_of_ne hi,
      Function.update_idem]
    change (packOps rest).foldl Operation.apply mid =
      Function.update mem Reg.input (packedValue mem (i :: rest))
    have hp : packedValue mid rest = packedValue mem (i :: rest) := by
      unfold packedValue
      rw [hmap, List.map_cons, List.foldl_cons]
      simp [mid, word]
    rw [ih mid hrest, hp]
    simp [mid, Function.update_idem]

private theorem pack_exec (registers : List ℕ) (mem : Memory) (h : Reg.input ∉ registers) :
    Executes Reg.jump (.linear (packOps registers)) mem
      (Function.update mem Reg.input (packedValue mem registers)) (2 * registers.length) := by
  have hlen : (packOps registers).length = 2 * registers.length := by
    simp [packOps, List.length_flatMap, Nat.mul_comm]
  simpa only [pack_effect registers mem h, hlen] using
    Executes.linear Reg.jump (packOps registers) mem

private def prefixIndices (k : ℕ) : List ℕ :=
  (List.range k).map (fun i => i + 1)

@[simp] private theorem prefixIndices_length (k : ℕ) : (prefixIndices k).length = k := by
  simp [prefixIndices]

private theorem input_not_mem_prefix (k : ℕ) : Reg.input ∉ prefixIndices k := by
  simp [prefixIndices, Reg.input]

private theorem packedValue_succ (mem : Memory) (k : ℕ) :
    packedValue mem (prefixIndices (k + 1)) =
      packedValue mem (prefixIndices k) + packedValue mem (prefixIndices k) + mem (k + 1) := by
  unfold packedValue prefixIndices
  rw [List.range_succ, List.map_append, List.map_append, List.foldl_append]
  rfl

private theorem packedValue_mod (mem : Memory) (k : ℕ) (h : mem (k + 1) ≤ 1) :
    packedValue mem (prefixIndices (k + 1)) % 2 = mem (k + 1) := by
  rw [packedValue_succ]
  omega

private theorem packedValue_half (mem : Memory) (k : ℕ) (h : mem (k + 1) ≤ 1) :
    packedValue mem (prefixIndices (k + 1)) / 2 = packedValue mem (prefixIndices k) := by
  rw [packedValue_succ]
  omega

private theorem packedValue_div (mem : Memory) (k : ℕ) (h : ∀ i, 0 < i → mem i ≤ 1) :
    packedValue mem (prefixIndices k) / 2 ^ k = mem Reg.input := by
  induction k with
  | zero => simp [packedValue, prefixIndices]
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, packedValue_half mem k (h _ (by omega)), ih]

private theorem halves_effect (mem : Memory) (reg count : ℕ) :
    (List.replicate count (Operation.half reg reg)).foldl Operation.apply mem =
      Function.update mem reg (mem reg / 2 ^ count) := by
  induction count generalizing mem with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp only [Operation.apply, Function.update_self, Function.update_idem]
    rw [Nat.div_div_eq_div_mul, pow_succ']

private def initializeHeader : Code := block [
  .linear (packOps (prefixIndices (registerCount - 1))),
  .linear [.const Reg.jump 0, .const Reg.one 1, .add Reg.vertices Reg.input Reg.jump],
  .linear (List.replicate (registerCount - 1) (Operation.half Reg.vertices Reg.vertices))
]

private theorem initializeHeader_correct (mem : Memory) (h : ∀ i, 0 < i → mem i ≤ 1) :
    ∃ out, Executes Reg.jump initializeHeader mem out (3 * registerCount) ∧
      out Reg.input = packedValue mem (prefixIndices (registerCount - 1)) ∧
      out Reg.vertices = mem Reg.input ∧ out Reg.one = 1 ∧ out Reg.jump = 0 ∧
      ∀ i, registerCount ≤ i → out i = mem i := by
  let regs := prefixIndices (registerCount - 1)
  let packed := packedValue mem regs
  let tmp := Function.update mem Reg.input packed
  let ops := [Operation.const Reg.jump 0, .const Reg.one 1, .add Reg.vertices Reg.input Reg.jump]
  let initialized := ops.foldl Operation.apply tmp
  let halves := List.replicate (registerCount - 1) (Operation.half Reg.vertices Reg.vertices)
  let out := halves.foldl Operation.apply initialized
  have hpack := pack_exec regs mem (input_not_mem_prefix _)
  have htail := Executes.seq (Executes.linear Reg.jump halves initialized) (.skip out)
  have hexec := Executes.seq hpack (Executes.seq (Executes.linear Reg.jump ops tmp) htail)
  have hdiv := packedValue_div mem (registerCount - 1) h
  have hout : out = Function.update initialized Reg.vertices (mem Reg.input) := by
    simp [out, halves, halves_effect, initialized, ops, Operation.apply, tmp, packed, regs, hdiv]
  refine ⟨out, ?_, ?_⟩
  · simpa [initializeHeader, block, regs, ops, halves, registerCount] using hexec
  · rw [hout]
    refine ⟨by simp [initialized, ops, Operation.apply, tmp, packed, regs],
      by simp, by simp [initialized, ops, Operation.apply, tmp],
      by simp [initialized, ops, Operation.apply, tmp], ?_⟩
    intro i hi
    have h0 : i ≠ Reg.input := by unfold registerCount Reg.input at *; omega
    have h1 : i ≠ Reg.vertices := by unfold registerCount Reg.vertices at *; omega
    have h2 : i ≠ Reg.one := by unfold registerCount Reg.one at *; omega
    have h3 : i ≠ Reg.jump := by unfold registerCount Reg.jump at *; omega
    simp [initialized, ops, Operation.apply, tmp, Function.update_of_ne, h0, h1, h2, h3]

private def inputLengthStart : List Operation :=
  [.const Reg.inputLength 2, .add Reg.remaining Reg.vertices Reg.jump]

private def inputLengthStep : List Operation :=
  [.add Reg.inputLength Reg.inputLength Reg.vertices, .sub Reg.remaining Reg.remaining Reg.one]

private def computeInputLength : Code :=
  .seq (.linear inputLengthStart) (.whileNonzero Reg.remaining (.linear inputLengthStep))

private theorem computeInputLength_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hone : mem Reg.one = 1) :
    ∃ out t, Executes Reg.jump computeInputLength mem out t ∧
      out Reg.inputLength = mem Reg.vertices * mem Reg.vertices + 2 ∧
      (∀ i, i ≠ Reg.inputLength → i ≠ Reg.remaining → out i = mem i) ∧
      t ≤ 4 * mem Reg.vertices + 3 := by
  let n := mem Reg.vertices
  let Inv (s : Memory) : Prop :=
    s Reg.remaining ≤ n ∧ s Reg.inputLength = (n - s Reg.remaining) * n + 2 ∧
      ∀ i, i ≠ Reg.inputLength → i ≠ Reg.remaining → s i = mem i
  let init := inputLengthStart.foldl Operation.apply mem
  have hi : init Reg.remaining = n := by simp [init, inputLengthStart, Operation.apply, hz, n]
  have hinv : Inv init := by
    refine ⟨hi.le, ?_, ?_⟩
    · rw [hi]
      simp [init, inputLengthStart, Operation.apply]
    · intro i hm hr
      simp [init, inputLengthStart, Operation.apply, Function.update_of_ne, hm, hr]
  have hb (s : Memory) (hs : Inv s) (hr : s Reg.remaining ≠ 0) :
      ∃ out t, Executes Reg.jump (.linear inputLengthStep) s out t ∧ Inv out ∧
        out Reg.jump = 0 ∧ out Reg.remaining < s Reg.remaining ∧ t ≤ 2 := by
    let out := inputLengthStep.foldl Operation.apply s
    have hone' : s Reg.one = 1 := (hs.2.2 _ (by decide) (by decide)).trans hone
    have hn' : s Reg.vertices = n := hs.2.2 _ (by decide) (by decide)
    have hrem : out Reg.remaining = s Reg.remaining - 1 := by
      simp [out, inputLengthStep, Operation.apply, hone']
    have hframe (i : ℕ) (hm : i ≠ Reg.inputLength) (hr : i ≠ Reg.remaining) :
        out i = mem i := by
      simpa [out, inputLengthStep, Operation.apply, Function.update_of_ne, hm, hr] using hs.2.2 i hm hr
    refine ⟨out, 2, Executes.linear _ _ _, ⟨?_, ?_, hframe⟩, ?_, ?_, le_rfl⟩
    · rw [hrem]
      exact (Nat.sub_le _ _).trans hs.1
    · have hd : n - (s Reg.remaining - 1) = n - s Reg.remaining + 1 := by
        have := hs.1
        omega
      rw [hrem, hd, Nat.succ_mul]
      simp [out, inputLengthStep, Operation.apply, hs.2.1, hn', Nat.add_comm]
      omega
    · exact (hframe _ (by decide) (by decide)).trans hz
    · rw [hrem]
      omega
  obtain ⟨out, t, hloop, ho, hdone, htime⟩ :=
    Executes.while_bounded Reg.jump Reg.remaining (.linear inputLengthStep) Inv
      (fun s => s Reg.remaining) 2 hb init hinv
  refine ⟨out, 2+t, .seq (Executes.linear _ _ _) hloop, ?_, ho.2.2, ?_⟩
  · simpa [hdone, n] using ho.2.1
  · change t ≤ init Reg.remaining * (2 + 2) + 1 at htime
    rw [hi] at htime
    dsimp [n] at htime
    omega

private def reserveOps : List Operation := [
  .const Reg.stride registerCount,
  .add Reg.stride Reg.stride Reg.inputLength,
  .add Reg.matrix Reg.stride Reg.jump,
  .add Reg.buffer Reg.matrix Reg.stride,
  .add Reg.counts Reg.buffer Reg.stride
]

private def reserveInput : Code := .linear reserveOps

private theorem reserveInput_correct (mem : Memory) (hz : mem Reg.jump = 0) :
    let base := registerCount + mem Reg.inputLength
    ∃ out, Executes Reg.jump reserveInput mem out 5 ∧
      out Reg.matrix = base ∧ out Reg.buffer = 2 * base ∧ out Reg.counts = 3 * base ∧
      ∀ i, i ≠ Reg.stride → i ≠ Reg.matrix → i ≠ Reg.buffer → i ≠ Reg.counts →
        out i = mem i := by
  let out := reserveOps.foldl Operation.apply mem
  refine ⟨out, Executes.linear _ _ _, ?_, ?_, ?_, ?_⟩
  · simp [out, reserveOps, Operation.apply, hz]
  · simp [out, reserveOps, Operation.apply, hz]
    omega
  · simp [out, reserveOps, Operation.apply, hz]
    omega
  · intro i hStride hMatrix hBuffer hCounts
    simp [out, reserveOps, Operation.apply, Function.update_of_ne, hStride, hMatrix, hBuffer, hCounts]

private def copyTailStart : List Operation :=
  [.const Reg.index registerCount, .sub Reg.remaining Reg.inputLength Reg.index]

private def copyTailStep : List Operation := [
  .load Reg.value Reg.index,
  .add Reg.pointer Reg.matrix Reg.index,
  .store Reg.pointer Reg.value,
  .add Reg.index Reg.index Reg.one,
  .sub Reg.remaining Reg.remaining Reg.one
]

private def copyTail : Code :=
  .seq (.linear copyTailStart) (.whileNonzero Reg.remaining (.linear copyTailStep))

private theorem copyTailStep_effect (mem : Memory)
    (hlarge : registerCount ≤ mem Reg.matrix + mem Reg.index) (hone : mem Reg.one = 1) :
    let dest := mem Reg.matrix + mem Reg.index
    let value := mem (mem Reg.index)
    copyTailStep.foldl Operation.apply mem =
      Function.update
        (Function.update
          (Function.update (Function.update (Function.update mem Reg.value value) Reg.pointer dest)
            dest value)
          Reg.index (mem Reg.index + 1))
        Reg.remaining (mem Reg.remaining - 1) := by
  have hI : Reg.index ≠ mem Reg.matrix + mem Reg.index := by
    unfold registerCount Reg.index at *
    omega
  have hO : Reg.one ≠ mem Reg.matrix + mem Reg.index := by
    unfold registerCount Reg.one at *
    omega
  have hR : Reg.remaining ≠ mem Reg.matrix + mem Reg.index := by
    unfold registerCount Reg.remaining at *
    omega
  simp [copyTailStep, Operation.apply, Function.update_of_ne, hI, hO, hR, hone]

private theorem copyTail_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hone : mem Reg.one = 1) (hbase : registerCount ≤ mem Reg.matrix)
    (hlen : mem Reg.inputLength ≤ mem Reg.matrix) :
    let base := mem Reg.matrix
    let len := mem Reg.inputLength
    ∃ out t, Executes Reg.jump copyTail mem out t ∧
      (∀ i, registerCount ≤ i → i < len → out (base + i) = mem i) ∧
      (∀ i, i ≠ Reg.remaining → i ≠ Reg.index → i ≠ Reg.pointer → i ≠ Reg.value →
        (i < base + registerCount ∨ base + max len registerCount ≤ i) → out i = mem i) ∧
      t ≤ 7 * len + 3 := by
  let base := mem Reg.matrix
  let len := mem Reg.inputLength
  let last := max len registerCount
  change registerCount ≤ base at hbase
  change len ≤ base at hlen
  have hlast : last ≤ base := max_le hlen hbase
  let frame (s : Memory) (stop : ℕ) :=
    ∀ i, i ≠ Reg.remaining → i ≠ Reg.index → i ≠ Reg.pointer → i ≠ Reg.value →
      (i < base + registerCount ∨ base + stop ≤ i) → s i = mem i
  let Inv (s : Memory) :=
    registerCount ≤ s Reg.index ∧ s Reg.index ≤ last ∧ s Reg.remaining = last - s Reg.index ∧
    (∀ i, registerCount ≤ i → i < s Reg.index → s (base + i) = mem i) ∧ frame s (s Reg.index)
  let start := copyTailStart.foldl Operation.apply mem
  have hstartIndex : start Reg.index = registerCount := by
    simp [start, copyTailStart, Operation.apply]
  have hstartRemaining : start Reg.remaining = len - registerCount := by
    simp [start, copyTailStart, Operation.apply, len]
  have hstartInv : Inv start := by
    refine ⟨hstartIndex.ge, by rw [hstartIndex]; exact le_max_right _ _, ?_, ?_, ?_⟩
    · rw [hstartRemaining, hstartIndex]
      dsimp [last]
      omega
    · intro i hi hlt
      rw [hstartIndex] at hlt
      omega
    · intro i hr hi hp hv _
      simp [start, copyTailStart, Operation.apply, Function.update_of_ne, hi, hr]
  have readFixed (s : Memory) (hs : Inv s) (i : ℕ) (hi : i < registerCount)
      (hr : i ≠ Reg.remaining) (hj : i ≠ Reg.index) (hp : i ≠ Reg.pointer)
      (hv : i ≠ Reg.value) : s i = mem i :=
    hs.2.2.2.2 i hr hj hp hv (Or.inl (by omega))
  have hbody (s : Memory) (hs : Inv s) (hr : s Reg.remaining ≠ 0) :
      ∃ out t, Executes Reg.jump (.linear copyTailStep) s out t ∧ Inv out ∧
        out Reg.jump = 0 ∧ out Reg.remaining < s Reg.remaining ∧ t ≤ 5 := by
    let i := s Reg.index
    have hidx : registerCount ≤ i := hs.1
    have hi : i < last := by have := hs.2.2.1; omega
    have hmatrix : s Reg.matrix = base :=
      readFixed s hs _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsOne := (readFixed s hs Reg.one (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hone
    have hsrc : s i = mem i := by
      refine hs.2.2.2.2 _ ?_ ?_ ?_ ?_ (Or.inl (by omega))
      · unfold registerCount Reg.remaining at *; omega
      · unfold registerCount Reg.index at *; omega
      · unfold registerCount Reg.pointer at *; omega
      · unfold registerCount Reg.value at *; omega
    let out := copyTailStep.foldl Operation.apply s
    have heffect : out =
        Function.update
          (Function.update
            (Function.update (Function.update (Function.update s Reg.value (mem i))
              Reg.pointer (base + i)) (base + i) (mem i))
            Reg.index (i + 1))
          Reg.remaining (s Reg.remaining - 1) := by
      have hh : registerCount ≤ s Reg.matrix + s Reg.index := by
        rw [hmatrix]
        omega
      simpa [out, hmatrix, i, hsrc] using copyTailStep_effect s hh hsOne
    have houtIndex : out Reg.index = i + 1 := by rw [heffect]; simp
    have houtRemaining : out Reg.remaining = s Reg.remaining - 1 := by rw [heffect]; simp
    have hcopyNew (a : ℕ) (ha : base ≤ a) : out a = if a = base + i then mem i else s a := by
      have hr' : a ≠ Reg.remaining := by unfold registerCount Reg.remaining at *; omega
      have hi' : a ≠ Reg.index := by unfold registerCount Reg.index at *; omega
      have hp' : a ≠ Reg.pointer := by unfold registerCount Reg.pointer at *; omega
      have hv' : a ≠ Reg.value := by unfold registerCount Reg.value at *; omega
      rw [heffect]
      simp only [Function.update_of_ne hr', Function.update_of_ne hi']
      by_cases he : a = base + i <;> simp [Function.update_of_ne, hp', hv', he]
    have hOutFrame : frame out (out Reg.index) := by
      intro a hr' hi' hp' hv' ha
      rw [houtIndex] at ha
      have hne : a ≠ base + i := by omega
      have ha' : a < base + registerCount ∨ base + s Reg.index ≤ a := by
        change a < base + registerCount ∨ base + i ≤ a
        omega
      rw [heffect]
      simp [Function.update_of_ne, hr', hi', hp', hv', hne, hs.2.2.2.2 a hr' hi' hp' hv' ha']
    refine ⟨out, 5, Executes.linear _ _ _, ⟨?_, ?_, ?_, ?_, hOutFrame⟩, ?_, ?_, le_rfl⟩
    · rw [houtIndex]; omega
    · rw [houtIndex]; omega
    · rw [houtRemaining, houtIndex]
      have := hs.2.2.1
      change s Reg.remaining - 1 = last - (s Reg.index + 1)
      omega
    · intro j hj hlt
      rw [houtIndex] at hlt
      rw [hcopyNew _ (by omega)]
      by_cases he : j = i
      · subst j; simp
      · simp [he, hs.2.2.2.1 j hj (by change j < i; omega)]
    · exact (hOutFrame _ (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by unfold registerCount Reg.jump; omega))).trans hz
    · rw [houtRemaining]; omega
  obtain ⟨out, t, he, hInv, hzero, htime⟩ :=
    Executes.while_bounded Reg.jump Reg.remaining (.linear copyTailStep) Inv
      (fun s => s Reg.remaining) 5 hbody start hstartInv
  have hend : out Reg.index = last := by
    have := hInv.2.1
    have := hInv.2.2.1
    omega
  refine ⟨out, 2 + t, .seq (Executes.linear _ _ _) he, ?_, ?_, ?_⟩
  · intro i hi hlt
    exact hInv.2.2.2.1 i hi (by rw [hend]; exact hlt.trans_le (le_max_left _ _))
  · simpa [hend, frame, last] using hInv.2.2.2.2
  · change t ≤ start Reg.remaining * (5 + 2) + 1 at htime
    rw [hstartRemaining] at htime
    omega

private def restoreOps (i : ℕ) : List Operation :=
  [.const Reg.pointer i, .add Reg.pointer Reg.matrix Reg.pointer, .store Reg.pointer Reg.bit]

private def restoreOne (i : ℕ) : Code :=
  .seq (readBit Reg.input Reg.bit) (.linear (restoreOps i))

private def restorePrefix (k : ℕ) : Code :=
  block ((List.range k).reverse.map fun i => restoreOne (i + 1))

private theorem restorePrefix_succ (k : ℕ) :
    restorePrefix (k + 1) = .seq (restoreOne (k + 1)) (restorePrefix k) := by
  simp [restorePrefix, List.range_succ, block]

private theorem restoreOne_correct (mem : Memory) (i : ℕ) (hz : mem Reg.jump = 0)
    (hbase : registerCount ≤ mem Reg.matrix) :
    ∃ out, Executes Reg.jump (restoreOne i) mem out 7 ∧
      out Reg.input = mem Reg.input / 2 ∧
      out (mem Reg.matrix + i) = mem Reg.input % 2 ∧
      ∀ a, a ≠ Reg.input → a ≠ Reg.bit → a ≠ Reg.pointer → a ≠ Reg.quotient →
        a ≠ Reg.twice → a ≠ mem Reg.matrix + i → out a = mem a := by
  obtain ⟨mid, he, hinput, hbit, hframe⟩ :=
    readBit_correct mem Reg.input Reg.bit (by decide) (by decide) hz
  let out := (restoreOps i).foldl Operation.apply mid
  have hmatrix : mid Reg.matrix = mem Reg.matrix :=
    hframe _ (by decide) (by decide) (by decide) (by decide)
  have hlarge : registerCount ≤ mem Reg.matrix + i := by omega
  have h0 : Reg.input ≠ mem Reg.matrix + i := by unfold registerCount Reg.input at *; omega
  have heffect :
      out = Function.update
        (Function.update mid Reg.pointer (mem Reg.matrix + i))
        (mem Reg.matrix + i) (mem Reg.input % 2) := by
    simp [out, restoreOps, Operation.apply, hmatrix, hbit, Function.update_idem]
  refine ⟨out, .seq he (Executes.linear _ _ _), ?_, ?_, ?_⟩
  · rw [heffect]
    simp [h0, Function.update_of_ne, hinput]
  · rw [heffect]
    simp
  · intro a hI hB hP hQ hT hD
    rw [heffect]
    simp [Function.update_of_ne, hP, hD, hframe a hI hB hQ hT]

private theorem restorePrefix_correct (source : Memory) (hbits : ∀ i, 0 < i → source i ≤ 1)
    (k : ℕ) (mem : Memory) (hz : mem Reg.jump = 0) (hbase : registerCount ≤ mem Reg.matrix)
    (hpack : mem Reg.input = packedValue source (prefixIndices k)) :
    ∃ out, Executes Reg.jump (restorePrefix k) mem out (7*k) ∧
      out Reg.input = source Reg.input ∧
      (∀ i, 0 < i → i ≤ k → out (mem Reg.matrix + i) = source i) ∧
      ∀ i, i ≠ Reg.input → i ≠ Reg.bit → i ≠ Reg.pointer → i ≠ Reg.quotient →
        i ≠ Reg.twice → (i ≤ mem Reg.matrix ∨ mem Reg.matrix + k < i) → out i = mem i := by
  induction k generalizing mem with
  | zero =>
    refine ⟨mem, ?_, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
    · exact .skip mem
    · simpa [packedValue, prefixIndices] using hpack
    · omega
  | succ k ih =>
    obtain ⟨mid, hstep, hhalf, hbit, hframe⟩ := restoreOne_correct mem (k+1) hz hbase
    have hlarge : registerCount ≤ mem Reg.matrix + (k+1) := by omega
    have hz' : mid Reg.jump = 0 := by
      rw [hframe _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold registerCount Reg.jump at *; omega)]
      exact hz
    have hmatrix : mid Reg.matrix = mem Reg.matrix :=
      hframe _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by
          change 38 ≤ mem Reg.matrix at hbase
          change 5 ≠ mem Reg.matrix + (k + 1)
          omega)
    have hmidPack : mid Reg.input = packedValue source (prefixIndices k) := by
      rw [hhalf, hpack, packedValue_half _ _ (hbits _ (by omega))]
    obtain ⟨out, hrest, hn, hvalues, hrestFrame⟩ :=
      ih mid hz' (hmatrix.symm ▸ hbase) hmidPack
    refine ⟨out, ?_, hn, ?_, ?_⟩
    · rw [restorePrefix_succ]
      convert Executes.seq hstep hrest using 1
      omega
    · intro i hi hle
      by_cases he : i ≤ k
      · simpa [hmatrix] using hvalues i hi he
      · have hi' : i = k+1 := by omega
        subst i
        let addr := mem Reg.matrix + (k+1)
        change out addr = source (k+1)
        have hAddr : out addr = mid addr := by
          refine hrestFrame _ ?_ ?_ ?_ ?_ ?_ (Or.inr (by rw [hmatrix]; dsimp [addr]; omega))
          all_goals unfold registerCount Reg.input Reg.bit Reg.pointer Reg.quotient Reg.twice at *
          all_goals change 38 ≤ addr at hlarge
          all_goals omega
        rw [hAddr]
        change mid (mem Reg.matrix + (k+1)) = _
        rw [hbit, hpack, packedValue_mod _ _ (hbits _ (by omega))]
    · intro i hi hb hp hq ht hloc
      have hloc' : i ≤ mid Reg.matrix ∨ mid Reg.matrix + k < i := by rw [hmatrix]; omega
      exact (hrestFrame i hi hb hp hq ht hloc').trans (hframe i hi hb hp hq ht (by omega))

private def readTagOps : List Operation :=
  [.add Reg.pointer Reg.matrix Reg.one, .load Reg.closed Reg.pointer]

private def readTag : Code := .linear readTagOps

private theorem readTag_correct (mem : Memory) (hone : mem Reg.one = 1)
    (hbase : registerCount ≤ mem Reg.matrix) :
    ∃ out, Executes Reg.jump readTag mem out 2 ∧
      out Reg.closed = mem (mem Reg.matrix + 1) ∧
      ∀ i, i ≠ Reg.pointer → i ≠ Reg.closed → out i = mem i := by
  let out := readTagOps.foldl Operation.apply mem
  refine ⟨out, Executes.linear _ _ _, ?_, ?_⟩
  · have hne : mem Reg.matrix + 1 ≠ Reg.pointer := by
      change 38 ≤ mem Reg.matrix at hbase
      change mem Reg.matrix + 1 ≠ 11
      omega
    simp [out, readTagOps, Operation.apply, hone, Function.update_of_ne hne]
  · intro i hp hc
    simp [out, readTagOps, Operation.apply, Function.update_of_ne, hp, hc]

/-- Preserve the low input cells while freeing the fixed working registers. -/
def prepareInput : Code := block [
  initializeHeader,
  computeInputLength,
  reserveInput,
  copyTail,
  restorePrefix (registerCount - 1),
  readTag
]

/-- The working registers and the relocated matrix after reading the input. -/
structure PreparedInput (source out : Memory) : Prop where
  vertices : out Reg.vertices = source Reg.input
  one : out Reg.one = 1
  jump : out Reg.jump = 0
  length : out Reg.inputLength = source Reg.input * source Reg.input + 2
  matrix : out Reg.matrix = registerCount + out Reg.inputLength
  buffer : out Reg.buffer = 2 * out Reg.matrix
  counts : out Reg.counts = 3 * out Reg.matrix
  closed : out Reg.closed = source 1
  copied : ∀ i, 0 < i → i < out Reg.inputLength → out (out Reg.matrix + i) = source i
  frame : ∀ i, 2 * out Reg.matrix ≤ i → out i = source i

theorem prepareInput_correct (source : Memory) (hbits : ∀ i, 0 < i → source i ≤ 1) :
    ∃ out t, Executes Reg.jump prepareInput source out t ∧ PreparedInput source out ∧
      t ≤ 400 + 4 * source Reg.input + 7 * (source Reg.input * source Reg.input + 2) := by
  let n := source Reg.input
  let len := n * n + 2
  let base := registerCount + len
  obtain ⟨header, hheader, hpacked, hn, hone, hjump, hHeaderFrame⟩ :=
    initializeHeader_correct source hbits
  obtain ⟨sized, ts, hsizeRun, hlen, hSizeFrame, hSizeTime⟩ :=
    computeInputLength_correct header hjump hone
  have hsizedLen : sized Reg.inputLength = len := by rw [hlen, hn]
  have hsizeJump := (hSizeFrame Reg.jump (by decide) (by decide)).trans hjump
  obtain ⟨reserved, hResRun, hmatrix, hbuffer, hcounts, hResFrame⟩ :=
    reserveInput_correct sized hsizeJump
  have hbase : reserved Reg.matrix = base := by rw [hmatrix, hsizedLen]
  have hreservedLen := (hResFrame Reg.inputLength (by decide) (by decide) (by decide)
    (by decide)).trans hsizedLen
  have hreservedJump := (hResFrame Reg.jump (by decide) (by decide) (by decide)
    (by decide)).trans hsizeJump
  have hreservedOne := (hResFrame Reg.one (by decide) (by decide) (by decide) (by decide)).trans
    ((hSizeFrame Reg.one (by decide) (by decide)).trans hone)
  have hreservePacked := (hResFrame Reg.input (by decide) (by decide) (by decide) (by decide)).trans
    ((hSizeFrame Reg.input (by decide) (by decide)).trans hpacked)
  have hbaseLower : registerCount ≤ base := by dsimp [base]; omega
  obtain ⟨copied, tc, hCopyRun, hCopied, hCopyFrame, hCopyTime⟩ := copyTail_correct reserved
    hreservedJump hreservedOne (by rw [hbase]; exact hbaseLower)
    (by rw [hbase, hreservedLen]; dsimp [base]; omega)
  have htailKeep (i : ℕ) (hi : i ≤ 7) : copied i = reserved i := by
    apply hCopyFrame i <;> unfold Reg.remaining Reg.index Reg.pointer Reg.value registerCount at *
    all_goals omega
  have hcopyBase : copied Reg.matrix = base := (htailKeep _ (by decide)).trans hbase
  have hcopyJump := (htailKeep Reg.jump (by decide)).trans hreservedJump
  have hcopyPack := (htailKeep Reg.input (by decide)).trans hreservePacked
  obtain ⟨restored, hRestoreRun, _, hRestored, hRestoreFrame⟩ :=
    restorePrefix_correct source hbits (registerCount - 1) copied hcopyJump
      (by rw [hcopyBase]; exact hbaseLower) hcopyPack
  have hrestoreKeep (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 7) : restored i = copied i := by
    apply hRestoreFrame i
    · unfold Reg.input; omega
    · unfold Reg.bit; omega
    · unfold Reg.pointer; omega
    · unfold Reg.quotient; omega
    · unfold Reg.twice; omega
    · rw [hcopyBase]; exact Or.inl (by unfold registerCount at hbaseLower; omega)
  have hrestoreOne := (hrestoreKeep Reg.one (by decide)).trans
    ((htailKeep _ (by decide)).trans hreservedOne)
  obtain ⟨out, hTagRun, hTag, hTagFrame⟩ := readTag_correct restored hrestoreOne (by rw [hrestoreKeep _ (by decide), hcopyBase]; exact hbaseLower)
  have hf : ∀ i, 1 ≤ i ∧ i ≤ 7 → out i = reserved i := by
    intro i hi
    have hp : i ≠ Reg.pointer := by unfold Reg.pointer; omega
    have hc : i ≠ Reg.closed := by unfold Reg.closed; omega
    exact (hTagFrame i hp hc).trans ((hrestoreKeep i hi).trans (htailKeep i hi.2))
  have houtMatrix : out Reg.matrix = base := (hf _ (by decide)).trans hbase
  have houtLen : out Reg.inputLength = len := (hf _ (by decide)).trans hreservedLen
  have hrestBase : restored Reg.matrix = base := (hrestoreKeep _ (by decide)).trans hcopyBase
  have hbeforeCopy (i : ℕ) (hi : registerCount ≤ i) : reserved i = source i := by
    have h1 : i ≠ Reg.stride := by unfold registerCount Reg.stride at *; omega
    have h2 : i ≠ Reg.matrix := by unfold registerCount Reg.matrix at *; omega
    have h3 : i ≠ Reg.buffer := by unfold registerCount Reg.buffer at *; omega
    have h4 : i ≠ Reg.counts := by unfold registerCount Reg.counts at *; omega
    have h5 : i ≠ Reg.inputLength := by unfold registerCount Reg.inputLength at *; omega
    have h6 : i ≠ Reg.remaining := by unfold registerCount Reg.remaining at *; omega
    exact (hResFrame i h1 h2 h3 h4).trans ((hSizeFrame i h5 h6).trans (hHeaderFrame i hi))
  have hafterRestore (i : ℕ) (hi : registerCount ≤ i)
      (haddr : base + (registerCount - 1) < i) : out i = copied i := by
    have h1 : i ≠ Reg.pointer := by unfold registerCount Reg.pointer at *; omega
    have h2 : i ≠ Reg.closed := by unfold registerCount Reg.closed at *; omega
    refine (hTagFrame i h1 h2).trans (hRestoreFrame i ?_ ?_ h1 ?_ ?_ (Or.inr ?_))
    · unfold registerCount Reg.input at *; omega
    · unfold registerCount Reg.bit at *; omega
    · unfold registerCount Reg.quotient at *; omega
    · unfold registerCount Reg.twice at *; omega
    · rw [hcopyBase]; exact haddr
  refine ⟨out, 3 * registerCount + (ts + (5 + (tc + (7 * (registerCount - 1) + (2 + 0))))), ?_, ?_, ?_⟩
  · exact Executes.seq hheader (Executes.seq hsizeRun (Executes.seq hResRun
      (Executes.seq hCopyRun (Executes.seq hRestoreRun (Executes.seq hTagRun (.skip out))))))
  · refine ⟨?_, (hf _ (by decide)).trans hreservedOne, (hf _ (by decide)).trans hreservedJump,
      houtLen, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hf _ (by decide)).trans
        ((hResFrame _ (by decide) (by decide) (by decide) (by decide)).trans
          ((hSizeFrame _ (by decide) (by decide)).trans hn))
    · rw [houtMatrix, houtLen]
    · rw [hf Reg.buffer (by decide), hbuffer, hsizedLen, houtMatrix]
    · rw [hf Reg.counts (by decide), hcounts, hsizedLen, houtMatrix]
    · rw [hTag, hrestBase]
      simpa [hcopyBase] using hRestored 1 (by decide) (by decide)
    · intro i hpos hlt
      rw [houtMatrix]
      rw [houtLen] at hlt
      by_cases hi : i < registerCount
      · have hp : base + i ≠ Reg.pointer := by unfold registerCount Reg.pointer at *; omega
        have hc : base + i ≠ Reg.closed := by unfold registerCount Reg.closed at *; omega
        rw [hTagFrame _ hp hc]
        simpa [hcopyBase] using hRestored i hpos (by omega)
      · rw [hafterRestore _ (by omega) (by omega)]
        have hCopy := hCopied i (by omega) (by rw [hreservedLen]; exact hlt)
        rw [hbase] at hCopy
        exact hCopy.trans (hbeforeCopy _ (by omega))
    · intro i hi
      rw [houtMatrix] at hi
      have hr : registerCount ≤ i := by omega
      have hc : copied i = reserved i := by
        refine hCopyFrame i ?_ ?_ ?_ ?_ (Or.inr ?_)
        · unfold registerCount Reg.remaining at *; omega
        · unfold registerCount Reg.index at *; omega
        · unfold registerCount Reg.pointer at *; omega
        · unfold registerCount Reg.value at *; omega
        · rw [hbase, hreservedLen]
          have : max len registerCount ≤ base := max_le (by dsimp [base]; omega) hbaseLower
          omega
      exact (hafterRestore i hr (by omega)).trans (hc.trans (hbeforeCopy i hr))
  · rw [hn] at hSizeTime
    rw [hreservedLen] at hCopyTime
    unfold registerCount
    change 3 * 38 + (ts + (5 + (tc + (7 * (38 - 1) + (2 + 0))))) ≤ 400 + 4 * n + 7 * len
    omega

private def bitValue (b : Bool) : ℕ := if b then 1 else 0

private def closureReadOps : List Operation := [
  .add Reg.pointer Reg.matrix Reg.rowOffset,
  .add Reg.pointer Reg.pointer Reg.index,
  .load Reg.oldEdge Reg.pointer,
  .add Reg.pointer Reg.matrix Reg.pivotOffset,
  .add Reg.pointer Reg.pointer Reg.index,
  .load Reg.fromPivot Reg.pointer,
  .add Reg.value Reg.toPivot Reg.fromPivot,
  .sub Reg.value Reg.value Reg.one,
  .add Reg.value Reg.value Reg.oldEdge
]

private def closureWriteOps : List Operation := [
  .add Reg.pointer Reg.buffer Reg.rowOffset,
  .add Reg.pointer Reg.pointer Reg.index,
  .store Reg.pointer Reg.value,
  .add Reg.index Reg.index Reg.one,
  .sub Reg.remaining Reg.remaining Reg.one
]

private def normalizeBit : Code := .ifZero Reg.value .skip (set Reg.value 1)

private theorem normalizeBit_correct (mem : Memory) (hz : mem Reg.jump = 0) :
    ∃ out t, Executes Reg.jump normalizeBit mem out t ∧
      out Reg.value = (if mem Reg.value = 0 then 0 else 1) ∧
      (∀ i, i ≠ Reg.value → out i = mem i) ∧ t ≤ 3 := by
  by_cases hv : mem Reg.value = 0
  · exact ⟨mem, 1, Executes.ifYes hv (.skip mem), by simp [hv], fun _ _ => rfl, by decide⟩
  · let out := Operation.apply mem (.const Reg.value 1)
    have hframe (i : ℕ) (hi : i ≠ Reg.value) : out i = mem i := by
      simp [out, Operation.apply, Function.update_of_ne hi]
    exact ⟨out, 3, Executes.ifNo hv (.op _ _) ((hframe _ (by decide)).trans hz),
      by simp [out, Operation.apply, hv], hframe, le_rfl⟩

private theorem normalize_closure_bit (old toPivot fromPivot : Bool) :
    (if (bitValue toPivot + bitValue fromPivot - 1) + bitValue old = 0 then 0 else 1) =
      bitValue (old || (toPivot && fromPivot)) := by
  cases old <;> cases toPivot <;> cases fromPivot <;> decide

private def closeCell : Code :=
  .seq (.linear closureReadOps) (.seq normalizeBit (.linear closureWriteOps))

private def closureWrites : List ℕ :=
  [Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index, Reg.remaining]

private theorem closeCell_correct (mem : Memory) (old toPivot fromPivot : Bool)
    (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1)
    (hMatrix : registerCount ≤ mem Reg.matrix) (hBuffer : registerCount ≤ mem Reg.buffer)
    (hOld : mem (mem Reg.matrix + mem Reg.rowOffset + mem Reg.index) = bitValue old)
    (hTo : mem Reg.toPivot = bitValue toPivot)
    (hFrom : mem (mem Reg.matrix + mem Reg.pivotOffset + mem Reg.index) = bitValue fromPivot) :
    let dest := mem Reg.buffer + mem Reg.rowOffset + mem Reg.index
    ∃ out t, Executes Reg.jump closeCell mem out t ∧
      out dest = bitValue (old || (toPivot && fromPivot)) ∧
      out Reg.index = mem Reg.index + 1 ∧ out Reg.remaining = mem Reg.remaining - 1 ∧
      (∀ i, i ∉ closureWrites →
        i ≠ dest → out i = mem i) ∧ t ≤ 17 := by
  let read := closureReadOps.foldl Operation.apply mem
  have hOldPtr : mem Reg.matrix + mem Reg.rowOffset + mem Reg.index ≠ Reg.pointer := by
    change 38 ≤ mem Reg.matrix at hMatrix
    change _ ≠ 11
    omega
  have hFromPtr : mem Reg.matrix + mem Reg.pivotOffset + mem Reg.index ≠ Reg.pointer := by
    change 38 ≤ mem Reg.matrix at hMatrix
    change _ ≠ 11
    omega
  have hFromOld : mem Reg.matrix + mem Reg.pivotOffset + mem Reg.index ≠ Reg.oldEdge := by
    change 38 ≤ mem Reg.matrix at hMatrix
    change _ ≠ 23
    omega
  have hread : read Reg.value = (bitValue toPivot + bitValue fromPivot - 1) + bitValue old := by
    simp [read, closureReadOps, Operation.apply, Function.update_of_ne, hOldPtr, hFromPtr,
      hFromOld, hOld, hTo, hFrom, hone, Function.update_idem]
  have hReadKeep (i : ℕ) (hp : i ≠ Reg.pointer) (ho : i ≠ Reg.oldEdge)
      (hf : i ≠ Reg.fromPivot) (hv : i ≠ Reg.value) : read i = mem i := by
    simp [read, closureReadOps, Operation.apply, Function.update_of_ne, hp, ho, hf, hv]
  have hreadJump := (hReadKeep Reg.jump (by decide) (by decide) (by decide) (by decide)).trans hz
  obtain ⟨norm, t, hNormRun, hNormValue, hNormKeep, hNormTime⟩ :=
    normalizeBit_correct read hreadJump
  have hbit : norm Reg.value = bitValue (old || (toPivot && fromPivot)) := by
    rw [hNormValue, hread, normalize_closure_bit]
  have hkeep (i : ℕ) (hp : i ≠ Reg.pointer) (ho : i ≠ Reg.oldEdge)
      (hf : i ≠ Reg.fromPivot) (hv : i ≠ Reg.value) : norm i = mem i :=
    (hNormKeep i hv).trans (hReadKeep i hp ho hf hv)
  have hbuf := hkeep Reg.buffer (by decide) (by decide) (by decide) (by decide)
  have hrow := hkeep Reg.rowOffset (by decide) (by decide) (by decide) (by decide)
  have hindex := hkeep Reg.index (by decide) (by decide) (by decide) (by decide)
  have hremaining := hkeep Reg.remaining (by decide) (by decide) (by decide) (by decide)
  have hOne := (hkeep Reg.one (by decide) (by decide) (by decide) (by decide)).trans hone
  let dest := mem Reg.buffer + mem Reg.rowOffset + mem Reg.index
  have hd : 38 ≤ dest := by change 38 ≤ mem Reg.buffer at hBuffer; dsimp [dest]; omega
  have hdi : Reg.index ≠ dest := by change 10 ≠ dest; omega
  have hdr : Reg.remaining ≠ dest := by change 9 ≠ dest; omega
  have hdo : Reg.one ≠ dest := by change 2 ≠ dest; omega
  let out := closureWriteOps.foldl Operation.apply norm
  have hwrite : out =
      Function.update
        (Function.update
          (Function.update (Function.update norm Reg.pointer dest) dest
            (bitValue (old || (toPivot && fromPivot))))
          Reg.index (mem Reg.index + 1))
        Reg.remaining (mem Reg.remaining - 1) := by
    simp [out, closureWriteOps, Operation.apply, hbuf, hrow, hindex, hremaining, hOne, hbit,
      dest, Function.update_of_ne, hdi, hdr, hdo, Function.update_idem]
  refine ⟨out, 9 + (t + 5), Executes.seq (Executes.linear _ _ _)
    (Executes.seq hNormRun (Executes.linear _ _ _)), ?_, ?_, ?_, ?_, by omega⟩
  · change out dest = _
    rw [hwrite]
    simp [Function.update_of_ne, hdi.symm, hdr.symm]
  · rw [hwrite]
    simp
  · rw [hwrite]
    simp
  · intro i hreg hi
    simp only [closureWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
    obtain ⟨hp, ho, hf, hv, hj, hr⟩ := hreg
    change i ≠ dest at hi
    rw [hwrite]
    simp [Function.update_of_ne, hp, hj, hr, hi, hkeep i hp ho hf hv]

private def closeCells : Code := .whileNonzero Reg.remaining closeCell

/-- The inner loop copies the pivot update for one row. Both rows it reads are disjoint from the
destination row. -/
private theorem closeCells_correct (mem : Memory) {n : ℕ} (old fromPivot : Fin n → Bool)
    (toPivot : Bool) (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1)
    (hm : registerCount ≤ mem Reg.matrix) (hb : registerCount ≤ mem Reg.buffer)
    (hi : mem Reg.index = 0) (hr : mem Reg.remaining = n)
    (hTo : mem Reg.toPivot = bitValue toPivot)
    (hOld : ∀ c, mem (mem Reg.matrix + mem Reg.rowOffset + c.val) = bitValue (old c))
    (hFrom : ∀ c, mem (mem Reg.matrix + mem Reg.pivotOffset + c.val) = bitValue (fromPivot c))
    (hDisjoint : ∀ c d : Fin n,
      mem Reg.matrix + mem Reg.rowOffset + c.val ≠ mem Reg.buffer + mem Reg.rowOffset + d.val ∧
      mem Reg.matrix + mem Reg.pivotOffset + c.val ≠ mem Reg.buffer + mem Reg.rowOffset + d.val) :
    let start := mem Reg.buffer + mem Reg.rowOffset
    ∃ out t, Executes Reg.jump closeCells mem out t ∧
      (∀ c : Fin n,
        out (start + c.val) = bitValue (old c || (toPivot && fromPivot c))) ∧
      (∀ a, a ∉ closureWrites → (∀ c : Fin n, a ≠ start + c.val) → out a = mem a) ∧
      t ≤ 19 * n + 1 := by
  let start := mem Reg.buffer + mem Reg.rowOffset
  have hstart : registerCount ≤ start := by dsimp [start]; omega
  let Frame (j : ℕ) (s : Memory) :=
    ∀ a, a ∉ closureWrites → (∀ k < j, a ≠ start + k) → s a = mem a
  let Inv (j : ℕ) (s : Memory) :=
    s Reg.index = j ∧ s Reg.remaining = n - j ∧
      (∀ c : Fin n, c.val < j → s (start + c.val) = bitValue (old c || (toPivot && fromPivot c))) ∧
      Frame j s
  have low (j : ℕ) (s : Memory) (h : Inv j s) (a : ℕ)
      (ha : a < registerCount) (hReg : a ∉ closureWrites) : s a = mem a :=
    h.2.2.2 a hReg (fun _ _ => by omega)
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump closeCell s out t ∧
        Inv (j + 1) out ∧ out Reg.jump = 0 ∧ t ≤ 17 := by
    let c : Fin n := ⟨j, hj⟩
    have eqLow (a : ℕ) (ha : a < registerCount) (hReg : a ∉ closureWrites) : s a = mem a :=
      low j s hs a ha hReg
    have hsM := eqLow Reg.matrix (by decide) (by decide)
    have hsB := eqLow Reg.buffer (by decide) (by decide)
    have hsR := eqLow Reg.rowOffset (by decide) (by decide)
    have hsP := eqLow Reg.pivotOffset (by decide) (by decide)
    have hsJ := (eqLow Reg.jump (by decide) (by decide)).trans hz
    have hs1 := (eqLow Reg.one (by decide) (by decide)).trans hone
    have hsTo := (eqLow Reg.toPivot (by decide) (by decide)).trans hTo
    have hsOld : s (s Reg.matrix + s Reg.rowOffset + s Reg.index) = bitValue (old c) := by
      rw [hsM, hsR, hs.1]
      refine (hs.2.2.2 _ ?_ ?_).trans (hOld c)
      · simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
          Reg.remaining]
        change 38 ≤ mem Reg.matrix at hm
        omega
      · exact fun k hk => (hDisjoint c ⟨k, hk.trans hj⟩).1
    have hsFrom : s (s Reg.matrix + s Reg.pivotOffset + s Reg.index) = bitValue (fromPivot c) := by
      rw [hsM, hsP, hs.1]
      refine (hs.2.2.2 _ ?_ ?_).trans (hFrom c)
      · simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
          Reg.remaining]
        change 38 ≤ mem Reg.matrix at hm
        omega
      · exact fun k hk => (hDisjoint c ⟨k, hk.trans hj⟩).2
    obtain ⟨out, t, he, hWrite, hIndex, hRemaining, hKeep, hTime⟩ :=
      closeCell_correct s (old c) toPivot (fromPivot c) hsJ hs1 (by rw [hsM]; exact hm)
        (by rw [hsB]; exact hb) hsOld hsTo hsFrom
    have hdest : s Reg.buffer + s Reg.rowOffset + s Reg.index = start + j := by
      rw [hsB, hsR, hs.1]
    rw [hdest] at hWrite hKeep
    have keep (a : ℕ) (hReg : a ∉ closureWrites) (ha : a ≠ start + j) : out a = s a :=
      hKeep a hReg ha
    refine ⟨out, t, he, ⟨hIndex.trans (congrArg (· + 1) hs.1), ?_, ?_, ?_⟩,
      (keep _ (by decide) (by unfold Reg.jump registerCount at *; omega)).trans hsJ, hTime⟩
    · rw [hRemaining, hs.2.1]; omega
    · intro col hcol
      by_cases he : col.val = j
      · have hc : col = c := Fin.ext he
        subst col
        exact hWrite
      · have hn : start + col.val ≠ start + j := by omega
        rw [keep _ ?_ hn]
        · exact hs.2.2.1 col (by omega)
        · simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
            Reg.remaining]
          change 38 ≤ start at hstart
          omega
    · intro a ha hRange
      exact (keep a ha (hRange j (by omega))).trans
        (hs.2.2.2 a ha (fun k hk => hRange k (by omega)))
  have hInit : Inv 0 mem :=
    ⟨hi, by simpa using hr, fun _ h => by omega, fun _ _ _ => rfl⟩
  obtain ⟨out, t, he, hLast, hTime⟩ :=
    Executes.counted Reg.jump Reg.remaining n 17 closeCell Inv (fun _ _ h => h.2.1)
      step 0 mem (Nat.zero_le _) hInit
  refine ⟨out, t, he, fun c => hLast.2.2.1 c c.isLt, ?_, by simpa [Nat.mul_comm] using hTime⟩
  intro a ha hrange
  exact hLast.2.2.2 a ha (fun k hk => hrange ⟨k, hk⟩)

def matrixAddr {n : ℕ} (base : ℕ) (i j : Fin n) : ℕ :=
  base + (2 + i.val * n + j.val)

private theorem offset_lt {n : ℕ} (i j : Fin n) :
    2 + i.val * n + j.val < n * n + 2 := by
  have hi : i.val * n + j.val < n * n := calc
    _ < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  omega

theorem matrixAddr_in_block {n : ℕ} (base : ℕ) (i j : Fin n) :
    base ≤ matrixAddr base i j ∧ matrixAddr base i j < base + (n * n + 2) := by
  unfold matrixAddr
  have := offset_lt i j
  omega

private def MatrixAt {n : ℕ} (mem : Memory) (base : ℕ) (m : Fin n → Fin n → Bool) : Prop :=
  ∀ i j, mem (matrixAddr base i j) = bitValue (m i j)

private def SeparateMatrices (n a b : ℕ) : Prop :=
  a + (n * n + 2) ≤ b ∨ b + (n * n + 2) ≤ a

private theorem separate_addr {n a b : ℕ} (h : SeparateMatrices n a b)
    (i j k l : Fin n) : matrixAddr a i j ≠ matrixAddr b k l := by
  have ha := matrixAddr_in_block a i j
  have hb := matrixAddr_in_block b k l
  unfold SeparateMatrices at h
  omega

private theorem separate_swap {n a b : ℕ} (h : SeparateMatrices n a b) :
    SeparateMatrices n b a := h.symm

private def rowStartOps : List Operation := [
  .add Reg.pointer Reg.matrix Reg.rowOffset,
  .add Reg.pointer Reg.pointer Reg.pivot,
  .load Reg.toPivot Reg.pointer,
  .const Reg.index 0,
  .add Reg.remaining Reg.vertices Reg.jump
]

private def rowFinishOps : List Operation := [
  .add Reg.rowOffset Reg.rowOffset Reg.vertices,
  .sub Reg.rowLeft Reg.rowLeft Reg.one
]

private def closeRow : Code :=
  .seq (.linear rowStartOps) (.seq closeCells (.linear rowFinishOps))

private def rowWrites : List ℕ := Reg.rowOffset :: Reg.rowLeft :: Reg.toPivot :: closureWrites

private theorem closureWrites_lt (a : ℕ) (ha : a ∈ closureWrites) : a < registerCount := by
  simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
    Reg.remaining] at ha
  change a < 38
  omega

private theorem rowWrites_lt (a : ℕ) (ha : a ∈ rowWrites) : a < registerCount := by
  simp only [rowWrites, List.mem_cons] at ha
  rcases ha with h | h | h | h
  · subst a; decide
  · subst a; decide
  · subst a; decide
  · exact closureWrites_lt _ h

/-- Compute one complete row of a Floyd–Warshall pivot in the other matrix. -/
private theorem closeRow_correct (mem : Memory) {n a b : ℕ} (m : Fin n → Fin n → Bool)
    (r k : Fin n) (ha : registerCount ≤ a) (hb : registerCount ≤ b)
    (hsep : SeparateMatrices n a b) (hmat : MatrixAt mem a m)
    (hA : mem Reg.matrix = a) (hB : mem Reg.buffer = b) (hN : mem Reg.vertices = n)
    (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1) (hK : mem Reg.pivot = k.val)
    (hRow : mem Reg.rowOffset = 2 + r.val * n) (hPivot : mem Reg.pivotOffset = 2 + k.val * n) :
    ∃ out t, Executes Reg.jump closeRow mem out t ∧
      out Reg.rowOffset = 2 + (r.val + 1) * n ∧ out Reg.rowLeft = mem Reg.rowLeft - 1 ∧
      (∀ c, out (matrixAddr b r c) = bitValue (m r c || (m r k && m k c))) ∧
      (∀ i, i ∉ rowWrites → (∀ c, i ≠ matrixAddr b r c) → out i = mem i) ∧
      t ≤ 19 * n + 8 := by
  let start := rowStartOps.foldl Operation.apply mem
  have startKeep (i : ℕ) (hp : i ≠ Reg.pointer) (ht : i ≠ Reg.toPivot)
      (hi : i ≠ Reg.index) (hr : i ≠ Reg.remaining) : start i = mem i := by
    simp [start, rowStartOps, Operation.apply, Function.update_of_ne, hp, ht, hi, hr]
  have startHigh (i : ℕ) (hi : registerCount ≤ i) : start i = mem i := by
    change 38 ≤ i at hi
    exact startKeep i (by change i ≠ 11; omega) (by change i ≠ 21; omega)
      (by change i ≠ 10; omega) (by change i ≠ 9; omega)
  have sA := (startKeep Reg.matrix (by decide) (by decide) (by decide) (by decide)).trans hA
  have sB := (startKeep Reg.buffer (by decide) (by decide) (by decide) (by decide)).trans hB
  have sRow := (startKeep Reg.rowOffset (by decide) (by decide) (by decide) (by decide)).trans hRow
  have sPivot := (startKeep Reg.pivotOffset (by decide) (by decide) (by decide) (by decide)).trans hPivot
  have sJ := (startKeep Reg.jump (by decide) (by decide) (by decide) (by decide)).trans hz
  have sOne := (startKeep Reg.one (by decide) (by decide) (by decide) (by decide)).trans hone
  have sI : start Reg.index = 0 := by simp [start, rowStartOps, Operation.apply]
  have sRem : start Reg.remaining = n := by simp [start, rowStartOps, Operation.apply, hN, hz]
  have sTo : start Reg.toPivot = bitValue (m r k) := by
    have hloc : matrixAddr a r k ≠ Reg.pointer := by
      have := (matrixAddr_in_block a r k).1
      change 38 ≤ a at ha
      change _ ≠ 11
      omega
    have hloc' : a + (2 + (r.val * n + k.val)) ≠ Reg.pointer := by
      simpa only [matrixAddr, Nat.add_assoc] using hloc
    rw [← hmat r k]
    simp [start, rowStartOps, Operation.apply, hA, hRow, hK, Function.update_of_ne,
      hloc', matrixAddr, Nat.add_assoc]
  have sOld (c : Fin n) :
      start (start Reg.matrix + start Reg.rowOffset + c.val) = bitValue (m r c) := by
    have e : start Reg.matrix + start Reg.rowOffset + c.val = matrixAddr a r c := by
      simp [sA, sRow, matrixAddr, Nat.add_assoc]
    rw [e, startHigh _ (ha.trans (matrixAddr_in_block a r c).1)]
    exact hmat r c
  have sFrom (c : Fin n) :
      start (start Reg.matrix + start Reg.pivotOffset + c.val) = bitValue (m k c) := by
    have e : start Reg.matrix + start Reg.pivotOffset + c.val = matrixAddr a k c := by
      simp [sA, sPivot, matrixAddr, Nat.add_assoc]
    rw [e, startHigh _ (ha.trans (matrixAddr_in_block a k c).1)]
    exact hmat k c
  have sSep (c d : Fin n) :
      start Reg.matrix + start Reg.rowOffset + c.val ≠ start Reg.buffer + start Reg.rowOffset + d.val ∧
      start Reg.matrix + start Reg.pivotOffset + c.val ≠ start Reg.buffer + start Reg.rowOffset + d.val := by
    simpa [sA, sB, sRow, sPivot, matrixAddr, Nat.add_assoc] using
      And.intro (separate_addr hsep r c r d) (separate_addr hsep k c r d)
  obtain ⟨mid, t, he, hupdate, hframe, htime⟩ :=
    closeCells_correct start (m r) (m k) (m r k) sJ sOne (by rw [sA]; exact ha)
      (by rw [sB]; exact hb) sI sRem sTo sOld sFrom sSep
  have dest (c : Fin n) : start Reg.buffer + start Reg.rowOffset + c.val = matrixAddr b r c := by
    simp [sB, sRow, matrixAddr, Nat.add_assoc]
  simp only [dest] at hupdate hframe
  have midLow (i : ℕ) (hi : i < registerCount) (hs : i ∉ closureWrites) :
      mid i = start i :=
    hframe i hs (fun c => by have := hb.trans (matrixAddr_in_block b r c).1; omega)
  have mN := (midLow Reg.vertices (by decide) (by decide)).trans
    ((startKeep _ (by decide) (by decide) (by decide) (by decide)).trans hN)
  have mOne := (midLow Reg.one (by decide) (by decide)).trans sOne
  have mRow := (midLow Reg.rowOffset (by decide) (by decide)).trans sRow
  have mLeft := (midLow Reg.rowLeft (by decide) (by decide)).trans
    (startKeep _ (by decide) (by decide) (by decide) (by decide))
  let out := rowFinishOps.foldl Operation.apply mid
  have outKeep (i : ℕ) (hRow : i ≠ Reg.rowOffset) (hLeft : i ≠ Reg.rowLeft) : out i = mid i := by
    simp [out, rowFinishOps, Operation.apply, Function.update_of_ne, hRow, hLeft]
  refine ⟨out, 5 + (t + 2), .seq (Executes.linear _ _ _) (.seq he (Executes.linear _ _ _)),
    ?_, ?_, ?_, ?_, by omega⟩
  · simp [out, rowFinishOps, Operation.apply, mRow, mN, Nat.succ_mul, Nat.add_assoc]
  · simp [out, rowFinishOps, Operation.apply, mLeft, mOne]
  · intro c
    have h := hb.trans (matrixAddr_in_block b r c).1
    change 38 ≤ matrixAddr b r c at h
    rw [outKeep _ (by change _ ≠ 19; omega) (by change _ ≠ 18; omega)]
    exact hupdate c
  · intro i hReg hAddr
    simp only [rowWrites, List.mem_cons, not_or] at hReg
    obtain ⟨hR, hL, hT, hC⟩ := hReg
    have nonScratch (r : ℕ) (hr : r ∈ closureWrites) : i ≠ r := fun h => hC (h.symm ▸ hr)
    exact (outKeep _ hR hL).trans ((hframe i hC hAddr).trans
      (startKeep _ (nonScratch _ (by decide)) hT (nonScratch _ (by decide)) (nonScratch _ (by decide))))

private def pivotUpdate {n : ℕ} (m : Fin n → Fin n → Bool) (k : Fin n) :
    Fin n → Fin n → Bool := fun r c => m r c || (m r k && m k c)

private theorem earlier_matrix_row {n : ℕ} (base : ℕ) (i j r c : Fin n) (h : i.val < r.val) :
    matrixAddr base i j < matrixAddr base r c := by
  have hmul : (i.val + 1) * n ≤ r.val * n :=
    Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hmul
  have := j.isLt
  unfold matrixAddr
  omega

private def closeRows : Code := .whileNonzero Reg.rowLeft closeRow

private theorem closeRows_correct (mem : Memory) {n a b : ℕ} (m : Fin n → Fin n → Bool)
    (k : Fin n) (ha : registerCount ≤ a) (hb : registerCount ≤ b)
    (hsep : SeparateMatrices n a b) (hmat : MatrixAt mem a m)
    (hA : mem Reg.matrix = a) (hB : mem Reg.buffer = b) (hN : mem Reg.vertices = n)
    (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1) (hK : mem Reg.pivot = k.val)
    (hRow : mem Reg.rowOffset = 2) (hLeft : mem Reg.rowLeft = n)
    (hPivot : mem Reg.pivotOffset = 2 + k.val * n) :
    ∃ out t, Executes Reg.jump closeRows mem out t ∧ MatrixAt out b (pivotUpdate m k) ∧
      (∀ i, i ∉ rowWrites → (∀ r c : Fin n, i ≠ matrixAddr b r c) → out i = mem i) ∧
      t ≤ n * (19 * n + 10) + 1 := by
  let updated := pivotUpdate m k
  let Frame (j : ℕ) (s : Memory) :=
    ∀ i, i ∉ rowWrites → (∀ (r : Fin n), r.val < j → ∀ c, i ≠ matrixAddr b r c) → s i = mem i
  let Inv (j : ℕ) (s : Memory) :=
    s Reg.rowOffset = 2 + j*n ∧ s Reg.rowLeft = n - j ∧
      (∀ (r : Fin n), r.val < j → ∀ c, s (matrixAddr b r c) = bitValue (updated r c)) ∧
        Frame j s
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump closeRow s out t ∧
        Inv (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ 19 * n + 8 := by
    let r : Fin n := ⟨j, hj⟩
    have low (i : ℕ) (hi : i < registerCount) (hReg : i ∉ rowWrites) : s i = mem i :=
      hs.2.2.2 i hReg (fun r _ c => by have := hb.trans (matrixAddr_in_block b r c).1; omega)
    have hsMat : MatrixAt s a m := by
      intro x y
      have hlarge := ha.trans (matrixAddr_in_block a x y).1
      exact (hs.2.2.2 _ (fun h => (not_lt_of_ge hlarge) (rowWrites_lt _ h))
        (fun r _ c => separate_addr hsep x y r c)).trans (hmat x y)
    have hjump := (low Reg.jump (by decide) (by decide)).trans hz
    obtain ⟨out, t, he, hrow, hleft, hupdate, hframe, htime⟩ :=
      closeRow_correct s m r k ha hb hsep hsMat
        ((low _ (by decide) (by decide)).trans hA)
        ((low _ (by decide) (by decide)).trans hB)
        ((low _ (by decide) (by decide)).trans hN) hjump
        ((low _ (by decide) (by decide)).trans hone)
        ((low _ (by decide) (by decide)).trans hK) hs.1
        ((low _ (by decide) (by decide)).trans hPivot)
    have hJ : out Reg.jump = 0 :=
      (hframe _ (by decide) (fun c => by
        have := hb.trans (matrixAddr_in_block b r c).1
        have lowJump : Reg.jump < registerCount := by decide
        omega)).trans hjump
    refine ⟨out, t, he, ⟨hrow, ?_, ?_, ?_⟩, hJ, htime⟩
    · rw [hleft, hs.2.1]
      omega
    · intro x hx c
      by_cases h : x.val = j
      · have he : x = r := Fin.ext h
        subst x
        exact hupdate c
      · have hlt : x.val < j := by omega
        have hlarge := hb.trans (matrixAddr_in_block b x c).1
        exact (hframe _ (fun h => (not_lt_of_ge hlarge) (rowWrites_lt _ h))
          (fun y => (earlier_matrix_row _ x c r y hlt).ne)).trans (hs.2.2.1 x hlt c)
    · intro i hReg hRange
      exact (hframe i hReg (fun c => hRange r (by change j < j+1; omega) c)).trans
        (hs.2.2.2 i hReg (fun r hr c => hRange r (by omega) c))
  have init : Inv 0 mem := ⟨by simpa using hRow, by simpa using hLeft,
    fun _ h => by omega, fun _ _ _ => rfl⟩
  obtain ⟨out, t, he, hend, htime⟩ :=
    Executes.counted Reg.jump Reg.rowLeft n (19*n+8) closeRow Inv
      (fun _ _ h => h.2.1) step 0 mem (Nat.zero_le _) init
  refine ⟨out, t, he, fun r => hend.2.2.1 r r.isLt, ?_, by simpa using htime⟩
  intro i hReg hloc
  exact hend.2.2.2 i hReg (fun r _ c => hloc r c)

/-- The two matrix regions and the fixed registers used by the pivot loops. -/
structure MatrixWorkspace (n : ℕ) (mem : Memory) : Prop where
  vertices : mem Reg.vertices = n
  one : mem Reg.one = 1
  jump : mem Reg.jump = 0
  matrixLow : registerCount ≤ mem Reg.matrix
  bufferLow : registerCount ≤ mem Reg.buffer
  separated : SeparateMatrices n (mem Reg.matrix) (mem Reg.buffer)
  matrixFits : mem Reg.matrix + (n*n+2) ≤ mem Reg.counts
  bufferFits : mem Reg.buffer + (n*n+2) ≤ mem Reg.counts

private def pivotStartOps : List Operation :=
  [.const Reg.rowOffset 2, .add Reg.rowLeft Reg.vertices Reg.jump]

private def pivotFinishOps : List Operation := [
  .add Reg.value Reg.matrix Reg.jump,
  .add Reg.matrix Reg.buffer Reg.jump,
  .add Reg.buffer Reg.value Reg.jump,
  .add Reg.pivot Reg.pivot Reg.one,
  .add Reg.pivotOffset Reg.pivotOffset Reg.vertices,
  .sub Reg.pivotLeft Reg.pivotLeft Reg.one
]

private def closePivot : Code :=
  .seq (.linear pivotStartOps) (.seq closeRows (.linear pivotFinishOps))

private theorem closePivot_correct (mem : Memory) {n : ℕ} (m : Fin n → Fin n → Bool)
    (k : Fin n) (hw : MatrixWorkspace n mem) (hmat : MatrixAt mem (mem Reg.matrix) m)
    (hk : mem Reg.pivot = k.val) (hoff : mem Reg.pivotOffset = 2 + k.val * n) :
    ∃ out t, Executes Reg.jump closePivot mem out t ∧ MatrixWorkspace n out ∧
      MatrixAt out (out Reg.matrix) (pivotUpdate m k) ∧
      out Reg.pivot = mem Reg.pivot + 1 ∧ out Reg.pivotOffset = 2 + (k.val+1)*n ∧
      out Reg.pivotLeft = mem Reg.pivotLeft - 1 ∧ out Reg.counts = mem Reg.counts ∧
      (∀ i, mem Reg.counts ≤ i → out i = mem i) ∧ t ≤ n * (19*n+10) + 9 := by
  let start := pivotStartOps.foldl Operation.apply mem
  have keepStart (i : ℕ) (hr : i ≠ Reg.rowOffset) (hl : i ≠ Reg.rowLeft) :
      start i = mem i := by
    simp [start, pivotStartOps, Operation.apply, Function.update_of_ne, hr, hl]
  have hinitRow : start Reg.rowOffset = 2 := by simp [start, pivotStartOps, Operation.apply]
  have hinitLeft : start Reg.rowLeft = n := by
    simp [start, pivotStartOps, Operation.apply, hw.vertices, hw.jump]
  have hstartMat : MatrixAt start (mem Reg.matrix) m := by
    intro i j
    have hlo := hw.matrixLow.trans (matrixAddr_in_block (mem Reg.matrix) i j).1
    change 38 ≤ matrixAddr (mem Reg.matrix) i j at hlo
    rw [keepStart _ (by change _ ≠ 19; omega) (by change _ ≠ 18; omega)]
    exact hmat i j
  obtain ⟨mid, t, he, hnew, hframe, htime⟩ :=
    closeRows_correct start m k hw.matrixLow hw.bufferLow hw.separated hstartMat
      (keepStart _ (by decide) (by decide)) (keepStart _ (by decide) (by decide))
      ((keepStart _ (by decide) (by decide)).trans hw.vertices)
      ((keepStart _ (by decide) (by decide)).trans hw.jump)
      ((keepStart _ (by decide) (by decide)).trans hw.one)
      ((keepStart _ (by decide) (by decide)).trans hk) hinitRow hinitLeft
      ((keepStart _ (by decide) (by decide)).trans hoff)
  have midLow (i : ℕ) (hi : i < registerCount) (hr : i ∉ rowWrites)
      (ho : i ≠ Reg.rowOffset) (hl : i ≠ Reg.rowLeft) : mid i = mem i :=
    (hframe i hr (fun r c => by
      have := hw.bufferLow.trans (matrixAddr_in_block (mem Reg.buffer) r c).1
      omega)).trans (keepStart i ho hl)
  have mA := midLow Reg.matrix (by decide) (by decide) (by decide) (by decide)
  have mB := midLow Reg.buffer (by decide) (by decide) (by decide) (by decide)
  have mJ := (midLow Reg.jump (by decide) (by decide) (by decide) (by decide)).trans hw.jump
  have mOne := (midLow Reg.one (by decide) (by decide) (by decide) (by decide)).trans hw.one
  have mN := (midLow Reg.vertices (by decide) (by decide) (by decide) (by decide)).trans hw.vertices
  have mK := midLow Reg.pivot (by decide) (by decide) (by decide) (by decide)
  have mOff := (midLow Reg.pivotOffset (by decide) (by decide) (by decide) (by decide)).trans hoff
  have mLeft := midLow Reg.pivotLeft (by decide) (by decide) (by decide) (by decide)
  have mCounts := midLow Reg.counts (by decide) (by decide) (by decide) (by decide)
  let out := pivotFinishOps.foldl Operation.apply mid
  have outMat : out Reg.matrix = mem Reg.buffer := by
    simp [out, pivotFinishOps, Operation.apply, mJ, mB]
  have outBuf : out Reg.buffer = mem Reg.matrix := by
    simp [out, pivotFinishOps, Operation.apply, mJ, mA]
  have outCounts : out Reg.counts = mem Reg.counts := by
    simp [out, pivotFinishOps, Operation.apply, mCounts]
  have outHigh (i : ℕ) (hi : registerCount ≤ i) : out i = mid i := by
    change 38 ≤ i at hi
    have hv : i ≠ Reg.value := by change i ≠ 12; omega
    have hm : i ≠ Reg.matrix := by change i ≠ 5; omega
    have hb : i ≠ Reg.buffer := by change i ≠ 6; omega
    have hp : i ≠ Reg.pivot := by change i ≠ 16; omega
    have ho : i ≠ Reg.pivotOffset := by change i ≠ 20; omega
    have hl : i ≠ Reg.pivotLeft := by change i ≠ 17; omega
    simp [out, pivotFinishOps, Operation.apply, Function.update_of_ne, hv, hm, hb, hp, ho, hl]
  have outWork : MatrixWorkspace n out := by
    refine ⟨?_, ?_, ?_, outMat.symm ▸ hw.bufferLow, outBuf.symm ▸ hw.matrixLow, ?_, ?_, ?_⟩
    · simp [out, pivotFinishOps, Operation.apply, mN]
    · simp [out, pivotFinishOps, Operation.apply, mOne]
    · simp [out, pivotFinishOps, Operation.apply, mJ]
    · rw [outMat, outBuf]
      exact separate_swap hw.separated
    · rw [outMat, outCounts]
      exact hw.bufferFits
    · rw [outBuf, outCounts]
      exact hw.matrixFits
  refine ⟨out, 2 + (t + 6), .seq (Executes.linear _ _ _) (.seq he (Executes.linear _ _ _)),
    outWork, ?_, ?_, ?_, ?_, outCounts, ?_, by omega⟩
  · rw [outMat]
    intro r c
    rw [outHigh _ (hw.bufferLow.trans (matrixAddr_in_block (mem Reg.buffer) r c).1)]
    exact hnew r c
  · simp [out, pivotFinishOps, Operation.apply, mK, mOne]
  · simp [out, pivotFinishOps, Operation.apply, mOff, mN, Nat.succ_mul, Nat.add_assoc]
  · simp [out, pivotFinishOps, Operation.apply, mLeft, mOne]
  · intro i hi
    have large : registerCount ≤ i := hw.bufferLow.trans (by have := hw.bufferFits; omega)
    have hnot : i ∉ rowWrites := fun h => (not_lt_of_ge large) (rowWrites_lt i h)
    have haddr (r c : Fin n) : i ≠ matrixAddr (mem Reg.buffer) r c := by
      have := (matrixAddr_in_block (mem Reg.buffer) r c).2
      have := hw.bufferFits
      omega
    rw [outHigh _ large, hframe _ hnot haddr, keepStart _]
    · change 38 ≤ i at large; change i ≠ 19; omega
    · change 38 ≤ i at large; change i ≠ 18; omega

private theorem order_input_length {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length = n * n + 2 := by
  simp [encodeOrder, List.length_flatMap, Nat.add_comm]
  omega

private theorem input_mem_zero {n : ℕ} (a : OrderInput n) :
    inputMem (encodeOrder a) 0 = n := rfl

private theorem input_mem_bit {n : ℕ} (a : OrderInput n) (i : ℕ) (hi : 0 < i) :
    inputMem (encodeOrder a) i ≤ 1 := by
  cases i with
  | zero => omega
  | succ i =>
    let tail : List ℕ := (if a.closed then 1 else 0) ::
      (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => if a.edge x y then 1 else 0))
    change tail.getD i 0 ≤ 1
    by_cases hb : i < tail.length
    · rw [List.getD_eq_getElem _ _ hb]
      have hm : tail[i] ∈ tail := List.getElem_mem hb
      rcases List.mem_cons.1 hm with hm | hm
      · rw [hm]
        split <;> decide
      · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 hm
        obtain ⟨y, _, he⟩ := List.mem_map.1 h
        rw [← he]
        split <;> decide
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hb)]
      decide

private theorem getD_row_major {α β : Type} (xs : List α) (row : α → List β) (width : ℕ)
    (hwidth : ∀ x ∈ xs, (row x).length = width) (fallback : β)
    (i j : ℕ) (hi : i < xs.length) (hj : j < width) :
    (xs.flatMap row).getD (i * width + j) fallback = (row xs[i]).getD j fallback := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := hwidth x (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rwa [hx])
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hstart : (row x).length ≤ (i+1) * width + j := by
        rw [hx, Nat.succ_mul]
        omega
      rw [List.getD_append_right _ _ _ _ hstart]
      have he : (i+1) * width + j - (row x).length = i * width + j := by
        rw [hx, Nat.succ_mul]
        omega
      rw [he]
      exact ih (fun y hy => hwidth y (List.mem_cons_of_mem _ hy)) i hi'

private theorem input_mem_edge {n : ℕ} (a : OrderInput n) (i j : Fin n) :
    inputMem (encodeOrder a) (2 + i.val * n + j.val) = if a.edge i j then 1 else 0 := by
  let row (x : Fin n) := (List.finRange n).map (fun y => if a.edge x y then (1 : ℕ) else 0)
  change ([n, if a.closed then 1 else 0] ++ (List.finRange n).flatMap row).getD
    (2 + i.val * n + j.val) 0 = _
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  have hindex : 2 + i.val * n + j.val - ([n, if a.closed then 1 else 0] : List ℕ).length
      = i.val * n + j.val := by simp; omega
  rw [hindex]
  have hi : i.val < (List.finRange n).length := by simp
  rw [getD_row_major _ row n (fun x _ => by simp [row]) 0 _ _ hi j.isLt]
  have hrow : (List.finRange n)[i.val] = i := Fin.ext (by simp [List.getElem_finRange])
  rw [hrow, List.getD_eq_getElem _ _ (by simp [row])]
  change ((List.finRange n).map (fun y => if a.edge i y then (1 : ℕ) else 0))[j.val] = _
  simp only [List.getElem_map]
  have hcol : (List.finRange n)[j.val]'(by simp) = j := Fin.ext (by simp [List.getElem_finRange])
  rw [hcol]

private theorem input_mem_tag {n : ℕ} (a : OrderInput n) :
    inputMem (encodeOrder a) 1 = (if a.closed then 1 else 0) := rfl

/-- Every encoded matrix cell is present at its row-major offset after the input prologue. -/
theorem PreparedInput.edge {n : ℕ} {a : OrderInput n} {out : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) out) (i j : Fin n) :
    out (out Reg.matrix + (2 + i.val * n + j.val)) = bitValue (a.edge i j) := by
  have hlt : i.val * n + j.val < n * n := calc
    _ < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  rw [h.copied _ (by omega) (by rw [h.length, input_mem_zero]; omega)]
  exact input_mem_edge a i j

theorem PreparedInput.tag {n : ℕ} {a : OrderInput n} {out : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) out) :
    out Reg.closed = bitValue a.closed :=
  h.closed.trans (input_mem_tag a)

theorem PreparedInput.trailingZero {n : ℕ} {a : OrderInput n} {out : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) out) {i : ℕ}
    (hi : 2 * out Reg.matrix ≤ i) : out i = 0 := by
  have hlen : (encodeOrder a).length ≤ i := by
    rw [order_input_length a, h.matrix, h.length, input_mem_zero] at *
    omega
  rw [h.frame _ hi]
  exact List.getD_eq_default _ _ hlen

theorem prepareOrder_correct {n : ℕ} (a : OrderInput n) :
    ∃ out t, Executes Reg.jump prepareInput (inputMem (encodeOrder a)) out t ∧
      PreparedInput (inputMem (encodeOrder a)) out ∧ t ≤ 400 + 4 * n + 7 * (n * n + 2) := by
  simpa only [input_mem_zero] using prepareInput_correct _ (input_mem_bit a)

private def matrixAfter {n : ℕ} (m : Fin n → Fin n → Bool) (j : ℕ) :
    Fin n → Fin n → Bool := ((List.finRange n).take j).foldl pivotUpdate m

private theorem matrixAfter_succ {n j : ℕ} (m : Fin n → Fin n → Bool) (h : j < n) :
    matrixAfter m (j+1) = pivotUpdate (matrixAfter m j) ⟨j, h⟩ := by
  have hl : j < (List.finRange n).length := by simpa using h
  have e : (List.finRange n)[j] = (⟨j, h⟩ : Fin n) := Fin.ext (by simp [List.getElem_finRange])
  simp [matrixAfter, List.take_succ_eq_append_getElem hl, List.foldl_append, e]

private def pivotSeedOps : List Operation :=
  [.const Reg.pivot 0, .const Reg.pivotOffset 2, .add Reg.pivotLeft Reg.vertices Reg.jump]

private def closeOpenMatrix : Code :=
  .seq (.linear pivotSeedOps) (.whileNonzero Reg.pivotLeft closePivot)

private theorem closeOpenMatrix_correct (mem : Memory) {n : ℕ} (m : Fin n → Fin n → Bool)
    (hw : MatrixWorkspace n mem) (hm : MatrixAt mem (mem Reg.matrix) m) :
    ∃ out t, Executes Reg.jump closeOpenMatrix mem out t ∧ MatrixWorkspace n out ∧
      MatrixAt out (out Reg.matrix) (boolClosure m) ∧ out Reg.counts = mem Reg.counts ∧
      (∀ i, mem Reg.counts ≤ i → out i = mem i) ∧ t ≤ n * (n * (19*n+10) + 11) + 4 := by
  let init := pivotSeedOps.foldl Operation.apply mem
  have keep (i : ℕ) (hp : i ≠ Reg.pivot) (ho : i ≠ Reg.pivotOffset) (hl : i ≠ Reg.pivotLeft) :
      init i = mem i := by
    simp [init, pivotSeedOps, Operation.apply, Function.update_of_ne, hp, ho, hl]
  have keepHigh (i : ℕ) (hi : registerCount ≤ i) : init i = mem i := by
    change 38 ≤ i at hi
    exact keep i (by change i ≠ 16; omega) (by change i ≠ 20; omega)
      (by change i ≠ 17; omega)
  have iA := keep Reg.matrix (by decide) (by decide) (by decide)
  have iB := keep Reg.buffer (by decide) (by decide) (by decide)
  have iC := keep Reg.counts (by decide) (by decide) (by decide)
  let Inv (j : ℕ) (s : Memory) :=
    MatrixWorkspace n s ∧ s Reg.pivot = j ∧ s Reg.pivotOffset = 2+j*n ∧
      s Reg.pivotLeft = n-j ∧ MatrixAt s (s Reg.matrix) (matrixAfter m j) ∧
      s Reg.counts = mem Reg.counts ∧ ∀ i, mem Reg.counts ≤ i → s i = mem i
  have iWork : MatrixWorkspace n init :=
    ⟨(keep _ (by decide) (by decide) (by decide)).trans hw.vertices,
      (keep _ (by decide) (by decide) (by decide)).trans hw.one,
      (keep _ (by decide) (by decide) (by decide)).trans hw.jump,
      by rw [iA]; exact hw.matrixLow, by rw [iB]; exact hw.bufferLow,
      by rw [iA, iB]; exact hw.separated,
      by rw [iA, iC]; exact hw.matrixFits, by rw [iB, iC]; exact hw.bufferFits⟩
  have highCounts : registerCount ≤ mem Reg.counts := hw.matrixLow.trans (by have := hw.matrixFits; omega)
  have hInit : Inv 0 init := by
    refine ⟨iWork, ?_, ?_, ?_, ?_, iC, fun i hi => keepHigh i (highCounts.trans hi)⟩
    · simp [init, pivotSeedOps, Operation.apply]
    · simp [init, pivotSeedOps, Operation.apply]
    · simp [init, pivotSeedOps, Operation.apply, hw.vertices, hw.jump]
    · rw [iA]
      intro r c
      rw [keepHigh _ (hw.matrixLow.trans (matrixAddr_in_block (mem Reg.matrix) r c).1)]
      simpa [matrixAfter] using hm r c
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump closePivot s out t ∧
        Inv (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ n * (19*n+10) + 9 := by
    obtain ⟨out, t, he, hWork, hMat, hPivot, hOffset, hLeft, hCounts, hFrame, hTime⟩ :=
      closePivot_correct s (matrixAfter m j) ⟨j, hj⟩ hs.1 hs.2.2.2.2.1 hs.2.1 hs.2.2.1
    refine ⟨out, t, he, ⟨hWork, hPivot.trans (congrArg (·+1) hs.2.1), hOffset, ?_, ?_,
      hCounts.trans hs.2.2.2.2.2.1, ?_⟩, hWork.jump, hTime⟩
    · rw [hLeft, hs.2.2.2.1]
      omega
    · rw [matrixAfter_succ m hj]
      exact hMat
    · intro i hi
      exact (hFrame _ (hs.2.2.2.2.2.1.symm ▸ hi)).trans (hs.2.2.2.2.2.2 i hi)
  obtain ⟨out, t, he, hLast, hTime⟩ :=
    Executes.counted Reg.jump Reg.pivotLeft n (n*(19*n+10)+9) closePivot Inv
      (fun _ _ h => h.2.2.2.1) step 0 init (Nat.zero_le _) hInit
  refine ⟨out, 3+t, .seq (Executes.linear _ _ _) he, hLast.1, ?_,
    hLast.2.2.2.2.2.1, hLast.2.2.2.2.2.2, ?_⟩
  · have hLastMatrix := hLast.2.2.2.2.1
    have ht : (List.finRange n).take n = List.finRange n :=
      List.take_of_length_le (by rw [List.length_finRange])
    have hc : (List.finRange n).foldl pivotUpdate m = boolClosure m := rfl
    rw [matrixAfter, ht, hc] at hLastMatrix
    exact hLastMatrix
  · have hadd : n * (19*n+10) + 9 + 2 = n * (19*n+10) + 11 := by omega
    rw [Nat.sub_zero, hadd] at hTime
    omega

/-- Apply all Floyd–Warshall pivots when the input does not already encode the strict order. -/
def closeOrder : Code := .ifZero Reg.closed closeOpenMatrix .skip

structure OrderMatrix {n : ℕ} (P : PartialOrder (Fin n)) (mem : Memory) : Prop where
  workspace : MatrixWorkspace n mem
  order : ∀ i j, mem (matrixAddr (mem Reg.matrix) i j) = 1 ↔ P.lt i j
  binary : ∀ i j : Fin n, mem (matrixAddr (mem Reg.matrix) i j) ≤ 1

structure PreparedPoset {n : ℕ} (P : PartialOrder (Fin n)) (mem : Memory)
    extends OrderMatrix P mem : Prop where
  free : ∀ i, mem Reg.counts ≤ i → mem i = 0

theorem MatrixWorkspace.congr {n : ℕ} {mem out : Memory} (h : MatrixWorkspace n mem)
    (keep : ∀ a, 1 ≤ a → a ≤ Reg.counts → out a = mem a) : MatrixWorkspace n out where
  vertices := (keep _ (by decide) (by decide)).trans h.vertices
  one := (keep _ (by decide) (by decide)).trans h.one
  jump := (keep _ (by decide) (by decide)).trans h.jump
  matrixLow := by rw [keep _ (by decide) (by decide)]; exact h.matrixLow
  bufferLow := by rw [keep _ (by decide) (by decide)]; exact h.bufferLow
  separated := by rw [keep Reg.matrix (by decide) (by decide), keep Reg.buffer (by decide) (by decide)]; exact h.separated
  matrixFits := by rw [keep Reg.matrix (by decide) (by decide), keep Reg.counts (by decide) (by decide)]; exact h.matrixFits
  bufferFits := by rw [keep Reg.buffer (by decide) (by decide), keep Reg.counts (by decide) (by decide)]; exact h.bufferFits

theorem OrderMatrix.congr {n : ℕ} {P : PartialOrder (Fin n)} {mem out : Memory}
    (h : OrderMatrix P mem) (keep : ∀ a, 1 ≤ a → a ≤ Reg.counts → out a = mem a)
    (cells : ∀ a, registerCount ≤ a → a < mem Reg.counts → out a = mem a) :
    OrderMatrix P out := by
  have atCell (i j : Fin n) :
      out (matrixAddr (out Reg.matrix) i j) = mem (matrixAddr (mem Reg.matrix) i j) := by
    rw [keep Reg.matrix (by decide) (by decide)]
    exact cells _ (h.workspace.matrixLow.trans (matrixAddr_in_block (mem Reg.matrix) i j).1)
      ((matrixAddr_in_block (mem Reg.matrix) i j).2.trans_le h.workspace.matrixFits)
  exact ⟨h.workspace.congr keep, fun i j => (congrArg (· = 1) (atCell i j)).to_iff.trans (h.order i j),
    fun i j => by rw [atCell i j]; exact h.binary i j⟩

private theorem workspace_of_prepared {n : ℕ} {a : OrderInput n} {mem : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) mem) : MatrixWorkspace n mem := by
  have hlen : mem Reg.inputLength = n*n+2 := by rw [h.length, input_mem_zero]
  have hm : mem Reg.matrix = registerCount + (n*n+2) := h.matrix.trans (by rw [hlen])
  refine ⟨h.vertices.trans (input_mem_zero a), h.one, h.jump, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [h.buffer]; omega
  · left
    rw [h.buffer]
    omega
  · rw [h.counts]
    omega
  · rw [h.buffer, h.counts]
    omega

theorem closeOrder_correct {n : ℕ} (P : PartialOrder (Fin n)) (a : OrderInput n)
    (hv : ValidInput P a) (mem : Memory) (h : PreparedInput (inputMem (encodeOrder a)) mem) :
    ∃ out t, Executes Reg.jump closeOrder mem out t ∧ PreparedPoset P out ∧
      t ≤ n * (n * (19*n+10) + 11) + 5 := by
  have hw := workspace_of_prepared h
  have hm : MatrixAt mem (mem Reg.matrix) a.edge := h.edge
  have hfree (i : ℕ) (hi : mem Reg.counts ≤ i) : mem i = 0 := by
    apply h.trailingZero
    rw [h.counts] at hi
    omega
  have tag := h.tag
  unfold ValidInput at hv
  cases hc : a.closed with
  | false =>
    have hz : mem Reg.closed = 0 := by simpa [hc, bitValue] using tag
    obtain ⟨out, t, he, ho, hmatrix, hcnt, hframe, htime⟩ :=
      closeOpenMatrix_correct mem a.edge hw hm
    refine ⟨out, 1+t, Executes.ifYes hz he, ⟨⟨ho, ?_, ?_⟩, ?_⟩, by omega⟩
    · intro i j
      rw [hmatrix i j]
      simp [hc] at hv
      simpa [bitValue] using hv i j
    · intro i j
      rw [hmatrix i j]
      cases boolClosure a.edge i j <;> decide
    · intro i hi
      rw [hcnt] at hi
      exact (hframe _ hi).trans (hfree _ hi)
  | true =>
    have hne : mem Reg.closed ≠ 0 := by simp [tag, hc, bitValue]
    refine ⟨mem, 2, Executes.ifNo hne (.skip mem) hw.jump, ⟨⟨hw, ?_, ?_⟩, hfree⟩, by omega⟩
    · intro i j
      rw [hm i j]
      simp [hc] at hv
      simpa [bitValue] using hv i j
    · intro i j
      rw [hm i j]
      cases a.edge i j <;> decide

/-- The full shared prologue reads the platform encoding and constructs the strict-order matrix. -/
theorem preparePoset_correct {n : ℕ} (P : PartialOrder (Fin n)) (a : OrderInput n)
    (hv : ValidInput P a) :
    ∃ out t, Executes Reg.jump (.seq prepareInput closeOrder) (inputMem (encodeOrder a)) out t ∧
      PreparedPoset P out ∧ t ≤ 405 + 4*n + 7*(n*n+2) + n*(n*(19*n+10)+11) := by
  obtain ⟨mem, s, hprepare, h, hs⟩ := prepareOrder_correct a
  obtain ⟨out, t, hclose, hready, ht⟩ := closeOrder_correct P a hv mem h
  exact ⟨out, s+t, .seq hprepare hclose, hready, by omega⟩

theorem order_input_bounds {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length ≤ 2*(n+1)^2 ∧ ∀ i, inputMem (encodeOrder a) i ≤ n+1 := by
  constructor
  · rw [order_input_length]
    nlinarith
  · intro i
    by_cases hi : i = 0
    · subst i
      rw [input_mem_zero]
      omega
    · exact (input_mem_bit a i (by omega)).trans (Nat.le_add_left _ _)

/-- Discharge the RAM cost accounting for a polynomial-step run on the platform's order encoding. -/
theorem polynomial_order_runsWithin_of_steps (program : List MinrankTW.Instr) (c d : ℕ) :
    ∃ c' d', ∀ n (a : OrderInput n) (Q : Memory → Prop) t,
      t ≤ c * (n+1)^d →
      MinrankTW.IsHalted program (MinrankTW.run program ⟨0, inputMem (encodeOrder a)⟩ t) →
      Q (MinrankTW.run program ⟨0, inputMem (encodeOrder a)⟩ t).mem →
      RunsWithin program (encodeOrder a) (polyBound c' d' n) Q := by
  obtain ⟨c', d', h⟩ := polynomial_runsWithin_of_steps program c d
  exact ⟨c', d', fun n a Q t ht hf hq =>
    h n (encodeOrder a) Q t (order_input_bounds a).1 (order_input_bounds a).2 ht hf hq⟩

end CountingLinExt33.IdealMachine

namespace CountingLinExt33.IdealMachine

open RAM CountingLinExt33.Main

private def predecessorStepOps : List Operation := [
  .add Reg.pointer Reg.matrix Reg.rowOffset,
  .add Reg.pointer Reg.pointer Reg.index,
  .load Reg.value Reg.pointer,
  .sub Reg.value Reg.value Reg.bit,
  .sub Reg.permitted Reg.permitted Reg.value,
  .add Reg.rowOffset Reg.rowOffset Reg.vertices,
  .sub Reg.rowLeft Reg.rowLeft Reg.one
]

private def testPredecessor : Code :=
  .seq (readBit Reg.trial Reg.bit) (.linear predecessorStepOps)

private def predecessorWrites : List ℕ :=
  [Reg.trial, Reg.bit, Reg.quotient, Reg.twice, Reg.pointer, Reg.value, Reg.permitted,
    Reg.rowOffset, Reg.rowLeft]

private theorem predecessorWrites_lt (i : ℕ) (hi : i ∈ predecessorWrites) : i < registerCount := by
  simp [predecessorWrites, Reg.trial, Reg.bit, Reg.quotient, Reg.twice, Reg.pointer,
    Reg.value, Reg.permitted, Reg.rowOffset, Reg.rowLeft] at hi
  change i < 38
  omega

/-- Subtracting a present bit from the edge bit detects an unmet predecessor. -/
private theorem testPredecessor_correct (mem : Memory)
    (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1)
    (hbase : registerCount ≤ mem Reg.matrix) :
    let address := mem Reg.matrix + mem Reg.rowOffset + mem Reg.index
    ∃ out, Executes Reg.jump testPredecessor mem out 11 ∧
      out Reg.trial = mem Reg.trial / 2 ∧
      out Reg.permitted = mem Reg.permitted - (mem address - mem Reg.trial % 2) ∧
      out Reg.rowOffset = mem Reg.rowOffset + mem Reg.vertices ∧
      out Reg.rowLeft = mem Reg.rowLeft - 1 ∧
      ∀ i, i ∉ predecessorWrites → out i = mem i := by
  obtain ⟨mid, he, htrial, hbit, hkeep⟩ :=
    readBit_correct mem Reg.trial Reg.bit (by decide) (by decide) hz
  have low (i : ℕ) (ht : i ≠ Reg.trial) (hb : i ≠ Reg.bit) (hq : i ≠ Reg.quotient)
      (hw : i ≠ Reg.twice) : mid i = mem i := hkeep i ht hb hq hw
  have hMatrix := low Reg.matrix (by decide) (by decide) (by decide) (by decide)
  have hRow := low Reg.rowOffset (by decide) (by decide) (by decide) (by decide)
  have hCol := low Reg.index (by decide) (by decide) (by decide) (by decide)
  have hPermitted := low Reg.permitted (by decide) (by decide) (by decide) (by decide)
  have hN := low Reg.vertices (by decide) (by decide) (by decide) (by decide)
  have hLeft := low Reg.rowLeft (by decide) (by decide) (by decide) (by decide)
  have hOne := (low Reg.one (by decide) (by decide) (by decide) (by decide)).trans hone
  let addr := mem Reg.matrix + mem Reg.rowOffset + mem Reg.index
  have hAddr : registerCount ≤ addr := by dsimp [addr]; omega
  have hp : addr ≠ Reg.pointer := by
    change 38 ≤ addr at hAddr
    change _ ≠ 11
    omega
  have hRead : mid addr = mem addr := by
    apply low
    all_goals change 38 ≤ addr at hAddr
    · change _ ≠ 33; omega
    · change _ ≠ 28; omega
    · change _ ≠ 13; omega
    · change _ ≠ 14; omega
  let out := predecessorStepOps.foldl Operation.apply mid
  refine ⟨out, .seq he (Executes.linear _ _ _), ?_, ?_, ?_, ?_, ?_⟩
  · simp [out, predecessorStepOps, Operation.apply, htrial]
  · change out Reg.permitted = mem Reg.permitted - (mem addr - mem Reg.trial % 2)
    simp [out, predecessorStepOps, Operation.apply, hMatrix, hRow, hCol, hPermitted, hbit,
      ← show addr = mem Reg.matrix + mem Reg.rowOffset + mem Reg.index from rfl,
      Function.update_of_ne, hp, hRead]
  · simp [out, predecessorStepOps, Operation.apply, hRow, hN]
  · simp [out, predecessorStepOps, Operation.apply, hLeft, hOne]
  · intro i hi
    simp only [predecessorWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨ht, hb, hq, hw, hp', hv, hm, hr, hl⟩ := hi
    simp [out, predecessorStepOps, Operation.apply, Function.update_of_ne, hp', hv, hm, hr, hl,
      hkeep i ht hb hq hw]

private def predecessorStartOps : List Operation := [
  .const Reg.permitted 1,
  .add Reg.trial Reg.mask Reg.jump,
  .const Reg.rowOffset 2,
  .add Reg.rowLeft Reg.vertices Reg.jump
]

private def testPredecessors : Code :=
  .seq (.linear predecessorStartOps) (.whileNonzero Reg.rowLeft testPredecessor)


private theorem testPredecessors_correct {n : ℕ} {P : PartialOrder (Fin n)} (mem : Memory)
    (ready : OrderMatrix P mem) (v : Fin n) (hv : mem Reg.index = v.val) :
    ∃ out t, Executes Reg.jump testPredecessors mem out t ∧
      (out Reg.permitted = 1 ↔ ∀ p : Fin n, P.lt p v → (mem Reg.mask / 2 ^ p.val) % 2 = 1) ∧
      out Reg.permitted ≤ 1 ∧
      (∀ i, i ∉ predecessorWrites → out i = mem i) ∧ t ≤ 13*n+5 := by
  classical
  let permitted (j : ℕ) :=
    ∀ p : Fin n, p.val < j → P.lt p v → (mem Reg.mask / 2 ^ p.val) % 2 = 1
  let Inv (j : ℕ) (s : Memory) : Prop :=
    s Reg.rowOffset = 2+j*n ∧ s Reg.rowLeft = n-j ∧ s Reg.trial = mem Reg.mask / 2^j ∧
      s Reg.permitted = (if permitted j then 1 else 0) ∧
      ∀ i, i ∉ predecessorWrites → s i = mem i
  let start := predecessorStartOps.foldl Operation.apply mem
  have h0 : permitted 0 := fun p h => (Nat.not_lt_zero p.val h).elim
  have hStart : Inv 0 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [start, predecessorStartOps, Operation.apply]
    · simp [start, predecessorStartOps, Operation.apply, ready.workspace.vertices, ready.workspace.jump]
    · simp [start, predecessorStartOps, Operation.apply, ready.workspace.jump]
    · simp [start, predecessorStartOps, Operation.apply, h0]
    · intro i hi
      have hne (k : ℕ) (hk : k ∈ predecessorWrites) : i ≠ k := fun h => hi (h.symm ▸ hk)
      simp only [start, predecessorStartOps, List.foldl_cons, List.foldl_nil, Operation.apply]
      rw [Function.update_of_ne (hne _ (by decide)), Function.update_of_ne (hne _ (by decide)),
        Function.update_of_ne (hne _ (by decide)), Function.update_of_ne (hne _ (by decide))]
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump testPredecessor s out t ∧
        Inv (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ 11 := by
    let p : Fin n := ⟨j, hj⟩
    have keep (i : ℕ) (h : i ∉ predecessorWrites) : s i = mem i := hs.2.2.2.2 i h
    have hz := (keep Reg.jump (by decide)).trans ready.workspace.jump
    have hOne := (keep Reg.one (by decide)).trans ready.workspace.one
    have hMat := keep Reg.matrix (by decide)
    obtain ⟨out, he, hTrial, hPerm, hOffset, hLeft, hKeep⟩ :=
      testPredecessor_correct s hz hOne (by rw [hMat]; exact ready.workspace.matrixLow)
    have hAddr : s Reg.matrix + s Reg.rowOffset + s Reg.index = matrixAddr (mem Reg.matrix) p v :=
      by rw [hMat, hs.1, keep Reg.index (by decide), hv]; simp [p, matrixAddr, Nat.add_assoc]
    have hLarge := ready.workspace.matrixLow.trans (matrixAddr_in_block (mem Reg.matrix) p v).1
    have hRead : s (matrixAddr (mem Reg.matrix) p v) = mem (matrixAddr (mem Reg.matrix) p v) :=
      keep _ (fun h => (not_lt_of_ge hLarge) (predecessorWrites_lt _ h))
    have hEdge : mem (matrixAddr (mem Reg.matrix) p v) = (if P.lt p v then 1 else 0) := by
      by_cases h : P.lt p v
      · rw [if_pos h]
        exact (ready.order p v).2 h
      · rw [if_neg h]
        have hne : mem (matrixAddr (mem Reg.matrix) p v) ≠ 1 := fun e => h ((ready.order p v).1 e)
        have := ready.binary p v
        omega
    have hMore : permitted (j+1) ↔ permitted j ∧
        (P.lt p v → (mem Reg.mask / 2^j) % 2 = 1) := by
      constructor
      · intro h
        exact ⟨fun q hq => h q (by omega), h p (Nat.lt_succ_self _)⟩
      · rintro ⟨hprev, hp⟩ q hq
        by_cases h : q.val = j
        · have he : q = p := Fin.ext h
          subst q
          exact hp
        · exact hprev q (by omega)
    refine ⟨out, 11, he, ⟨?_, ?_, ?_, ?_, ?_⟩,
      (hKeep Reg.jump (by decide)).trans hz, le_rfl⟩
    · rw [hOffset, hs.1, keep Reg.vertices (by decide), ready.workspace.vertices, Nat.succ_mul]
      omega
    · rw [hLeft, hs.2.1]
      omega
    · rw [hTrial, hs.2.2.1, Nat.div_div_eq_div_mul, pow_succ]
    · rw [hPerm, hAddr, hRead, hEdge, hs.2.2.1, hs.2.2.2.1]
      have hBound := Nat.mod_lt (mem Reg.mask / 2^j) (by decide : 0 < 2)
      by_cases hA : permitted j <;> by_cases hB : P.lt p v <;>
        by_cases hC : (mem Reg.mask / 2^j) % 2 = 1 <;>
          simp [hMore, hA, hB, hC] <;> omega
    · intro i hi
      exact (hKeep i hi).trans (keep i hi)
  obtain ⟨out, t, he, hFinal, hTime⟩ :=
    Executes.counted Reg.jump Reg.rowLeft n 11 testPredecessor Inv
      (fun _ _ h => h.2.1) step 0 start (Nat.zero_le _) hStart
  refine ⟨out, 4+t, .seq (Executes.linear _ _ _) he, ?_, ?_, hFinal.2.2.2.2, ?_⟩
  · rw [hFinal.2.2.2.1]
    constructor
    · intro h
      have hp : permitted n := by by_contra hn; simp [hn] at h
      exact fun p => hp p p.isLt
    · intro h
      have hp : permitted n := fun p _ => h p
      simp [hp]
  · rw [hFinal.2.2.2.1]; split <;> decide
  · rw [Nat.sub_zero] at hTime
    omega

private def childReadOps : List Operation := [
  .add Reg.child Reg.mask Reg.power,
  .add Reg.pointer Reg.counts Reg.child,
  .load Reg.childCount Reg.pointer
]

private def enqueueChildOps : List Operation := [
  .add Reg.pointer Reg.queue Reg.tail,
  .store Reg.pointer Reg.child,
  .add Reg.tail Reg.tail Reg.one
]

private def childWriteOps : List Operation := [
  .add Reg.childCount Reg.childCount Reg.count,
  .add Reg.pointer Reg.counts Reg.child,
  .store Reg.pointer Reg.childCount
]

private def enqueueNewChild : Code := .ifZero Reg.childCount (.linear enqueueChildOps) .skip

private def accumulate : Code :=
  .seq (.linear childReadOps) (.seq enqueueNewChild (.linear childWriteOps))

private def accumulateWrites : List ℕ := [Reg.child, Reg.pointer, Reg.childCount, Reg.tail]

/-- Add one parent count and enqueue precisely when the child's previous count was zero. -/
private theorem accumulate_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hone : mem Reg.one = 1)
    (hc : registerCount ≤ mem Reg.counts + (mem Reg.mask + mem Reg.power))
    (hq : registerCount ≤ mem Reg.queue + mem Reg.tail)
    (hsep : mem Reg.counts + (mem Reg.mask + mem Reg.power) ≠ mem Reg.queue + mem Reg.tail) :
    let child := mem Reg.mask + mem Reg.power
    let countAddr := mem Reg.counts + child
    let queueAddr := mem Reg.queue + mem Reg.tail
    let old := mem countAddr
    ∃ out t, Executes Reg.jump accumulate mem out t ∧
      out countAddr = old + mem Reg.count ∧
      out Reg.tail = (if old = 0 then mem Reg.tail + 1 else mem Reg.tail) ∧
      out queueAddr = (if old = 0 then child else mem queueAddr) ∧
      (∀ i, i ∉ accumulateWrites → i ≠ countAddr → i ≠ queueAddr → out i = mem i) ∧
      t ≤ 10 := by
  let child := mem Reg.mask + mem Reg.power
  let countAddr := mem Reg.counts + child
  let queueAddr := mem Reg.queue + mem Reg.tail
  let old := mem countAddr
  change registerCount ≤ countAddr at hc
  change registerCount ≤ queueAddr at hq
  change countAddr ≠ queueAddr at hsep
  let read := childReadOps.foldl Operation.apply mem
  have rKeep (i : ℕ) (hp : i ≠ Reg.pointer) (hc : i ≠ Reg.child) (hN : i ≠ Reg.childCount) :
      read i = mem i := by
    simp [read, childReadOps, Operation.apply, Function.update_of_ne, hp, hc, hN]
  have hReadChild : read Reg.child = child := by simp [read, childReadOps, Operation.apply, child]
  have hcPtr : countAddr ≠ Reg.pointer := by change 38 ≤ countAddr at hc; change _ ≠ 11; omega
  have hcChild : countAddr ≠ Reg.child := by change 38 ≤ countAddr at hc; change _ ≠ 31; omega
  have hReadOld : read Reg.childCount = old := by
    change _ = mem countAddr
    simp only [read, childReadOps, List.foldl_cons, List.foldl_nil, Operation.apply,
      Function.update_self, Function.update_of_ne (show Reg.counts ≠ Reg.child by decide)]
    change Function.update (Function.update mem Reg.child child) Reg.pointer countAddr countAddr = _
    rw [Function.update_of_ne hcPtr, Function.update_of_ne hcChild]
  have rOne := (rKeep Reg.one (by decide) (by decide) (by decide)).trans hone
  have rJump := (rKeep Reg.jump (by decide) (by decide) (by decide)).trans hz
  have rTail := rKeep Reg.tail (by decide) (by decide) (by decide)
  have rQueue := rKeep Reg.queue (by decide) (by decide) (by decide)
  have rAtQueue : read queueAddr = mem queueAddr := by
    change 38 ≤ queueAddr at hq
    exact rKeep _ (by change _ ≠ 11; omega) (by change _ ≠ 31; omega) (by change _ ≠ 36; omega)
  have branch :
      ∃ mid t, Executes Reg.jump enqueueNewChild read mid t ∧
        mid Reg.tail = (if old = 0 then mem Reg.tail + 1 else mem Reg.tail) ∧
        mid queueAddr = (if old = 0 then child else mem queueAddr) ∧
        (∀ i, i ≠ Reg.pointer → i ≠ Reg.tail → i ≠ queueAddr → mid i = read i) ∧ t ≤ 4 := by
    by_cases hzero : old = 0
    · let mid := enqueueChildOps.foldl Operation.apply read
      have hqTail : Reg.tail ≠ queueAddr := by change 38 ≤ queueAddr at hq; change 25 ≠ _; omega
      have hqOne : Reg.one ≠ queueAddr := by change 38 ≤ queueAddr at hq; change 2 ≠ _; omega
      have hEff : mid = Function.update (Function.update (Function.update
          read Reg.pointer queueAddr) queueAddr child) Reg.tail (mem Reg.tail + 1) := by
        simp [mid, enqueueChildOps, Operation.apply, hReadChild, rTail, rQueue, rOne,
          queueAddr, Function.update_of_ne, hqTail, hqOne]
      refine ⟨mid, 4, .ifYes (hReadOld.trans hzero) (Executes.linear _ _ _), ?_, ?_, ?_, le_rfl⟩
      · rw [hEff]; simp [hzero]
      · rw [hEff]; simp [hzero, Function.update_of_ne hqTail.symm]
      · intro i hp ht ha
        rw [hEff]
        simp [Function.update_of_ne, hp, ht, ha]
    · refine ⟨read, 2, .ifNo (fun h => hzero (hReadOld.symm.trans h)) (.skip read) rJump,
        ?_, ?_, fun _ _ _ _ => rfl, by decide⟩
      · simpa [hzero] using rTail
      · simpa [hzero] using rAtQueue
  obtain ⟨mid, t, hm, hTail, hQueue, hFrame, hTime⟩ := branch
  have low (i : ℕ) (hi : i < registerCount) (hp : i ≠ Reg.pointer) (ht : i ≠ Reg.tail) :
      mid i = read i := hFrame i hp ht (by omega)
  have mC := (low Reg.counts (by decide) (by decide) (by decide)).trans
    (rKeep _ (by decide) (by decide) (by decide))
  have mChild := (low Reg.child (by decide) (by decide) (by decide)).trans hReadChild
  have mOld := (low Reg.childCount (by decide) (by decide) (by decide)).trans hReadOld
  have mParent := (low Reg.count (by decide) (by decide) (by decide)).trans
    (rKeep _ (by decide) (by decide) (by decide))
  let out := childWriteOps.foldl Operation.apply mid
  have hOut : out =
      Function.update
        (Function.update (Function.update mid Reg.childCount (old + mem Reg.count)) Reg.pointer countAddr)
        countAddr (old + mem Reg.count) := by
    simp [out, childWriteOps, Operation.apply, mC, mChild, mOld, mParent, countAddr]
  refine ⟨out, 3 + (t + 3), .seq (Executes.linear _ _ _) (.seq hm (Executes.linear _ _ _)),
    ?_, ?_, ?_, ?_, by omega⟩
  · change out countAddr = old + mem Reg.count
    rw [hOut]
    simp
  · have ht : Reg.tail ≠ countAddr := by change 38 ≤ countAddr at hc; change 25 ≠ _; omega
    rw [hOut]
    simpa [Function.update_of_ne ht] using hTail
  · change out queueAddr = _
    have hp : queueAddr ≠ Reg.pointer := by change 38 ≤ queueAddr at hq; change _ ≠ 11; omega
    have hN : queueAddr ≠ Reg.childCount := by change 38 ≤ queueAddr at hq; change _ ≠ 36; omega
    rw [hOut]
    simpa [Function.update_of_ne, hp, hN, hsep.symm] using hQueue
  · intro i hi hc' hq'
    simp only [accumulateWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨hchild, hptr, hN, htail⟩ := hi
    change i ≠ countAddr at hc'
    change i ≠ queueAddr at hq'
    rw [hOut]
    simp [Function.update_of_ne, hc', hptr, hN, hFrame i hptr htail hq', rKeep i hptr hchild hN]

def candidateAllowed {n : ℕ} (P : PartialOrder (Fin n)) (mem : Memory) (v : Fin n) : Prop :=
  mem Reg.restMask % 2 = 0 ∧ ∀ p : Fin n, P.lt p v → (mem Reg.mask / 2 ^ p.val) % 2 = 1

def candidateCountAddress (mem : Memory) : ℕ :=
  mem Reg.counts + (mem Reg.mask + mem Reg.power)

def candidateQueueAddress (mem : Memory) : ℕ :=
  mem Reg.queue + mem Reg.tail

def candidateWrites : List ℕ :=
  [Reg.restMask, Reg.bit, Reg.quotient, Reg.twice] ++ predecessorWrites ++ accumulateWrites

theorem candidateWrites_lt (i : ℕ) (h : i ∈ candidateWrites) : i < registerCount := by
  simp [candidateWrites, predecessorWrites, accumulateWrites, Reg.restMask, Reg.bit, Reg.quotient,
    Reg.twice, Reg.trial, Reg.pointer, Reg.value, Reg.permitted, Reg.rowOffset, Reg.rowLeft,
    Reg.child, Reg.childCount, Reg.tail] at h
  change i < 38
  omega

theorem not_candidateWrites_of_ge {i : ℕ} (h : registerCount ≤ i) : i ∉ candidateWrites :=
  fun he => (not_lt_of_ge h) (candidateWrites_lt i he)

def tryCandidate : Code :=
  .seq (readBit Reg.restMask Reg.bit)
    (.ifZero Reg.bit (.seq testPredecessors (.ifZero Reg.permitted .skip accumulate)) .skip)

open scoped Classical in
structure CandidateResult {n : ℕ} (P : PartialOrder (Fin n)) (v : Fin n) (mem out : Memory) :
    Prop where
  rest : out Reg.restMask = mem Reg.restMask / 2
  count : out (candidateCountAddress mem) =
    mem (candidateCountAddress mem) + (if candidateAllowed P mem v then mem Reg.count else 0)
  tail : out Reg.tail = mem Reg.tail +
    (if candidateAllowed P mem v ∧ mem (candidateCountAddress mem) = 0 then 1 else 0)
  append : out (candidateQueueAddress mem) =
    (if candidateAllowed P mem v ∧ mem (candidateCountAddress mem) = 0 then
      mem Reg.mask + mem Reg.power else mem (candidateQueueAddress mem))
  frame : ∀ i, i ∉ candidateWrites →
    (i ≠ candidateCountAddress mem ∨ ¬candidateAllowed P mem v) →
    (i ≠ candidateQueueAddress mem ∨ ¬(candidateAllowed P mem v ∧ mem (candidateCountAddress mem) = 0)) →
    out i = mem i

/-- Run one candidate test and, if admissible, perform exactly one counter update. -/
theorem tryCandidate_correct {n : ℕ} {P : PartialOrder (Fin n)} (mem : Memory)
    (mat : OrderMatrix P mem) (v : Fin n) (hv : mem Reg.index = v.val)
    (hc : registerCount ≤ candidateCountAddress mem)
    (hq : registerCount ≤ candidateQueueAddress mem)
    (hsep : candidateAllowed P mem v → candidateCountAddress mem ≠ candidateQueueAddress mem) :
    ∃ out t, Executes Reg.jump tryCandidate mem out t ∧ CandidateResult P v mem out ∧
      t ≤ 13*n+22 := by
  classical
  obtain ⟨read, hr, hRest, hBit, hRead⟩ :=
    readBit_correct mem Reg.restMask Reg.bit (by decide) (by decide) mat.workspace.jump
  have rKeep (i : ℕ) (hi : i ∉ candidateWrites) : read i = mem i := by
    have h : i ∉ [Reg.restMask, Reg.bit, Reg.quotient, Reg.twice] :=
      fun e => hi (by simp only [candidateWrites, List.mem_append]; tauto)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact hRead _ h.1 h.2.1 h.2.2.1 h.2.2.2
  have rTail : read Reg.tail = mem Reg.tail :=
    hRead _ (by decide) (by decide) (by decide) (by decide)
  have rMat : OrderMatrix P read := mat.congr (fun i h₁ h₂ => by
    change i ≤ 7 at h₂
    exact hRead _
      (by change i ≠ 30; omega) (by change i ≠ 28; omega)
      (by change i ≠ 13; omega) (by change i ≠ 14; omega))
    (fun a h₁ _ => rKeep a (not_candidateWrites_of_ge h₁))
  have skipResult (out : Memory) (hRest' : out Reg.restMask = mem Reg.restMask / 2)
      (hT : out Reg.tail = mem Reg.tail)
      (hSame : ∀ i, i ∉ candidateWrites → out i = mem i)
      (h : ¬candidateAllowed P mem v) : CandidateResult P v mem out := by
    refine ⟨hRest', ?_, ?_, ?_, fun i hi _ _ => hSame i hi⟩
    · simp [h, hSame _ (not_candidateWrites_of_ge hc)]
    · simp [h, hT]
    · simp [h, hSame _ (not_candidateWrites_of_ge hq)]
  by_cases hb : mem Reg.restMask % 2 = 0
  · have hz : read Reg.bit = 0 := hBit.trans hb
    have rIndex : read Reg.index = v.val := (rKeep _ (by decide)).trans hv
    obtain ⟨pred, t, hPredRun, hPerm, hBinary, hPredKeep, hPredTime⟩ :=
      testPredecessors_correct read rMat v rIndex
    rw [rKeep Reg.mask (by decide)] at hPerm
    have keep (i : ℕ) (hi : i ∉ candidateWrites) : pred i = mem i := by
      have hNot : i ∉ predecessorWrites := by
        intro h
        exact hi (by simp [candidateWrites, h])
      exact (hPredKeep i hNot).trans (rKeep i hi)
    have hPredRest := (hPredKeep Reg.restMask (by decide)).trans hRest
    have hPredTail := (hPredKeep Reg.tail (by decide)).trans rTail
    by_cases h : candidateAllowed P mem v
    · have hP : pred Reg.permitted = 1 := hPerm.2 h.2
      have pJump := (keep Reg.jump (by decide)).trans mat.workspace.jump
      have pOne := (keep Reg.one (by decide)).trans mat.workspace.one
      have cc : pred Reg.counts + (pred Reg.mask + pred Reg.power) = candidateCountAddress mem := by
        rw [keep Reg.counts (by decide), keep Reg.mask (by decide), keep Reg.power (by decide), candidateCountAddress]
      have qq : pred Reg.queue + pred Reg.tail = candidateQueueAddress mem := by
        rw [keep Reg.queue (by decide), hPredTail, candidateQueueAddress]
      obtain ⟨out, u, hAccRun, hCount, hTail, hAppend, hFrame, hAccTime⟩ :=
        accumulate_correct pred pJump pOne (by rw [cc]; exact hc) (by rw [qq]; exact hq)
          (by rw [cc, qq]; exact hsep h)
      rw [cc] at hCount hTail hAppend hFrame
      rw [qq] at hAppend hFrame
      have cKeep := keep _ (not_candidateWrites_of_ge hc)
      have qKeep := keep _ (not_candidateWrites_of_ge hq)
      rw [cKeep, keep Reg.count (by decide)] at hCount
      rw [cKeep, hPredTail] at hTail
      rw [cKeep, qKeep, keep Reg.mask (by decide), keep Reg.power (by decide)] at hAppend
      have hRun : Executes Reg.jump tryCandidate mem out (4 + (1 + (t + (1 + (u + 1))))) :=
        .seq hr (.ifYes hz (.seq hPredRun (.ifNo (by rw [hP]; decide) hAccRun (by
          rw [hFrame _ (by decide) (by change 3 ≠ _; change 38 ≤ _ at hc; omega)
            (by change 3 ≠ _; change 38 ≤ _ at hq; omega)]
          exact pJump))))
      refine ⟨out, _, hRun, ⟨?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hFrame _ (by decide) (by change 30 ≠ _; change 38 ≤ _ at hc; omega)
          (by change 30 ≠ _; change 38 ≤ _ at hq; omega)]
        exact hPredRest
      · simpa [h] using hCount
      · by_cases h0 : mem (candidateCountAddress mem) = 0 <;> simpa [h, h0] using hTail
      · simpa [h] using hAppend
      · intro i hi hC hQ
        have hNot : i ∉ accumulateWrites := fun he => hi (by simp [candidateWrites, he])
        rcases hC with hC | hC
        · rcases hQ with hQ | hQ
          · exact (hFrame i hNot hC hQ).trans (keep i hi)
          · have hOld : mem (candidateCountAddress mem) ≠ 0 := fun e => hQ ⟨h, e⟩
            by_cases he : i = candidateQueueAddress mem
            · subst i
              simpa [hOld] using hAppend
            · exact (hFrame i hNot hC he).trans (keep i hi)
        · exact (hC h).elim
    · have hNo : pred Reg.permitted ≠ 1 := fun e => h ⟨hb, hPerm.1 e⟩
      have hZero : pred Reg.permitted = 0 := by omega
      exact ⟨pred, 4 + (1 + (t + 1)),
        .seq hr (.ifYes hz (.seq hPredRun (.ifYes hZero (.skip pred)))),
        skipResult pred hPredRest hPredTail keep h, by omega⟩
  · have hNo : ¬candidateAllowed P mem v := fun h => hb h.1
    exact ⟨read, 6, .seq hr (.ifNo (fun h => hb (hBit.symm.trans h)) (.skip read) rMat.workspace.jump),
      skipResult read hRest rTail rKeep hNo, by omega⟩

private def maskStart : List Operation :=
  [.const Reg.maskLimit 1, .add Reg.remaining Reg.vertices Reg.jump]

private def maskStep : List Operation :=
  [.add Reg.maskLimit Reg.maskLimit Reg.maskLimit, .sub Reg.remaining Reg.remaining Reg.one]

def computeMaskLimit : Code :=
  .seq (.linear maskStart) (.whileNonzero Reg.remaining (.linear maskStep))

/-- The mask-address interval has size (2^n), computed with (n) doublings. -/
theorem computeMaskLimit_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hOne : mem Reg.one = 1) :
    ∃ out steps, Executes Reg.jump computeMaskLimit mem out steps ∧
      out Reg.maskLimit = 2 ^ mem Reg.vertices ∧
      (∀ i, i ≠ Reg.maskLimit → i ≠ Reg.remaining → out i = mem i) ∧
      steps ≤ 4 * mem Reg.vertices + 3 := by
  let n := mem Reg.vertices
  let Inv (s : Memory) : Prop :=
    s Reg.remaining ≤ n ∧ s Reg.maskLimit = 2 ^ (n - s Reg.remaining) ∧
      ∀ i, i ≠ Reg.maskLimit → i ≠ Reg.remaining → s i = mem i
  let init := maskStart.foldl Operation.apply mem
  have hi : init Reg.remaining = n := by simp [init, maskStart, Operation.apply, hz, n]
  have hinv : Inv init := by
    refine ⟨hi.le, ?_, ?_⟩
    · rw [hi]
      simp [init, maskStart, Operation.apply]
    · intro i hm hr
      simp [init, maskStart, Operation.apply, Function.update_of_ne, hm, hr]
  have hb (s : Memory) (hs : Inv s) (hr : s Reg.remaining ≠ 0) :
      ∃ out t, Executes Reg.jump (.linear maskStep) s out t ∧ Inv out ∧
        out Reg.jump = 0 ∧ out Reg.remaining < s Reg.remaining ∧ t ≤ 2 := by
    let out := maskStep.foldl Operation.apply s
    have hOne' : s Reg.one = 1 := (hs.2.2 _ (by decide) (by decide)).trans hOne
    have hrem : out Reg.remaining = s Reg.remaining - 1 := by
      simp [out, maskStep, Operation.apply, hOne']
    have hframe (i : ℕ) (hm : i ≠ Reg.maskLimit) (hr : i ≠ Reg.remaining) :
        out i = mem i := by
      simpa [out, maskStep, Operation.apply, Function.update_of_ne, hm, hr] using hs.2.2 i hm hr
    refine ⟨out, 2, Executes.linear _ _ _, ⟨?_, ?_, hframe⟩, ?_, ?_, le_rfl⟩
    · rw [hrem]
      exact (Nat.sub_le _ _).trans hs.1
    · have hpow : n - (s Reg.remaining - 1) = n - s Reg.remaining + 1 := by
        have := hs.1
        omega
      rw [hrem, hpow, pow_succ]
      simp [out, maskStep, Operation.apply, hs.2.1, Nat.mul_two]
    · exact (hframe _ (by decide) (by decide)).trans hz
    · rw [hrem]
      omega
  obtain ⟨out, t, hloop, ho, hdone, htime⟩ :=
    Executes.while_bounded Reg.jump Reg.remaining (.linear maskStep) Inv
      (fun s => s Reg.remaining) 2 hb init hinv
  refine ⟨out, 2+t, .seq (Executes.linear _ _ _) hloop, ?_, ho.2.2, ?_⟩
  · simpa [hdone, n] using ho.2.1
  · change t ≤ init Reg.remaining * (2 + 2) + 1 at htime
    rw [hi] at htime
    dsimp [n] at htime
    omega

private def counterSeedOps : List Operation := [
  .add Reg.queue Reg.counts Reg.maskLimit,
  .store Reg.counts Reg.one,
  .const Reg.head 0,
  .const Reg.tail 1,
  .const Reg.queued 1
]

def initializeCounters : Code := .seq computeMaskLimit (.linear counterSeedOps)

/-- Initially the only known ideal is the empty set, which has one extension and mask zero. -/
theorem initializeCounters_correct {n : ℕ} {P : PartialOrder (Fin n)} (mem : Memory)
    (ready : PreparedPoset P mem) :
    ∃ out t, Executes Reg.jump initializeCounters mem out t ∧
      out Reg.maskLimit = 2^n ∧ out Reg.queue = mem Reg.counts + 2^n ∧
      out Reg.head = 0 ∧ out Reg.tail = 1 ∧ out Reg.queued = 1 ∧
      (∀ i, 1 ≤ i → i ≤ Reg.counts → out i = mem i) ∧
      (∀ i, registerCount ≤ i → i ≠ mem Reg.counts → out i = mem i) ∧
      (∀ i, mem Reg.counts ≤ i → out i = if i = mem Reg.counts then 1 else 0) ∧
      t ≤ 4*n + 8 := by
  obtain ⟨mid, t, he, hMask, hFrame, hTime⟩ :=
    computeMaskLimit_correct mem ready.workspace.jump ready.workspace.one
  rw [ready.workspace.vertices] at hMask hTime
  have hC := hFrame Reg.counts (by decide) (by decide)
  have hOne := (hFrame Reg.one (by decide) (by decide)).trans ready.workspace.one
  let base := mem Reg.counts
  have hBase : registerCount ≤ base := ready.workspace.matrixLow.trans (by
    have := ready.workspace.matrixFits
    dsimp [base]
    omega)
  let out := counterSeedOps.foldl Operation.apply mid
  have eff : out = Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update mid Reg.queue (base + 2^n)) base 1)
          Reg.head 0) Reg.tail 1) Reg.queued 1 := by
    simp [out, counterSeedOps, Operation.apply, hC, hMask, hOne, base]
  refine ⟨out, t+5, .seq he (Executes.linear _ _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · have hne : Reg.maskLimit ≠ base := by change 38 ≤ base at hBase; change 34 ≠ _; omega
    rw [eff]
    simp [Function.update_of_ne hne, hMask]
  · have hne : Reg.queue ≠ base := by change 38 ≤ base at hBase; change 8 ≠ _; omega
    rw [eff]
    simp [Function.update_of_ne hne, base]
  · rw [eff]; simp
  · rw [eff]; simp
  · rw [eff]; simp
  · intro i hLow hHigh
    change i ≤ 7 at hHigh
    change 38 ≤ base at hBase
    have hq : i ≠ Reg.queue := by change _ ≠ 8; omega
    have hh : i ≠ Reg.head := by change _ ≠ 24; omega
    have ht : i ≠ Reg.tail := by change _ ≠ 25; omega
    have hqq : i ≠ Reg.queued := by change _ ≠ 37; omega
    have hm : i ≠ Reg.maskLimit := by change _ ≠ 34; omega
    have hr : i ≠ Reg.remaining := by change _ ≠ 9; omega
    have hb : i ≠ base := by omega
    rw [eff]
    simp [Function.update_of_ne, hq, hh, ht, hqq, hb, hFrame i hm hr]
  · intro i hi hb
    change i ≠ base at hb
    change 38 ≤ i at hi
    have hq : i ≠ Reg.queue := by change _ ≠ 8; omega
    have hh : i ≠ Reg.head := by change _ ≠ 24; omega
    have ht : i ≠ Reg.tail := by change _ ≠ 25; omega
    have hqq : i ≠ Reg.queued := by change _ ≠ 37; omega
    have hm : i ≠ Reg.maskLimit := by change _ ≠ 34; omega
    have hr : i ≠ Reg.remaining := by change _ ≠ 9; omega
    rw [eff]
    simp [Function.update_of_ne, hq, hh, ht, hqq, hb, hFrame i hm hr]
  · intro i hi
    change base ≤ i at hi
    change 38 ≤ base at hBase
    have hq : i ≠ Reg.queue := by change _ ≠ 8; omega
    have hh : i ≠ Reg.head := by change _ ≠ 24; omega
    have ht : i ≠ Reg.tail := by change _ ≠ 25; omega
    have hqq : i ≠ Reg.queued := by change _ ≠ 37; omega
    have hm : i ≠ Reg.maskLimit := by change _ ≠ 34; omega
    have hr : i ≠ Reg.remaining := by change _ ≠ 9; omega
    change out i = if i = base then 1 else 0
    rw [eff]
    simp only [Function.update_of_ne hh, Function.update_of_ne ht, Function.update_of_ne hqq]
    by_cases hb : i = base
    · simp [hb]
    · simp [Function.update_of_ne, hq, hb, hFrame i hm hr, ready.free i hi]

def advanceCandidate : Code :=
  .linear [.add Reg.power Reg.power Reg.power, .add Reg.index Reg.index Reg.one,
    .sub Reg.remaining Reg.remaining Reg.one]

theorem advanceCandidate_correct (mem : Memory) (hone : mem Reg.one = 1) :
    ∃ out, Executes Reg.jump advanceCandidate mem out 3 ∧
      out Reg.power = mem Reg.power + mem Reg.power ∧
      out Reg.index = mem Reg.index+1 ∧ out Reg.remaining = mem Reg.remaining-1 ∧
      ∀ i, i ≠ Reg.power → i ≠ Reg.index → i ≠ Reg.remaining → out i = mem i := by
  refine ⟨_, Executes.linear Reg.jump _ mem, ?_, ?_, ?_, ?_⟩
  · simp [Operation.apply]
  · simp [Operation.apply, hone]
  · simp [Operation.apply, hone]
  · intro i hp hi hr
    simp [Operation.apply, Function.update_of_ne, hp, hi, hr]

def scanCandidate : Code := .seq tryCandidate advanceCandidate

private def startParentOps : List Operation := [
  .add Reg.pointer Reg.queue Reg.head,
  .load Reg.mask Reg.pointer,
  .add Reg.pointer Reg.counts Reg.mask,
  .load Reg.count Reg.pointer,
  .add Reg.restMask Reg.mask Reg.jump,
  .const Reg.index 0,
  .const Reg.power 1,
  .add Reg.remaining Reg.vertices Reg.jump
]

def startParent : Code := .linear startParentOps

def parentStartWrites : List ℕ :=
  [Reg.pointer, Reg.mask, Reg.count, Reg.restMask, Reg.index, Reg.power, Reg.remaining]

theorem parentStartWrites_lt (i : ℕ) (hi : i ∈ parentStartWrites) : i < registerCount := by
  simp [parentStartWrites, Reg.pointer, Reg.mask, Reg.count, Reg.restMask, Reg.index,
    Reg.power, Reg.remaining] at hi
  change i < 38
  omega

theorem startParent_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hq : registerCount ≤ mem Reg.queue) (hc : registerCount ≤ mem Reg.counts) :
    let mask := mem (mem Reg.queue + mem Reg.head)
    ∃ out, Executes Reg.jump startParent mem out 8 ∧
      out Reg.mask = mask ∧ out Reg.count = mem (mem Reg.counts + mask) ∧ out Reg.restMask = mask ∧
      out Reg.index = 0 ∧ out Reg.power = 1 ∧ out Reg.remaining = mem Reg.vertices ∧
      ∀ i, i ∉ parentStartWrites → out i = mem i := by
  let mask := mem (mem Reg.queue + mem Reg.head)
  let out := startParentOps.foldl Operation.apply mem
  have qp : mem Reg.queue + mem Reg.head ≠ Reg.pointer := by
    change 38 ≤ mem Reg.queue at hq
    change _ ≠ 11
    omega
  have cp : mem Reg.counts + mask ≠ Reg.pointer := by
    change 38 ≤ mem Reg.counts at hc
    change _ ≠ 11
    omega
  have cm : mem Reg.counts + mask ≠ Reg.mask := by
    change 38 ≤ mem Reg.counts at hc
    change _ ≠ 26
    omega
  refine ⟨out, Executes.linear _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [out, startParentOps, Operation.apply, Function.update_of_ne, qp, mask]
  · change out Reg.count = mem (mem Reg.counts + mask)
    simp [out, startParentOps, Operation.apply, Function.update_of_ne, qp, cp, cm, ← show
      mask = mem (mem Reg.queue + mem Reg.head) from rfl]
  · simp [out, startParentOps, Operation.apply, Function.update_of_ne, qp, hz, mask]
  · simp [out, startParentOps, Operation.apply]
  · simp [out, startParentOps, Operation.apply]
  · simp [out, startParentOps, Operation.apply, hz]
  · intro i hi
    simp only [parentStartWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨hp, hm, hc', hr, hi, hp', hn⟩ := hi
    simp [out, startParentOps, Operation.apply, Function.update_of_ne, hp, hm, hc', hr, hi, hp', hn]

def finishParent : Code :=
  .linear [.add Reg.head Reg.head Reg.one, .sub Reg.queued Reg.tail Reg.head]

theorem finishParent_correct (mem : Memory) (hone : mem Reg.one = 1) :
    ∃ out, Executes Reg.jump finishParent mem out 2 ∧
      out Reg.head = mem Reg.head+1 ∧ out Reg.queued = mem Reg.tail-(mem Reg.head+1) ∧
      ∀ i, i ≠ Reg.head → i ≠ Reg.queued → out i = mem i := by
  refine ⟨_, Executes.linear Reg.jump _ mem, ?_, ?_, ?_⟩
  · simp [Operation.apply, hone]
  · simp [Operation.apply, hone]
  · intro i hh hq
    simp [Operation.apply, Function.update_of_ne, hh, hq]

def returnCount : Code :=
  .linear [.sub Reg.pointer Reg.maskLimit Reg.one, .add Reg.pointer Reg.counts Reg.pointer,
    .load Reg.input Reg.pointer]

theorem returnCount_correct (mem : Memory) (hone : mem Reg.one = 1)
    (hc : registerCount ≤ mem Reg.counts) :
    ∃ out, Executes Reg.jump returnCount mem out 3 ∧
      out Reg.input = mem (mem Reg.counts + (mem Reg.maskLimit-1)) := by
  have hp : mem Reg.counts + (mem Reg.maskLimit-1) ≠ Reg.pointer := by
    change 38 ≤ mem Reg.counts at hc
    change _ ≠ 11
    omega
  exact ⟨_, Executes.linear _ _ _, by simp [Operation.apply, hone, Function.update_of_ne, hp,
    Function.update_idem]⟩

/-- Registers kept between parent visits. All other work registers can be cleared at that point. -/
def frontierRegister (i : ℕ) : Prop :=
  (1 ≤ i ∧ i ≤ Reg.queue) ∨ i = Reg.maskLimit ∨ i = Reg.head ∨ i = Reg.tail ∨ i = Reg.queued

instance (i : ℕ) : Decidable (frontierRegister i) := by
  unfold frontierRegister
  infer_instance

theorem frontierRegister_lt {i : ℕ} (h : frontierRegister i) : i < registerCount := by
  unfold frontierRegister Reg.queue Reg.maskLimit Reg.head Reg.tail Reg.queued at h
  change i < 38
  omega

theorem candidate_keeps_frontier {i : ℕ} (h : frontierRegister i) (ht : i ≠ Reg.tail) :
    i ∉ candidateWrites ∧ i ≠ Reg.power ∧ i ≠ Reg.index ∧ i ≠ Reg.remaining := by
  unfold frontierRegister Reg.queue Reg.maskLimit Reg.head Reg.tail Reg.queued at h
  change i ≠ 25 at ht
  simp [candidateWrites, predecessorWrites, accumulateWrites, Reg.restMask, Reg.bit, Reg.quotient,
    Reg.twice, Reg.trial, Reg.pointer, Reg.value, Reg.permitted, Reg.rowOffset, Reg.rowLeft,
    Reg.child, Reg.childCount, Reg.tail, Reg.power, Reg.index, Reg.remaining]
  omega

theorem parentStart_keeps_frontier {i : ℕ} (h : frontierRegister i) : i ∉ parentStartWrites := by
  unfold frontierRegister Reg.queue Reg.maskLimit Reg.head Reg.tail Reg.queued at h
  simp [parentStartWrites, Reg.pointer, Reg.mask, Reg.count, Reg.restMask, Reg.index,
    Reg.power, Reg.remaining]
  omega

private def clearTargets : List ℕ :=
  (List.range registerCount).filter (fun i => !decide (frontierRegister i))

def clearScratch : Code := .linear (clearTargets.map (fun i => .const i 0))

private theorem clear_effect (targets : List ℕ) (mem : Memory) (i : ℕ) :
    (targets.map (fun a => Operation.const a 0)).foldl Operation.apply mem i =
      (if i ∈ targets then 0 else mem i) := by
  induction targets generalizing mem with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.foldl_cons, ih, Operation.apply, List.mem_cons]
    by_cases ha : i = a <;> by_cases hr : i ∈ rest <;>
      simp [ha, hr, Function.update_of_ne]

theorem clearScratch_correct (mem : Memory) :
    ∃ out t, Executes Reg.jump clearScratch mem out t ∧
      (∀ i, frontierRegister i → out i = mem i) ∧
      (∀ i, registerCount ≤ i → out i = mem i) ∧
      (∀ i, i < registerCount → ¬frontierRegister i → out i = 0) ∧
      t ≤ registerCount := by
  refine ⟨_, _, Executes.linear Reg.jump _ mem, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [clear_effect]
    simp [clearTargets, hi]
  · intro i hi
    rw [clear_effect]
    simp [clearTargets, Nat.not_lt_of_ge hi]
  · intro i hi hn
    rw [clear_effect]
    simp [clearTargets, hi, hn]
  · have h := List.length_filter_le (l := List.range registerCount)
      (p := fun i => !decide (frontierRegister i))
    simpa [clearTargets] using h

def processParent : Code :=
  .seq startParent (.seq (.whileNonzero Reg.remaining scanCandidate) (.seq finishParent clearScratch))

def prepareCounts : Code :=
  .seq (.seq prepareInput closeOrder) (.seq initializeCounters clearScratch)

/-- Visit each positive-count ideal once in FIFO order. Counts are addressed by their bit masks. -/
def visitIdeals : Code := .whileNonzero Reg.queued processParent

def code : Code := .seq prepareCounts (.seq visitIdeals returnCount)

def program : List MinrankTW.Instr := code.compile Reg.jump 0

end CountingLinExt33.IdealMachine

open CountingLinExt33
open MinrankTW

open CountingLinExt33.Main CountingLinExt33.IdealMachine CountingLinExt33.RAM

private noncomputable def idealLayer {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.powerset.filter (fun I => IdealOn P Finset.univ I ∧ I.card = k)

private theorem mem_idealLayer {n k : ℕ} {P : PartialOrder (Fin n)} {I : Finset (Fin n)} :
    I ∈ idealLayer P k ↔ IdealOn P Finset.univ I ∧ I.card = k := by
  classical
  simp [idealLayer]

private def CanAdd {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∉ I ∧ ∀ u, P.lt u v → u ∈ I

private noncomputable def nextIdeals {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.filter (CanAdd P I)).image (fun v => insert v I)

private theorem mem_nextIdeals {n : ℕ} {P : PartialOrder (Fin n)} {I J : Finset (Fin n)} :
    J ∈ nextIdeals P I ↔ ∃ v, CanAdd P I v ∧ insert v I = J := by
  classical
  simp [nextIdeals]

private theorem next_ideal_layer {n k : ℕ} (P : PartialOrder (Fin n)) :
    (idealLayer P k).biUnion (nextIdeals P) = idealLayer P (k + 1) := by
  classical
  ext J
  rw [Finset.mem_biUnion, mem_idealLayer]
  constructor
  · rintro ⟨I, hI, hJ⟩
    obtain ⟨hi, hcard⟩ := mem_idealLayer.1 hI
    obtain ⟨v, hv, rfl⟩ := mem_nextIdeals.1 hJ
    refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [Finset.card_insert_of_notMem hv.1, hcard]⟩
    intro b hb u hu hub
    rcases Finset.mem_insert.1 hb with h | hb
    · rw [h] at hub
      exact Finset.mem_insert_of_mem (hv.2 u hub)
    · exact Finset.mem_insert_of_mem (hi.2 b hb u hu hub)
  · rintro ⟨hJ, hcard⟩
    have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
    let transitive : IsTrans (Fin n) P.le := ⟨P.le_trans⟩
    obtain ⟨v, hv, hmax⟩ := @Finset.exists_maximal _ P.toLE transitive J hJne
    have hvlt (z : Fin n) (hz : z ∈ J) : ¬ P.lt v z := by
      intro h
      obtain ⟨hle, hnle⟩ := (P.lt_iff_le_not_ge v z).1 h
      exact hnle (hmax hz hle)
    have hin (b : Fin n) (hb : b ∈ J) (u : Fin n) (hub : P.lt u b) : u ∈ J.erase v := by
      refine Finset.mem_erase.2 ⟨?_, hJ.2 b hb u (Finset.mem_univ u) hub⟩
      intro h
      exact hvlt b hb (h ▸ hub)
    refine ⟨J.erase v, mem_idealLayer.2 ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
    · intro b hb u _ hub
      exact hin b (Finset.mem_of_mem_erase hb) u hub
    · rw [Finset.card_erase_of_mem hv, hcard, Nat.add_sub_cancel]
    · exact mem_nextIdeals.2 ⟨v, ⟨Finset.notMem_erase _ _, hin v hv⟩, Finset.insert_erase hv⟩

private theorem sum_ideal_layers {n : ℕ} (P : PartialOrder (Fin n)) :
    (∑ k ∈ Finset.range (n + 1), (idealLayer P k).card) = idealCount P Finset.univ := by
  classical
  let all := (Finset.univ : Finset (Fin n)).powerset.filter (IdealOn P Finset.univ)
  have hf (I : Finset (Fin n)) (_ : I ∈ all) : I.card ∈ Finset.range (n + 1) := by
    apply Finset.mem_range.2
    have hc := Finset.card_le_univ I
    rw [Fintype.card_fin] at hc
    omega
  have h := Finset.card_eq_sum_card_fiberwise hf
  change (∑ k ∈ Finset.range (n + 1), (idealLayer P k).card) = all.card
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ext I
  rw [mem_idealLayer]
  simp [all]



private def maskOf {n : ℕ} (I : Finset (Fin n)) : ℕ :=
  ∑ v : Fin n, if v ∈ I then 2 ^ v.val else 0

private def succMembers {n : ℕ} (I : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.succ ∈ I

private theorem mask_split {n : ℕ} (I : Finset (Fin (n+1))) :
    maskOf I = 2 * maskOf (succMembers I) + (if 0 ∈ I then 1 else 0) := by
  unfold maskOf
  rw [Fin.sum_univ_succ, Nat.add_comm]
  simp only [Fin.val_zero, pow_zero]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm : i ∈ succMembers I ↔ i.succ ∈ I := by simp [succMembers]
  rw [if_congr hm rfl rfl, Fin.val_succ, pow_succ]
  split <;> simp [Nat.mul_comm]

private theorem mask_div_two {n : ℕ} (I : Finset (Fin (n+1))) :
    maskOf I / 2 = maskOf (succMembers I) := by
  rw [mask_split]
  split <;> omega

private theorem mask_bit {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    (maskOf I).testBit i.val = decide (i ∈ I) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (maskOf I).testBit 0 = decide ((0 : Fin (n+1)) ∈ I)
      by_cases h : (0 : Fin (n+1)) ∈ I
      · simp only [h, decide_true]
        apply Nat.mod_two_eq_one_iff_testBit_zero.1
        rw [mask_split, if_pos h]
        omega
      · simp only [h, decide_false]
        apply Nat.mod_two_eq_zero_iff_testBit_zero.1
        rw [mask_split, if_neg h]
        omega
    · rw [Fin.val_succ, Nat.testBit_add_one, mask_div_two, ih]
      simp [succMembers]

private theorem mask_injective (n : ℕ) : Function.Injective (@maskOf n) := by
  intro I J h
  ext i
  have hb := congrArg (fun x => Nat.testBit x i.val) h
  simpa [mask_bit] using hb

private theorem mask_bound {n : ℕ} (I : Finset (Fin n)) : maskOf I < 2^n := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    rw [mask_split, pow_succ]
    have h := ih (succMembers I)
    split <;> omega

private theorem mask_finite_sum {n : ℕ} (I : Finset (Fin n)) :
    maskOf I = ∑ v ∈ I, 2 ^ v.val := by
  unfold maskOf
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun v => v ∈ I) = I := by ext; simp
  rw [h]

private theorem mask_insert {n : ℕ} (I : Finset (Fin n)) (v : Fin n) (hv : v ∉ I) :
    maskOf (insert v I) = maskOf I + 2 ^ v.val := by
  rw [mask_finite_sum, mask_finite_sum, Finset.sum_insert hv, Nat.add_comm]

private theorem mask_full (n : ℕ) : maskOf (Finset.univ : Finset (Fin n)) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    rw [mask_split]
    have he : succMembers (Finset.univ : Finset (Fin (n+1))) = Finset.univ := by
      ext; simp [succMembers]
    rw [he, ih, if_pos (Finset.mem_univ 0), pow_succ]
    have h := Nat.two_pow_pos n
    omega

private theorem maximal_predecessor {n k : ℕ} (P : PartialOrder (Fin n))
    (J : Finset (Fin n)) (hJ : IdealOn P Finset.univ J) (hcard : J.card = k + 1)
    (v : Fin n) (hv : v ∈ maxElems P J) :
    J.erase v ∈ (idealLayer P k).filter (fun I => J ∈ nextIdeals P I) := by
  classical
  have hmax : v ∈ J ∧ ∀ z ∈ J, ¬ P.lt v z := by simpa [maxElems] using hv
  have hclosed (b : Fin n) (hb : b ∈ J) (x : Fin n) (hxb : P.lt x b) :
      x ∈ J.erase v := by
    refine Finset.mem_erase.2 ⟨fun he => hmax.2 b hb (he ▸ hxb),
      hJ.2 b hb x (Finset.mem_univ x) hxb⟩
  apply Finset.mem_filter.2
  refine ⟨mem_idealLayer.2 ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
  · intro b hb u _ hub
    exact hclosed b (Finset.mem_of_mem_erase hb) u hub
  · rw [Finset.card_erase_of_mem hmax.1, hcard, Nat.add_sub_cancel]
  · exact mem_nextIdeals.2
      ⟨v, ⟨Finset.notMem_erase _ _, hclosed v hmax.1⟩, Finset.insert_erase hmax.1⟩

private theorem erase_of_predecessor {n k : ℕ} (P : PartialOrder (Fin n))
    (J I : Finset (Fin n))
    (h : I ∈ (idealLayer P k).filter (fun I => J ∈ nextIdeals P I)) :
    ∃ v ∈ maxElems P J, J.erase v = I := by
  classical
  obtain ⟨hI, hstep⟩ := Finset.mem_filter.1 h
  obtain ⟨v, hv, rfl⟩ := mem_nextIdeals.1 hstep
  refine ⟨v, ?_, Finset.erase_insert hv.1⟩
  have hclosed := (mem_idealLayer.1 hI).1
  simp only [maxElems, Finset.mem_filter, Finset.mem_insert_self, true_and]
  intro z hz hvz
  rcases Finset.mem_insert.1 hz with rfl | hzI
  · exact @lt_irrefl _ P.toPreorder _ hvz
  · exact hv.1 (hclosed.2 z hzI v (Finset.mem_univ v) hvz)

private noncomputable def layerCounts {n : ℕ} (P : PartialOrder (Fin n)) :
    ℕ → Finset (Fin n) → ℕ
  | 0, J => if J = ∅ then 1 else 0
  | k+1, J => by
    classical
    exact ∑ I ∈ (idealLayer P k).filter (fun I => J ∈ nextIdeals P I), layerCounts P k I

private theorem layerCounts_pos {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ)
    (J : Finset (Fin n)) (hJ : J ∈ idealLayer P k) : 0 < layerCounts P k J := by
  classical
  induction k generalizing J with
  | zero =>
    have h : J = ∅ := Finset.card_eq_zero.1 (mem_idealLayer.1 hJ).2
    simp [layerCounts, h]
  | succ k ih =>
    rw [← next_ideal_layer P] at hJ
    obtain ⟨I, hI, hnext⟩ := Finset.mem_biUnion.1 hJ
    have him : I ∈ (idealLayer P k).filter (fun I => J ∈ nextIdeals P I) :=
      Finset.mem_filter.2 ⟨hI, hnext⟩
    rw [layerCounts]
    exact (ih I hI).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le _) him)

private theorem layerCounts_recurrence {n : ℕ} (P : PartialOrder (Fin n))
    (J : Finset (Fin n)) (hJ : IdealOn P Finset.univ J) (hne : J.Nonempty) :
    layerCounts P J.card J = ∑ v ∈ maxElems P J, layerCounts P (J.erase v).card (J.erase v) := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.2 hne))
  have hk' : J.card = k + 1 := hk
  rw [hk', layerCounts]
  symm
  refine Finset.sum_bij (fun v _ => J.erase v)
    (fun v hv => maximal_predecessor P J hJ hk' v hv) ?_ ?_ ?_
  · intro v hv w hw he
    have hvm : v ∈ J := (Finset.mem_filter.1 hv).1
    by_contra hne
    have hm : v ∈ J.erase w := Finset.mem_erase.2 ⟨hne, hvm⟩
    exact Finset.notMem_erase v J (he.symm ▸ hm)
  · intro I hI
    obtain ⟨v, hv, h⟩ := erase_of_predecessor P J I hI
    exact ⟨v, hv, h⟩
  · intro v hv
    have hm : J.erase v ∈ idealLayer P k :=
      (Finset.mem_filter.1 (maximal_predecessor P J hJ hk' v hv)).1
    rw [(mem_idealLayer.1 hm).2]

/-- The forward sum over the preceding layer returns the correct count for the full ideal. -/
private theorem layerCounts_correct {n : ℕ} (P : PartialOrder (Fin n)) :
    layerCounts P (Finset.univ : Finset (Fin n)).card Finset.univ = extensionCount P := by
  exact (CountingLinExt33.order_ideal_recurrence n P
    (fun I => layerCounts P I.card I) (by simp [layerCounts])
    (layerCounts_recurrence P)).2

private theorem next_ideal_card {n : ℕ} {P : PartialOrder (Fin n)} {I J : Finset (Fin n)}
    (h : J ∈ nextIdeals P I) : J.card = I.card + 1 := by
  obtain ⟨v, hv, rfl⟩ := mem_nextIdeals.1 h
  exact Finset.card_insert_of_notMem hv.1

/-- A FIFO frontier whose next item has rank `cut` has served every ideal of smaller rank. -/
private theorem earlier_ideals_served {n : ℕ} (P : PartialOrder (Fin n))
    (seen served : Finset (Finset (Fin n))) (cut : ℕ)
    (emptySeen : ∅ ∈ seen)
    (closed : ∀ I ∈ served, nextIdeals P I ⊆ seen)
    (earlier : ∀ I ∈ seen, I.card < cut → I ∈ served) :
    ∀ k < cut, ∀ I ∈ idealLayer P k, I ∈ served := by
  intro k
  induction k with
  | zero =>
    intro hk I hI
    have hc := (mem_idealLayer.1 hI).2
    obtain rfl := Finset.card_eq_zero.1 hc
    exact earlier _ emptySeen (by simpa using hk)
  | succ k ih =>
    intro hk I hI
    have hc := (mem_idealLayer.1 hI).2
    rw [← next_ideal_layer] at hI
    obtain ⟨J, hJ, hnext⟩ := Finset.mem_biUnion.1 hI
    exact earlier I (closed J (ih (by omega) J hJ) hnext) (hc.symm ▸ hk)

private noncomputable def counterFrom {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (I : Finset (Fin n)) : ℕ := by
  classical
  exact (if I = ∅ then 1 else 0) +
     ∑ J ∈ served, if I ∈ nextIdeals P J then layerCounts P J.card J else 0

private theorem counterFrom_insert {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (J : Finset (Fin n)) (hj : J ∉ served)
    (I : Finset (Fin n)) :
    counterFrom P (insert J served) I =
      counterFrom P served I + (if I ∈ nextIdeals P J then layerCounts P J.card J else 0) := by
  classical
  simp only [counterFrom, Finset.sum_insert hj]
  omega

private theorem counterFrom_pos {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (hserved : ∀ J ∈ served, IdealOn P Finset.univ J) :
    0 < counterFrom P served I ↔ I = ∅ ∨ ∃ J ∈ served, I ∈ nextIdeals P J := by
  classical
  by_cases he : I = ∅
  · simp [counterFrom, he]
  · simp only [counterFrom, he, if_false, Nat.zero_add, false_or]
    constructor
    · intro h
      by_contra! hnone
      have hsum : (∑ J ∈ served, if I ∈ nextIdeals P J then layerCounts P J.card J else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro J hj
        simp [hnone J hj]
      omega
    · rintro ⟨J, hj, hEdge⟩
      have hp := layerCounts_pos P J.card J (mem_idealLayer.2 ⟨hserved J hj, rfl⟩)
      have h := Finset.single_le_sum (s := served)
        (f := fun J => if I ∈ nextIdeals P J then layerCounts P J.card J else 0)
        (fun _ _ => Nat.zero_le _) hj
      exact hp.trans_le (by simpa [hEdge] using h)

/-- Once all smaller ideals have been served, an ideal's counter equals its full layer count. -/
private theorem counterFrom_complete {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (hserved : ∀ J ∈ served, IdealOn P Finset.univ J)
    (hall : ∀ J, IdealOn P Finset.univ J → J.card < I.card → J ∈ served) :
    counterFrom P served I = layerCounts P I.card I := by
  classical
  by_cases he : I = ∅
  · subst I
    have hempty (J : Finset (Fin n)) : ∅ ∉ nextIdeals P J := by
      intro h
      have hc := next_ideal_card h
      simp at hc
    simp [counterFrom, layerCounts, hempty]
  · have hn := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 he)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hs : served.filter (fun J => I ∈ nextIdeals P J) =
        (idealLayer P k).filter (fun J => I ∈ nextIdeals P J) := by
      ext J
      simp only [Finset.mem_filter, mem_idealLayer]
      constructor
      · rintro ⟨hJ, h⟩
        have hc := next_ideal_card h
        exact ⟨⟨hserved J hJ, by omega⟩, h⟩
      · rintro ⟨⟨hIdeal, hc⟩, h⟩
        exact ⟨hall J hIdeal (by omega), h⟩
    rw [counterFrom, if_neg he, Nat.zero_add, ← Finset.sum_filter, hs, hk, layerCounts]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [(mem_idealLayer.1 (Finset.mem_filter.1 hJ).1).2]

private theorem layerCounts_factorial {n : ℕ} (P : PartialOrder (Fin n))
    (k : ℕ) (I : Finset (Fin n)) (hI : I ∈ idealLayer P k) :
    layerCounts P k I ≤ k.factorial := by
  classical
  induction k generalizing I with
  | zero => simp [layerCounts]; split <;> decide
  | succ k ih =>
    obtain ⟨hIdeal, hcard⟩ := mem_idealLayer.1 hI
    have hn : I.Nonempty := Finset.card_pos.1 (by omega)
    rw [← hcard, layerCounts_recurrence P I hIdeal hn, hcard, Nat.factorial_succ]
    calc
      _ ≤ ∑ _v ∈ maxElems P I, k.factorial := by
        apply Finset.sum_le_sum
        intro v hv
        have hm := (Finset.mem_filter.1 (maximal_predecessor P I hIdeal hcard v hv)).1
        rw [(mem_idealLayer.1 hm).2]
        exact ih _ hm
      _ = (maxElems P I).card * k.factorial := by simp
      _ ≤ (k+1) * k.factorial := by
        apply Nat.mul_le_mul_right
        rw [← hcard]
        exact Finset.card_filter_le _ _


private structure IdealFrontier {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (queue : List (Finset (Fin n))) : Prop where
  nodup : queue.Nodup
  disjoint : ∀ I ∈ queue, I ∉ served
  ordered : queue.Pairwise (fun I J => I.card ≤ J.card)
  window : ∀ I ∈ queue, ∀ J ∈ queue, J.card ≤ I.card + 1
  ideals : ∀ I ∈ served ∪ queue.toFinset, IdealOn P Finset.univ I
  discovered : ∀ I, I ∈ served ∪ queue.toFinset ↔ I = ∅ ∨ ∃ J ∈ served, I ∈ nextIdeals P J

private theorem frontier_initial {n : ℕ} (P : PartialOrder (Fin n)) :
    IdealFrontier P ∅ [∅] := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
  · intro I hI
    have h : I = ∅ := by simpa using hI
    subst I
    simp [IdealOn]
  · simp

/-- Serving the first item and appending its previously unseen neighbors preserves the FIFO
frontier. The new neighbors may be appended in any order. -/
private theorem frontier_advance {n : ℕ} {P : PartialOrder (Fin n)} {served : Finset (Finset (Fin n))}
    {I : Finset (Fin n)} {rest children : List (Finset (Fin n))}
    (h : IdealFrontier P served (I :: rest))
    (hNew : children.toFinset = nextIdeals P I \ (served ∪ (I :: rest).toFinset))
    (hUnique : children.Nodup) :
    IdealFrontier P (insert I served) (rest ++ children) := by
  classical
  let seen := served ∪ (I :: rest).toFinset
  have hI : I ∈ seen := Finset.mem_union.2 (Or.inr (List.mem_toFinset.2 (by simp)))
  have hRest (J : Finset (Fin n)) (hJ : J ∈ rest) : J ∈ seen :=
    Finset.mem_union.2 (Or.inr (List.mem_toFinset.2 (List.mem_cons_of_mem _ hJ)))
  have hChild (J : Finset (Fin n)) (hJ : J ∈ children) :
      J ∈ nextIdeals P I ∧ J ∉ seen := by
    apply Finset.mem_sdiff.1
    rw [← hNew]
    exact List.mem_toFinset.2 hJ
  have hRank (J : Finset (Fin n)) (hJ : J ∈ children) : J.card = I.card + 1 :=
    next_ideal_card (hChild J hJ).1
  have hCons := List.nodup_cons.1 h.nodup
  have hOrder := List.pairwise_cons.1 h.ordered
  have hAdded : insert I served ∪ (rest ++ children).toFinset = seen ∪ nextIdeals P I := by
    ext J
    simp only [seen, List.toFinset_append, List.toFinset_cons, hNew, Finset.mem_union,
      Finset.mem_insert, Finset.mem_sdiff]
    tauto
  refine ⟨List.nodup_append.2 ⟨hCons.2, hUnique, ?_⟩, ?_,
    List.pairwise_append.2 ⟨hOrder.2, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro J hJ K hK he
    exact (hChild K hK).2 (he ▸ hRest J hJ)
  · intro J hJ hServed
    rcases List.mem_append.1 hJ with hJ | hJ
    · rcases Finset.mem_insert.1 hServed with rfl | hOld
      · exact hCons.1 hJ
      · exact h.disjoint _ (List.mem_cons_of_mem _ hJ) hOld
    · apply (hChild J hJ).2
      rcases Finset.mem_insert.1 hServed with rfl | hOld
      · exact hI
      · exact Finset.mem_union.2 (Or.inl hOld)
  · apply List.pairwise_of_forall_mem_list
    intro J hJ K hK
    rw [hRank J hJ, hRank K hK]
  · intro J hJ K hK
    rw [hRank K hK]
    exact h.window I (by simp) J (List.mem_cons_of_mem _ hJ)
  · intro J hJ K hK
    rcases List.mem_append.1 hJ with hJ | hJ <;> rcases List.mem_append.1 hK with hK | hK
    · exact h.window J (List.mem_cons_of_mem _ hJ) K (List.mem_cons_of_mem _ hK)
    · rw [hRank K hK]
      exact Nat.add_le_add_right (hOrder.1 J hJ) 1
    · rw [hRank J hJ]
      exact (h.window I (by simp) K (List.mem_cons_of_mem _ hK)).trans (Nat.le_add_right _ _)
    · rw [hRank J hJ, hRank K hK]
      exact Nat.le_add_right _ _
  · intro J hJ
    rw [hAdded] at hJ
    rcases Finset.mem_union.1 hJ with hOld | hNext
    · exact h.ideals _ hOld
    · have hMem : J ∈ (idealLayer P I.card).biUnion (nextIdeals P) :=
        Finset.mem_biUnion.2 ⟨I, mem_idealLayer.2 ⟨h.ideals I hI, rfl⟩, hNext⟩
      rw [next_ideal_layer P] at hMem
      exact (mem_idealLayer.1 hMem).1
  · intro J
    rw [hAdded, Finset.mem_union]
    change (J ∈ served ∪ (I :: rest).toFinset ∨ J ∈ nextIdeals P I) ↔ _
    rw [h.discovered J]
    constructor
    · rintro ((he | ⟨K, hK, hE⟩) | hm)
      · exact Or.inl he
      · exact Or.inr ⟨K, Finset.mem_insert_of_mem hK, hE⟩
      · exact Or.inr ⟨I, Finset.mem_insert_self _ _, hm⟩
    · rintro (he | ⟨K, hK, hE⟩)
      · exact Or.inl (Or.inl he)
      · rcases Finset.mem_insert.1 hK with rfl | hK
        · exact Or.inr hE
        · exact Or.inl (Or.inr ⟨K, hK, hE⟩)

private theorem frontier_first_count {n : ℕ} {P : PartialOrder (Fin n)}
    {served : Finset (Finset (Fin n))} {I : Finset (Fin n)} {rest : List (Finset (Fin n))}
    (h : IdealFrontier P served (I :: rest)) :
    counterFrom P served I = layerCounts P I.card I := by
  apply counterFrom_complete P served I
  · exact fun J hJ => h.ideals J (Finset.mem_union.2 (Or.inl hJ))
  · intro J hIdeal hj
    let seen := served ∪ (I :: rest).toFinset
    have earlier (K : Finset (Fin n)) (hk : K ∈ seen) (hRank : K.card < I.card) : K ∈ served := by
      rcases Finset.mem_union.1 hk with hYes | hWait
      · exact hYes
      · rcases List.mem_cons.1 (List.mem_toFinset.1 hWait) with rfl | hRest
        · omega
        · have := (List.pairwise_cons.1 h.ordered).1 K hRest
          omega
    have initial : (∅ : Finset (Fin n)) ∈ seen := (h.discovered ∅).2 (Or.inl rfl)
    have closed (K : Finset (Fin n)) (hk : K ∈ served) : nextIdeals P K ⊆ seen :=
      fun _ hm => (h.discovered _).2 (Or.inr ⟨K, hk, hm⟩)
    exact earlier_ideals_served P seen served I.card initial closed earlier
      J.card hj J (mem_idealLayer.2 ⟨hIdeal, rfl⟩)


private theorem maskOf_bit_value {n : ℕ} (I : Finset (Fin n)) (v : Fin n) :
    ((maskOf I / 2^v.val) % 2 = 1) ↔ v ∈ I := by
  rw [Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add, mask_bit]
  simp

private theorem counterFrom_mono {n : ℕ} (P : PartialOrder (Fin n))
    {served all : Finset (Finset (Fin n))} (h : served ⊆ all) (I : Finset (Fin n)) :
    counterFrom P served I ≤ counterFrom P all I := by
  classical
  unfold counterFrom
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

/-- Every partial counter fits in a polynomial number of bits. -/
private theorem counterFrom_word_bound {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (hI : IdealOn P Finset.univ I) (hs : ∀ J ∈ served, IdealOn P Finset.univ J) :
    counterFrom P served I ≤ 2^((n+1)^2) := by
  classical
  let all := (Finset.univ : Finset (Fin n)).powerset.filter (IdealOn P Finset.univ)
  have hall : ∀ J, IdealOn P Finset.univ J → J ∈ all := fun J h =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ J), h⟩
  have hfull : counterFrom P all I = layerCounts P I.card I :=
    counterFrom_complete P all I (fun J h => (Finset.mem_filter.1 h).2) (fun J h _ => hall J h)
  have hsize : I.card ≤ n := by simpa using Finset.card_le_univ I
  calc
    _ ≤ counterFrom P all I := counterFrom_mono P (fun J h => hall J (hs J h)) I
    _ = layerCounts P I.card I := hfull
    _ ≤ I.card.factorial := layerCounts_factorial P I.card I (mem_idealLayer.2 ⟨hI, rfl⟩)
    _ ≤ n.factorial := Nat.factorial_le hsize
    _ ≤ n^n := Nat.factorial_le_pow n
    _ ≤ (2^n)^n := Nat.pow_le_pow_left n.lt_two_pow_self.le _
    _ = 2^(n*n) := (pow_mul ..).symm
    _ ≤ 2^((n+1)^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem frontier_finished {n : ℕ} {P : PartialOrder (Fin n)}
    {served : Finset (Finset (Fin n))} (h : IdealFrontier P served []) :
    served.card = idealCount P Finset.univ ∧
      counterFrom P served Finset.univ = extensionCount P := by
  classical
  have initial : (∅ : Finset (Fin n)) ∈ served := by
    have h' := (h.discovered ∅).2 (Or.inl rfl)
    simpa using h'
  have closed (I : Finset (Fin n)) (hi : I ∈ served) : nextIdeals P I ⊆ served := by
    intro J hj
    have h' := (h.discovered J).2 (Or.inr ⟨I, hi, hj⟩)
    simpa using h'
  have all (I : Finset (Fin n)) (hI : IdealOn P Finset.univ I) : I ∈ served := by
    have hc : I.card ≤ n := by simpa using Finset.card_le_univ I
    exact earlier_ideals_served P served served (n+1) initial closed (fun _ hm _ => hm)
      _ (Nat.lt_succ_of_le hc) I (mem_idealLayer.2 ⟨hI, rfl⟩)
  have servedIdeal (I : Finset (Fin n)) (hi : I ∈ served) : IdealOn P Finset.univ I :=
    h.ideals I (Finset.mem_union.2 (Or.inl hi))
  constructor
  · have he : served = (Finset.univ : Finset (Fin n)).powerset.filter (IdealOn P Finset.univ) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ⟨servedIdeal _, all _⟩
    rw [he, idealCount]
  · rw [counterFrom_complete P served _ servedIdeal (fun I hi _ => all I hi)]
    exact layerCounts_correct P

private noncomputable def scannedNeighbors {n : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.filter fun v : Fin n => v.val < k ∧ CanAdd P I v).image (fun v => insert v I)

private theorem mem_scannedNeighbors {n k : ℕ} {P : PartialOrder (Fin n)} {I J : Finset (Fin n)} :
    J ∈ scannedNeighbors P I k ↔ ∃ v : Fin n, v.val < k ∧ CanAdd P I v ∧ insert v I = J := by
  classical
  simp [scannedNeighbors, and_assoc]

@[simp] private theorem scannedNeighbors_zero {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n)) :
    scannedNeighbors P I 0 = ∅ := by
  ext J
  simp [mem_scannedNeighbors]

private theorem scannedNeighbors_full {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n)) :
    scannedNeighbors P I n = nextIdeals P I := by
  ext J
  simp [mem_scannedNeighbors, mem_nextIdeals]

private theorem insert_eq_of_absent {n : ℕ} {I : Finset (Fin n)} {u v : Fin n}
    (hu : u ∉ I) (he : insert u I = insert v I) : u = v := by
  have hm : u ∈ insert v I := he ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.1 hm).resolve_right hu

private theorem new_neighbor_not_scanned {n : ℕ} {P : PartialOrder (Fin n)}
    {I : Finset (Fin n)} (v : Fin n) (_hv : CanAdd P I v) :
    insert v I ∉ scannedNeighbors P I v.val := by
  intro h
  obtain ⟨u, hlt, hu, he⟩ := mem_scannedNeighbors.1 h
  have e := insert_eq_of_absent hu.1 he
  subst u
  exact (Nat.lt_irrefl _) hlt

open scoped Classical in
private theorem scannedNeighbors_succ {n : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (v : Fin n) :
    scannedNeighbors P I (v.val+1) =
      if CanAdd P I v then insert (insert v I) (scannedNeighbors P I v.val)
      else scannedNeighbors P I v.val := by
  classical
  have he (J : Finset (Fin n)) :
      J ∈ scannedNeighbors P I (v.val+1) ↔
        J ∈ scannedNeighbors P I v.val ∨ (CanAdd P I v ∧ J = insert v I) := by
    rw [mem_scannedNeighbors, mem_scannedNeighbors]
    constructor
    · rintro ⟨u, hu, hCan, h⟩
      by_cases hl : u.val < v.val
      · exact Or.inl ⟨u, hl, hCan, h⟩
      · have e : u = v := Fin.ext (by omega)
        subst u
        exact Or.inr ⟨hCan, h.symm⟩
    · rintro (⟨u, hu, hCan, h⟩ | ⟨hCan, h⟩)
      · exact ⟨u, by omega, hCan, h⟩
      · exact ⟨v, Nat.lt_succ_self _, hCan, h.symm⟩
  ext J
  by_cases h : CanAdd P I v <;> simp [h, he, or_comm, Finset.mem_insert]

private noncomputable def scanCounter {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (I : Finset (Fin n)) (j : ℕ) (J : Finset (Fin n)) : ℕ := by
  classical
  exact counterFrom P served J +
    (if J ∈ scannedNeighbors P I j then layerCounts P I.card I else 0)

open scoped Classical in
private theorem scanCounter_step {n : ℕ} (P : PartialOrder (Fin n))
    (served : Finset (Finset (Fin n))) (I : Finset (Fin n)) (v : Fin n) (J : Finset (Fin n)) :
    scanCounter P served I (v.val+1) J = scanCounter P served I v.val J +
      (if CanAdd P I v ∧ J = insert v I then layerCounts P I.card I else 0) := by
  classical
  by_cases hv : CanAdd P I v
  · by_cases he : J = insert v I
    · subst J
      simp [scanCounter, scannedNeighbors_succ, hv, new_neighbor_not_scanned v hv]
    · simp [scanCounter, scannedNeighbors_succ, hv, he]
  · simp [scanCounter, scannedNeighbors_succ, hv]

private theorem added_ideal {n : ℕ} {P : PartialOrder (Fin n)} {I : Finset (Fin n)}
    (h : IdealOn P Finset.univ I) {v : Fin n} (hv : CanAdd P I v) :
    IdealOn P Finset.univ (insert v I) := by
  refine ⟨Finset.subset_univ _, ?_⟩
  intro b hb a ha hab
  rcases Finset.mem_insert.1 hb with e | hb
  · subst b
    exact Finset.mem_insert_of_mem (hv.2 _ hab)
  · exact Finset.mem_insert_of_mem (h.2 _ hb _ ha hab)

private theorem maskOf_bit_zero {n : ℕ} (I : Finset (Fin n)) (v : Fin n) :
    (maskOf I / 2^v.val) % 2 = 0 ↔ v ∉ I := by
  have h := maskOf_bit_value I v
  have hlt := Nat.mod_lt (maskOf I / 2^v.val) (by decide : 0 < 2)
  constructor
  · intro hz hv
    have hp := h.2 hv
    omega
  · intro hn
    by_contra hz
    have hp : (maskOf I / 2^v.val) % 2 = 1 := by omega
    exact hn (h.1 hp)

open scoped Classical in
private theorem extend_discovered_children {n : ℕ} {P : PartialOrder (Fin n)}
    {I : Finset (Fin n)} (seen : Finset (Finset (Fin n))) (v : Fin n)
    (added : List (Finset (Fin n)))
    (hSet : added.toFinset = scannedNeighbors P I v.val \ seen) (hND : added.Nodup) :
    let next := if CanAdd P I v ∧ insert v I ∉ seen then added ++ [insert v I] else added
    next.toFinset = scannedNeighbors P I (v.val+1) \ seen ∧ next.Nodup := by
  classical
  by_cases hv : CanAdd P I v
  · by_cases hSeen : insert v I ∈ seen
    · simp only [hv, hSeen, not_true_eq_false, and_false, if_false]
      refine ⟨?_, hND⟩
      rw [hSet, scannedNeighbors_succ, if_pos hv]
      ext J
      by_cases hj : J = insert v I
      · subst J; simp [hSeen]
      · simp [hj]
    · simp only [hv, hSeen, not_false_eq_true, and_self, if_true]
      refine ⟨?_, List.nodup_append.2 ⟨hND, by simp, ?_⟩⟩
      · rw [List.toFinset_append, hSet, scannedNeighbors_succ, if_pos hv]
        ext J
        by_cases hj : J = insert v I
        · subst J; simp [hSeen]
        · simp [hj]
      · intro J hJ K hK he
        have hK' : K = insert v I := by simpa using hK
        have hmem : J ∈ scannedNeighbors P I v.val :=
          Finset.mem_sdiff.1 (hSet ▸ List.mem_toFinset.2 hJ) |>.1
        rw [he, hK'] at hmem
        exact new_neighbor_not_scanned v hv hmem
  · simp [hv, hND, hSet, scannedNeighbors_succ]

/-- State of the neighbor scan, with counters interpreted after precisely the prefix already seen. -/
private structure ScanMemory {n : ℕ} (P : PartialOrder (Fin n))
    (served seen : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (seed : Memory) (bound j : ℕ) (added : List (Finset (Fin n))) (mem : Memory) : Prop where
  matrix : OrderMatrix P mem
  fixed : ∀ i, frontierRegister i → i ≠ Reg.tail → mem i = seed i
  mask : mem Reg.mask = maskOf I
  weight : mem Reg.count = layerCounts P I.card I
  rest : mem Reg.restMask = maskOf I / 2^j
  index : mem Reg.index = j
  power : mem Reg.power = 2^j
  left : mem Reg.remaining = n-j
  counters : ∀ J, mem (seed Reg.counts + maskOf J) = scanCounter P served I j J
  tail : mem Reg.tail = seed Reg.tail + added.length
  priorQueue : ∀ k < seed Reg.tail, mem (seed Reg.queue+k) = seed (seed Reg.queue+k)
  newQueue : ∀ (k : ℕ) (hk : k < added.length),
    mem (seed Reg.queue + (seed Reg.tail+k)) = maskOf added[k]
  addedSet : added.toFinset = scannedNeighbors P I j \ seen
  addedNodup : added.Nodup
  highBound : ∀ i, registerCount ≤ i → mem i ≤ bound

set_option maxHeartbeats 650000 in
private theorem scanCandidate_refines {n : ℕ} {P : PartialOrder (Fin n)}
    {served seen : Finset (Finset (Fin n))} {I : Finset (Fin n)} {seed : Memory}
    {bound j : ℕ} {added : List (Finset (Fin n))} {mem : Memory}
    (hj : j < n) (s : ScanMemory P served seen I seed bound j added mem)
    (qlayout : seed Reg.queue = seed Reg.counts + 2^n)
    (wordBound : 2^((n+1)^2) ≤ bound) (maskLimit : 2^n ≤ bound)
    (hI : IdealOn P Finset.univ I) (hNotServed : I ∉ served)
    (hServed : ∀ J ∈ served, IdealOn P Finset.univ J)
    (hSeen : ∀ J, 0 < counterFrom P served J ↔ J ∈ seen) :
    ∃ out t next, Executes Reg.jump scanCandidate mem out t ∧
      ScanMemory P served seen I seed bound (j+1) next out ∧
      out Reg.jump = 0 ∧ t ≤ 13*n+25 := by
  classical
  let v : Fin n := ⟨j, hj⟩
  let child := insert v I
  let addedNow := CanAdd P I v ∧ child ∉ seen
  let next := if addedNow then added ++ [child] else added
  let C := seed Reg.counts
  let Q := seed Reg.queue
  have cEq : mem Reg.counts = C := s.fixed _ (by decide) (by decide)
  have qEq : mem Reg.queue = Q := s.fixed _ (by decide) (by decide)
  have cLow : registerCount ≤ C := s.matrix.workspace.matrixLow.trans (by
    have h := s.matrix.workspace.matrixFits
    rw [cEq] at h
    omega)
  change Q = C + 2^n at qlayout
  have qGe : C ≤ Q := qlayout.symm ▸ Nat.le_add_right C (2^n)
  have cHigh : registerCount ≤ candidateCountAddress mem := by
    unfold candidateCountAddress
    omega
  have qHigh : registerCount ≤ candidateQueueAddress mem := by
    rw [candidateQueueAddress, qEq]
    exact cLow.trans (qGe.trans (Nat.le_add_right _ _))
  have allow : candidateAllowed P mem v ↔ CanAdd P I v := by
    unfold candidateAllowed CanAdd
    rw [s.rest, s.mask]
    change ((maskOf I / 2 ^ v.val) % 2 = 0 ∧ _) ↔ _
    simp only [maskOf_bit_zero, maskOf_bit_value]
  have countAddress (h : CanAdd P I v) : candidateCountAddress mem = C + maskOf child := by
    rw [candidateCountAddress, cEq, s.mask, s.power]
    change C + (maskOf I + 2 ^ v.val) = C + maskOf (insert v I)
    rw [mask_insert I v h.1]
  have queueAddress : candidateQueueAddress mem = Q + (seed Reg.tail + added.length) := by
    rw [candidateQueueAddress, qEq, s.tail]
  have countBelow (h : candidateAllowed P mem v) : candidateCountAddress mem < Q := by
    rw [countAddress (allow.1 h), qlayout]
    exact Nat.add_lt_add_left (mask_bound child) _
  have oldCounter (h : CanAdd P I v) :
      mem (candidateCountAddress mem) = counterFrom P served child := by
    rw [countAddress h, s.counters, scanCounter, if_neg (new_neighbor_not_scanned v h), Nat.add_zero]
  have freshness :
      (candidateAllowed P mem v ∧ mem (candidateCountAddress mem) = 0) ↔ addedNow := by
    constructor
    · rintro ⟨h, hz⟩
      refine ⟨allow.1 h, fun hs => ?_⟩
      have hp := (hSeen child).2 hs
      rw [oldCounter (allow.1 h)] at hz
      omega
    · rintro ⟨h, hn⟩
      refine ⟨allow.2 h, ?_⟩
      rw [oldCounter h]
      have hn' : ¬0 < counterFrom P served child := fun hp => hn ((hSeen child).1 hp)
      omega
  obtain ⟨mid, t, hRun, r, ht⟩ :=
    tryCandidate_correct mem s.matrix v s.index cHigh qHigh (fun h => by
      have := countBelow h
      rw [queueAddress]
      omega)
  have lowTrial (a : ℕ) (ha : a < registerCount) (hn : a ∉ candidateWrites) : mid a = mem a :=
    r.frame a hn (Or.inl (by omega)) (Or.inl (by omega))
  have one : mid Reg.one = 1 :=
    (lowTrial _ (by decide) (by decide)).trans s.matrix.workspace.one
  obtain ⟨out, hAdv, hPower, hIndex, hLeft, hAdvKeep⟩ := advanceCandidate_correct mid one
  have advHigh (a : ℕ) (ha : registerCount ≤ a) : out a = mid a := by
    change 38 ≤ a at ha
    exact hAdvKeep _ (by change a ≠ 29; omega) (by change a ≠ 10; omega)
      (by change a ≠ 9; omega)
  have lowFixed (a : ℕ) (ha : frontierRegister a) (hn : a ≠ Reg.tail) : out a = mem a := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := candidate_keeps_frontier ha hn
    exact (hAdvKeep _ h₁ h₂ h₃).trans (lowTrial _ (frontierRegister_lt ha) h₀)
  have highFrame (a : ℕ) (ha : registerCount ≤ a)
      (hC : a ≠ candidateCountAddress mem ∨ ¬candidateAllowed P mem v)
      (hQ : a ≠ candidateQueueAddress mem ∨ ¬addedNow) :
      out a = mem a :=
    (advHigh a ha).trans (r.frame a (not_candidateWrites_of_ge ha) hC (by
      rcases hQ with he | hn
      · exact Or.inl he
      · exact Or.inr (fun hp => hn (freshness.1 hp))))
  have keepQueue (a : ℕ) (ha : Q ≤ a) (hQ : a ≠ candidateQueueAddress mem ∨ ¬addedNow) :
      out a = mem a := by
    refine highFrame a (cLow.trans (qGe.trans ha)) ?_ hQ
    by_cases h : candidateAllowed P mem v
    · exact Or.inl (by have := countBelow h; omega)
    · exact Or.inr h
  have keepConst (a : ℕ) (ha : registerCount ≤ a) (hBelow : a < mem Reg.counts) :
      out a = mem a := by
    have hc : mem Reg.counts ≤ candidateCountAddress mem := Nat.le_add_right _ _
    have hq : mem Reg.counts ≤ candidateQueueAddress mem := by
      rw [cEq, queueAddress]
      exact qGe.trans (Nat.le_add_right _ _)
    exact highFrame a ha (Or.inl (by omega)) (Or.inl (by omega))
  have updateQueue : addedNow → out (candidateQueueAddress mem) = maskOf child := by
    intro h
    rw [advHigh _ qHigh, r.append, if_pos (freshness.2 h), s.mask, s.power]
    change maskOf I + 2^v.val = maskOf (insert v I)
    exact (mask_insert I v h.1.1).symm
  have observed : ∀ J, out (C + maskOf J) = scanCounter P served I (j+1) J := by
    intro J
    have hStep : scanCounter P served I (j+1) J =
        scanCounter P served I j J +
          (if CanAdd P I v ∧ J = child then layerCounts P I.card I else 0) :=
      scanCounter_step P served I v J
    rw [hStep]
    by_cases hHit : CanAdd P I v ∧ J = child
    · obtain ⟨hCan, rfl⟩ := hHit
      rw [← countAddress hCan, advHigh _ cHigh, r.count, if_pos (allow.2 hCan),
        countAddress hCan, s.counters, s.weight, if_pos ⟨hCan, rfl⟩]
    · rw [if_neg hHit, Nat.add_zero, ← s.counters J]
      have ha : registerCount ≤ C + maskOf J := by omega
      refine highFrame _ ha ?_ (Or.inl ?_)
      · by_cases h : candidateAllowed P mem v
        · refine Or.inl (fun e => hHit ⟨allow.1 h, ?_⟩)
          rw [countAddress (allow.1 h)] at e
          exact mask_injective n (Nat.add_left_cancel e)
        · exact Or.inr h
      · rw [queueAddress, qlayout]
        have := mask_bound J
        omega
  have hAdded := extend_discovered_children seen v added s.addedSet s.addedNodup
  refine ⟨out, t+3, next, .seq hRun hAdv, ?_,
    (lowFixed Reg.jump (by decide) (by decide)).trans s.matrix.workspace.jump, by omega⟩
  refine ⟨s.matrix.congr (fun a h₁ h₂ => lowFixed a (Or.inl ⟨h₁, h₂.trans (by decide)⟩)
      (by change a ≠ 25; change a ≤ 7 at h₂; omega)) keepConst,
    fun a h₁ h₂ => (lowFixed a h₁ h₂).trans (s.fixed a h₁ h₂), ?_, ?_, ?_, ?_, ?_, ?_,
    observed, ?_, ?_, ?_, hAdded.1, hAdded.2, ?_⟩
  · rw [hAdvKeep _ (by decide) (by decide) (by decide), lowTrial _ (by decide) (by decide), s.mask]
  · rw [hAdvKeep _ (by decide) (by decide) (by decide), lowTrial _ (by decide) (by decide), s.weight]
  · rw [hAdvKeep _ (by decide) (by decide) (by decide), r.rest, s.rest,
      Nat.div_div_eq_div_mul, pow_succ]
  · rw [hIndex, lowTrial _ (by decide) (by decide), s.index]
  · rw [hPower, lowTrial _ (by decide) (by decide), s.power, pow_succ, Nat.mul_two]
  · rw [hLeft, lowTrial _ (by decide) (by decide), s.left]
    omega
  · rw [hAdvKeep _ (by decide) (by decide) (by decide), r.tail, s.tail]
    by_cases h : addedNow
    · simp [next, h, freshness.2 h, Nat.add_assoc]
    · have h' : ¬(candidateAllowed P mem v ∧ mem (candidateCountAddress mem) = 0) :=
        fun e => h (freshness.1 e)
      simp [next, h, h']
  · intro k hk
    rw [keepQueue _ (by omega) (Or.inl (by rw [queueAddress]; omega))]
    exact s.priorQueue k hk
  · by_cases h : addedNow
    · simp only [next, if_pos h, List.length_append, List.length_singleton]
      intro k hk
      by_cases hk' : k < added.length
      · rw [List.getElem_append_left hk', keepQueue _ (by omega)
          (Or.inl (by rw [queueAddress]; omega))]
        exact s.newQueue k hk'
      · have he : k = added.length := by omega
        subst k
        rw [← queueAddress, updateQueue h]
        simp
    · simp only [next, if_neg h]
      intro k hk
      rw [keepQueue _ (by omega) (Or.inr h)]
      exact s.newQueue k hk
  · intro a ha
    by_cases hx : a = candidateCountAddress mem ∧ candidateAllowed P mem v
    · obtain ⟨rfl, h⟩ := hx
      have hCan := allow.1 h
      rw [countAddress hCan, observed child, scanCounter_step P served I v, if_pos ⟨hCan, rfl⟩,
        scanCounter, if_neg (new_neighbor_not_scanned v hCan), Nat.add_zero]
      have hT : counterFrom P served child + layerCounts P I.card I =
          counterFrom P (insert I served) child := by
        rw [counterFrom_insert _ _ _ hNotServed]
        rw [if_pos (mem_nextIdeals.2 ⟨v, hCan, rfl⟩)]
      rw [hT]
      exact (counterFrom_word_bound P _ _ (added_ideal hI hCan) (fun J hJ => by
        rcases Finset.mem_insert.1 hJ with rfl | hJ
        · exact hI
        · exact hServed J hJ)).trans wordBound
    · have hC : a ≠ candidateCountAddress mem ∨ ¬candidateAllowed P mem v := by
        by_cases he : a = candidateCountAddress mem
        · exact Or.inr (fun hp => hx ⟨he, hp⟩)
        · exact Or.inl he
      by_cases hy : a = candidateQueueAddress mem ∧ addedNow
      · obtain ⟨rfl, h⟩ := hy
        rw [updateQueue h]
        have hmask : maskOf child ≤ 2^n := (mask_bound child).le
        exact Nat.le_trans hmask maskLimit
      · have hQ : a ≠ candidateQueueAddress mem ∨ ¬addedNow := by
          by_cases he : a = candidateQueueAddress mem
          · exact Or.inr (fun hp => hy ⟨he, hp⟩)
          · exact Or.inl he
        rw [highFrame a ha hC hQ]
        exact s.highBound a ha

private theorem frontier_size_le {n : ℕ} {P : PartialOrder (Fin n)}
    {served : Finset (Finset (Fin n))} {queue : List (Finset (Fin n))}
    (h : IdealFrontier P served queue) : served.card + queue.length ≤ idealCount P Finset.univ := by
  classical
  have hd : Disjoint served queue.toFinset := by
    rw [Finset.disjoint_left]
    exact fun I hServed hQueue => h.disjoint I (List.mem_toFinset.1 hQueue) hServed
  have hc : (served ∪ queue.toFinset).card = served.card + queue.length := by
    rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup h.nodup]
  rw [← hc, idealCount]
  exact Finset.card_le_card (fun I hI =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), h.ideals _ hI⟩)

private theorem idealCount_word_bound {n : ℕ} (P : PartialOrder (Fin n)) :
    idealCount P Finset.univ ≤ 2^n := by
  classical
  unfold idealCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private structure QueueMemory {n : ℕ} (P : PartialOrder (Fin n)) (mem : Memory)
    (served : Finset (Finset (Fin n))) (queue : List (Finset (Fin n))) : Prop where
  matrix : OrderMatrix P mem
  frontier : IdealFrontier P served queue
  layout : mem Reg.queue = mem Reg.counts + 2^n
  limit : mem Reg.maskLimit = 2^n
  head : mem Reg.head = served.card
  tail : mem Reg.tail = served.card + queue.length
  queued : mem Reg.queued = queue.length
  counters : ∀ I, mem (mem Reg.counts + maskOf I) = counterFrom P served I
  entries : ∀ (i : ℕ) (hi : i < queue.length),
    mem (mem Reg.queue + (mem Reg.head+i)) = maskOf queue[i]

private theorem maskOf_empty {n : ℕ} : maskOf (∅ : Finset (Fin n)) = 0 := by
  simp [maskOf]

private theorem initialize_refines {n : ℕ} {P : PartialOrder (Fin n)} {mem : Memory}
    (ready : PreparedPoset P mem) :
    ∃ out t, Executes Reg.jump (.seq initializeCounters clearScratch) mem out t ∧
      QueueMemory P out ∅ [∅] ∧ t ≤ 4*n+46 := by
  classical
  obtain ⟨seed, a, hInit, hLimit, hLayout, hHead, hTail, hQueued, hFix, hHigh, hZero, hTime⟩ :=
    initializeCounters_correct mem ready
  obtain ⟨out, b, hClear, hStable, hHigh', _, hCost⟩ := clearScratch_correct seed
  have keep (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i ≤ Reg.counts) : out i = mem i :=
    (hStable i (Or.inl ⟨h₁, h₂.trans (by decide)⟩)).trans (hFix i h₁ h₂)
  have hMat : OrderMatrix P out := ready.toOrderMatrix.congr keep
    (fun i h₁ h₂ => (hHigh' i h₁).trans (hHigh i h₁ h₂.ne))
  have cEq : out Reg.counts = mem Reg.counts := keep _ (by decide) (by decide)
  have qEq : out Reg.queue = mem Reg.counts + 2^n := (hStable _ (by decide)).trans hLayout
  have headEq : out Reg.head = 0 := (hStable _ (by decide)).trans hHead
  have hc : registerCount ≤ mem Reg.counts := ready.workspace.matrixLow.trans (by
    have := ready.workspace.matrixFits
    omega)
  refine ⟨out, a+b, .seq hInit hClear, ⟨hMat, frontier_initial P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [qEq, cEq]
  · exact (hStable _ (by decide)).trans hLimit
  · simp [headEq]
  · exact (hStable _ (by decide)).trans hTail
  · exact (hStable _ (by decide)).trans hQueued
  · intro I
    have hge : registerCount ≤ mem Reg.counts + maskOf I := by omega
    have hzero : maskOf I = 0 ↔ I = ∅ := by
      constructor
      · intro h
        exact mask_injective n (h.trans maskOf_empty.symm)
      · intro h
        rw [h, maskOf_empty]
    rw [cEq, hHigh' _ hge, hZero _ (Nat.le_add_right _ _), counterFrom]
    simp [hzero]
  · intro i hi
    have e : i = 0 := by simpa using hi
    subst i
    rw [qEq, headEq]
    change out (mem Reg.counts + 2^n) = maskOf (∅ : Finset (Fin n))
    rw [hHigh' _ (by omega), hZero _ (Nat.le_add_right _ _)]
    simp [maskOf_empty]
  · change b ≤ 38 at hCost
    omega

set_option maxHeartbeats 900000 in
private theorem processParent_refines {n : ℕ} {P : PartialOrder (Fin n)} {mem : Memory}
    {served : Finset (Finset (Fin n))} {I : Finset (Fin n)} {rest : List (Finset (Fin n))}
    {bound : ℕ} (h : QueueMemory P mem served (I :: rest)) (hWords : ∀ a, mem a ≤ bound)
    (wordBound : 2^((n+1)^2) ≤ bound) (maskLimit : 2^n ≤ bound) :
    ∃ out t queue, Executes Reg.jump processParent mem out t ∧
      QueueMemory P out (insert I served) queue ∧ (∀ a, out a ≤ bound) ∧
      t ≤ n * (13*n+27) + 49 := by
  classical
  have hc : registerCount ≤ mem Reg.counts := h.matrix.workspace.matrixLow.trans (by
    have := h.matrix.workspace.matrixFits
    omega)
  have hq : registerCount ≤ mem Reg.queue := by
    rw [h.layout]
    exact hc.trans (Nat.le_add_right _ _)
  obtain ⟨seed, hStart, hMask, hWeight, hRest, hIndex, hPower, hRemaining, hStartFrame⟩ :=
    startParent_correct mem h.matrix.workspace.jump hq hc
  have seedLow (a : ℕ) (ha : frontierRegister a) : seed a = mem a :=
    hStartFrame a (parentStart_keeps_frontier ha)
  have seedHigh (a : ℕ) (ha : registerCount ≤ a) : seed a = mem a :=
    hStartFrame a (fun he => (not_lt_of_ge ha) (parentStartWrites_lt a he))
  have seedOrder : OrderMatrix P seed := h.matrix.congr
    (fun i hi hn => seedLow _ (Or.inl ⟨hi, hn.trans (by decide)⟩)) (fun i hi _ => seedHigh i hi)
  have tailSeed := seedLow Reg.tail (by decide)
  have headSeed := seedLow Reg.head (by decide)
  have cSeed := seedLow Reg.counts (by decide)
  have qSeed := seedLow Reg.queue (by decide)
  have seedLayout : seed Reg.queue = seed Reg.counts + 2^n := by
    rw [qSeed, cSeed, h.layout]
  have first : mem (mem Reg.queue + mem Reg.head) = maskOf I :=
    h.entries 0 (by simp)
  have hWeight' : seed Reg.count = layerCounts P I.card I := by
    rw [hWeight, first, h.counters, frontier_first_count h.frontier]
  rw [first] at hMask hRest
  let seen := served ∪ (I :: rest).toFinset
  have hNotServed : I ∉ served := h.frontier.disjoint I (by simp)
  have hI : IdealOn P Finset.univ I :=
    h.frontier.ideals _ (Finset.mem_union.2 (Or.inr (List.mem_toFinset.2 (by simp))))
  have hServed (J : Finset (Fin n)) (hj : J ∈ served) : IdealOn P Finset.univ J :=
    h.frontier.ideals J (Finset.mem_union.2 (Or.inl hj))
  have seenPositive (J : Finset (Fin n)) : 0 < counterFrom P served J ↔ J ∈ seen :=
    (counterFrom_pos P served J hServed).trans (h.frontier.discovered J).symm
  have initial : ScanMemory P served seen I seed bound 0 [] seed := by
    refine ⟨seedOrder, fun _ _ _ => rfl, hMask, hWeight', ?_, hIndex, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, List.nodup_nil, ?_⟩
    · simpa using hRest
    · simpa using hPower
    · simpa using hRemaining.trans h.matrix.workspace.vertices
    · intro J
      have haddr : registerCount ≤ mem Reg.counts + maskOf J := hc.trans (Nat.le_add_right _ _)
      rw [cSeed, seedHigh _ haddr, h.counters]
      simp [scanCounter]
    · simp
    · intro k hk
      rfl
    · intro k hk
      simp at hk
    · simp
    · intro k hk
      rw [seedHigh k hk]; exact hWords k
  let Inv (j : ℕ) (s : Memory) := ∃ added, ScanMemory P served seen I seed bound j added s
  have advance (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump scanCandidate s out t ∧ Inv (j+1) out ∧
        out Reg.jump = 0 ∧ t ≤ 13*n+25 := by
    obtain ⟨added, hScan⟩ := hs
    obtain ⟨out, t, next, he, hn, hz, ht⟩ := scanCandidate_refines hj hScan seedLayout
      wordBound maskLimit hI hNotServed hServed seenPositive
    exact ⟨out, t, he, ⟨next, hn⟩, hz, ht⟩
  obtain ⟨mid, t, hScan, ⟨added, last⟩, hScanTime⟩ :=
    Executes.counted Reg.jump Reg.remaining n (13*n+25) scanCandidate Inv
      (fun _ _ ⟨_, hs⟩ => hs.left) advance 0 seed (Nat.zero_le _) ⟨[], initial⟩
  have addedSet : added.toFinset = nextIdeals P I \ seen := by
    rw [last.addedSet, scannedNeighbors_full]
  let next := rest ++ added
  let done := insert I served
  have correctFrontier : IdealFrontier P done next :=
    frontier_advance h.frontier addedSet last.addedNodup
  have doneCard : done.card = served.card+1 := Finset.card_insert_of_notMem hNotServed
  obtain ⟨advanced, hFinish, hFinishHead, hFinishQueued, hFinishKeep⟩ :=
    finishParent_correct mid last.matrix.workspace.one
  obtain ⟨out, u, hClear, hClearKeeps, hClearHigh, hClearZero, hClearTime⟩ :=
    clearScratch_correct advanced
  have finishHigh (i : ℕ) (hi : registerCount ≤ i) : out i = mid i := by
    change 38 ≤ i at hi
    exact (hClearHigh i hi).trans (hFinishKeep i (by change _ ≠ 24; omega) (by change _ ≠ 37; omega))
  have finishFixed (i : ℕ) (hi : frontierRegister i) (hh : i ≠ Reg.head) (hq : i ≠ Reg.queued) :
      out i = mid i := (hClearKeeps i hi).trans (hFinishKeep i hh hq)
  have oldFixed (i : ℕ) (hi : frontierRegister i) (ha : i ≠ Reg.head)
      (hb : i ≠ Reg.queued) (hc : i ≠ Reg.tail) : out i = mem i :=
    (finishFixed i hi ha hb).trans ((last.fixed i hi hc).trans (seedLow i hi))
  have mat : OrderMatrix P out := last.matrix.congr (fun i h₁ h₂ => by
    change i ≤ 7 at h₂
    exact finishFixed i (Or.inl ⟨h₁, h₂.trans (by decide)⟩)
      (by change i ≠ 24; omega) (by change i ≠ 37; omega)) (fun i hi _ => finishHigh i hi)
  have outHead : out Reg.head = done.card := by
    rw [hClearKeeps _ (by decide), hFinishHead, last.fixed _ (by decide) (by decide), headSeed,
      h.head, doneCard]
  have midTail : mid Reg.tail = done.card + next.length := by
    rw [last.tail, tailSeed, h.tail, doneCard]
    simp only [next, List.length_cons, List.length_append]
    omega
  have outTail : out Reg.tail = done.card + next.length := by
    rw [finishFixed _ (by decide) (by decide) (by decide), midTail]
  have outQueued : out Reg.queued = next.length := by
    have hm : mid Reg.head+1 = done.card := by
      rw [last.fixed _ (by decide) (by decide), headSeed, h.head, doneCard]
    rw [hClearKeeps _ (by decide), hFinishQueued, midTail, hm, Nat.add_sub_cancel_left]
  have outC : out Reg.counts = mem Reg.counts := oldFixed _ (by decide) (by decide) (by decide) (by decide)
  have outQ : out Reg.queue = mem Reg.queue := oldFixed _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨out, 8+(t+(2+u)), next, .seq hStart (.seq hScan (.seq hFinish hClear)), ?_, ?_, ?_⟩
  · refine ⟨mat, correctFrontier, ?_, ?_, outHead, outTail, outQueued, ?_, ?_⟩
    · rw [outQ, outC, h.layout]
    · rw [oldFixed _ (by decide) (by decide) (by decide) (by decide), h.limit]
    · intro J
      rw [outC, finishHigh _ (hc.trans (Nat.le_add_right _ _)), ← cSeed, last.counters,
        scanCounter, scannedNeighbors_full, counterFrom_insert P served I hNotServed]
    · intro k hk
      rw [outQ, outHead, finishHigh _ (hq.trans (Nat.le_add_right _ _))]
      by_cases hOld : k < rest.length
      · rw [doneCard, ← h.head, ← qSeed]
        have hbelow : mem Reg.head+1+k < seed Reg.tail := by
          rw [tailSeed, h.tail, h.head, List.length_cons]
          omega
        rw [last.priorQueue _ hbelow, qSeed, seedHigh _ (hq.trans (Nat.le_add_right _ _))]
        have hidx : k+1 < (I :: rest).length := by simpa using hOld
        rw [show mem Reg.head + 1 + k = mem Reg.head + (k+1) by omega, h.entries _ hidx]
        simp [next, List.getElem_append_left hOld]
      · have hle : rest.length ≤ k := by omega
        have ha : k-rest.length < added.length := by
          simp only [next, List.length_append] at hk
          omega
        have he : done.card+k = seed Reg.tail + (k-rest.length) := by
          rw [doneCard, tailSeed, h.tail, List.length_cons]
          omega
        rw [he, ← qSeed, last.newQueue _ ha]
        exact congrArg maskOf (List.getElem_append_right hle).symm
  · intro i
    by_cases hi : registerCount ≤ i
    · rw [finishHigh _ hi]
      exact last.highBound _ hi
    · by_cases hf : frontierRegister i
      · have hcap : done.card + next.length ≤ bound :=
          (frontier_size_le correctFrontier).trans ((idealCount_word_bound P).trans maskLimit)
        by_cases hH : i = Reg.head
        · subst i; rw [outHead]; omega
        by_cases hT : i = Reg.tail
        · subst i; rw [outTail]; exact hcap
        by_cases hQ : i = Reg.queued
        · subst i; rw [outQueued]; omega
        rw [oldFixed _ hf hH hQ hT]
        exact hWords i
      · rw [hClearZero _ (by omega) hf]
        exact Nat.zero_le _
  · change u ≤ 38 at hClearTime
    change t ≤ (n-0)*(13*n+25+2)+1 at hScanTime
    rw [Nat.sub_zero, show 13*n+25+2 = 13*n+27 by omega] at hScanTime
    omega

private def parentStepLimit (n : ℕ) : ℕ := n*(13*n+27)+49

private def VisitInvariant {n : ℕ} (P : PartialOrder (Fin n)) (bits : ℕ) (mem : Memory) : Prop :=
  ∃ served queue, QueueMemory P mem served queue ∧ ∀ i, mem i ≤ 2^bits

private theorem loop_step {n bits : ℕ} {P : PartialOrder (Fin n)}
    (hWord : (n+1)^2 ≤ bits) (hMask : n ≤ bits)
    (mem : Memory) (hm : VisitInvariant P bits mem) (hn : mem Reg.queued ≠ 0) :
    ∃ next t, Executes Reg.jump processParent mem next t ∧ VisitInvariant P bits next ∧
      next Reg.jump = 0 ∧ idealCount P Finset.univ - next Reg.head <
        idealCount P Finset.univ - mem Reg.head ∧ t ≤ parentStepLimit n := by
  classical
  obtain ⟨served, queue, h, hw⟩ := hm
  cases queue with
  | nil => exact (hn (by simpa using h.queued)).elim
  | cons I rest =>
    obtain ⟨out, t, next, hRun, hQueue, hWords, hTime⟩ :=
      processParent_refines h hw (Nat.pow_le_pow_right (by decide) hWord)
        (Nat.pow_le_pow_right (by decide) hMask)
    refine ⟨out, t, hRun, ⟨_, next, hQueue, hWords⟩, hQueue.matrix.workspace.jump, ?_, hTime⟩
    have hSize := frontier_size_le h.frontier
    have hNot : I ∉ served := h.frontier.disjoint I (by simp)
    rw [hQueue.head, h.head, Finset.card_insert_of_notMem hNot]
    simp only [List.length_cons] at hSize
    omega

private theorem finished_count {n bits : ℕ} {P : PartialOrder (Fin n)} {mem : Memory}
    (hm : VisitInvariant P bits mem) (hz : mem Reg.queued = 0) :
    ∃ out, Executes Reg.jump returnCount mem out 3 ∧ out 0 = extensionCount P := by
  obtain ⟨served, queue, h, _⟩ := hm
  have he := List.length_eq_zero_iff.1 (h.queued.symm.trans hz)
  subst queue
  have hc : registerCount ≤ mem Reg.counts := h.matrix.workspace.matrixLow.trans (by
    have := h.matrix.workspace.matrixFits
    omega)
  obtain ⟨out, hExec, hOut⟩ := returnCount_correct mem h.matrix.workspace.one hc
  refine ⟨out, hExec, ?_⟩
  change out Reg.input = _
  rw [hOut, h.limit, ← mask_full, h.counters]
  exact (frontier_finished h.frontier).2

private theorem budget_bound (k n setupSteps ideals : ℕ) (hPrefix : setupSteps ≤ 500*(n+1)^3)
    (hIdeals : 1 ≤ ideals) :
    let bits := k+(n+1)+setupSteps+(n+1)^2+n
    let S := parentStepLimit n
    let L := 1+6*(bits+S+5)
    10*(n+1)^4 + setupSteps*L + (ideals*(S+2)+1)*L + 3*L ≤
      (10+604*(1+6*(k+610)))*(n+1)^6*ideals := by
  let a := n+1
  let bits := k+a+setupSteps+a^2+n
  let S := parentStepLimit n
  let L := 1+6*(bits+S+5)
  let C := 1+6*(k+610)
  change 10*a^4+setupSteps*L+(ideals*(S+2)+1)*L+3*L ≤ (10+604*C)*a^6*ideals
  have ha : 0 < a := Nat.succ_pos _
  have h1 : 1 ≤ a^3 := Nat.one_le_pow _ _ ha
  have ha3 : a ≤ a^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right ha (show 1 ≤ 3 by decide)
  have h23 : a^2 ≤ a^3 := Nat.pow_le_pow_right ha (by decide)
  have h43 : a^4 ≤ a^6 := Nat.pow_le_pow_right ha (by decide)
  have hk : k ≤ k*a^3 := by simpa using Nat.mul_le_mul_left k h1
  have hS : S+2 ≤ 100*a^3 := by
    dsimp [S, parentStepLimit, a]
    nlinarith [Nat.zero_le (n*n), Nat.zero_le (n*n*n)]
  have hBS : bits+S+5 ≤ (k+610)*a^3 := by
    dsimp [bits]
    rw [Nat.add_mul]
    change setupSteps ≤ 500*a^3 at hPrefix
    omega
  have hL : L ≤ C*a^3 := calc
    _ ≤ a^3+6*((k+610)*a^3) := Nat.add_le_add h1 (Nat.mul_le_mul_left _ hBS)
    _ = _ := by dsimp [C]; ring
  have hInit : 10*a^4 ≤ 10*a^6*ideals :=
    (Nat.mul_le_mul_left _ h43).trans (by simpa using Nat.mul_le_mul_left (10*a^6) hIdeals)
  have hPC : setupSteps*L ≤ 500*C*a^6*ideals := calc
    _ ≤ (500*a^3)*(C*a^3) := Nat.mul_le_mul hPrefix hL
    _ = 500*C*a^6 := by ring
    _ ≤ _ := by simpa using Nat.mul_le_mul_left (500*C*a^6) hIdeals
  have hLoopSteps : ideals*(S+2)+1 ≤ 101*a^3*ideals := calc
    _ ≤ ideals*(100*a^3)+a^3*ideals :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hS) (h1.trans (by
        simpa using Nat.mul_le_mul_left (a^3) hIdeals))
    _ = _ := by ring
  have hLC : (ideals*(S+2)+1)*L ≤ 101*C*a^6*ideals := calc
    _ ≤ (101*a^3*ideals)*(C*a^3) := Nat.mul_le_mul hLoopSteps hL
    _ = _ := by ring
  have hRC : 3*L ≤ 3*C*a^6*ideals := calc
    _ ≤ 3*(C*a^3) := Nat.mul_le_mul_left _ hL
    _ = 3*C*a^3 := by ring
    _ ≤ 3*C*a^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by decide))
    _ ≤ _ := by simpa using Nat.mul_le_mul_left (3*C*a^6) hIdeals
  calc
    _ ≤ 10*a^6*ideals+500*C*a^6*ideals+101*C*a^6*ideals+3*C*a^6*ideals :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hInit hPC) hLC) hRC
    _ = _ := by ring

set_option maxHeartbeats 900000 in
theorem solution :
    CountsInStarTime (fun _ _ => True) (fun _ P => (idealCount P Finset.univ : ℝ)) := by
  classical
  obtain ⟨k, hk⟩ := operand_bound_exists IdealMachine.program
  refine ⟨IdealMachine.program, 10+604*(1+6*(k+610)), 6, ?_⟩
  intro n P a ha _
  let inpt := encodeOrder a
  obtain ⟨hlen, hval⟩ := order_input_bounds a
  obtain ⟨ready, p₁, hPrep, hReady, hp₁⟩ := preparePoset_correct P a ha
  obtain ⟨start, p₂, hSeed, hEmpty, hp₂⟩ := initialize_refines hReady
  let p := p₁+p₂
  let A := n+1
  let b₀ := k+A
  let bits := b₀+p+A^2+n
  let S := parentStepLimit n
  let L := 1+6*(bits+S+5)
  let ideals := idealCount P Finset.univ
  let loopPc := prepareCounts.size
  let retPc := loopPc+visitIdeals.size
  have hp : p ≤ 500*(n+1)^3 := by
    dsimp [p]
    nlinarith [Nat.zero_le (n*n), Nat.zero_le (n*n*n)]
  have placed : Occupies IdealMachine.program 0
      (prepareCounts.compile Reg.jump 0 ++
        (visitIdeals.compile Reg.jump loopPc ++ returnCount.compile Reg.jump retPc)) := by
    have h : Occupies IdealMachine.program 0 IdealMachine.program :=
      ⟨[], [], rfl, by simp⟩
    rw [show IdealMachine.program = prepareCounts.compile Reg.jump 0 ++
      (visitIdeals.compile Reg.jump loopPc ++ returnCount.compile Reg.jump retPc) by
        rw [IdealMachine.program, IdealMachine.code, Code.compile, Nat.zero_add, Code.compile]] at h
    exact h
  have placedLoopReturn := placed.right
  simp only [Code.compile_length, Nat.zero_add] at placedLoopReturn
  have placedLoop : Occupies IdealMachine.program loopPc (visitIdeals.compile Reg.jump loopPc) :=
    placedLoopReturn.left
  have hPrefix : Executes Reg.jump prepareCounts (inputMem inpt) start p := .seq hPrep hSeed
  have prefixRun := hPrefix.compiled IdealMachine.program 0 placed.left
  simp only [Nat.zero_add] at prefixRun
  have k0 : k ≤ 2^b₀ := (Nat.le_add_right k A).trans b₀.lt_two_pow_self.le
  have input0 i : inputMem inpt i ≤ 2^b₀ :=
    (hval i).trans ((Nat.le_add_left A k).trans b₀.lt_two_pow_self.le)
  have code0 i hi := operandsWithin_mono k0 i (hk i hi)
  have codeBits i hi := operandsWithin_mono
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show b₀ ≤ bits by dsimp [bits]; omega)) i (code0 i hi)
  have hStart i : start i ≤ 2^bits := by
    have h := run_mem_pow_bound IdealMachine.program ⟨0, inputMem inpt⟩ p b₀ code0 input0 i
    rw [prefixRun] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by dsimp [bits]; omega))
  have hStartInv : VisitInvariant P bits start := ⟨∅, [∅], hEmpty, hStart⟩
  have wBits : (n+1)^2 ≤ bits := by dsimp [bits, A]; omega
  have mBits : n ≤ bits := Nat.le_add_left _ _
  obtain ⟨last, t, hLoop, hLast, hZero, hLoopCost⟩ :=
    Executes.while_with_cost (bits := bits) (maxSteps := S) placedLoop codeBits (VisitInvariant P bits)
      (fun mem => ideals-mem Reg.head) (fun _ ⟨_, _, _, hw⟩ => hw)
      (loop_step wBits mBits) start hStartInv
  obtain ⟨out, hReturn, hOut⟩ := finished_count hLast hZero
  have loopRun := hLoop.compiled IdealMachine.program loopPc placedLoop
  have full : Executes Reg.jump IdealMachine.code (inputMem inpt) out (p+(t+3)) :=
    .seq hPrefix (.seq hLoop hReturn)
  have pcost : runCost IdealMachine.program ⟨0, inputMem inpt⟩ p ≤ p*L :=
    (run_cost_of_steps IdealMachine.program ⟨0, inputMem inpt⟩ p b₀ code0 input0).trans
      (Nat.mul_le_mul_left _ (by dsimp [L, bits]; omega))
  have lcost : runCost IdealMachine.program ⟨loopPc, start⟩ t ≤ (ideals*(S+2)+1)*L :=
    hLoopCost.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
  obtain ⟨_, _, _, hLastWords⟩ := hLast
  have rcost : runCost IdealMachine.program ⟨retPc, last⟩ 3 ≤ 3*L :=
    (run_cost_of_steps IdealMachine.program ⟨retPc, last⟩ 3 bits codeBits hLastWords).trans
      (Nat.mul_le_mul_left 3 (by dsimp [L, S, parentStepLimit]; omega))
  have totals : runCost IdealMachine.program ⟨0, inputMem inpt⟩ (p+(t+3)) ≤
      p*L+(ideals*(S+2)+1)*L+3*L := by
    rw [runCost_add_steps IdealMachine.program ⟨0, inputMem inpt⟩ p (t+3), prefixRun]
    change runCost IdealMachine.program ⟨0, inputMem inpt⟩ p +
      runCost IdealMachine.program ⟨loopPc, start⟩ (t+3) ≤ _
    rw [runCost_add_steps IdealMachine.program ⟨loopPc, start⟩ t 3, loopRun]
    exact (Nat.add_le_add pcost (Nat.add_le_add lcost rcost)).trans_eq (Nat.add_assoc _ _ _).symm
  have hA : 0 < A := Nat.succ_pos _
  have hA2 : A ≤ A^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hA (show 1 ≤ 2 by decide)
  have hOne : 1 ≤ A^2 := Nat.one_le_pow _ _ hA
  have ib : initialBits inpt ≤ 10*A^4 := calc
    _ ≤ inpt.length * (logLen (2*A^2) + logLen A) := initialBits_le inpt _ _ hlen hval
    _ ≤ 2*A^2 * ((2*A^2+1) + (A+1)) :=
      Nat.mul_le_mul hlen (Nat.add_le_add (logLen_le_succ _) (logLen_le_succ _))
    _ ≤ 2*A^2 * (5*A^2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have positive : 1 ≤ ideals := by
    simpa only [Nat.succ_le_iff, Nat.zero_add, List.length_cons, List.length_nil, Finset.card_empty] using
      frontier_size_le (frontier_initial P)
  have hAll : initialBits inpt + runCost IdealMachine.program ⟨0, inputMem inpt⟩ (p+(t+3)) ≤
      (10+604*(1+6*(k+610)))*(n+1)^6*ideals := by
    calc
      _ ≤ 10*A^4 + (p*L+(ideals*(S+2)+1)*L+3*L) := Nat.add_le_add ib totals
      _ = 10*A^4 + p*L + (ideals*(S+2)+1)*L + 3*L := by
        simp only [Nat.add_assoc]
      _ ≤ _ := budget_bound k n p ideals hp positive
  refine full.runsWithin _ _ hOut ?_
  change ((initialBits inpt + runCost IdealMachine.program ⟨0, inputMem inpt⟩ (p+(t+3)) : ℕ) : ℝ) ≤
    polyBound (10+604*(1+6*(k+610))) 6 n * (ideals : ℝ)
  have hCast := (Nat.cast_le (α := ℝ)).2 hAll
  simpa only [polyBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hCast
