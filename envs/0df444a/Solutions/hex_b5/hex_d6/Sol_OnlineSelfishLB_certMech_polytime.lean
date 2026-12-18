-- Prove2me | solution 1 for OnlineSelfishLB.certMech_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:13:37.251046+00:00
-- url     : https://prove2.me/submissions/5cad0d3b-1589-4a03-938b-9aa713c35d07

import Mathlib
import Definitions.hex_d4.hex_f2.Def_BlottoFPTAS_Main_BitRAM
import Definitions.hex_fe.hex_fe.Def_BlottoFPTAS_Main_Sizes
import Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime
import Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

-- ===== Solutions.Work.RamCore =====
section
/-!
# A structured layer over the log-cost rational RAM `BlottoFPTAS.Main.BitRAM`

Structured statements (straight-line code, sequencing, conditionals and while loops) compiled to
instruction lists with absolute jump targets, a big-step semantics on machine states, and the
simulation theorem: a big-step execution is realized by the compiled code.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Plain instructions: no jump and no halt. -/
def Plain : Instr → Prop
  | .jle _ _ => False
  | .halt => False
  | _ => True

/-- The effect of a plain instruction on a state (the program counter is not touched). -/
noncomputable def eff (inp : List Bool) (ω : ℕ → Bool) (i : Instr) (s : State) : State :=
  match i with
  | .const d q => { s with regs := s.regs.update d q, cost := s.cost + 1 + ratSize q }
  | .add d a b => { s with regs := s.regs.update d (s.regs a + s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .sub d a b => { s with regs := s.regs.update d (s.regs a - s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .mul d a b => { s with regs := s.regs.update d (s.regs a * s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .div d a b => { s with regs := s.regs.update d (s.regs a / s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .floor d a => { s with regs := s.regs.update d (⌊s.regs a⌋ : ℚ), cost := s.cost + 1 + ratSize (s.regs a) }
  | .gcd d a b => { s with regs := s.regs.update d ((Int.gcd ⌊s.regs a⌋ ⌊s.regs b⌋ : ℕ) : ℚ), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .load d a => { s with regs := s.regs.update d (s.mem ⌊s.regs a⌋), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.mem ⌊s.regs a⌋) }
  | .store a src => { s with mem := s.mem.update ⌊s.regs a⌋ (s.regs src), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs src) }
  | .coin d => { s with regs := s.regs.update d (bitVal (ω s.coins)), coins := s.coins + 1, cost := s.cost + 1 }
  | .inBit d => { s with regs := s.regs.update d (match inp[s.inPos]? with | some bit => bitVal bit | none => 2), inPos := s.inPos + 1, cost := s.cost + 1 }
  | .inBitAt d a => { s with regs := s.regs.update d (match (if 0 ≤ ⌊s.regs a⌋ then inp[(⌊s.regs a⌋).toNat]? else none) with | some bit => bitVal bit | none => 2), cost := s.cost + 1 + ratSize (s.regs a) }
  | .outBit src => { s with out := s.out ++ [decide (s.regs src ≠ 0)], cost := s.cost + 1 }
  | .jle _ _ => s
  | .halt => s

theorem step_plain (P : Program) (inp : List Bool) (ω : ℕ → Bool) (s : State) (i : Instr)
    (hP : P[s.pc]? = some i) (hi : Plain i) (hs : s.halted = false) :
    step P inp ω s = { eff inp ω i s with pc := s.pc + 1 } := by
  cases i <;> simp_all [step, eff, Plain] <;> congr 1

theorem eff_halted (inp : List Bool) (ω : ℕ → Bool) (i : Instr) (s : State) :
    (eff inp ω i s).halted = s.halted := by
  cases i <;> rfl

theorem eff_pc (inp : List Bool) (ω : ℕ → Bool) (i : Instr) (s : State) :
    (eff inp ω i s).pc = s.pc := by
  cases i <;> rfl

/-- Run straight-line plain code. -/
noncomputable def runP (inp : List Bool) (ω : ℕ → Bool) : List Instr → State → State
  | [], s => s
  | i :: is, s => runP inp ω is (eff inp ω i s)

theorem runP_append (inp : List Bool) (ω : ℕ → Bool) (c d : List Instr) (s : State) :
    runP inp ω (c ++ d) s = runP inp ω d (runP inp ω c s) := by
  induction c generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

theorem runP_halted (inp : List Bool) (ω : ℕ → Bool) (c : List Instr) (s : State) :
    (runP inp ω c s).halted = s.halted := by
  induction c generalizing s with
  | nil => rfl
  | cons i is ih => simp only [runP]; rw [ih, eff_halted]

theorem runP_pc (inp : List Bool) (ω : ℕ → Bool) (c : List Instr) (s : State) :
    (runP inp ω c s).pc = s.pc := by
  induction c generalizing s with
  | nil => rfl
  | cons i is ih => simp only [runP]; rw [ih, eff_pc]

/-- The register used by the unconditional jumps of compiled code. -/
def JR : ℕ := 1000

/-- Structured statements. `ifle c r s t`: run `c`, then if `r[r] ≤ 0` run `s` else `t`.
`wh c r s`: repeat { run `c`; if `r[r] ≤ 0` exit; run `s` }. -/
inductive St where
  | code (cs : List Instr)
  | seq (s t : St)
  | ifle (c : List Instr) (r : ℕ) (s t : St)
  | wh (c : List Instr) (r : ℕ) (s : St)

/-- Length of the compiled code. -/
def St.len : St → ℕ
  | .code cs => cs.length
  | .seq s t => s.len + t.len
  | .ifle c _ s t => c.length + 1 + t.len + 2 + s.len
  | .wh c _ s => c.length + 1 + s.len + 2

/-- Compile at absolute address `b`. -/
def St.comp : St → ℕ → List Instr
  | .code cs, _ => cs
  | .seq s t, b => s.comp b ++ t.comp (b + s.len)
  | .ifle c r s t, b =>
      c ++ [.jle r (b + c.length + 1 + t.len + 2)] ++ t.comp (b + c.length + 1) ++
        [.const JR 0, .jle JR (b + c.length + 1 + t.len + 2 + s.len)] ++
        s.comp (b + c.length + 1 + t.len + 2)
  | .wh c r s, b =>
      c ++ [.jle r (b + c.length + 1 + s.len + 2)] ++ s.comp (b + c.length + 1) ++
        [.const JR 0, .jle JR b]

theorem St.comp_length (s : St) (b : ℕ) : (s.comp b).length = s.len := by
  induction s generalizing b with
  | code cs => rfl
  | seq s t ihs iht => simp [St.comp, St.len, ihs, iht]
  | ifle c r s t ihs iht => simp [St.comp, St.len, ihs, iht]; omega
  | wh c r s ihs => simp [St.comp, St.len, ihs]; omega

/-- Cost of a conditional jump on register `r`. -/
def jc (r : ℕ) (a : State) : State := { a with cost := a.cost + 1 + ratSize (a.regs r) }

/-- Effect of the unconditional jump `const JR 0; jle JR _`. -/
noncomputable def jmp (a : State) : State := { a with regs := a.regs.update JR 0, cost := a.cost + 6 }

/-- Big-step semantics. -/
inductive Exec (inp : List Bool) (ω : ℕ → Bool) : St → State → State → Prop
  | code (cs : List Instr) (a : State) (h : ∀ i ∈ cs, Plain i) :
      Exec inp ω (.code cs) a (runP inp ω cs a)
  | seq {s t : St} {a b c : State} : Exec inp ω s a b → Exec inp ω t b c → Exec inp ω (.seq s t) a c
  | ifle_le {c : List Instr} {r : ℕ} {s t : St} {a b : State} (hc : ∀ i ∈ c, Plain i)
      (hr : (runP inp ω c a).regs r ≤ 0) (hs : Exec inp ω s (jc r (runP inp ω c a)) b) :
      Exec inp ω (.ifle c r s t) a b
  | ifle_gt {c : List Instr} {r : ℕ} {s t : St} {a b : State} (hc : ∀ i ∈ c, Plain i)
      (hr : 0 < (runP inp ω c a).regs r) (ht : Exec inp ω t (jc r (runP inp ω c a)) b) :
      Exec inp ω (.ifle c r s t) a (jmp b)
  | wh_done {c : List Instr} {r : ℕ} {s : St} {a : State} (hc : ∀ i ∈ c, Plain i)
      (hr : (runP inp ω c a).regs r ≤ 0) :
      Exec inp ω (.wh c r s) a (jc r (runP inp ω c a))
  | wh_step {c : List Instr} {r : ℕ} {s : St} {a b d : State} (hc : ∀ i ∈ c, Plain i)
      (hr : 0 < (runP inp ω c a).regs r) (hs : Exec inp ω s (jc r (runP inp ω c a)) b)
      (hw : Exec inp ω (.wh c r s) (jmp b) d) :
      Exec inp ω (.wh c r s) a d

theorem Exec.halted {inp : List Bool} {ω : ℕ → Bool} {s : St} {a b : State}
    (h : Exec inp ω s a b) : b.halted = a.halted := by
  induction h with
  | code cs a _ => exact runP_halted _ _ _ _
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | ifle_le _ _ _ ih => rw [ih]; simp [jc, runP_halted]
  | ifle_gt _ _ _ ih => simp only [jmp]; rw [ih]; simp [jc, runP_halted]
  | wh_done _ _ => simp [jc, runP_halted]
  | wh_step _ _ _ _ ih1 ih2 => rw [ih2]; simp only [jmp]; rw [ih1]; simp [jc, runP_halted]

/-- `cs` is placed at address `b` of `P`. -/
def At (P : Program) (b : ℕ) (cs : List Instr) : Prop :=
  ∀ k < cs.length, P[b + k]? = cs[k]?

theorem At.left {P : Program} {b : ℕ} {c d : List Instr} (h : At P b (c ++ d)) : At P b c := by
  intro k hk
  rw [h k (by simp; omega)]
  simp [List.getElem?_append_left hk]

theorem At.right {P : Program} {b : ℕ} {c d : List Instr} (h : At P b (c ++ d)) :
    At P (b + c.length) d := by
  intro k hk
  rw [add_assoc, h (c.length + k) (by simp; omega)]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem At.base_eq {P : Program} {b b' : ℕ} {cs : List Instr} (h : At P b cs) (e : b = b') :
    At P b' cs := e ▸ h

theorem runP_iter (P : Program) (inp : List Bool) (ω : ℕ → Bool) (c : List Instr) (b : ℕ)
    (hP : At P b c) (hc : ∀ i ∈ c, Plain i) (a : State) (ha : a.halted = false) :
    (step P inp ω)^[c.length] { a with pc := b } = { runP inp ω c a with pc := b + c.length } := by
  induction c generalizing a b with
  | nil => simp [runP]
  | cons i is ih =>
    have hP0 : P[b]? = some i := by simpa using hP 0 (by simp)
    have hi : Plain i := hc i (by simp)
    rw [List.length_cons, Function.iterate_succ_apply]
    have e1 : step P inp ω { a with pc := b } = { eff inp ω i a with pc := b + 1 } := by
      rw [step_plain P inp ω { a with pc := b } i hP0 hi ha]
      cases i <;> simp [eff]
    rw [e1]
    have hP' : At P (b + 1) is := by
      intro k hk
      have := hP (k + 1) (by simp; omega)
      rw [show b + (k + 1) = b + 1 + k by omega] at this
      simpa using this
    have := ih (b + 1) hP' (fun j hj => hc j (by simp [hj])) (eff inp ω i a)
      (by rw [eff_halted]; exact ha)
    rw [this]
    simp only [runP]
    congr 1
    omega

theorem step_jle (P : Program) (inp : List Bool) (ω : ℕ → Bool) (s : State) (r t : ℕ)
    (hP : P[s.pc]? = some (.jle r t)) (hs : s.halted = false) :
    step P inp ω s = { s with pc := if s.regs r ≤ 0 then t else s.pc + 1, cost := s.cost + 1 + ratSize (s.regs r) } := by
  simp [step, hP, hs]

theorem jump_iter (P : Program) (inp : List Bool) (ω : ℕ → Bool) (b t : ℕ)
    (hP : At P b [.const JR 0, .jle JR t]) (a : State) (ha : a.halted = false) :
    (step P inp ω)^[2] { a with pc := b } = { jmp a with pc := t } := by
  have h0 : P[b]? = some (.const JR 0) := by simpa using hP 0 (by simp)
  have h1 : P[b + 1]? = some (.jle JR t) := by simpa using hP 1 (by simp)
  rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one]
  rw [step_plain P inp ω { a with pc := b } _ h0 trivial ha]
  rw [step_jle P inp ω _ JR t (by simpa [eff] using h1) (by simpa [eff] using ha)]
  simp [eff, jmp, Finsupp.update_apply, ratSize]

theorem sim {inp : List Bool} {ω : ℕ → Bool} {s : St} {a b : State}
    (h : Exec inp ω s a b) :
    ∀ (P : Program) (base : ℕ), At P base (s.comp base) → a.halted = false →
      ∃ n, (step P inp ω)^[n] { a with pc := base } = { b with pc := base + s.len } := by
  induction h with
  | code cs a hc =>
    intro P base hP ha
    exact ⟨cs.length, runP_iter P inp ω cs base hP hc a ha⟩
  | @seq s t a b c hs ht ih1 ih2 =>
    intro P base hP ha
    simp only [St.comp] at hP
    obtain ⟨n1, h1⟩ := ih1 P base hP.left ha
    have hP2 := hP.right
    rw [St.comp_length] at hP2
    obtain ⟨n2, h2⟩ := ih2 P (base + s.len) hP2 (by rw [hs.halted]; exact ha)
    refine ⟨n2 + n1, ?_⟩
    rw [Function.iterate_add_apply, h1, h2]
    simp only [St.len]
    congr 1
    omega
  | @ifle_le c r s t a b hc hr hs ih =>
    intro P base hP ha
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + t.len + 2)] := by
      have := hP.left.left.left.right; exact this
    have hPs : At P (base + c.length + 1 + t.len + 2) (s.comp (base + c.length + 1 + t.len + 2)) :=
      hP.right.base_eq (by simp [St.comp_length]; omega)
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + t.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 + t.len + 2 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, hr]
    obtain ⟨n3, h3⟩ := ih P (base + c.length + 1 + t.len + 2) hPs (by simp [jc]; exact ha1h)
    refine ⟨n3 + 1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, e1, Function.iterate_one, e2, h3]
    simp only [St.len]
    congr 1
    omega
  | @ifle_gt c r s t a b hc hr ht ih =>
    intro P base hP ha
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + t.len + 2)] :=
      hP.left.left.left.right
    have hPt : At P (base + c.length + 1) (t.comp (base + c.length + 1)) :=
      hP.left.left.right.base_eq (by simp; omega)
    have hPk : At P (base + c.length + 1 + t.len)
        [.const JR 0, .jle JR (base + c.length + 1 + t.len + 2 + s.len)] :=
      hP.left.right.base_eq (by simp [St.comp_length]; omega)
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + t.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, not_le.mpr hr]
    obtain ⟨n3, h3⟩ := ih P (base + c.length + 1) hPt (by simp [jc]; exact ha1h)
    have hbh : b.halted = false := by rw [ht.halted]; simp [jc]; exact ha1h
    have e4 := jump_iter P inp ω (base + c.length + 1 + t.len)
      (base + c.length + 1 + t.len + 2 + s.len) hPk b hbh
    refine ⟨2 + n3 + 1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, e1,
      Function.iterate_one, e2, h3, e4]
    simp only [St.len]
    congr 1
    omega
  | @wh_done c r s a hc hr =>
    intro P base hP ha
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + s.len + 2)] :=
      hP.left.left.right
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + s.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 + s.len + 2 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, hr]
    refine ⟨1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, e1, Function.iterate_one, e2]
    simp only [St.len]
    congr 1
    omega
  | @wh_step c r s a b d hc hr hs hw ih1 ih2 =>
    intro P base hP ha
    have hP0 := hP
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + s.len + 2)] :=
      hP.left.left.right
    have hPs : At P (base + c.length + 1) (s.comp (base + c.length + 1)) :=
      hP.left.right.base_eq (by simp; omega)
    have hPk : At P (base + c.length + 1 + s.len) [.const JR 0, .jle JR base] :=
      hP.right.base_eq (by simp [St.comp_length]; omega)
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + s.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, not_le.mpr hr]
    obtain ⟨n3, h3⟩ := ih1 P (base + c.length + 1) hPs (by simp [jc]; exact ha1h)
    have hbh : b.halted = false := by rw [hs.halted]; simp [jc]; exact ha1h
    have e4 := jump_iter P inp ω (base + c.length + 1 + s.len) base hPk b hbh
    obtain ⟨n5, h5⟩ := ih2 P base hP0 (by simp [jmp]; exact hbh)
    refine ⟨n5 + 2 + n3 + 1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, e1, Function.iterate_one, e2, h3]
    rw [show base + c.length + 1 + s.len = base + c.length + 1 + s.len from rfl] at e4
    rw [e4]
    exact h5

/-- The full program: compiled code followed by `halt`. -/
def prog (s : St) : Program := s.comp 0 ++ [.halt]

theorem run_prog {inp : List Bool} {ω : ℕ → Bool} {s : St} {b : State}
    (h : Exec inp ω s initState b) :
    ∃ n, run (prog s) inp ω n = { b with pc := s.len + 1, halted := true, cost := b.cost + 1 } := by
  have hAt : At (prog s) 0 (s.comp 0) := by
    intro k hk
    simp only [prog, zero_add]
    rw [List.getElem?_append_left hk]
  obtain ⟨n, hn⟩ := sim h (prog s) 0 hAt rfl
  refine ⟨n + 1, ?_⟩
  have hb : b.halted = false := by rw [h.halted]; rfl
  unfold run
  rw [Function.iterate_succ_apply', show initState = { initState with pc := 0 } from rfl, hn]
  have hP : (prog s)[s.len]? = some .halt := by
    simp [prog, ← St.comp_length s 0]
  simp [step, hb, hP]

theorem finalState_eq {P : Program} {inp : List Bool} {ω : ℕ → Bool} {n : ℕ}
    (h : (run P inp ω n).halted = true) : finalState P inp ω = run P inp ω n := by
  classical
  have hex : ∃ k, (run P inp ω k).halted = true := ⟨n, h⟩
  unfold finalState haltStep
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ n := Nat.find_min' hex h
  have hfix : ∀ k, (run P inp ω k).halted = true → ∀ t, run P inp ω (k + t) = run P inp ω k := by
    intro k hk t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc]
      unfold run at ih hk ⊢
      rw [Function.iterate_succ_apply', ih]
      simp [step, hk]
  have := hfix _ (Nat.find_spec hex) (n - Nat.find hex)
  rw [show Nat.find hex + (n - Nat.find hex) = n by omega] at this
  exact this.symm

/-- Main interface: a big-step execution of `s` from the initial state gives a halting run of
`prog s` with the same output and cost `+1`. -/
theorem prog_spec {inp : List Bool} {ω : ℕ → Bool} {s : St} {b : State}
    (h : Exec inp ω s initState b) :
    Halts (prog s) inp ω ∧ output (prog s) inp ω = b.out ∧ bitCost (prog s) inp ω = b.cost + 1 := by
  obtain ⟨n, hn⟩ := run_prog h
  have hh : (run (prog s) inp ω n).halted = true := by rw [hn]
  refine ⟨⟨n, hh⟩, ?_, ?_⟩
  · unfold output; rw [finalState_eq hh, hn]
  · unfold bitCost; rw [finalState_eq hh, hn]

end RamKit

end

-- ===== Solutions.Work.RamExpr =====
section
/-!
# Expressions for the structured RAM layer

Expressions over registers and memory, compiled to straight-line code that writes the value into
a destination register using temporaries at addresses `≥ t`. User registers are `< 1000`
(`1000` is the jump register `JR`, temporaries start at `TB = 1001`).
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Expressions. -/
inductive Ex where
  | r (k : ℕ)
  | c (q : ℚ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | fl (a : Ex)
  | gcd (a b : Ex)
  | ld (a : Ex)

/-- Value of an expression in a state. -/
noncomputable def Ex.ev : Ex → State → ℚ
  | .r k, s => s.regs k
  | .c q, _ => q
  | .add a b, s => a.ev s + b.ev s
  | .sub a b, s => a.ev s - b.ev s
  | .mul a b, s => a.ev s * b.ev s
  | .div a b, s => a.ev s / b.ev s
  | .fl a, s => (⌊a.ev s⌋ : ℚ)
  | .gcd a b, s => ((Int.gcd ⌊a.ev s⌋ ⌊b.ev s⌋ : ℕ) : ℚ)
  | .ld a, s => s.mem ⌊a.ev s⌋

/-- Temporary registers used. -/
def Ex.nodes : Ex → ℕ
  | .r _ => 1
  | .c _ => 1
  | .add a b => a.nodes + 1 + b.nodes + 1
  | .sub a b => a.nodes + 1 + b.nodes + 1
  | .mul a b => a.nodes + 1 + b.nodes + 1
  | .div a b => a.nodes + 1 + b.nodes + 1
  | .fl a => a.nodes + 1
  | .gcd a b => a.nodes + 1 + b.nodes + 1
  | .ld a => a.nodes + 1

/-- Is a register expression. -/
def Ex.isR : Ex → Bool
  | .r _ => true
  | _ => false

/-- The register holding the operand value: the register itself, or the temporary `t`. -/
def Ex.reg : Ex → ℕ → ℕ
  | .r k, _ => k
  | _, t => t

/-- Operand code: nothing for a register, otherwise the given code. -/
def Ex.opc (e : Ex) (code : List Instr) : List Instr := if e.isR then [] else code

/-- Code writing the value of `e` into `d`, temporaries from `t`. -/
def Ex.to : Ex → ℕ → ℕ → List Instr
  | .r k, d, t => [.const t 0, .add d k t]
  | .c q, d, _ => [.const d q]
  | .add a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.add d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .sub a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.sub d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .mul a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.mul d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .div a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.div d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .fl a, d, t => a.opc (a.to t (t + 1)) ++ [.floor d (a.reg t)]
  | .gcd a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.gcd d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .ld a, d, t => a.opc (a.to t (t + 1)) ++ [.load d (a.reg t)]

/-- Code making the operand value available in `e.reg t` (nothing for a register). -/
def Ex.op (e : Ex) (t : ℕ) : List Instr := e.opc (e.to t (t + 1))

/-- All registers read by `e` are `< t`. -/
def Ex.wf : Ex → ℕ → Prop
  | .r k, t => k < t
  | .c _, _ => True
  | .add a b, t => a.wf t ∧ b.wf t
  | .sub a b, t => a.wf t ∧ b.wf t
  | .mul a b, t => a.wf t ∧ b.wf t
  | .div a b, t => a.wf t ∧ b.wf t
  | .fl a, t => a.wf t
  | .gcd a b, t => a.wf t ∧ b.wf t
  | .ld a, t => a.wf t

theorem Ex.wf_mono {e : Ex} {t t' : ℕ} (h : e.wf t) (ht : t ≤ t') : e.wf t' := by
  induction e <;> simp_all [Ex.wf] <;> omega

/-- Cost of making an operand available. -/
noncomputable def Ex.opCost (e : Ex) (s : State) (cost : ℕ) : ℕ :=
  if e.isR then 0 else cost

/-- Exact cost of `e.to d t`. -/
noncomputable def Ex.cost : Ex → State → ℕ
  | .r k, s => 6 + ratSize (s.regs k)
  | .c q, _ => 1 + ratSize q
  | .add a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .sub a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .mul a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .div a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .fl a, s => a.opCost s (a.cost s) + 1 + ratSize (a.ev s)
  | .gcd a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .ld a, s => a.opCost s (a.cost s) + 1 + ratSize (a.ev s) + ratSize (s.mem ⌊a.ev s⌋)

/-- Two states agree on registers below `t` and on everything except registers and cost. -/
structure Same (t : ℕ) (s s' : State) : Prop where
  regs : ∀ k < t, s'.regs k = s.regs k
  mem : s'.mem = s.mem
  inPos : s'.inPos = s.inPos
  out : s'.out = s.out
  coins : s'.coins = s.coins
  halted : s'.halted = s.halted
  pc : s'.pc = s.pc

theorem Ex.ev_same {e : Ex} {t : ℕ} {s s' : State} (he : e.wf t) (h : Same t s s') :
    e.ev s' = e.ev s := by
  induction e with
  | r k => exact h.regs k he
  | c q => rfl
  | add a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | sub a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | mul a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | div a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | fl a iha => simp only [Ex.ev]; rw [iha he]
  | gcd a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | ld a iha => simp only [Ex.ev]; rw [iha he, h.mem]

theorem Ex.cost_same {e : Ex} {t : ℕ} {s s' : State} (he : e.wf t) (h : Same t s s') :
    e.cost s' = e.cost s := by
  induction e with
  | r k => simp only [Ex.cost]; rw [h.regs k he]
  | c q => rfl
  | add a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | sub a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | mul a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | div a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | fl a iha => simp only [Ex.cost, Ex.opCost]; rw [iha he, Ex.ev_same (e := a) he h]
  | gcd a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | ld a iha => simp only [Ex.cost, Ex.opCost]; rw [iha he, Ex.ev_same (e := a) he h, h.mem]

theorem Same.refl (t : ℕ) (s : State) : Same t s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {t : ℕ} {a b c : State} (h1 : Same t a b) (h2 : Same t b c) : Same t a c :=
  ⟨fun k hk => (h2.regs k hk).trans (h1.regs k hk), h2.mem.trans h1.mem, h2.inPos.trans h1.inPos,
    h2.out.trans h1.out, h2.coins.trans h1.coins, h2.halted.trans h1.halted, h2.pc.trans h1.pc⟩

theorem Same.mono {t t' : ℕ} {a b : State} (h : Same t a b) (ht : t' ≤ t) : Same t' a b :=
  ⟨fun k hk => h.regs k (by omega), h.mem, h.inPos, h.out, h.coins, h.halted, h.pc⟩

/-- A single register update above `t` keeps `Same t`. -/
theorem same_update (t d : ℕ) (hd : t ≤ d) (s : State) (v : ℚ) (c : ℕ) :
    Same t s { s with regs := s.regs.update d v, cost := c } :=
  ⟨fun k hk => by simp [Finsupp.update_apply]; omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem all_plain_append {c d : List Instr} (hc : ∀ i ∈ c, Plain i) (hd : ∀ i ∈ d, Plain i) :
    ∀ i ∈ c ++ d, Plain i := by
  intro i hi; rcases List.mem_append.mp hi with h | h; exact hc i h; exact hd i h

/-- Specification of the "to" code of `e`. -/
def ToSpec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) : Prop :=
  ∀ (d t : ℕ) (s : State), e.wf t → d < t →
      (∀ i ∈ e.to d t, Plain i) ∧
      (runP inp ω (e.to d t) s).regs d = e.ev s ∧
      Same d s (runP inp ω (e.to d t) s) ∧
      (∀ k, d < k → k < t → (runP inp ω (e.to d t) s).regs k = s.regs k) ∧
      (runP inp ω (e.to d t) s).cost = s.cost + e.cost s

/-- Specification of the operand code of `e`. -/
def OpSpec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) : Prop :=
  ∀ (t : ℕ) (s : State), e.wf t →
      (∀ i ∈ e.op t, Plain i) ∧
      (runP inp ω (e.op t) s).regs (e.reg t) = e.ev s ∧
      Same t s (runP inp ω (e.op t) s) ∧
      (runP inp ω (e.op t) s).cost = s.cost + e.opCost s (e.cost s)

theorem Ex.reg_le (e : Ex) (t : ℕ) (he : e.wf t) : e.reg t ≤ t := by
  cases e <;> simp_all [Ex.reg, Ex.wf] <;> omega

theorem opSpec_of_toSpec {inp : List Bool} {ω : ℕ → Bool} {e : Ex} (hR : e.isR = false)
    (hreg : ∀ t, e.reg t = t) (h : ToSpec inp ω e) :
    OpSpec inp ω e := by
  intro t s he
  obtain ⟨h1, h2, h3, _, h5⟩ := h t (t + 1) s (Ex.wf_mono he (by omega)) (by omega)
  have hop : e.op t = e.to t (t + 1) := by simp [Ex.op, Ex.opc, hR]
  rw [hop, hreg]
  exact ⟨h1, h2, h3, by rw [h5]; simp [Ex.opCost, hR]⟩

/-- Binary operation case. -/
theorem bin_case {inp : List Bool} {ω : ℕ → Bool} (a b : Ex) (mk : ℕ → ℕ → ℕ → Instr)
    (g : ℚ → ℚ → ℚ) (hpl : ∀ d x y, Plain (mk d x y))
    (heff : ∀ d x y (s : State), eff inp ω (mk d x y) s =
      { s with regs := s.regs.update d (g (s.regs x) (s.regs y)), cost := s.cost + 1 + ratSize (s.regs x) + ratSize (s.regs y) })
    (ha : OpSpec inp ω a) (hb : OpSpec inp ω b)
    (d t : ℕ) (s : State) (hwa : a.wf t) (hwb : b.wf t) (hd : d < t) :
    let code := a.op t ++ b.op (t + a.nodes + 1) ++ [mk d (a.reg t) (b.reg (t + a.nodes + 1))]
    (∀ i ∈ code, Plain i) ∧
      (runP inp ω code s).regs d = g (a.ev s) (b.ev s) ∧
      Same d s (runP inp ω code s) ∧
      (∀ k, d < k → k < t → (runP inp ω code s).regs k = s.regs k) ∧
      (runP inp ω code s).cost = s.cost + (a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 +
        ratSize (a.ev s) + ratSize (b.ev s)) := by
  intro code
  set t2 := t + a.nodes + 1 with ht2
  obtain ⟨pa, va, sa, ca⟩ := ha t s hwa
  set s1 := runP inp ω (a.op t) s with hs1
  have hwb2 : b.wf t2 := Ex.wf_mono hwb (by omega)
  obtain ⟨pb, vb, sb, cb⟩ := hb t2 s1 hwb2
  set s2 := runP inp ω (b.op t2) s1 with hs2
  have hra : a.reg t ≤ t := Ex.reg_le a t hwa
  have v1 : s2.regs (a.reg t) = a.ev s := by rw [sb.regs _ (by omega)]; exact va
  have evb : b.ev s1 = b.ev s := Ex.ev_same hwb sa
  have cstb : b.cost s1 = b.cost s := Ex.cost_same hwb sa
  have s12 : Same t s s2 := sa.trans (sb.mono (by omega))
  have hrun : runP inp ω code s = eff inp ω (mk d (a.reg t) (b.reg t2)) s2 := by
    simp only [code, runP_append, runP]; rfl
  rw [hrun, heff]
  refine ⟨all_plain_append (all_plain_append pa pb) (by simp [hpl]), ?_, ?_, ?_, ?_⟩
  · simp [Finsupp.update_apply, v1, vb, evb]
  · exact ⟨fun k hk => by simp [Finsupp.update_apply, show k ≠ d by omega]; exact s12.regs k (by omega),
      s12.mem, s12.inPos, s12.out, s12.coins, s12.halted, s12.pc⟩
  · intro k hk1 hk2
    simp [Finsupp.update_apply, show k ≠ d by omega]
    exact s12.regs k hk2
  · show s2.cost + 1 + ratSize (s2.regs (a.reg t)) + ratSize (s2.regs (b.reg t2)) = _
    rw [v1, vb, evb, cb, ca, cstb]
    simp only [Ex.opCost]
    omega

/-- Unary operation case. -/
theorem un_case {inp : List Bool} {ω : ℕ → Bool} (a : Ex) (mk : ℕ → ℕ → Instr)
    (g : State → ℚ → ℚ) (extra : State → ℚ → ℕ) (hpl : ∀ d x, Plain (mk d x))
    (heff : ∀ d x (s : State), eff inp ω (mk d x) s =
      { s with regs := s.regs.update d (g s (s.regs x)), cost := s.cost + 1 + ratSize (s.regs x) + extra s (s.regs x) })
    (ha : OpSpec inp ω a) (d t : ℕ) (s : State) (hwa : a.wf t) (hd : d < t)
    (hg : ∀ s', Same t s s' → g s' = g s) (hx : ∀ s', Same t s s' → extra s' = extra s) :
    let code := a.op t ++ [mk d (a.reg t)]
    (∀ i ∈ code, Plain i) ∧
      (runP inp ω code s).regs d = g s (a.ev s) ∧
      Same d s (runP inp ω code s) ∧
      (∀ k, d < k → k < t → (runP inp ω code s).regs k = s.regs k) ∧
      (runP inp ω code s).cost = s.cost + (a.opCost s (a.cost s) + 1 + ratSize (a.ev s) +
        extra s (a.ev s)) := by
  intro code
  obtain ⟨pa, va, sa, ca⟩ := ha t s hwa
  set s1 := runP inp ω (a.op t) s with hs1
  have hrun : runP inp ω code s = eff inp ω (mk d (a.reg t)) s1 := by
    simp only [code, runP_append, runP]; rfl
  rw [hrun, heff, va, hg s1 sa, hx s1 sa]
  refine ⟨all_plain_append pa (by simp [hpl]), ?_, ?_, ?_, ?_⟩
  · simp [Finsupp.update_apply]
  · exact ⟨fun k hk => by simp [Finsupp.update_apply, show k ≠ d by omega]; exact sa.regs k (by omega),
      sa.mem, sa.inPos, sa.out, sa.coins, sa.halted, sa.pc⟩
  · intro k hk1 hk2
    simp [Finsupp.update_apply, show k ≠ d by omega]
    exact sa.regs k hk2
  · rw [ca]; dsimp only; omega

theorem Ex.spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) :
    ToSpec inp ω e ∧ OpSpec inp ω e := by
  induction e with
  | r k =>
    refine ⟨?_, ?_⟩
    · intro d t s he hd
      simp only [Ex.wf] at he
      refine ⟨by simp [Ex.to, Plain], ?_, ?_, ?_, ?_⟩
      · simp [Ex.to, runP, eff, Finsupp.update_apply, Ex.ev, show k ≠ t by omega]
      · exact ⟨fun j hj => by simp [Ex.to, runP, eff, Finsupp.update_apply,
          show j ≠ d by omega, show j ≠ t by omega], rfl, rfl, rfl, rfl, rfl, by simp [Ex.to, runP, eff]⟩
      · intro j hj1 hj2
        simp [Ex.to, runP, eff, Finsupp.update_apply, show j ≠ d by omega, show j ≠ t by omega]
      · simp [Ex.to, runP, eff, Finsupp.update_apply, Ex.cost, ratSize, show k ≠ t by omega]
        omega
    · intro t s he
      exact ⟨by simp [Ex.op, Ex.opc, Ex.isR], by simp [Ex.op, Ex.opc, Ex.isR, runP, Ex.reg, Ex.ev],
        by simp [Ex.op, Ex.opc, Ex.isR, runP]; exact Same.refl _ _,
        by simp [Ex.op, Ex.opc, runP, Ex.opCost, Ex.isR]⟩
  | c q =>
    have hto : ToSpec inp ω (.c q) := by
      intro d t s he hd
      refine ⟨by simp [Ex.to, Plain], ?_, ?_, ?_, ?_⟩
      · simp [Ex.to, runP, eff, Finsupp.update_apply, Ex.ev]
      · exact ⟨fun j hj => by simp [Ex.to, runP, eff, Finsupp.update_apply, show j ≠ d by omega],
          rfl, rfl, rfl, rfl, rfl, by simp [Ex.to, runP, eff]⟩
      · intro j hj1 hj2
        simp [Ex.to, runP, eff, Finsupp.update_apply, show j ≠ d by omega]
      · simp [Ex.to, runP, eff, Ex.cost]; omega
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | add a b iha ihb =>
    have hto : ToSpec inp ω (.add a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.add (· + ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | sub a b iha ihb =>
    have hto : ToSpec inp ω (.sub a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.sub (· - ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | mul a b iha ihb =>
    have hto : ToSpec inp ω (.mul a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.mul (· * ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | div a b iha ihb =>
    have hto : ToSpec inp ω (.div a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.div (· / ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | gcd a b iha ihb =>
    have hto : ToSpec inp ω (.gcd a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.gcd (fun x y => ((Int.gcd ⌊x⌋ ⌊y⌋ : ℕ) : ℚ)) (fun _ _ _ => trivial)
        (fun _ _ _ _ => rfl) iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | fl a iha =>
    have hto : ToSpec inp ω (.fl a) := by
      intro d t s he hd
      have := un_case (inp := inp) (ω := ω) a Instr.floor (fun _ x => (⌊x⌋ : ℚ)) (fun _ _ => 0) (fun _ _ => trivial)
        (fun _ _ _ => by simp [eff]) iha.2 d t s he hd (fun _ _ => rfl) (fun _ _ => rfl)
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | ld a iha =>
    have hto : ToSpec inp ω (.ld a) := by
      intro d t s he hd
      have := un_case (inp := inp) (ω := ω) a Instr.load (fun s x => s.mem ⌊x⌋) (fun s x => ratSize (s.mem ⌊x⌋))
        (fun _ _ => trivial) (fun _ _ _ => rfl) iha.2 d t s he hd
        (fun s' h => by rw [h.mem]) (fun s' h => by rw [h.mem])
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩

end RamKit

end

-- ===== Solutions.Work.RamHL =====
section
/-!
# High-level statements and Hoare-style rules

User registers are `< 1000`; `TB = 1001` is the base of the expression temporaries.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Base of the temporaries. -/
def TB : ℕ := 1001

/-- `r[d] := e`. -/
def sSet (d : ℕ) (e : Ex) : St := .code (e.to d TB)

/-- `M[⌊a⌋] := v`. -/
def sStore (a v : Ex) : St :=
  .code (a.op TB ++ v.op (TB + a.nodes + 1) ++ [.store (a.reg TB) (v.reg (TB + a.nodes + 1))])

/-- `r[d] :=` next coin. -/
def sCoin (d : ℕ) : St := .code [.coin d]

/-- `r[d] :=` next input bit. -/
def sIn (d : ℕ) : St := .code [.inBit d]

/-- Output the bit `e ≠ 0`. -/
def sOut (e : Ex) : St := .code (e.op TB ++ [.outBit (e.reg TB)])

/-- `if e ≤ 0 then s else t`. -/
def sIf (e : Ex) (s t : St) : St := .ifle (e.op TB) (e.reg TB) s t

/-- `while 0 < e do s`. -/
def sWhile (e : Ex) (s : St) : St := .wh (e.op TB) (e.reg TB) s

/-- Total-correctness triple. -/
def HT (inp : List Bool) (ω : ℕ → Bool) (P : State → Prop) (c : St) (Q : State → Prop) : Prop :=
  ∀ s, P s → s.halted = false → ∃ s', Exec inp ω c s s' ∧ Q s'

theorem HT.seq {inp : List Bool} {ω : ℕ → Bool} {P Q R : State → Prop} {a b : St}
    (h1 : HT inp ω P a Q) (h2 : HT inp ω Q b R) : HT inp ω P (.seq a b) R := by
  intro s hs hh
  obtain ⟨s1, e1, q1⟩ := h1 s hs hh
  obtain ⟨s2, e2, q2⟩ := h2 s1 q1 (by rw [e1.halted]; exact hh)
  exact ⟨s2, .seq e1 e2, q2⟩

theorem HT.conseq {inp : List Bool} {ω : ℕ → Bool} {P P' Q Q' : State → Prop} {a : St}
    (h : HT inp ω P a Q) (hp : ∀ s, P' s → P s) (hq : ∀ s, Q s → Q' s) : HT inp ω P' a Q' := by
  intro s hs hh
  obtain ⟨s1, e1, q1⟩ := h s (hp s hs) hh
  exact ⟨s1, e1, hq s1 q1⟩

theorem HT.pre {inp : List Bool} {ω : ℕ → Bool} {P P' Q : State → Prop} {a : St}
    (h : HT inp ω P a Q) (hp : ∀ s, P' s → P s) : HT inp ω P' a Q := h.conseq hp (fun _ h => h)

theorem HT.post {inp : List Bool} {ω : ℕ → Bool} {P Q Q' : State → Prop} {a : St}
    (h : HT inp ω P a Q) (hq : ∀ s, Q s → Q' s) : HT inp ω P a Q' := h.conseq (fun _ h => h) hq

/-- Existential precondition. -/
theorem HT.exists_pre {inp : List Bool} {ω : ℕ → Bool} {α : Type*} {P : α → State → Prop}
    {Q : State → Prop} {a : St} (h : ∀ x, HT inp ω (P x) a Q) :
    HT inp ω (fun s => ∃ x, P x s) a Q := by
  intro s ⟨x, hx⟩ hh
  exact h x s hx hh

/-! ## Effect of `set` -/

/-- The state after `r[d] := e`. -/
noncomputable def setS (inp : List Bool) (ω : ℕ → Bool) (d : ℕ) (e : Ex) (s : State) : State :=
  runP inp ω (e.to d TB) s

theorem setS_spec (inp : List Bool) (ω : ℕ → Bool) (d : ℕ) (e : Ex) (s : State) (he : e.wf TB)
    (hd : d < TB) :
    (∀ i ∈ e.to d TB, Plain i) ∧ (setS inp ω d e s).regs d = e.ev s ∧
      (∀ k < TB, k ≠ d → (setS inp ω d e s).regs k = s.regs k) ∧
      (setS inp ω d e s).mem = s.mem ∧ (setS inp ω d e s).inPos = s.inPos ∧
      (setS inp ω d e s).out = s.out ∧ (setS inp ω d e s).coins = s.coins ∧
      (setS inp ω d e s).halted = s.halted ∧
      (setS inp ω d e s).cost = s.cost + e.cost s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (Ex.spec inp ω e).1 d TB s he hd
  refine ⟨h1, h2, ?_, h3.mem, h3.inPos, h3.out, h3.coins, h3.halted, h5⟩
  intro k hk hkd
  rcases lt_or_gt_of_ne hkd with h | h
  · exact h3.regs k h
  · exact h4 k h hk

theorem HT.set {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (d : ℕ) (e : Ex)
    (he : e.wf TB) (hd : d < TB) :
    HT inp ω (fun s => Q (setS inp ω d e s)) (sSet d e) Q := by
  intro s hs _
  exact ⟨_, .code _ s (setS_spec inp ω d e s he hd).1, hs⟩

/-! ## Effects of `store`, `coin`, `in`, `out` -/

/-- The state after `M[⌊a⌋] := v`. -/
noncomputable def storeS (inp : List Bool) (ω : ℕ → Bool) (a v : Ex) (s : State) : State :=
  runP inp ω (a.op TB ++ v.op (TB + a.nodes + 1) ++ [.store (a.reg TB) (v.reg (TB + a.nodes + 1))]) s

theorem storeS_spec (inp : List Bool) (ω : ℕ → Bool) (a v : Ex) (s : State) (ha : a.wf TB)
    (hv : v.wf TB) :
    (∀ i ∈ a.op TB ++ v.op (TB + a.nodes + 1) ++ [.store (a.reg TB) (v.reg (TB + a.nodes + 1))],
        Plain i) ∧
      (∀ k < TB, (storeS inp ω a v s).regs k = s.regs k) ∧
      (storeS inp ω a v s).mem = s.mem.update ⌊a.ev s⌋ (v.ev s) ∧
      (storeS inp ω a v s).inPos = s.inPos ∧
      (storeS inp ω a v s).out = s.out ∧ (storeS inp ω a v s).coins = s.coins ∧
      (storeS inp ω a v s).halted = s.halted ∧
      (storeS inp ω a v s).cost = s.cost + (a.opCost s (a.cost s) + v.opCost s (v.cost s) + 1 +
        ratSize (a.ev s) + ratSize (v.ev s)) := by
  set t2 := TB + a.nodes + 1 with ht2
  obtain ⟨pa, va, sa, ca⟩ := (Ex.spec inp ω a).2 TB s ha
  set s1 := runP inp ω (a.op TB) s with hs1
  have hv2 : v.wf t2 := Ex.wf_mono hv (by omega)
  obtain ⟨pb, vb, sb, cb⟩ := (Ex.spec inp ω v).2 t2 s1 hv2
  set s2 := runP inp ω (v.op t2) s1 with hs2
  have hra : a.reg TB ≤ TB := Ex.reg_le a TB ha
  have v1 : s2.regs (a.reg TB) = a.ev s := by rw [sb.regs _ (by omega)]; exact va
  have evb : v.ev s1 = v.ev s := Ex.ev_same hv sa
  have cstb : v.cost s1 = v.cost s := Ex.cost_same hv sa
  have s12 : Same TB s s2 := sa.trans (sb.mono (by omega))
  have hrun : storeS inp ω a v s = eff inp ω (.store (a.reg TB) (v.reg t2)) s2 := by
    simp only [storeS, runP_append, runP]; rfl
  rw [hrun]
  refine ⟨all_plain_append (all_plain_append pa pb) (by simp [Plain]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; simp only [eff]; exact s12.regs k hk
  · simp only [eff]; rw [v1, vb, evb, s12.mem]
  · simp only [eff]; exact s12.inPos
  · simp only [eff]; exact s12.out
  · simp only [eff]; exact s12.coins
  · simp only [eff]; exact s12.halted
  · simp only [eff]; rw [v1, vb, evb, cb, ca, cstb]; simp only [Ex.opCost]; omega

theorem HT.store {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (a v : Ex)
    (ha : a.wf TB) (hv : v.wf TB) :
    HT inp ω (fun s => Q (storeS inp ω a v s)) (sStore a v) Q := by
  intro s hs _
  exact ⟨_, .code _ s (storeS_spec inp ω a v s ha hv).1, hs⟩

theorem HT.coin {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (d : ℕ) :
    HT inp ω (fun s => Q (eff inp ω (.coin d) s)) (sCoin d) Q := by
  intro s hs _
  exact ⟨_, .code _ s (by simp [Plain]), hs⟩

theorem HT.inBit {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (d : ℕ) :
    HT inp ω (fun s => Q (eff inp ω (.inBit d) s)) (sIn d) Q := by
  intro s hs _
  exact ⟨_, .code _ s (by simp [Plain]), hs⟩

/-- The state after outputting the bit `e ≠ 0`. -/
noncomputable def outS (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) : State :=
  runP inp ω (e.op TB ++ [.outBit (e.reg TB)]) s

theorem outS_spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) (he : e.wf TB) :
    (∀ i ∈ e.op TB ++ [.outBit (e.reg TB)], Plain i) ∧
      (∀ k < TB, (outS inp ω e s).regs k = s.regs k) ∧
      (outS inp ω e s).mem = s.mem ∧ (outS inp ω e s).inPos = s.inPos ∧
      (outS inp ω e s).out = s.out ++ [decide (e.ev s ≠ 0)] ∧ (outS inp ω e s).coins = s.coins ∧
      (outS inp ω e s).halted = s.halted ∧
      (outS inp ω e s).cost = s.cost + e.opCost s (e.cost s) + 1 := by
  obtain ⟨pa, va, sa, ca⟩ := (Ex.spec inp ω e).2 TB s he
  have hrun : outS inp ω e s = eff inp ω (.outBit (e.reg TB)) (runP inp ω (e.op TB) s) := by
    simp only [outS, runP_append, runP]
  rw [hrun]
  refine ⟨all_plain_append pa (by simp [Plain]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; simp only [eff]; exact sa.regs k hk
  · simp only [eff]; exact sa.mem
  · simp only [eff]; exact sa.inPos
  · simp only [eff]; rw [va, sa.out]
  · simp only [eff]; exact sa.coins
  · simp only [eff]; exact sa.halted
  · simp only [eff]; rw [ca]

theorem HT.out {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (e : Ex) (he : e.wf TB) :
    HT inp ω (fun s => Q (outS inp ω e s)) (sOut e) Q := by
  intro s hs _
  exact ⟨_, .code _ s (outS_spec inp ω e s he).1, hs⟩

/-! ## Conditions -/

/-- The state after evaluating a condition `e` and the conditional jump. -/
noncomputable def condS (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) : State :=
  jc (e.reg TB) (runP inp ω (e.op TB) s)

theorem condS_spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) (he : e.wf TB) :
    (∀ i ∈ e.op TB, Plain i) ∧ (runP inp ω (e.op TB) s).regs (e.reg TB) = e.ev s ∧
      Same TB s (condS inp ω e s) ∧
      (condS inp ω e s).cost = s.cost + e.opCost s (e.cost s) + 1 + ratSize (e.ev s) := by
  obtain ⟨pa, va, sa, ca⟩ := (Ex.spec inp ω e).2 TB s he
  refine ⟨pa, va, ⟨sa.regs, sa.mem, sa.inPos, sa.out, sa.coins, sa.halted, sa.pc⟩, ?_⟩
  simp only [condS, jc]; rw [va, ca]

theorem HT.ifz {inp : List Bool} {ω : ℕ → Bool} {P Q : State → Prop} (e : Ex) (he : e.wf TB)
    (a b : St)
    (ha : HT inp ω (fun s' => ∃ s, P s ∧ e.ev s ≤ 0 ∧ s' = condS inp ω e s) a Q)
    (hb : HT inp ω (fun s' => ∃ s, P s ∧ 0 < e.ev s ∧ s' = condS inp ω e s) b
      (fun s'' => Q (jmp s''))) :
    HT inp ω P (sIf e a b) (fun s' => Q s') := by
  intro s hs hh
  obtain ⟨pa, va, sa, _⟩ := condS_spec inp ω e s he
  rcases le_or_gt (e.ev s) 0 with hle | hgt
  · obtain ⟨s', e', q'⟩ := ha (condS inp ω e s) ⟨s, hs, hle, rfl⟩ (by rw [sa.halted]; exact hh)
    exact ⟨s', .ifle_le pa (by rw [va]; exact hle) e', q'⟩
  · obtain ⟨s'', e', q''⟩ := hb (condS inp ω e s) ⟨s, hs, hgt, rfl⟩
      (by rw [sa.halted]; exact hh)
    exact ⟨jmp s'', .ifle_gt pa (by rw [va]; exact hgt) e', q''⟩

/-- While rule with an invariant `I` and a natural-number variant `V`. -/
theorem HT.whileRule {inp : List Bool} {ω : ℕ → Bool} (I : State → Prop) (V : State → ℕ)
    (e : Ex) (he : e.wf TB) (body : St)
    (hbody : ∀ s, I s → s.halted = false → 0 < e.ev s →
      ∃ s', Exec inp ω body (condS inp ω e s) s' ∧ I (jmp s') ∧ V (jmp s') < V s) :
    HT inp ω I (sWhile e body) (fun s' => ∃ s, I s ∧ e.ev s ≤ 0 ∧ s' = condS inp ω e s) := by
  intro s
  induction h : V s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hs hh
    obtain ⟨pa, va, sa, _⟩ := condS_spec inp ω e s he
    rcases le_or_gt (e.ev s) 0 with hle | hgt
    · exact ⟨_, .wh_done pa (by rw [va]; exact hle), s, hs, hle, rfl⟩
    · obtain ⟨s', e', hI, hV⟩ := hbody s hs hh hgt
      have hh' : (jmp s').halted = false := by
        simp only [jmp]; rw [e'.halted, sa.halted]; exact hh
      obtain ⟨s'', e'', q''⟩ := ih (V (jmp s')) (h ▸ hV) (jmp s') rfl hI hh'
      exact ⟨s'', .wh_step pa (by rw [va]; exact hgt) e' e'', q''⟩

/-- Facts about `jmp`. -/
theorem jmp_same (s : State) : Same 1000 s (jmp s) :=
  ⟨fun k hk => by simp [jmp, Finsupp.update_apply, JR]; omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem jmp_cost (s : State) : (jmp s).cost = s.cost + 6 := rfl

end RamKit

end

-- ===== Solutions.Work.RamIO =====
section
/-!
# Simp lemmas for statement effects, size lemmas, and reading `encNat`
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-! ## Well-formedness simp lemmas (use `simp (maxDischargeDepth := 8)`) -/

@[simp] theorem wf_c (q : ℚ) (t : ℕ) : (Ex.c q).wf t := trivial
@[simp] theorem wf_r (k t : ℕ) (h : k < t) : (Ex.r k).wf t := h
@[simp] theorem wf_add (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.add a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_sub (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.sub a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_mul (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.mul a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_div (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.div a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_gcd (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.gcd a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_fl (a : Ex) (t : ℕ) (ha : a.wf t) : (Ex.fl a).wf t := ha
@[simp] theorem wf_ld (a : Ex) (t : ℕ) (ha : a.wf t) : (Ex.ld a).wf t := ha

@[simp] theorem ev_r (k : ℕ) (s : State) : (Ex.r k).ev s = s.regs k := rfl
@[simp] theorem ev_c (q : ℚ) (s : State) : (Ex.c q).ev s = q := rfl
@[simp] theorem ev_add (a b : Ex) (s : State) : (Ex.add a b).ev s = a.ev s + b.ev s := rfl
@[simp] theorem ev_sub (a b : Ex) (s : State) : (Ex.sub a b).ev s = a.ev s - b.ev s := rfl
@[simp] theorem ev_mul (a b : Ex) (s : State) : (Ex.mul a b).ev s = a.ev s * b.ev s := rfl
@[simp] theorem ev_div (a b : Ex) (s : State) : (Ex.div a b).ev s = a.ev s / b.ev s := rfl
@[simp] theorem ev_fl (a : Ex) (s : State) : (Ex.fl a).ev s = (⌊a.ev s⌋ : ℚ) := rfl
@[simp] theorem ev_gcd (a b : Ex) (s : State) :
    (Ex.gcd a b).ev s = ((Int.gcd ⌊a.ev s⌋ ⌊b.ev s⌋ : ℕ) : ℚ) := rfl
@[simp] theorem ev_ld (a : Ex) (s : State) : (Ex.ld a).ev s = s.mem ⌊a.ev s⌋ := rfl

/-! ## Simp lemmas for `setS`, `eff`, `jmp`, `condS` -/

section simps
variable (inp : List Bool) (ω : ℕ → Bool)

@[simp] theorem setS_regs_self (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).regs d = e.ev s := (setS_spec inp ω d e s he hd).2.1
@[simp] theorem setS_regs_ne (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) (k : ℕ)
    (hk : k < TB) (hkd : k ≠ d) : (setS inp ω d e s).regs k = s.regs k :=
  (setS_spec inp ω d e s he hd).2.2.1 k hk hkd
@[simp] theorem setS_mem (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).mem = s.mem := (setS_spec inp ω d e s he hd).2.2.2.1
@[simp] theorem setS_inPos (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).inPos = s.inPos := (setS_spec inp ω d e s he hd).2.2.2.2.1
@[simp] theorem setS_out (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).out = s.out := (setS_spec inp ω d e s he hd).2.2.2.2.2.1
@[simp] theorem setS_coins (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).coins = s.coins := (setS_spec inp ω d e s he hd).2.2.2.2.2.2.1
@[simp] theorem setS_halted (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).halted = s.halted := (setS_spec inp ω d e s he hd).2.2.2.2.2.2.2.1
@[simp] theorem setS_cost (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).cost = s.cost + e.cost s := (setS_spec inp ω d e s he hd).2.2.2.2.2.2.2.2

/-- Value of an input read. -/
def inVal : Option Bool → ℚ
  | some bit => bitVal bit
  | none => 2

@[simp] theorem inBit_regs (d : ℕ) (s : State) (k : ℕ) :
    (eff inp ω (.inBit d) s).regs k = if k = d then inVal inp[s.inPos]? else s.regs k := by
  simp only [eff, Finsupp.update_apply]
  split_ifs
  · cases inp[s.inPos]? <;> rfl
  · rfl
@[simp] theorem inBit_mem (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).mem = s.mem := rfl
@[simp] theorem inBit_inPos (d : ℕ) (s : State) :
    (eff inp ω (.inBit d) s).inPos = s.inPos + 1 := rfl
@[simp] theorem inBit_out (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).out = s.out := rfl
@[simp] theorem inBit_coins (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).coins = s.coins := rfl
@[simp] theorem inBit_halted (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).halted = s.halted := rfl
@[simp] theorem inBit_cost (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).cost = s.cost + 1 := rfl

@[simp] theorem coin_regs (d : ℕ) (s : State) (k : ℕ) :
    (eff inp ω (.coin d) s).regs k = if k = d then bitVal (ω s.coins) else s.regs k := by
  simp [eff, Finsupp.update_apply]
@[simp] theorem coin_mem (d : ℕ) (s : State) : (eff inp ω (.coin d) s).mem = s.mem := rfl
@[simp] theorem coin_inPos (d : ℕ) (s : State) : (eff inp ω (.coin d) s).inPos = s.inPos := rfl
@[simp] theorem coin_out (d : ℕ) (s : State) : (eff inp ω (.coin d) s).out = s.out := rfl
@[simp] theorem coin_coins (d : ℕ) (s : State) :
    (eff inp ω (.coin d) s).coins = s.coins + 1 := rfl
@[simp] theorem coin_halted (d : ℕ) (s : State) : (eff inp ω (.coin d) s).halted = s.halted := rfl
@[simp] theorem coin_cost (d : ℕ) (s : State) : (eff inp ω (.coin d) s).cost = s.cost + 1 := rfl

@[simp] theorem jmp_regs (s : State) (k : ℕ) (hk : k < 1000) : (jmp s).regs k = s.regs k := by
  simp [jmp, Finsupp.update_apply, JR]; omega
@[simp] theorem jmp_mem (s : State) : (jmp s).mem = s.mem := rfl
@[simp] theorem jmp_inPos (s : State) : (jmp s).inPos = s.inPos := rfl
@[simp] theorem jmp_out (s : State) : (jmp s).out = s.out := rfl
@[simp] theorem jmp_coins (s : State) : (jmp s).coins = s.coins := rfl
@[simp] theorem jmp_halted (s : State) : (jmp s).halted = s.halted := rfl
@[simp] theorem jmp_cost' (s : State) : (jmp s).cost = s.cost + 6 := rfl

@[simp] theorem condS_regs (e : Ex) (s : State) (he : e.wf TB) (k : ℕ) (hk : k < TB) :
    (condS inp ω e s).regs k = s.regs k := (condS_spec inp ω e s he).2.2.1.regs k hk
@[simp] theorem condS_mem (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).mem = s.mem := (condS_spec inp ω e s he).2.2.1.mem
@[simp] theorem condS_inPos (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).inPos = s.inPos := (condS_spec inp ω e s he).2.2.1.inPos
@[simp] theorem condS_out (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).out = s.out := (condS_spec inp ω e s he).2.2.1.out
@[simp] theorem condS_coins (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).coins = s.coins := (condS_spec inp ω e s he).2.2.1.coins
@[simp] theorem condS_halted (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).halted = s.halted := (condS_spec inp ω e s he).2.2.1.halted
@[simp] theorem condS_cost (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).cost = s.cost + e.opCost s (e.cost s) + 1 + ratSize (e.ev s) :=
  (condS_spec inp ω e s he).2.2.2

end simps

/-! ## Sizes -/

theorem ratSize_nat (n : ℕ) : ratSize (n : ℚ) = Nat.size n + 2 := by
  simp [ratSize, Nat.size_one]

theorem ratSize_int (z : ℤ) : ratSize (z : ℚ) = Nat.size z.natAbs + 2 := by
  simp [ratSize, Nat.size_one]

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

/-! ## Reading `encNat` -/

theorem encNat_zero : encNat 0 = [false] := by simp [encNat]

theorem encNat_pos {k : ℕ} (hk : 0 < k) :
    encNat k = true :: decide (k % 2 = 1) :: encNat (k / 2) := by
  unfold encNat
  have hk2 : k = Nat.bit (decide (k % 2 = 1)) (k / 2) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp [Nat.bit, h]; omega
    · simp [Nat.bit, h]; omega
  have hne : k / 2 = 0 → decide (k % 2 = 1) = true := by
    intro h; have : k = 1 := by omega
    subst this; rfl
  have := Nat.bits_append_bit (k / 2) (decide (k % 2 = 1)) hne
  rw [← hk2] at this
  rw [this]
  simp

/-- `bitVal` of a read bit, as a value in `{0, 1}`. -/
theorem bitVal_decide (k : ℕ) : bitVal (decide (k % 2 = 1)) = ((k % 2 : ℕ) : ℚ) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [bitVal, h]

theorem getElem?_of_drop {l : List Bool} {n : ℕ} {b : Bool} {tl : List Bool}
    (h : l.drop n = b :: tl) : l[n]? = some b := by
  have := congrArg (fun x : List Bool => x[0]?) h
  simpa [List.getElem?_drop] using this

theorem drop_succ_of_drop {l : List Bool} {n : ℕ} {b : Bool} {tl : List Bool}
    (h : l.drop n = b :: tl) : l.drop (n + 1) = tl := by
  have := congrArg List.tail h
  simpa [List.tail_drop] using this

/-! ## Exec builders -/

theorem exec_set {inp : List Bool} {ω : ℕ → Bool} (d : ℕ) (e : Ex) (s : State) (he : e.wf TB)
    (hd : d < TB) : Exec inp ω (sSet d e) s (setS inp ω d e s) :=
  .code _ s (setS_spec inp ω d e s he hd).1

theorem exec_in {inp : List Bool} {ω : ℕ → Bool} (d : ℕ) (s : State) :
    Exec inp ω (sIn d) s (eff inp ω (.inBit d) s) := .code _ s (by simp [Plain])

theorem exec_coin {inp : List Bool} {ω : ℕ → Bool} (d : ℕ) (s : State) :
    Exec inp ω (sCoin d) s (eff inp ω (.coin d) s) := .code _ s (by simp [Plain])

theorem exec_store {inp : List Bool} {ω : ℕ → Bool} (a v : Ex) (s : State) (ha : a.wf TB)
    (hv : v.wf TB) : Exec inp ω (sStore a v) s (storeS inp ω a v s) :=
  .code _ s (storeS_spec inp ω a v s ha hv).1

theorem exec_out {inp : List Bool} {ω : ℕ → Bool} (e : Ex) (s : State) (he : e.wf TB) :
    Exec inp ω (sOut e) s (outS inp ω e s) :=
  .code _ s (outS_spec inp ω e s he).1

/-- Loop rule in relational form: from `s`, a loop with invariant `I` and variant `V`. -/
theorem while_exec {inp : List Bool} {ω : ℕ → Bool} (I : State → Prop) (V : State → ℕ)
    (e : Ex) (he : e.wf TB) (body : St)
    (hbody : ∀ s, I s → s.halted = false → 0 < e.ev s →
      ∃ s', Exec inp ω body (condS inp ω e s) s' ∧ I (jmp s') ∧ V (jmp s') < V s)
    (s : State) (hs : I s) (hh : s.halted = false) :
    ∃ s0 s', Exec inp ω (sWhile e body) s s' ∧ I s0 ∧ e.ev s0 ≤ 0 ∧ s' = condS inp ω e s0 := by
  obtain ⟨s', h1, s0, h2, h3, h4⟩ := HT.whileRule I V e he body hbody s hs hh
  exact ⟨s0, s', h1, h2, h3, h4⟩

end RamKit

end

-- ===== Solutions.Work.RamSize =====
section
/-!
# Size bounds for rationals (`ratSize`)
-/

open BlottoFPTAS.Main

namespace RamKit

theorem size_mul_le' (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_add_le' (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem size_mono {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

/-- The key lemma: if `x * D` is an integer `z` with `D > 0`, then
`ratSize x ≤ size |z| + size D + 1`. -/
theorem ratSize_le_of_mul (x : ℚ) (D : ℕ) (z : ℤ) (hD : 0 < D) (h : x * D = z) :
    ratSize x ≤ Nat.size z.natAbs + Nat.size D + 1 := by
  unfold ratSize
  have hxd : x * x.den = x.num := Rat.mul_den_eq_num x
  have hden : (x.den : ℤ) ∣ x.num * D := by
    have h1 : (x.num : ℚ) * D = x.den * z := by rw [← hxd, ← h]; ring
    exact ⟨z, by exact_mod_cast h1⟩
  have hcop : IsCoprime (x.den : ℤ) x.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := x.reduced
    rw [Int.gcd_comm]; exact_mod_cast this
  have hdD : (x.den : ℤ) ∣ D := hcop.dvd_of_dvd_mul_left hden
  have hdD' : x.den ∣ D := by exact_mod_cast hdD
  have hdle : x.den ≤ D := Nat.le_of_dvd hD hdD'
  obtain ⟨c, hc⟩ := hdD'
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc; omega
    · exact h0
  have hz : z = x.num * c := by
    have : (z : ℚ) = x.num * c := by
      rw [← h, hc, ← hxd]; push_cast; ring
    exact_mod_cast this
  have hnum : x.num.natAbs ≤ z.natAbs := by
    rw [hz, Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hcpos
  have := size_mono hnum
  have := size_mono hdle
  omega

theorem ratSize_mul_le (a b : ℚ) : ratSize (a * b) ≤ ratSize a + ratSize b := by
  have h : a * b * ((a.den * b.den : ℕ) : ℚ) = ((a.num * b.num : ℤ) : ℚ) := by
    push_cast
    have ha : a * a.den = a.num := Rat.mul_den_eq_num a
    have hb : b * b.den = b.num := Rat.mul_den_eq_num b
    rw [← ha, ← hb]; ring
  have := ratSize_le_of_mul (a * b) (a.den * b.den) (a.num * b.num)
    (Nat.mul_pos a.den_pos b.den_pos) h
  have h1 := size_mul_le' a.num.natAbs b.num.natAbs
  have h2 := size_mul_le' a.den b.den
  rw [Int.natAbs_mul] at this
  unfold ratSize at *
  omega

theorem ratSize_neg (a : ℚ) : ratSize (-a) = ratSize a := by
  simp [ratSize]

theorem ratSize_inv_le (a : ℚ) : ratSize a⁻¹ ≤ ratSize a := by
  rcases eq_or_ne a 0 with h | h
  · subst h; simp
  · have hn : a.num ≠ 0 := Rat.num_ne_zero.mpr h
    have hxd : a * a.den = a.num := Rat.mul_den_eq_num a
    have key : a⁻¹ * ((a.num.natAbs : ℕ) : ℚ) = ((Int.sign a.num * a.den : ℤ) : ℚ) := by
      have e1 : ((a.num.natAbs : ℕ) : ℚ) = ((Int.sign a.num * a.num : ℤ) : ℚ) := by
        rw [Int.sign_mul_self_eq_natAbs]; simp
      rw [e1]; push_cast; rw [← hxd]; field_simp
    have hx := ratSize_le_of_mul a⁻¹ a.num.natAbs _ (Int.natAbs_pos.mpr hn) key
    have : (Int.sign a.num * (a.den : ℤ)).natAbs = a.den := by
      rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn]; simp
    rw [this] at hx
    unfold ratSize at *
    omega

theorem ratSize_div_le (a b : ℚ) : ratSize (a / b) ≤ ratSize a + ratSize b := by
  rw [div_eq_mul_inv]
  exact (ratSize_mul_le a b⁻¹).trans (by have := ratSize_inv_le b; omega)

theorem ratSize_add_le (a b : ℚ) : ratSize (a + b) ≤ 2 * (ratSize a + ratSize b) := by
  have h : (a + b) * ((a.den * b.den : ℕ) : ℚ) = ((a.num * b.den + b.num * a.den : ℤ) : ℚ) := by
    push_cast
    have ha : a * a.den = a.num := Rat.mul_den_eq_num a
    have hb : b * b.den = b.num := Rat.mul_den_eq_num b
    rw [← ha, ← hb]; ring
  have := ratSize_le_of_mul (a + b) (a.den * b.den) _ (Nat.mul_pos a.den_pos b.den_pos) h
  have h1 : (a.num * b.den + b.num * a.den).natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
    have := Int.natAbs_add_le (a.num * b.den) (b.num * a.den)
    simpa [Int.natAbs_mul] using this
  have h2 := size_mono h1
  have h3 := size_add_le' (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have h4 := size_mul_le' a.num.natAbs b.den
  have h5 := size_mul_le' b.num.natAbs a.den
  have h6 := size_mul_le' a.den b.den
  unfold ratSize at *
  omega

theorem ratSize_sub_le (a b : ℚ) : ratSize (a - b) ≤ 2 * (ratSize a + ratSize b) := by
  rw [sub_eq_add_neg]; have := ratSize_add_le a (-b); rw [ratSize_neg] at this; exact this

theorem ratSize_natCast (n : ℕ) : ratSize (n : ℚ) = Nat.size n + 2 := by
  simp [ratSize, Nat.size_one]

theorem ratSize_intCast (z : ℤ) : ratSize (z : ℚ) = Nat.size z.natAbs + 2 := by
  simp [ratSize, Nat.size_one]

theorem ratSize_floor_le (a : ℚ) : ratSize (⌊a⌋ : ℚ) ≤ ratSize a + 1 := by
  rw [ratSize_intCast]
  have h : ⌊a⌋.natAbs ≤ a.num.natAbs := by
    rw [Rat.floor_def']
    exact Int.natAbs_ediv_le_natAbs a.num a.den
  have := size_mono h
  have hd : 1 ≤ Nat.size a.den := Nat.size_pos.mpr a.den_pos
  unfold ratSize
  omega

theorem ratSize_two_zpow (z : ℤ) : ratSize ((2 : ℚ) ^ z) = z.natAbs + 3 := by
  rcases le_or_gt 0 z with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast]
    have : ((2 : ℚ) ^ n) = ((2 ^ n : ℕ) : ℚ) := by push_cast; rfl
    rw [this, ratSize_natCast, Nat.size_pow]; simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, z = -((n + 1 : ℕ) : ℤ) := ⟨(-z - 1).toNat, by omega⟩
    subst hn
    rw [zpow_neg, zpow_natCast]
    have : ((2 : ℚ) ^ (n + 1)) = ((2 ^ (n + 1) : ℕ) : ℚ) := by push_cast; rfl
    rw [this]
    unfold ratSize
    have h1 : (((2 ^ (n + 1) : ℕ) : ℚ)⁻¹).num = 1 := by
      rw [Rat.inv_natCast_num]; simp
    have h2 : (((2 ^ (n + 1) : ℕ) : ℚ)⁻¹).den = 2 ^ (n + 1) := by
      rw [Rat.inv_natCast_den]; simp
    rw [h1, h2, Nat.size_pow]
    simp [Nat.size_one]
    omega

end RamKit

end

-- ===== Solutions.Work.RamRead =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-! ## Reading a natural number -/

/-- Read `encNat k` into register `v` (scratch registers `pw`, `c`, `d`). -/
def rdNat (v pw c d : ℕ) : St :=
  .seq (sSet v (.c 0)) (.seq (sSet pw (.c 1)) (.seq (sIn c)
    (sWhile (.r c) (.seq (sIn d) (.seq (sSet v (.add (.r v) (.mul (.r d) (.r pw))))
      (.seq (sSet pw (.add (.r pw) (.r pw))) (sIn c)))))))

theorem encNat_length (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  simp [encNat, List.length_flatMap, ← Nat.size_eq_bits_len]
  ring

theorem ratSize_two_pow (i : ℕ) : ratSize ((2 : ℚ) ^ i) = i + 3 := by
  have : ((2 : ℚ) ^ i) = ((2 ^ i : ℕ) : ℚ) := by push_cast; rfl
  rw [this, ratSize_nat, Nat.size_pow]

theorem ratSize_nat_lt (n i : ℕ) (h : n < 2 ^ i) : ratSize (n : ℚ) ≤ i + 2 := by
  rw [ratSize_nat]; have := Nat.size_le.mpr h; omega

theorem size_div_two (r : ℕ) (hr : 0 < r) : Nat.size r = Nat.size (r / 2) + 1 := by
  have h := Nat.size_bit (b := decide (r % 2 = 1)) (n := r / 2)
  have hb : Nat.bit (decide (r % 2 = 1)) (r / 2) = r := by
    rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [Nat.bit, h'] <;> omega
  rw [hb] at h
  exact h (by omega)

theorem aux_ineq_rd (n : ℕ) : n * (7 * n + 51) + 15 ≤ 60 * (n + 1) ^ 2 := by nlinarith

theorem rdNat_spec (inp : List Bool) (ω : ℕ → Bool) (v pw c d : ℕ) (hv : v < 1000)
    (hpw : pw < 1000) (hc : c < 1000) (hd : d < 1000) (h1 : v ≠ pw) (h2 : v ≠ c) (h3 : v ≠ d)
    (h4 : pw ≠ c) (h5 : pw ≠ d) (h6 : c ≠ d) (k : ℕ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encNat k ++ rest) (hh : s.halted = false) :
    ∃ s', Exec inp ω (rdNat v pw c d) s s' ∧ s'.regs v = k ∧
      s'.inPos = s.inPos + (encNat k).length ∧
      (∀ r < 1000, r ≠ v → r ≠ pw → r ≠ c → r ≠ d → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.cost ≤ s.cost + 60 * (Nat.size k + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set sk := Nat.size k with hsk
  -- initial part
  set s1 := setS inp ω v (.c 0) s with hs1
  set s2 := setS inp ω pw (.c 1) s1 with hs2
  set s3 := eff inp ω (.inBit c) s2 with hs3
  -- loop invariant
  let I : State → Prop := fun t => ∃ r i : ℕ,
    (t.regs v : ℚ) + t.regs pw * r = k ∧ t.regs pw = 2 ^ i ∧ t.regs v < 2 ^ i ∧
    0 ≤ t.regs v ∧ (∃ nv : ℕ, t.regs v = nv) ∧
    i + Nat.size r = sk ∧ t.regs c = (if 0 < r then 1 else 0) ∧
    inp.drop t.inPos = (encNat r).tail ++ rest ∧ t.inPos = s.inPos + 1 + 2 * i ∧
    (∀ x < 1000, x ≠ v → x ≠ pw → x ≠ c → x ≠ d → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.out = s.out ∧ t.coins = s.coins ∧ t.halted = s.halted ∧
    t.cost ≤ s.cost + 12 + i * (7 * sk + 51)
  have hv' := hTB v hv
  have hpw' := hTB pw hpw
  have hc' := hTB c hc
  have hd' := hTB d hd
  have hh3 : s3.halted = false := by simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hv', hpw']; exact hh
  -- the first marker
  have hI3 : I s3 := by
    have hfirst : inp.drop s.inPos = (if 0 < k then true else false) :: ((encNat k).tail ++ rest) := by
      rw [hin]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [encNat_zero]
      · rw [encNat_pos hk]; simp [hk]
    have hget := getElem?_of_drop hfirst
    have hdrop := drop_succ_of_drop hfirst
    refine ⟨k, 0, ?_, ?_, ?_, ?_, ⟨0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hv', hpw', hc', h1, h2, h4,
      h1.symm, h2.symm, h4.symm, hget, hdrop, inVal, Ex.cost, ratSize, Nat.size_one]
    all_goals try exact hsk.symm
    all_goals try (rcases Nat.eq_zero_or_pos k with hk | hk <;> simp [hk, bitVal]; done)
    all_goals try (intro x hx hxv hxpw hxc _; simp (maxDischargeDepth := 8) [hxc, hTB x hx, hxv, hxpw, hv', hpw']; done)
  -- the loop body
  have hbody : ∀ t, I t → t.halted = false → 0 < (Ex.r c).ev t →
      ∃ t', Exec inp ω (.seq (sIn d) (.seq (sSet v (.add (.r v) (.mul (.r d) (.r pw))))
        (.seq (sSet pw (.add (.r pw) (.r pw))) (sIn c)))) (condS inp ω (.r c) t) t' ∧
        I (jmp t') ∧ (fun t => inp.length - t.inPos) (jmp t') < (fun t => inp.length - t.inPos) t := by
    intro t ⟨r, i, hk, hpwv, hvlt, hv0, ⟨nv, hnv⟩, hsz, hcv, hdrop, hpos, hfr, hmem, hout, hcoins,
      hhalt, hcost⟩ _ hpos'
    have hr : 0 < r := by
      by_contra h
      simp only [not_lt, Nat.le_zero] at h
      subst h
      simp [hcv] at hpos'
    set t0 := condS inp ω (.r c) t with ht0
    set t1 := eff inp ω (.inBit d) t0 with ht1
    set t2 := setS inp ω v (.add (.r v) (.mul (.r d) (.r pw))) t1 with ht2
    set t3 := setS inp ω pw (.add (.r pw) (.r pw)) t2 with ht3
    set t4 := eff inp ω (.inBit c) t3 with ht4
    have hex : Exec inp ω (.seq (sIn d) (.seq (sSet v (.add (.r v) (.mul (.r d) (.r pw))))
        (.seq (sSet pw (.add (.r pw) (.r pw))) (sIn c)))) t0 t4 :=
      Exec.seq (exec_in d t0) (Exec.seq (exec_set v _ t1 (by simp (maxDischargeDepth := 8) [hv', hpw', hd']) hv')
        (Exec.seq (exec_set pw _ t2 (by simp (maxDischargeDepth := 8) [hpw']) hpw') (exec_in c t3)))
    have hE := encNat_pos hr
    have hd1 : inp.drop t.inPos = decide (r % 2 = 1) :: (encNat (r / 2) ++ rest) := by
      rw [hdrop, hE]; simp
    have hg1 := getElem?_of_drop hd1
    have hd2 := drop_succ_of_drop hd1
    have hd3 : inp.drop (t.inPos + 1) =
        (if 0 < r / 2 then true else false) :: ((encNat (r / 2)).tail ++ rest) := by
      rw [hd2]
      rcases Nat.eq_zero_or_pos (r / 2) with h0 | h0
      · rw [h0]; simp [encNat_zero]
      · rw [encNat_pos h0]; simp [h0]
    have hg2 := getElem?_of_drop hd3
    have hd4 := drop_succ_of_drop hd3
    -- register values
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => by
      simp (maxDischargeDepth := 8) [ht0, hc', hx]
    have p0 : t0.inPos = t.inPos := by simp (maxDischargeDepth := 8) [ht0, hc']
    have e1d : t1.regs d = ((r % 2 : ℕ) : ℚ) := by
      simp [ht1, p0, hg1, inVal, bitVal_decide]
    have e1 : ∀ x < TB, x ≠ d → t1.regs x = t.regs x := fun x hx hxd => by
      simp [ht1, hxd, e0 x hx]
    have e2v : t2.regs v = nv + ((r % 2 : ℕ) : ℚ) * 2 ^ i := by
      simp (maxDischargeDepth := 8) [ht2, hv', hpw', hd', e1 v hv' h3, e1 pw hpw' h5, e1d, hnv, hpwv]
    have e2 : ∀ x < TB, x ≠ v → t2.regs x = t1.regs x := fun x hx hxv => by
      simp (maxDischargeDepth := 8) [ht2, hv', hpw', hd', hx, hxv]
    have e3pw : t3.regs pw = 2 ^ (i + 1) := by
      simp (maxDischargeDepth := 8) [ht3, hpw', e2 pw hpw' h1.symm, e1 pw hpw' h5, hpwv]; ring
    have e3 : ∀ x < TB, x ≠ pw → t3.regs x = t2.regs x := fun x hx hxpw => by
      simp (maxDischargeDepth := 8) [ht3, hpw', hx, hxpw]
    have p3 : t3.inPos = t.inPos + 1 := by
      simp (maxDischargeDepth := 8) [ht3, ht2, ht1, hv', hpw', hd', p0]
    have e4c : t4.regs c = if 0 < r / 2 then 1 else 0 := by
      simp [ht4, p3, hg2, inVal]; split_ifs <;> simp [bitVal] <;> omega
    have e4 : ∀ x < TB, x ≠ c → t4.regs x = t3.regs x := fun x hx hxc => by
      simp [ht4, hxc]
    have p4 : t4.inPos = t.inPos + 2 := by simp [ht4, p3]
    have hsr := size_div_two r hr
    have hilt : i < sk := by have := Nat.size_pos.mpr hr; omega
    have hpw4 : t4.regs pw = 2 ^ (i + 1) := by rw [e4 pw hpw' h4, e3pw]
    have hv4 : t4.regs v = nv + ((r % 2 : ℕ) : ℚ) * 2 ^ i := by
      rw [e4 v hv' h2, e3 v hv' h1, e2v]
    have hnv' : nv < 2 ^ i := by exact_mod_cast (hnv ▸ hvlt)
    have hr2 : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
    -- frame and other components of t4
    have hfr4 : ∀ x < 1000, x ≠ v → x ≠ pw → x ≠ c → x ≠ d → t4.regs x = s.regs x := by
      intro x hx hxv hxpw hxc hxd
      rw [e4 x (hTB x hx) hxc, e3 x (hTB x hx) hxpw, e2 x (hTB x hx) hxv, e1 x (hTB x hx) hxd]
      exact hfr x hx hxv hxpw hxc hxd
    have hmem4 : t4.mem = s.mem := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hmem]
    have hout4 : t4.out = s.out := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hout]
    have hcoins4 : t4.coins = s.coins := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hcoins]
    have hhalt4 : t4.halted = s.halted := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hhalt]
    -- cost
    have hcv1 : t.regs c = 1 := by rw [hcv]; simp [hr]
    have c0 : t0.cost = t.cost + 4 := by
      simp (maxDischargeDepth := 8) [ht0, hc', Ex.opCost, Ex.isR, hcv1, ratSize]
    have c2 : t2.cost ≤ t1.cost + (3 * i + 13) := by
      have hb1 : ratSize (t1.regs d) ≤ 3 := by
        rw [e1d, ratSize_nat]; have := Nat.size_le.mpr (show r % 2 < 2 ^ 1 by omega); omega
      have hb2 : ratSize (t1.regs pw) = i + 3 := by rw [e1 pw hpw' h5, hpwv, ratSize_two_pow]
      have hb3 : ratSize (t1.regs v) ≤ i + 2 := by
        rw [e1 v hv' h3, hnv]; exact ratSize_nat_lt nv i hnv'
      have hb4 : ratSize (t1.regs d * t1.regs pw) ≤ i + 3 := by
        rw [e1d, e1 pw hpw' h5, hpwv]
        have : ((r % 2 : ℕ) : ℚ) * 2 ^ i = (((r % 2) * 2 ^ i : ℕ) : ℚ) := by push_cast; ring
        rw [this]
        have : (r % 2) * 2 ^ i < 2 ^ (i + 1) := by
          rw [pow_succ]; have := Nat.two_pow_pos i
          nlinarith
        exact (ratSize_nat_lt _ _ this).trans (by omega)
      simp (maxDischargeDepth := 8) [ht2, hv', hpw', hd', Ex.cost, Ex.opCost, Ex.isR]
      omega
    have c3 : t3.cost = t2.cost + (2 * i + 7) := by
      simp (maxDischargeDepth := 8) [ht3, hpw', Ex.cost, Ex.opCost, Ex.isR]
      rw [e2 pw hpw' h1.symm, e1 pw hpw' h5, hpwv, ratSize_two_pow]; ring
    have c1 : t1.cost = t0.cost + 1 := by simp [ht1]
    have c4 : t4.cost = t3.cost + 1 := by simp [ht4]
    clear_value t0 t1 t2 t3 t4
    refine ⟨t4, hex, ⟨r / 2, i + 1, ?_, ?_, ?_, ?_, ⟨nv + (r % 2) * 2 ^ i, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ hv, jmp_regs _ _ hpw, hv4, hpw4, ← hk, hnv, hpwv]
      have : (r : ℚ) = ((r % 2 : ℕ) : ℚ) + 2 * ((r / 2 : ℕ) : ℚ) := by
        have := Nat.mod_add_div r 2; exact_mod_cast this.symm
      rw [this]; ring
    · rw [jmp_regs _ _ hpw, hpw4]
    · rw [jmp_regs _ _ hv, hv4, pow_succ]
      have : ((r % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (show r % 2 ≤ 1 by omega)
      have h2i : (0 : ℚ) < 2 ^ i := by positivity
      have : (nv : ℚ) < 2 ^ i := by exact_mod_cast hnv'
      nlinarith
    · rw [jmp_regs _ _ hv, hv4]; positivity
    · rw [jmp_regs _ _ hv, hv4]; push_cast; ring
    · omega
    · rw [jmp_regs _ _ hc, e4c]
    · simp only [jmp_inPos, p4]
      rw [show t.inPos + 2 = t.inPos + 1 + 1 by omega, hd4]
    · simp only [jmp_inPos, p4, hpos]; ring
    · intro x hx hxv hxpw hxc hxd
      rw [jmp_regs _ _ hx]; exact hfr4 x hx hxv hxpw hxc hxd
    · simp [hmem4]
    · simp [hout4]
    · simp [hcoins4]
    · simp [hhalt4]
    · simp only [jmp_cost']
      have : t4.cost + 6 ≤ t.cost + (5 * i + 32) := by omega
      have : (i + 1) * (7 * sk + 51) = i * (7 * sk + 51) + (7 * sk + 51) := by ring
      omega
    · simp only [jmp_inPos, p4]
      have : t.inPos + 2 ≤ inp.length := by
        have := congrArg List.length hd3
        simp at this; omega
      omega
  obtain ⟨s0, s', hloop, ⟨r, i, hk, hpwv, hvlt, hv0, ⟨nv, hnv⟩, hsz, hcv, hdrop, hpos, hfr, hmem, hout,
    hcoins, hhalt, hcost⟩, hle, rfl⟩ := while_exec I (fun t => inp.length - t.inPos) (.r c)
      (by simp (maxDischargeDepth := 8) [hc']) _ hbody s3 hI3 hh3
  have hr0 : r = 0 := by
    by_contra h
    have : 0 < r := Nat.pos_of_ne_zero h
    rw [ev_r, hcv, if_pos this] at hle; norm_num at hle
  subst hr0
  have hex : Exec inp ω (rdNat v pw c d) s (condS inp ω (.r c) s0) :=
    Exec.seq (exec_set v _ s (by simp) hv') (Exec.seq (exec_set pw _ s1 (by simp) hpw')
      (Exec.seq (exec_in c s2) hloop))
  have hi : i = sk := by simpa using hsz
  subst hi
  clear_value s1 s2 s3
  refine ⟨_, hex, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']) v hv']; simpa using hk
  · rw [condS_inPos _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hpos, encNat_length]; ring
  · intro x hx hxv hxpw hxc hxd
    rw [condS_regs _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']) x (hTB x hx)]
    exact hfr x hx hxv hxpw hxc hxd
  · rw [condS_mem _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hmem]
  · rw [condS_out _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hout]
  · rw [condS_coins _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hcoins]
  · rw [condS_cost _ _ _ _ (by simp (maxDischargeDepth := 8) [hc'])]
    simp only [Ex.opCost, Ex.isR, ev_r, hcv]
    simp only [lt_self_iff_false, if_false, if_true]
    have h0 : ratSize (0 : ℚ) = 2 := by simp [ratSize]
    rw [h0]
    clear_value sk
    have := aux_ineq_rd sk
    omega

end RamKit

namespace RamKit

/-- Read a natural number into register 0 (scratch 1, 2, 3). -/
def RN : St := rdNat 0 1 2 3

theorem RN_spec (inp : List Bool) (ω : ℕ → Bool) (k : ℕ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encNat k ++ rest) (hh : s.halted = false) :
    ∃ s', Exec inp ω RN s s' ∧ s'.regs 0 = k ∧ s'.inPos = s.inPos + (encNat k).length ∧
      (∀ r < 1000, 4 ≤ r → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = s.halted ∧
      s'.cost ≤ s.cost + 60 * (Nat.size k + 1) ^ 2 := by
  obtain ⟨s', e, h1, h2, h3, h4, h5, h6, h7⟩ :=
    rdNat_spec inp ω 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k rest s hin hh
  exact ⟨s', e, h1, h2, fun r hr h4r => h3 r hr (by omega) (by omega) (by omega) (by omega),
    h4, h5, h6, e.halted, h7⟩

/-- Read a rational into register 6 (scratch 0–5). -/
def RR : St :=
  .seq (sIn 4) (.seq RN (.seq (sSet 5 (.r 0)) (.seq RN
    (sSet 6 (.div (.mul (.sub (.c 1) (.mul (.c 2) (.r 4))) (.r 5)) (.r 0))))))

theorem ratSize_num_le (q : ℚ) : Nat.size q.num.natAbs + 1 ≤ ratSize q := by
  unfold ratSize; omega

theorem ratSize_den_le (q : ℚ) : Nat.size q.den + 1 ≤ ratSize q := by
  unfold ratSize; omega

end RamKit

end

-- ===== Solutions.Work.RamLoop =====
section
/-!
# Counted loops

`sFor ir nr body`: `ir := 0; while ir < r[nr] do { body; ir := ir + 1 }`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- `for ir := 0 to r[nr] - 1 do body`. -/
def sFor (ir nr : ℕ) (body : St) : St :=
  .seq (sSet ir (.c 0)) (sWhile (.sub (.r nr) (.r ir)) (.seq body (sSet ir (.add (.r ir) (.c 1)))))

/-- A state predicate that only depends on the user registers other than `ir`, the memory,
the input position, the output and the coins. -/
def Stable (ir : ℕ) (J : State → Prop) : Prop :=
  ∀ s t, J s → (∀ x < 1000, x ≠ ir → t.regs x = s.regs x) → t.mem = s.mem → t.inPos = s.inPos →
    t.out = s.out → t.coins = s.coins → J t

theorem ratSize_nat_le (n N : ℕ) (h : n ≤ N) : ratSize (n : ℚ) ≤ Nat.size N + 2 := by
  rw [ratSize_nat]; have := Nat.size_le_size h; omega

theorem for_spec {inp : List Bool} {ω : ℕ → Bool} (ir nr : ℕ) (hir : ir < 1000) (hnr : nr < 1000)
    (hne : ir ≠ nr) (N : ℕ) (body : St) (J : ℕ → State → Prop) (Bd : ℕ)
    (hst : ∀ k, Stable ir (J k))
    (hbody : ∀ k < N, ∀ s, J k s → s.halted = false → s.regs ir = k → s.regs nr = N →
      ∃ s', Exec inp ω body s s' ∧ J (k + 1) s' ∧ s'.regs ir = k ∧ s'.regs nr = N ∧
        s'.cost ≤ s.cost + Bd)
    (s : State) (hJ : J 0 s) (hh : s.halted = false) (hN : s.regs nr = N) :
    ∃ s', Exec inp ω (sFor ir nr body) s s' ∧ J N s' ∧ s'.regs ir = N ∧ s'.regs nr = N ∧
      s'.cost ≤ s.cost + N * (Bd + 4 * Nat.size N + 26) + 3 * Nat.size N + 11 := by
  have hir' : ir < TB := by unfold TB; omega
  have hnr' : nr < TB := by unfold TB; omega
  set s1 := setS inp ω ir (.c 0) s with hs1
  have e1 : Exec inp ω (sSet ir (.c 0)) s s1 := exec_set ir _ s (by simp) hir'
  -- invariant
  let I : State → Prop := fun t => ∃ k ≤ N, J k t ∧ t.regs ir = k ∧ t.regs nr = N ∧
    t.halted = false ∧ t.cost ≤ s.cost + 3 + k * (Bd + 4 * Nat.size N + 26)
  have hI1 : I s1 := by
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
    · exact hst 0 s s1 hJ (fun x hx hxi => by simp (maxDischargeDepth := 8) [hs1, hir', hxi, show x < TB by unfold TB; omega])
        (by simp [hs1, hir']) (by simp [hs1, hir']) (by simp [hs1, hir']) (by simp [hs1, hir'])
    · simp [hs1, hir']
    · simp (maxDischargeDepth := 8) [hs1, hir', hnr', hne.symm, hN]
    · simp [hs1, hir', hh]
    · simp [hs1, hir', Ex.cost, ratSize]
  have hwf : (Ex.sub (.r nr) (.r ir)).wf TB := by simp (maxDischargeDepth := 8) [hir', hnr']
  let V : State → ℕ := fun t => N - (⌊t.regs ir⌋).toNat
  have hbody' : ∀ t, I t → t.halted = false → 0 < (Ex.sub (.r nr) (.r ir)).ev t →
      ∃ t', Exec inp ω (.seq body (sSet ir (.add (.r ir) (.c 1))))
        (condS inp ω (.sub (.r nr) (.r ir)) t) t' ∧ I (jmp t') ∧ V (jmp t') < V t := by
    intro t ⟨k, hkN, hJk, hik, hnk, hht, hct⟩ _ hpos
    have hkN' : k < N := by
      simp only [ev_sub, ev_r, hik, hnk] at hpos
      exact_mod_cast (sub_pos.mp hpos)
    set t0 := condS inp ω (.sub (.r nr) (.r ir)) t with ht0
    have h0r : ∀ x < TB, t0.regs x = t.regs x := fun x hx => by
      simp (maxDischargeDepth := 8) [ht0, hwf, hx]
    have hJ0 : J k t0 := hst k t t0 hJk (fun x hx _ => h0r x (by unfold TB; omega))
      (by simp [ht0, hwf]) (by simp [ht0, hwf]) (by simp [ht0, hwf]) (by simp [ht0, hwf])
    obtain ⟨t1, ex1, hJ1, hi1, hn1, hc1⟩ := hbody k hkN' t0 hJ0
      (by simp [ht0, hwf, hht]) (by rw [h0r ir hir', hik]) (by rw [h0r nr hnr', hnk])
    set t2 := setS inp ω ir (.add (.r ir) (.c 1)) t1 with ht2
    have ex2 : Exec inp ω (sSet ir (.add (.r ir) (.c 1))) t1 t2 :=
      exec_set ir _ t1 (by simp (maxDischargeDepth := 8) [hir']) hir'
    have hi2 : t2.regs ir = ((k + 1 : ℕ) : ℚ) := by
      simp (maxDischargeDepth := 8) [ht2, hir', hi1]
    have hn2 : t2.regs nr = N := by simp (maxDischargeDepth := 8) [ht2, hir', hnr', hne.symm, hn1]
    have hJ2 : J (k + 1) t2 := hst (k + 1) t1 t2 hJ1
      (fun x hx hxi => by simp (maxDischargeDepth := 8) [ht2, hir', hxi, show x < TB by unfold TB; omega])
      (by simp (maxDischargeDepth := 8) [ht2, hir']) (by simp (maxDischargeDepth := 8) [ht2, hir'])
      (by simp (maxDischargeDepth := 8) [ht2, hir']) (by simp (maxDischargeDepth := 8) [ht2, hir'])
    have hh1 : t1.halted = false := by rw [ex1.halted]; simp [ht0, hwf, hht]
    have hc0 : t0.cost ≤ t.cost + 3 * Nat.size N + 8 := by
      simp (maxDischargeDepth := 8) [ht0, hwf, Ex.opCost, Ex.isR, Ex.cost, hik, hnk]
      have e1 := ratSize_nat_le k N hkN
      have e2 := ratSize_nat_le N N le_rfl
      have e3 : ratSize ((N : ℚ) - k) ≤ Nat.size N + 2 := by
        rw [show ((N : ℚ) - k) = ((N - k : ℕ) : ℚ) by push_cast [hkN]; ring]
        exact ratSize_nat_le _ N (by omega)
      omega
    have hc2 : t2.cost ≤ t1.cost + Nat.size N + 10 := by
      simp (maxDischargeDepth := 8) [ht2, hir', Ex.opCost, Ex.isR, Ex.cost, hi1]
      have e1 := ratSize_nat_le k N hkN
      have : ratSize (1 : ℚ) = 3 := by simp [ratSize]
      omega
    clear_value t0 t2
    refine ⟨t2, .seq ex1 ex2, ⟨k + 1, hkN', ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hst (k + 1) t2 (jmp t2) hJ2 (fun x hx _ => jmp_regs t2 x hx) rfl rfl rfl rfl
    · rw [jmp_regs _ _ hir, hi2]
    · rw [jmp_regs _ _ hnr, hn2]
    · simp only [jmp_halted]; rw [ht2]; simp (maxDischargeDepth := 8) [hir', hh1]
    · simp only [jmp_cost']
      have : (k + 1) * (Bd + 4 * Nat.size N + 26) = k * (Bd + 4 * Nat.size N + 26) + (Bd + 4 * Nat.size N + 26) := by ring
      omega
    · simp only [V, jmp_regs _ _ hir, hi2, hik]
      rw [show ((k + 1 : ℕ) : ℚ) = ((k + 1 : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast,
        show ((k : ℕ) : ℚ) = ((k : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
      simp; omega
  obtain ⟨t, t', hloop, ⟨k, hkN, hJk, hik, hnk, hht, hct⟩, hle, rfl⟩ :=
    while_exec I V _ hwf _ hbody' s1 hI1 (by simp [hs1, hir', hh])
  have hkN' : k = N := by
    simp only [ev_sub, ev_r, hik, hnk, sub_nonpos] at hle
    have : N ≤ k := by exact_mod_cast hle
    omega
  subst hkN'
  refine ⟨_, .seq e1 hloop, ?_, ?_, ?_, ?_⟩
  · exact hst k t _ hJk (fun x hx _ => by simp (maxDischargeDepth := 8) [hwf, show x < TB by unfold TB; omega])
      (by simp [hwf]) (by simp [hwf]) (by simp [hwf]) (by simp [hwf])
  · simp (maxDischargeDepth := 8) [hwf, hir', hik]
  · simp (maxDischargeDepth := 8) [hwf, hnr', hnk]
  · simp (maxDischargeDepth := 8) [hwf, Ex.opCost, Ex.isR, Ex.cost, hik, hnk]
    have e2 := ratSize_nat_le k k le_rfl
    have : ratSize (0 : ℚ) = 2 := by simp [ratSize]
    omega

end RamKit

end

-- ===== Solutions.Work.RamBase =====
section
/-!
# Uniform cost bounds for expressions

`Ex.SzLe e s W`: every subexpression of `e` (and every loaded memory value) has `ratSize ≤ W`
in state `s`. Then `e.cost s ≤ e.nodes * (2 * W + 6)`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- All subexpression values have size at most `W`. -/
def Ex.SzLe : Ex → State → ℕ → Prop
  | .r k, s, W => ratSize (s.regs k) ≤ W
  | .c q, _, W => ratSize q ≤ W
  | .add a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .sub a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .mul a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .div a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .fl a, s, W => a.SzLe s W ∧ ratSize (a.ev s) ≤ W
  | .gcd a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .ld a, s, W => a.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (s.mem ⌊a.ev s⌋) ≤ W

@[simp] theorem SzLe_r (k : ℕ) (s : State) (W : ℕ) : (Ex.r k).SzLe s W ↔ ratSize (s.regs k) ≤ W :=
  Iff.rfl
@[simp] theorem SzLe_c (q : ℚ) (s : State) (W : ℕ) : (Ex.c q).SzLe s W ↔ ratSize q ≤ W := Iff.rfl
@[simp] theorem SzLe_add (a b : Ex) (s : State) (W : ℕ) : (Ex.add a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_sub (a b : Ex) (s : State) (W : ℕ) : (Ex.sub a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_mul (a b : Ex) (s : State) (W : ℕ) : (Ex.mul a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_div (a b : Ex) (s : State) (W : ℕ) : (Ex.div a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_fl (a : Ex) (s : State) (W : ℕ) : (Ex.fl a).SzLe s W ↔
    a.SzLe s W ∧ ratSize (a.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_gcd (a b : Ex) (s : State) (W : ℕ) : (Ex.gcd a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_ld (a : Ex) (s : State) (W : ℕ) : (Ex.ld a).SzLe s W ↔
    a.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (s.mem ⌊a.ev s⌋) ≤ W := Iff.rfl

theorem Ex.opCost_le (e : Ex) (s : State) (c : ℕ) : e.opCost s c ≤ c := by
  unfold Ex.opCost; split_ifs <;> omega

theorem Ex.cost_le (e : Ex) (s : State) (W : ℕ) (h : e.SzLe s W) :
    e.cost s ≤ e.nodes * (2 * W + 6) := by
  induction e with
  | r k => simp only [Ex.SzLe] at h; simp only [Ex.cost, Ex.nodes]; omega
  | c q => simp only [Ex.SzLe] at h; simp only [Ex.cost, Ex.nodes]; omega
  | add a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | sub a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | mul a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | div a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | fl a iha =>
    obtain ⟨ha, h1⟩ := h
    have := iha ha; have := Ex.opCost_le a s (a.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | gcd a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | ld a iha =>
    obtain ⟨ha, h1, h2⟩ := h
    have := iha ha; have := Ex.opCost_le a s (a.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith

/-- Cost of a condition test: `e.opCost + 1 + ratSize (e.ev s)`. -/
theorem Ex.condCost_le (e : Ex) (s : State) (W : ℕ) (h : e.SzLe s W)
    (hv : ratSize (e.ev s) ≤ W) :
    e.opCost s (e.cost s) + 1 + ratSize (e.ev s) ≤ e.nodes * (2 * W + 6) + W + 1 := by
  have := Ex.cost_le e s W h; have := Ex.opCost_le e s (e.cost s); omega

end RamKit

end

-- ===== Solutions.Work.RamRR =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem sign_val (z : ℤ) : (1 - 2 * bitVal (decide (z < 0))) * ((z.natAbs : ℕ) : ℚ) = z := by
  unfold bitVal
  by_cases h : z < 0
  · simp only [h, decide_true, if_true]
    have : ((z.natAbs : ℕ) : ℚ) = -z := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    rw [this]; ring
  · simp only [h, decide_false]
    have : ((z.natAbs : ℕ) : ℚ) = z := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by push_neg at h; exact_mod_cast h)]
    simp [this]

theorem bitVal_size (b : Bool) : ratSize (bitVal b) ≤ 3 := by
  cases b <;> simp [bitVal, ratSize]

theorem aux_rr (a d : ℕ) (W : ℕ) (hW : W = a + d + 5) :
    1 + 60 * (a + 1) ^ 2 + (6 + (a + 2)) + 60 * (d + 1) ^ 2 + 13 * (2 * W + 6) ≤
      200 * (a + d + 2) ^ 2 := by
  subst hW; nlinarith

theorem size_two : Nat.size 2 = 2 := by
  have := Nat.size_pow (n := 1); simpa using this

theorem RR_spec (inp : List Bool) (ω : ℕ → Bool) (q : ℚ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encRat q ++ rest) (hh : s.halted = false) :
    ∃ s', Exec inp ω RR s s' ∧ s'.regs 6 = q ∧ s'.inPos = s.inPos + (encRat q).length ∧
      (∀ r < 1000, 7 ≤ r → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 200 * (ratSize q + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set sg := decide (q.num < 0) with hsg
  have hin' : inp.drop s.inPos = sg :: (encNat q.num.natAbs ++ (encNat q.den ++ rest)) := by
    rw [hin]; simp [encRat, encInt, sg]
  set s1 := eff inp ω (.inBit 4) s with hs1
  have e1 : Exec inp ω (sIn 4) s s1 := exec_in 4 s
  have h1in : inp.drop s1.inPos = encNat q.num.natAbs ++ (encNat q.den ++ rest) := by
    simp only [hs1, inBit_inPos]; exact drop_succ_of_drop hin'
  have h1r4 : s1.regs 4 = bitVal sg := by
    simp [hs1, inVal, getElem?_of_drop hin']
  have h1h : s1.halted = false := by simp [hs1, hh]
  obtain ⟨s2, e2, h2v, h2p, h2f, h2m, h2o, h2c, h2h, h2cost⟩ :=
    RN_spec inp ω q.num.natAbs _ s1 h1in h1h
  set s3 := setS inp ω 5 (.r 0) s2 with hs3
  have e3 : Exec inp ω (sSet 5 (.r 0)) s2 s3 := exec_set 5 _ s2 (by simp [TB]) (by simp [TB])
  have h3in : inp.drop s3.inPos = encNat q.den ++ rest := by
    simp (maxDischargeDepth := 8) [hs3, h2p, hTB]
    rw [← List.drop_drop, h1in, List.drop_left]
  have h3h : s3.halted = false := by simp (maxDischargeDepth := 8) [hs3, h2h, hTB, h1h]
  obtain ⟨s4, e4, h4v, h4p, h4f, h4m, h4o, h4c, h4h, h4cost⟩ :=
    RN_spec inp ω q.den _ s3 h3in h3h
  let E : Ex := .div (.mul (.sub (.c 1) (.mul (.c 2) (.r 4))) (.r 5)) (.r 0)
  have hEwf : E.wf TB := by simp (maxDischargeDepth := 8) [E, hTB]
  set s5 := setS inp ω 6 E s4 with hs5
  have e5 : Exec inp ω (sSet 6 E) s4 s5 := exec_set 6 _ s4 hEwf (by simp [TB])
  -- register values in s4
  have r4 : s4.regs 4 = bitVal sg := by
    rw [h4f 4 (by norm_num) le_rfl]
    simp (maxDischargeDepth := 8) [hs3, hTB]
    rw [h2f 4 (by norm_num) le_rfl, h1r4]
  have r5 : s4.regs 5 = (q.num.natAbs : ℚ) := by
    rw [h4f 5 (by norm_num) (by norm_num)]
    simp (maxDischargeDepth := 8) [hs3, hTB, h2v]
  have r0 : s4.regs 0 = (q.den : ℚ) := h4v
  have hval : E.ev s4 = q := by
    simp only [E, ev_div, ev_mul, ev_sub, ev_c, ev_r, r4, r5, r0]
    rw [sign_val q.num]; exact Rat.num_div_den q
  obtain ⟨_, v6, fr5, m5, p5, o5, c5, hl5, cost5⟩ := setS_spec inp ω 6 E s4 hEwf (hTB 6 (by norm_num))
  refine ⟨s5, .seq e1 (.seq e2 (.seq e3 (.seq e4 e5))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v6, hval]
  · rw [p5, h4p]
    simp (maxDischargeDepth := 8) [hs3, hTB, h2p, hs1, encRat, encInt]
    omega
  · intro r hr h7
    rw [fr5 r (hTB r hr) (by omega), h4f r hr (by omega)]
    simp (maxDischargeDepth := 8) [hs3, hTB, hr, show r ≠ 5 by omega]
    rw [h2f r hr (by omega)]
    simp [hs1, show r ≠ 4 by omega]
  · rw [m5, h4m]; simp (maxDischargeDepth := 8) [hs3, hTB, h2m, hs1]
  · rw [o5, h4o]; simp (maxDischargeDepth := 8) [hs3, hTB, h2o, hs1]
  · rw [c5, h4c]; simp (maxDischargeDepth := 8) [hs3, hTB, h2c, hs1]
  · rw [hl5, h4h, h3h]
  · -- cost
    set a := Nat.size q.num.natAbs with ha
    set d := Nat.size q.den with hd
    have hq : ratSize q = a + d + 1 := rfl
    set W := a + d + 5 with hW
    have hnum : ratSize ((q.num.natAbs : ℕ) : ℚ) = a + 2 := ratSize_nat _
    have hden : ratSize ((q.den : ℕ) : ℚ) = d + 2 := ratSize_nat _
    have hc5 : s5.cost = s4.cost + E.cost s4 := cost5
    have hsz : E.SzLe s4 W := by
      simp only [E, SzLe_div, SzLe_mul, SzLe_sub, SzLe_c, SzLe_r, ev_mul, ev_sub, ev_c, ev_r,
        r4, r5, r0, hnum, hden]
      have hb := bitVal_size sg
      have h1 : ratSize (1 : ℚ) = 3 := by simp [ratSize]
      have h2 : ratSize (2 : ℚ) = 4 := by
        have := ratSize_nat 2; rw [size_two] at this; exact_mod_cast this
      have h3 : ratSize (2 * bitVal sg) ≤ 4 := by
        cases sg
        · simp [bitVal, ratSize]
        · simp only [bitVal]; norm_num; omega
      have h4 : ratSize (1 - 2 * bitVal sg) ≤ 3 := by cases sg <;> simp [bitVal, ratSize] <;> norm_num <;> rfl
      have h5 : ratSize ((1 - 2 * bitVal sg) * ((q.num.natAbs : ℕ) : ℚ)) ≤ a + 2 := by
        rw [hsg, sign_val q.num, ratSize_int]
      omega
    have hEc := Ex.cost_le E s4 W hsz
    have hEn : E.nodes = 13 := rfl
    have h3c : s3.cost = s2.cost + (6 + ratSize (s2.regs 0)) := by
      simp (maxDischargeDepth := 8) [hs3, hTB, Ex.cost]
    have h1c : s1.cost = s.cost + 1 := by simp [hs1]
    rw [h2v, hnum] at h3c
    have := aux_rr a d W hW
    rw [hEn] at hEc
    rw [hq]
    have e : (a + d + 1 + 1) = a + d + 2 := by ring
    rw [e]
    omega

end RamKit

end

-- ===== Solutions.Work.RamArr =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem encRat_length_ge (q : ℚ) : ratSize q ≤ (encRat q).length := by
  simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length, ratSize]
  omega

theorem encRats_take_succ (L : List ℚ) (k : ℕ) (hk : k < L.length) :
    encRats (L.take (k + 1)) = encRats (L.take k) ++ encRat L[k] := by
  unfold encRats
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  simp

theorem encRats_split (L : List ℚ) (k : ℕ) (hk : k < L.length) :
    encRats L = encRats (L.take k) ++ (encRat L[k] ++ encRats (L.drop (k + 1))) := by
  unfold encRats
  conv_lhs => rw [← List.take_append_drop k L]
  rw [List.flatMap_append, List.drop_eq_getElem_cons hk, List.flatMap_cons]

theorem ratSize_le_encRats (L : List ℚ) (k : ℕ) (hk : k < L.length) :
    ratSize L[k] ≤ (encRats L).length := by
  rw [encRats_split L k hk]
  have := encRat_length_ge L[k]
  simp only [List.length_append]; omega

/-- Address `stride * r[ir] + off`. -/
def addrE (stride off ir : ℕ) : Ex := .add (.mul (.c stride) (.r ir)) (.c off)

theorem addrE_ev (stride off ir : ℕ) (s : State) (k : ℕ) (h : s.regs ir = k) :
    (addrE stride off ir).ev s = ((stride * k + off : ℕ) : ℚ) := by
  simp [addrE, h]

/-- Read `r[nr]` rationals into `M[stride * i + off]`; loop counter `ir`. -/
def rdRats (ir nr stride off : ℕ) : St :=
  sFor ir nr (.seq RR (sStore (addrE stride off ir) (.r 6)))

theorem floor_natCast_q (n : ℕ) : ⌊((n : ℕ) : ℚ)⌋ = (n : ℤ) := by
  exact_mod_cast Int.floor_natCast n

theorem aux_addr (stride N k off : ℕ) (hst : 0 < stride) (hk : k < N) :
    k ≤ stride * N + off ∧ stride * k ≤ stride * N + off ∧ stride ≤ stride * N + off := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem aux_addr2 (stride N k off : ℕ) (hk : k < N) :
    stride * k + off ≤ stride * N + off := by
  have := Nat.mul_le_mul_left stride hk.le; omega

theorem aux_rdrats (Lb A : ℕ) :
    200 * (Lb + 1) ^ 2 + (7 * (2 * (A + 2) + 6) + 1 + (A + 2) + Lb) ≤
      300 * (Lb + A + 3) ^ 2 := by nlinarith

theorem rdRats_spec (inp : List Bool) (ω : ℕ → Bool) (ir nr stride off : ℕ) (hir : ir < 1000)
    (hnr : nr < 1000) (hir7 : 7 ≤ ir) (hnr7 : 7 ≤ nr) (hne : ir ≠ nr) (hst : 0 < stride)
    (L : List ℚ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encRats L ++ rest) (hh : s.halted = false)
    (hN : s.regs nr = L.length) :
    ∃ s', Exec inp ω (rdRats ir nr stride off) s s' ∧
      (∀ i (hi : i < L.length), s'.mem ((stride * i + off : ℕ) : ℤ) = L[i]) ∧
      (∀ a : ℤ, (∀ i < L.length, a ≠ ((stride * i + off : ℕ) : ℤ)) → s'.mem a = s.mem a) ∧
      s'.inPos = s.inPos + (encRats L).length ∧
      (∀ r < 1000, 7 ≤ r → r ≠ ir → s'.regs r = s.regs r) ∧ s'.regs nr = L.length ∧
      s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + (L.length + 1) * (300 * ((encRats L).length +
        Nat.size (stride * L.length + off) + 3) ^ 2 + 4 * Nat.size L.length + 26) +
        3 * Nat.size L.length + 11 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set N := L.length with hNdef
  set Lb := (encRats L).length with hLb
  set A := Nat.size (stride * N + off) with hA
  let J : ℕ → State → Prop := fun k t =>
    t.inPos = s.inPos + (encRats (L.take k)).length ∧
    (∀ i (hi : i < N), i < k → t.mem ((stride * i + off : ℕ) : ℤ) = L[i]) ∧
    (∀ a : ℤ, (∀ i < k, a ≠ ((stride * i + off : ℕ) : ℤ)) → t.mem a = s.mem a) ∧
    (∀ r < 1000, 7 ≤ r → r ≠ ir → t.regs r = s.regs r) ∧ t.out = s.out ∧ t.coins = s.coins
  have hstJ : ∀ k, Stable ir (J k) := by
    intro k t t' hJ hr hm hp ho hc
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    refine ⟨hp ▸ j1, fun i hi hik => hm ▸ j2 i hi hik, fun a ha => hm ▸ j3 a ha,
      fun r hr1 hr7 hri => (hr r hr1 hri).trans (j4 r hr1 hr7 hri), ho ▸ j5, hc ▸ j6⟩
  have hbody : ∀ k < N, ∀ t, J k t → t.halted = false → t.regs ir = k → t.regs nr = N →
      ∃ t', Exec inp ω (.seq RR (sStore (addrE stride off ir) (.r 6))) t t' ∧ J (k + 1) t' ∧
        t'.regs ir = k ∧ t'.regs nr = N ∧
        t'.cost ≤ t.cost + 300 * (Lb + A + 3) ^ 2 := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6⟩ hht hik hnk
    have hin1 : inp.drop t.inPos = encRat L[k] ++ (encRats (L.drop (k + 1)) ++ rest) := by
      rw [j1, ← List.drop_drop, hin, encRats_split L k hk]
      simp only [List.append_assoc]
      rw [List.drop_left]
    obtain ⟨t1, e1, v1, p1, f1, m1, o1, c1, h1, cost1⟩ := RR_spec inp ω L[k] _ t hin1 hht
    have hawf : (addrE stride off ir).wf TB := by simp (maxDischargeDepth := 8) [addrE, hTB, hir]
    have hvwf : (Ex.r 6).wf TB := by simp [hTB]
    obtain ⟨_, sr2, sm2, sp2, so2, sc2, sh2, scost2⟩ := storeS_spec inp ω (addrE stride off ir)
      (.r 6) t1 hawf hvwf
    set t2 := storeS inp ω (addrE stride off ir) (.r 6) t1 with ht2
    have e2 := exec_store (inp := inp) (ω := ω) (addrE stride off ir) (.r 6) t1 hawf hvwf
    have i1 : t1.regs ir = k := by rw [f1 ir hir hir7, hik]
    have n1 : t1.regs nr = N := by rw [f1 nr hnr hnr7, hnk]
    have hav : (addrE stride off ir).ev t1 = ((stride * k + off : ℕ) : ℚ) := addrE_ev _ _ _ _ k i1
    have hmem2 : t2.mem = t1.mem.update ((stride * k + off : ℕ) : ℤ) L[k] := by
      rw [sm2, hav, floor_natCast_q]; simp [v1]
    have hinj : ∀ i, ((stride * i + off : ℕ) : ℤ) = ((stride * k + off : ℕ) : ℤ) → i = k := by
      intro i h
      have h' : stride * i + off = stride * k + off := by exact_mod_cast h
      have : stride * i = stride * k := by omega
      exact Nat.eq_of_mul_eq_mul_left hst this
    refine ⟨t2, .seq e1 e2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [sp2, p1, j1, encRats_take_succ L k hk, List.length_append]; ring
    · intro i hi hik1
      rw [hmem2, Finsupp.update_apply]
      split_ifs with heq
      · have := hinj i heq; subst this; rfl
      · rw [m1]; exact j2 i hi (by
          rcases Nat.lt_or_ge i k with h | h
          · exact h
          · exfalso; have : i = k := by omega
            subst this; exact heq rfl)
    · intro a ha
      rw [hmem2, Finsupp.update_apply, if_neg (ha k (by omega)), m1]
      exact j3 a (fun i hi => ha i (by omega))
    · intro r hr hr7 hri
      rw [sr2 r (hTB r hr), f1 r hr hr7]; exact j4 r hr hr7 hri
    · rw [so2, o1, j5]
    · rw [sc2, c1, j6]
    · rw [sr2 ir (hTB ir hir), i1]
    · rw [sr2 nr (hTB nr hnr), n1]
    · -- cost
      have hsz : (addrE stride off ir).SzLe t1 (A + 2) := by
        obtain ⟨hk', hsk, hst'⟩ := aux_addr stride N k off hst hk
        simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, i1]
        have e1 : ratSize ((stride : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ hst'
        have e2 : ratSize ((k : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ hk'
        have e3 : ratSize ((off : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ (by omega)
        have e4 : ratSize (((stride : ℕ) : ℚ) * ((k : ℕ) : ℚ)) ≤ A + 2 := by
          rw [← Nat.cast_mul]; exact ratSize_nat_le _ _ hsk
        exact ⟨⟨e1, e2, e1, e2⟩, e3, e4, e3⟩
      have hac := Ex.cost_le _ t1 _ hsz
      have hnodes : (addrE stride off ir).nodes = 7 := rfl
      have hop := Ex.opCost_le (addrE stride off ir) t1 ((addrE stride off ir).cost t1)
      have hav' : ratSize ((addrE stride off ir).ev t1) ≤ A + 2 := by
        rw [hav]; exact ratSize_nat_le _ _ (aux_addr2 stride N k off hk)
      have hvv : ratSize ((Ex.r 6).ev t1) ≤ Lb := by
        simp only [ev_r, v1]; exact ratSize_le_encRats L k hk
      have hrr : ratSize L[k] ≤ Lb := ratSize_le_encRats L k hk
      have hop6 : (Ex.r 6).opCost t1 ((Ex.r 6).cost t1) = 0 := rfl
      have := aux_rdrats Lb A
      have h1' : (ratSize L[k] + 1) ^ 2 ≤ (Lb + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hnodes] at hac
      rw [scost2]
      omega
  have hJ0 : J 0 s := ⟨by simp [encRats], fun i _ h => absurd h (by omega),
    fun a _ => rfl, fun r _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨s', ex, hJ, hiN, hnN, hcost⟩ := for_spec ir nr hir hnr hne N _ J _ hstJ hbody s hJ0 hh hN
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
  refine ⟨s', ex, fun i hi => j2 i hi hi, fun a ha => j3 a ha, ?_, j4, hnN, j5, j6, ?_, ?_⟩
  · rw [j1, List.take_length]
  · rw [ex.halted, hh]
  · have : N * (300 * (Lb + A + 3) ^ 2 + 4 * Nat.size N + 26) ≤
        (N + 1) * (300 * (Lb + A + 3) ^ 2 + 4 * Nat.size N + 26) := by nlinarith
    rw [← hNdef]
    omega

end RamKit

end

-- ===== Solutions.Work.RamOut =====
section
/-!
# Writing naturals and rationals; decoding outputs
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

section simps
variable (inp : List Bool) (ω : ℕ → Bool)

@[simp] theorem outS_regs (e : Ex) (s : State) (he : e.wf TB) (k : ℕ) (hk : k < TB) :
    (outS inp ω e s).regs k = s.regs k := (outS_spec inp ω e s he).2.1 k hk
@[simp] theorem outS_mem (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).mem = s.mem := (outS_spec inp ω e s he).2.2.1
@[simp] theorem outS_inPos (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).inPos = s.inPos := (outS_spec inp ω e s he).2.2.2.1
@[simp] theorem outS_out (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).out = s.out ++ [decide (e.ev s ≠ 0)] := (outS_spec inp ω e s he).2.2.2.2.1
@[simp] theorem outS_coins (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).coins = s.coins := (outS_spec inp ω e s he).2.2.2.2.2.1
@[simp] theorem outS_halted (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).halted = s.halted := (outS_spec inp ω e s he).2.2.2.2.2.2.1

theorem outS_cost_le (e : Ex) (s : State) (he : e.wf TB) (W : ℕ) (hW : e.SzLe s W) :
    (outS inp ω e s).cost ≤ s.cost + e.nodes * (2 * W + 6) + 1 := by
  rw [(outS_spec inp ω e s he).2.2.2.2.2.2.2]
  have := Ex.cost_le e s W hW; have := Ex.opCost_le e s (e.cost s); omega

theorem setS_cost_le (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) (W : ℕ)
    (hW : e.SzLe s W) : (setS inp ω d e s).cost ≤ s.cost + e.nodes * (2 * W + 6) := by
  rw [setS_cost inp ω d e s he hd]; have := Ex.cost_le e s W hW; omega

theorem condS_cost_le (e : Ex) (s : State) (he : e.wf TB) (W : ℕ) (hW : e.SzLe s W)
    (hv : ratSize (e.ev s) ≤ W) :
    (condS inp ω e s).cost ≤ s.cost + e.nodes * (2 * W + 6) + W + 1 := by
  rw [condS_cost inp ω e s he]; have := Ex.condCost_le e s W hW hv; omega

end simps

theorem exec_if_le {inp : List Bool} {ω : ℕ → Bool} (e : Ex) (he : e.wf TB) (a b : St)
    (s s' : State) (hle : e.ev s ≤ 0) (ha : Exec inp ω a (condS inp ω e s) s') :
    Exec inp ω (sIf e a b) s s' := by
  obtain ⟨pa, va, _, _⟩ := condS_spec inp ω e s he
  exact .ifle_le pa (by rw [va]; exact hle) ha

theorem exec_if_gt {inp : List Bool} {ω : ℕ → Bool} (e : Ex) (he : e.wf TB) (a b : St)
    (s s' : State) (hgt : 0 < e.ev s) (hb : Exec inp ω b (condS inp ω e s) s') :
    Exec inp ω (sIf e a b) s (jmp s') := by
  obtain ⟨pa, va, _, _⟩ := condS_spec inp ω e s he
  exact .ifle_gt pa (by rw [va]; exact hgt) hb

theorem ratSize_zero' : ratSize (0 : ℚ) = 2 := by simp [ratSize]
theorem ratSize_one' : ratSize (1 : ℚ) = 3 := by simp [ratSize]
theorem ratSize_two' : ratSize (2 : ℚ) = 4 := by
  have : ((2 : ℚ)) = ((2 : ℕ) : ℚ) := by norm_num
  rw [this, ratSize_natCast]; decide

/-! ## Writing a natural number -/

/-- Output `encNat k` for the natural `k` in register `v` (scratch `w`; `v` is clobbered). -/
def wrNat (v w : ℕ) : St :=
  .seq (sWhile (.r v) (.seq (sOut (.c 1)) (.seq (sSet w (.fl (.div (.r v) (.c 2))))
    (.seq (sOut (.sub (.r v) (.mul (.c 2) (.r w)))) (sSet v (.r w)))))) (sOut (.c 0))

theorem floor_half_nat (r : ℕ) : ⌊((r : ℚ) / 2)⌋ = ((r / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  have h2 : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h3 : ((r / 2 : ℕ) : ℚ) * 2 ≤ r := by exact_mod_cast (by omega : r / 2 * 2 ≤ r)
  have h4 : (r : ℚ) < ((r / 2 : ℕ) : ℚ) * 2 + 2 := by
    exact_mod_cast (by omega : r < r / 2 * 2 + 2)
  constructor <;> linarith

theorem ratSize_nat_le' (r k : ℕ) (h : r ≤ k) : ratSize (r : ℚ) ≤ Nat.size k + 2 := by
  rw [ratSize_natCast]; have := size_mono h; omega

theorem wrNat_aux (n : ℕ) : n * (32 * n + 300) + 5 * n + 44 ≤ 400 * (n + 1) ^ 2 := by nlinarith

theorem wrNat_spec (inp : List Bool) (ω : ℕ → Bool) (v w : ℕ) (hv : v < 1000) (hw : w < 1000)
    (hvw : v ≠ w) (k : ℕ) (s : State) (hk : s.regs v = (k : ℚ)) (hh : s.halted = false) :
    ∃ s', Exec inp ω (wrNat v w) s s' ∧ s'.out = s.out ++ encNat k ∧
      (∀ r < 1000, r ≠ v → r ≠ w → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 400 * (Nat.size k + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hv' := hTB v hv
  have hw' := hTB w hw
  set W := Nat.size k + 6 with hW
  set B := 32 * Nat.size k + 300 with hB
  let I : State → Prop := fun t => ∃ r : ℕ, t.regs v = r ∧ r ≤ k ∧
    s.out ++ encNat k = t.out ++ encNat r ∧
    (∀ x < 1000, x ≠ v → x ≠ w → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.inPos = s.inPos ∧ t.coins = s.coins ∧ t.halted = false ∧
    t.cost + Nat.size r * B ≤ s.cost + Nat.size k * B
  have hI0 : I s := ⟨k, hk, le_rfl, rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, hh, le_rfl⟩
  have hbody : ∀ t, I t → t.halted = false → 0 < (Ex.r v).ev t →
      ∃ t', Exec inp ω (.seq (sOut (.c 1)) (.seq (sSet w (.fl (.div (.r v) (.c 2))))
        (.seq (sOut (.sub (.r v) (.mul (.c 2) (.r w)))) (sSet v (.r w)))))
        (condS inp ω (.r v) t) t' ∧ I (jmp t') ∧
        (fun t => (⌊t.regs v⌋).toNat) (jmp t') < (fun t => (⌊t.regs v⌋).toNat) t := by
    intro t ⟨r, hrv, hrk, hout, hfr, hmem, hpos, hcoins, hhalt, hcost⟩ _ hgt
    have hr : 0 < r := by
      simp only [ev_r, hrv] at hgt; exact_mod_cast hgt
    set t0 := condS inp ω (.r v) t with ht0
    set t1 := outS inp ω (.c 1) t0 with ht1
    set t2 := setS inp ω w (.fl (.div (.r v) (.c 2))) t1 with ht2
    set t3 := outS inp ω (.sub (.r v) (.mul (.c 2) (.r w))) t2 with ht3
    set t4 := setS inp ω v (.r w) t3 with ht4
    have hex : Exec inp ω (.seq (sOut (.c 1)) (.seq (sSet w (.fl (.div (.r v) (.c 2))))
        (.seq (sOut (.sub (.r v) (.mul (.c 2) (.r w)))) (sSet v (.r w))))) t0 t4 :=
      Exec.seq (exec_out _ t0 (by simp)) (Exec.seq (exec_set w _ t1
        (by simp (maxDischargeDepth := 8) [hv']) hw')
        (Exec.seq (exec_out _ t2 (by simp (maxDischargeDepth := 8) [hv', hw']))
          (exec_set v _ t3 (by simp (maxDischargeDepth := 8) [hw']) hv')))
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => by
      simp (maxDischargeDepth := 8) [ht0, hv', hx]
    have e1 : ∀ x < TB, t1.regs x = t.regs x := fun x hx => by
      rw [ht1, outS_regs _ _ _ _ (by simp) x hx, e0 x hx]
    have v1 : t1.regs v = r := by rw [e1 v hv', hrv]
    have hfl : ⌊(r : ℚ) / 2⌋ = ((r / 2 : ℕ) : ℤ) := floor_half_nat r
    have w2 : t2.regs w = ((r / 2 : ℕ) : ℚ) := by
      rw [ht2, setS_regs_self inp ω w _ t1 (by simp (maxDischargeDepth := 8) [hv']) hw', ev_fl,
        ev_div, ev_r, ev_c, v1, hfl]
      exact Int.cast_natCast _
    have e2 : ∀ x < TB, x ≠ w → t2.regs x = t1.regs x := fun x hx hxw => by
      simp (maxDischargeDepth := 8) [ht2, hv', hw', hx, hxw]
    have v2 : t2.regs v = r := by rw [e2 v hv' hvw, v1]
    have hbit : (r : ℚ) - 2 * ((r / 2 : ℕ) : ℚ) = ((r % 2 : ℕ) : ℚ) := by
      have := Nat.div_add_mod r 2
      have : (r : ℚ) = 2 * ((r / 2 : ℕ) : ℚ) + ((r % 2 : ℕ) : ℚ) := by exact_mod_cast this.symm
      linarith
    have e3 : ∀ x < TB, t3.regs x = t2.regs x := fun x hx => by
      rw [ht3, outS_regs _ _ _ _ (by simp (maxDischargeDepth := 8) [hv', hw']) x hx]
    have v4 : t4.regs v = ((r / 2 : ℕ) : ℚ) := by
      simp (maxDischargeDepth := 8) [ht4, hv', hw', e3 w hw', w2]
    have e4 : ∀ x < TB, x ≠ v → t4.regs x = t3.regs x := fun x hx hxv => by
      simp (maxDischargeDepth := 8) [ht4, hv', hw', hx, hxv]
    have o3 : t3.out = t2.out ++ [decide (((r % 2 : ℕ) : ℚ) ≠ 0)] := by
      rw [ht3, outS_out _ _ _ _ (by simp (maxDischargeDepth := 8) [hv', hw'])]
      simp only [ev_sub, ev_mul, ev_r, ev_c, v2, w2, hbit]
    have o2 : t2.out = t.out ++ [true] := by
      simp (maxDischargeDepth := 8) [ht2, ht1, ht0, hv', hw']
    have out4 : t4.out = t.out ++ [true, decide (r % 2 = 1)] := by
      rw [ht4, setS_out _ _ _ _ _ (by simp (maxDischargeDepth := 8) [hw']) hv', o3, o2]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
    have misc4 : t4.mem = t.mem ∧ t4.inPos = t.inPos ∧ t4.coins = t.coins ∧
        t4.halted = t.halted := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hw']
    -- costs
    have hsr := size_div_two r hr
    have hrk' : Nat.size r ≤ Nat.size k := size_mono hrk
    have sz_r : ratSize (r : ℚ) ≤ W := by have := ratSize_nat_le' r k hrk; omega
    have sz_r2 : ratSize ((r / 2 : ℕ) : ℚ) ≤ W := by
      have := ratSize_nat_le' (r / 2) k (by omega); omega
    have c0 : t0.cost ≤ t.cost + 1 * (2 * W + 6) + W + 1 := by
      have := condS_cost_le inp ω (.r v) t (by simp (maxDischargeDepth := 8) [hv']) W
        (by simp [hrv, sz_r]) (by simp [hrv, sz_r])
      simpa [Ex.nodes] using this
    have c1 : t1.cost ≤ t0.cost + 1 * (2 * W + 6) + 1 := by
      have := outS_cost_le inp ω (.c 1) t0 (by simp) W (by simp [ratSize_one']; omega)
      simpa [Ex.nodes] using this
    have c2 : t2.cost ≤ t1.cost + 5 * (2 * W + 6) := by
      have hdiv : ratSize ((r : ℚ) / 2) ≤ W := by
        have := ratSize_div_le (r : ℚ) 2
        rw [ratSize_two', ratSize_natCast] at this; omega
      have := setS_cost_le inp ω w (.fl (.div (.r v) (.c 2))) t1
        (by simp (maxDischargeDepth := 8) [hv']) hw' W
        (by simp [v1, sz_r, ratSize_two', hdiv]; omega)
      simpa [Ex.nodes] using this
    have c3 : t3.cost ≤ t2.cost + 7 * (2 * W + 6) + 1 := by
      have hmul : ratSize (2 * ((r / 2 : ℕ) : ℚ)) ≤ W := by
        have : 2 * ((r / 2 : ℕ) : ℚ) = ((2 * (r / 2) : ℕ) : ℚ) := by push_cast; ring
        rw [this]; have := ratSize_nat_le' (2 * (r / 2)) k (by omega); omega
      have := outS_cost_le inp ω (.sub (.r v) (.mul (.c 2) (.r w))) t2
        (by simp (maxDischargeDepth := 8) [hv', hw']) W
        (by simp [v2, w2, sz_r, sz_r2, ratSize_two', hmul]; omega)
      simpa [Ex.nodes] using this
    have c4 : t4.cost ≤ t3.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω v (.r w) t3 (by simp (maxDischargeDepth := 8) [hw']) hv' W
        (by simp [e3 w hw', w2, sz_r2])
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2 t3 t4
    refine ⟨t4, hex, ⟨r / 2, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ hv, v4]
    · rw [hout, encNat_pos hr, jmp_out, out4]; simp
    · intro x hx hxv hxw
      rw [jmp_regs _ _ hx, e4 x (hTB x hx) hxv, e3 x (hTB x hx), e2 x (hTB x hx) hxw,
        e1 x (hTB x hx)]
      exact hfr x hx hxv hxw
    · rw [jmp_mem, misc4.1, hmem]
    · rw [jmp_inPos, misc4.2.1, hpos]
    · rw [jmp_coins, misc4.2.2.1, hcoins]
    · rw [jmp_halted, misc4.2.2.2, hhalt]
    · rw [jmp_cost']
      rw [hsr] at hcost
      have : (Nat.size (r / 2) + 1) * B = Nat.size (r / 2) * B + B := by ring
      omega
    · simp only [jmp_regs _ _ hv, v4, hrv]
      have h1 : ⌊((r / 2 : ℕ) : ℚ)⌋ = ((r / 2 : ℕ) : ℤ) := Int.floor_natCast _
      have h2 : ⌊((r : ℕ) : ℚ)⌋ = ((r : ℕ) : ℤ) := Int.floor_natCast _
      rw [h1, h2]; simp; omega
  obtain ⟨s0, s1, hloop, ⟨r, hrv, hrk, hout, hfr, hmem, hpos, hcoins, hhalt, hcost⟩, hle, rfl⟩ :=
    while_exec I (fun t => (⌊t.regs v⌋).toNat) (.r v) (by simp (maxDischargeDepth := 8) [hv'])
      _ hbody s hI0 hh
  have hr0 : r = 0 := by
    simp only [ev_r, hrv] at hle; exact_mod_cast (le_antisymm hle (by positivity))
  subst hr0
  set u := condS inp ω (.r v) s0 with hu
  have hwf : (Ex.r v).wf TB := by simp (maxDischargeDepth := 8) [hv']
  have cu : u.cost ≤ s0.cost + 1 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω (.r v) s0 hwf W (by simp [hrv, ratSize_zero']; omega)
      (by simp [hrv, ratSize_zero']; omega)
    simpa [Ex.nodes] using this
  have cf : (outS inp ω (.c 0) u).cost ≤ u.cost + 1 * (2 * W + 6) + 1 := by
    have := outS_cost_le inp ω (.c 0) u (by simp) W (by simp [ratSize_zero']; omega)
    simpa [Ex.nodes] using this
  refine ⟨outS inp ω (.c 0) u, .seq hloop (exec_out _ u (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outS_out _ _ _ _ (by simp), hu, condS_out _ _ _ _ hwf, hout, encNat_zero]; simp
  · intro x hx hxv hxw
    rw [outS_regs _ _ _ _ (by simp) x (hTB x hx), hu, condS_regs _ _ _ _ hwf x (hTB x hx)]
    exact hfr x hx hxv hxw
  · rw [outS_mem _ _ _ _ (by simp), hu, condS_mem _ _ _ _ hwf, hmem]
  · rw [outS_inPos _ _ _ _ (by simp), hu, condS_inPos _ _ _ _ hwf, hpos]
  · rw [outS_coins _ _ _ _ (by simp), hu, condS_coins _ _ _ _ hwf, hcoins]
  · rw [outS_halted _ _ _ _ (by simp), hu, condS_halted _ _ _ _ hwf, hhalt]
  · clear_value u
    simp only [Nat.size_zero, zero_mul, add_zero] at hcost
    have := wrNat_aux (Nat.size k)
    rw [hW] at cu cf
    rw [hB] at hcost
    linarith

/-! ## Euclid's algorithm on rationals -/

theorem floor_natdiv (X Y : ℕ) : ⌊((X : ℚ) / Y)⌋ = ((X / Y : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos Y with h0 | hY
  · subst h0; simp
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  have hYq : (0 : ℚ) < Y := by exact_mod_cast hY
  have h3 : ((X / Y : ℕ) : ℚ) * Y ≤ X := by exact_mod_cast Nat.div_mul_le_self X Y
  have h4 : (X : ℚ) < (((X / Y : ℕ) : ℚ) + 1) * Y := by
    have := Nat.lt_div_mul_add (a := X) hY
    exact_mod_cast (by nlinarith [Nat.div_add_mod X Y, Nat.mod_lt X hY] : X < (X / Y + 1) * Y)
  constructor
  · rw [le_div_iff₀ hYq]; exact h3
  · rw [div_lt_iff₀ hYq]; exact h4

theorem ratSize_natdiv (N D : ℕ) : ratSize ((N : ℚ) / D) ≤ Nat.size N + Nat.size D + 4 := by
  have := ratSize_div_le (N : ℚ) D; rw [ratSize_natCast, ratSize_natCast] at this; omega

theorem size_two_mul (a : ℕ) (ha : 0 < a) : Nat.size (2 * a) = Nat.size a + 1 := by
  have := size_div_two (2 * a) (by omega)
  rw [show 2 * a / 2 = a by omega] at this; exact this

theorem size_lt_of_two_mul_le (a b : ℕ) (h : 2 * a ≤ b) (hb : 0 < b) :
    Nat.size a + 1 ≤ Nat.size b := by
  rcases Nat.eq_zero_or_pos a with h0 | ha
  · subst h0; simp; exact Nat.size_pos.mpr hb
  · rw [← size_two_mul a ha]; exact size_mono h

theorem euclid_halve (X Y : ℕ) (hYX : Y < X) (hY : 0 < Y) : 2 * (Y * (X % Y)) ≤ X * Y := by
  have h1 : X % Y < Y := Nat.mod_lt X hY
  have h2 : X % Y ≤ X - Y := by
    rw [Nat.mod_eq_sub_mod hYX.le]; exact Nat.mod_le _ _
  have : 2 * (X % Y) ≤ X := by omega
  nlinarith

theorem gcd_step (X Y : ℕ) : Nat.gcd Y (X % Y) = Nat.gcd X Y := by
  rw [Nat.gcd_comm Y, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Euclid's loop body: `t := x − ⌊x/y⌋ y; x := y; y := t`. -/
def euBody (x y t : ℕ) : St :=
  .seq (sSet t (.sub (.r x) (.mul (.fl (.div (.r x) (.r y))) (.r y))))
    (.seq (sSet x (.r y)) (sSet y (.r t)))

theorem size_max_le (A D : ℕ) : Nat.size (max A D) ≤ Nat.size A + Nat.size D := by
  rcases le_total A D with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem euclid_spec (inp : List Bool) (ω : ℕ → Bool) (x y t : ℕ) (hx : x < 1000) (hy : y < 1000)
    (ht : t < 1000) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (A D : ℕ) (hD : 0 < D)
    (hcop : Nat.gcd A D = 1) (s : State) (hxv : s.regs x = (A : ℚ) / D)
    (hyv : s.regs y = (D : ℚ) / D) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sWhile (.r y) (euBody x y t)) s s' ∧ s'.regs x = 1 / (D : ℚ) ∧
      (∀ r < 1000, r ≠ x → r ≠ y → r ≠ t → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + (2 + Nat.size A + Nat.size D) * (60 * (Nat.size A + Nat.size D) + 300) := by
  have hTB : ∀ z < 1000, z < TB := fun z hz => by unfold TB; omega
  have hx' := hTB x hx
  have hy' := hTB y hy
  have ht' := hTB t ht
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  set M := max A D with hM
  set S := Nat.size A + Nat.size D with hS
  have hSM : Nat.size M ≤ S := size_max_le A D
  set W := 2 * S + 6 with hW
  set B := 60 * S + 300 with hB
  have hND : ∀ N ≤ M, ratSize ((N : ℚ) / D) ≤ W := by
    intro N hN
    have := ratSize_natdiv N D; have := size_mono hN
    have : Nat.size D ≤ S := by omega
    omega
  have hNN : ∀ N ≤ M, ∀ N' ≤ M, ratSize ((N : ℚ) / N') ≤ W := by
    intro N hN N' hN'
    have := ratSize_natdiv N N'; have := size_mono hN; have := size_mono hN'
    omega
  have hNat : ∀ N ≤ M, ratSize (N : ℚ) ≤ W := by
    intro N hN; rw [ratSize_natCast]; have := size_mono hN; omega
  have hΦ0 : Nat.size (A * D) ≤ S := size_mul_le' A D
  let I : State → Prop := fun u => ∃ X Y i : ℕ, u.regs x = (X : ℚ) / D ∧ u.regs y = (Y : ℚ) / D ∧
    Nat.gcd X Y = 1 ∧ X ≤ M ∧ Y ≤ M ∧
    ((i = 0 ∧ X * Y ≤ A * D) ∨ (0 < i ∧ Y < X ∧ i + Nat.size (X * Y) ≤ 1 + Nat.size (A * D))) ∧
    (∀ r < 1000, r ≠ x → r ≠ y → r ≠ t → u.regs r = s.regs r) ∧ u.mem = s.mem ∧
    u.inPos = s.inPos ∧ u.out = s.out ∧ u.coins = s.coins ∧ u.halted = false ∧
    u.cost ≤ s.cost + i * B
  have hI0 : I s := ⟨A, D, 0, hxv, hyv, hcop, le_max_left _ _, le_max_right _ _, Or.inl ⟨rfl, le_rfl⟩,
    fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, hh, by simp⟩
  have hwfc : (Ex.r y).wf TB := by simp (maxDischargeDepth := 8) [hy']
  have hbody : ∀ u, I u → u.halted = false → 0 < (Ex.r y).ev u →
      ∃ u', Exec inp ω (euBody x y t) (condS inp ω (.r y) u) u' ∧ I (jmp u') ∧
        (fun u => (⌊u.regs y * D⌋).toNat) (jmp u') < (fun u => (⌊u.regs y * D⌋).toNat) u := by
    intro u ⟨X, Y, i, hXv, hYv, hg, hXM, hYM, hcase, hfr, hmem, hpos, hout, hcoins, hhalt, hcost⟩
      _ hgt
    have hY : 0 < Y := by
      simp only [ev_r, hYv] at hgt
      have : (0 : ℚ) < Y := by
        by_contra hc; push_neg at hc
        have : (Y : ℚ) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
        linarith
      exact_mod_cast this
    have hYq : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
    set t0 := condS inp ω (.r y) u with ht0
    set t1 := setS inp ω t (.sub (.r x) (.mul (.fl (.div (.r x) (.r y))) (.r y))) t0 with ht1
    set t2 := setS inp ω x (.r y) t1 with ht2
    set t3 := setS inp ω y (.r t) t2 with ht3
    have wf1 : (Ex.sub (.r x) (.mul (.fl (.div (.r x) (.r y))) (.r y))).wf TB := by
      simp (maxDischargeDepth := 8) [hx', hy']
    have hex : Exec inp ω (euBody x y t) t0 t3 :=
      Exec.seq (exec_set t _ t0 wf1 ht') (Exec.seq (exec_set x _ t1
        (by simp (maxDischargeDepth := 8) [hy']) hx')
        (exec_set y _ t2 (by simp (maxDischargeDepth := 8) [ht']) hy'))
    have e0 : ∀ z < TB, t0.regs z = u.regs z := fun z hz => by
      rw [ht0, condS_regs _ _ _ _ hwfc z hz]
    have hX0 : t0.regs x = (X : ℚ) / D := by rw [e0 x hx', hXv]
    have hY0 : t0.regs y = (Y : ℚ) / D := by rw [e0 y hy', hYv]
    have hq : (X : ℚ) / D / ((Y : ℚ) / D) = (X : ℚ) / Y := by field_simp
    have hprod : ((X / Y : ℕ) : ℚ) * ((Y : ℚ) / D) = (((X / Y) * Y : ℕ) : ℚ) / D := by
      push_cast; ring
    have v1 : t1.regs t = ((X % Y : ℕ) : ℚ) / D := by
      rw [ht1, setS_regs_self inp ω t _ t0 wf1 ht', ev_sub, ev_mul, ev_fl, ev_div, ev_r, ev_r,
        hX0, hY0, hq, floor_natdiv, Int.cast_natCast, hprod]
      have h := Nat.div_add_mod X Y
      have : (X : ℚ) = ((X / Y * Y : ℕ) : ℚ) + ((X % Y : ℕ) : ℚ) := by
        push_cast; rw [mul_comm]; exact_mod_cast h.symm
      rw [this]; field_simp; ring
    have e1 : ∀ z < TB, z ≠ t → t1.regs z = t0.regs z := fun z hz hzt => by
      rw [ht1, setS_regs_ne inp ω t _ t0 wf1 ht' z hz hzt]
    have v2 : t2.regs x = (Y : ℚ) / D := by
      simp (maxDischargeDepth := 8) [ht2, hx', hy']
      rw [e1 y hy' hyt, hY0]
    have e2 : ∀ z < TB, z ≠ x → t2.regs z = t1.regs z := fun z hz hzx => by
      simp (maxDischargeDepth := 8) [ht2, hx', hy', hz, hzx]
    have v3y : t3.regs y = ((X % Y : ℕ) : ℚ) / D := by
      simp (maxDischargeDepth := 8) [ht3, hy', ht']
      rw [e2 t ht' (Ne.symm hxt), v1]
    have e3 : ∀ z < TB, z ≠ y → t3.regs z = t2.regs z := fun z hz hzy => by
      simp (maxDischargeDepth := 8) [ht3, ht', hy', hz, hzy]
    have v3x : t3.regs x = (Y : ℚ) / D := by rw [e3 x hx' hxy, v2]
    have misc : t3.mem = u.mem ∧ t3.inPos = u.inPos ∧ t3.out = u.out ∧ t3.coins = u.coins ∧
        t3.halted = u.halted := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht3, ht2, ht1, ht0, hx', hy', ht', wf1]
    -- costs
    have hmodM : X % Y ≤ M := le_trans (Nat.mod_le _ _) hXM
    have c0 : t0.cost ≤ u.cost + 1 * (2 * W + 6) + W + 1 := by
      have := condS_cost_le inp ω (.r y) u hwfc W (by simp [hYv, hND Y hYM])
        (by simp [hYv, hND Y hYM])
      simpa [Ex.nodes] using this
    have c1 : t1.cost ≤ t0.cost + 11 * (2 * W + 6) := by
      have hdq : X / Y * Y ≤ M := le_trans (Nat.div_mul_le_self X Y) hXM
      have hdv : X / Y ≤ M := le_trans (Nat.div_le_self X Y) hXM
      have := setS_cost_le inp ω t _ t0 wf1 ht' W (by
        simp only [SzLe_sub, SzLe_mul, SzLe_fl, SzLe_div, SzLe_r, ev_r, ev_div, ev_fl, ev_mul,
          hX0, hY0, hq, floor_natdiv, Int.cast_natCast, hprod]
        exact ⟨hND X hXM, ⟨⟨⟨hND X hXM, hND Y hYM, hND X hXM, hND Y hYM⟩, hNN X hXM Y hYM⟩,
          hND Y hYM, hNat _ hdv, hND Y hYM⟩, hND X hXM, hND _ hdq⟩)
      simpa [Ex.nodes] using this
    have c2 : t2.cost ≤ t1.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω x (.r y) t1 (by simp (maxDischargeDepth := 8) [hy']) hx' W
        (by simp only [SzLe_r]; rw [e1 y hy' hyt, hY0]; exact hND Y hYM)
      simpa [Ex.nodes] using this
    have c3 : t3.cost ≤ t2.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω y (.r t) t2 (by simp (maxDischargeDepth := 8) [ht']) hy' W
        (by simp only [SzLe_r]; rw [e2 t ht' (Ne.symm hxt), v1]; exact hND _ hmodM)
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2 t3
    refine ⟨t3, hex, ⟨Y, X % Y, i + 1, ?_, ?_, ?_, hYM, hmodM, Or.inr ⟨by omega, Nat.mod_lt _ hY, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ hx, v3x]
    · rw [jmp_regs _ _ hy, v3y]
    · rw [gcd_step, hg]
    · rcases hcase with ⟨hi0, hle⟩ | ⟨hi, hYX, hsz⟩
      · subst hi0
        have : Y * (X % Y) ≤ A * D :=
          le_trans (by rw [mul_comm X Y]; exact Nat.mul_le_mul_left _ (Nat.mod_le _ _)) hle
        have := size_mono this; omega
      · have h2 := euclid_halve X Y hYX hY
        have hpos : 0 < X * Y := Nat.mul_pos (by omega) hY
        have := size_lt_of_two_mul_le _ _ h2 hpos
        omega
    · intro r hr hrx hry hrt
      rw [jmp_regs _ _ hr, e3 r (hTB r hr) hry, e2 r (hTB r hr) hrx, e1 r (hTB r hr) hrt,
        e0 r (hTB r hr)]
      exact hfr r hr hrx hry hrt
    · rw [jmp_mem, misc.1, hmem]
    · rw [jmp_inPos, misc.2.1, hpos]
    · rw [jmp_out, misc.2.2.1, hout]
    · rw [jmp_coins, misc.2.2.2.1, hcoins]
    · rw [jmp_halted, misc.2.2.2.2, hhalt]
    · rw [jmp_cost']
      have : (i + 1) * B = i * B + B := by ring
      omega
    · simp only [jmp_regs _ _ hy, v3y, hYv]
      rw [div_mul_cancel₀ _ hDq, div_mul_cancel₀ _ hDq, Int.floor_natCast, Int.floor_natCast]
      simp only [Int.toNat_natCast]
      exact Nat.mod_lt _ hY
  obtain ⟨u, u', hloop, ⟨X, Y, i, hXv, hYv, hg, hXM, hYM, hcase, hfr, hmem, hpos, hout, hcoins,
    hhalt, hcost⟩, hle, rfl⟩ :=
    while_exec I (fun u => (⌊u.regs y * D⌋).toNat) (.r y) hwfc _ hbody s hI0 hh
  have hY0 : Y = 0 := by
    simp only [ev_r, hYv] at hle
    have : (Y : ℚ) ≤ 0 := by
      have h := mul_le_mul_of_nonneg_right hle (show (0 : ℚ) ≤ D by positivity)
      rwa [div_mul_cancel₀ _ hDq, zero_mul] at h
    exact_mod_cast le_antisymm this (by positivity)
  subst hY0
  have hX1 : X = 1 := by simpa using hg
  subst hX1
  have hi : i ≤ 1 + S := by
    rcases hcase with ⟨hi0, _⟩ | ⟨_, _, hsz⟩
    · omega
    · omega
  have cu : (condS inp ω (.r y) u).cost ≤ u.cost + 1 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω (.r y) u hwfc W (by simp [hYv]; have := hND 0 (by omega); simpa using this)
      (by simp [hYv]; have := hND 0 (by omega); simpa using this)
    simpa [Ex.nodes] using this
  refine ⟨_, hloop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ hwfc x hx', hXv]; simp
  · intro r hr hrx hry hrt
    rw [condS_regs _ _ _ _ hwfc r (hTB r hr)]; exact hfr r hr hrx hry hrt
  · rw [condS_mem _ _ _ _ hwfc, hmem]
  · rw [condS_inPos _ _ _ _ hwfc, hpos]
  · rw [condS_out _ _ _ _ hwfc, hout]
  · rw [condS_coins _ _ _ _ hwfc, hcoins]
  · rw [condS_halted _ _ _ _ hwfc, hhalt]
  · have h1 : i * B ≤ (1 + S) * B := Nat.mul_le_mul_right _ hi
    have h2 : (2 + Nat.size A + Nat.size D) * (60 * (Nat.size A + Nat.size D) + 300) =
        (1 + S) * B + B := by rw [hB, hS]; ring
    rw [h2]
    omega

/-! ## Writing a rational -/

/-- Output the sign bit of `r[u]` and put `|r[u]|` in `a`. -/
def wrSign (u a : ℕ) : St :=
  sIf (.sub (.c 0) (.r u)) (.seq (sOut (.c 0)) (sSet a (.r u)))
    (.seq (sOut (.c 1)) (sSet a (.sub (.c 0) (.r u))))

theorem wrSign_spec (inp : List Bool) (ω : ℕ → Bool) (u a : ℕ) (hu : u < 1000) (ha : a < 1000)
    (hua : u ≠ a) (q : ℚ) (s : State) (hq : s.regs u = q) (hh : s.halted = false) :
    ∃ s', Exec inp ω (wrSign u a) s s' ∧ s'.regs a = |q| ∧
      s'.out = s.out ++ [decide (q < 0)] ∧
      (∀ r < 1000, r ≠ a → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 20 * ratSize q + 140 := by
  have hTB : ∀ z < 1000, z < TB := fun z hz => by unfold TB; omega
  have hu' := hTB u hu
  have ha' := hTB a ha
  set W := ratSize q + 4 with hW
  have we : (Ex.sub (.c 0) (.r u)).wf TB := by simp (maxDischargeDepth := 8) [hu']
  set c0 := condS inp ω (.sub (.c 0) (.r u)) s with hc0
  have e0 : ∀ z < TB, c0.regs z = s.regs z := fun z hz => by rw [hc0, condS_regs _ _ _ _ we z hz]
  have cc0 : c0.cost ≤ s.cost + 4 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω _ s we W (by simp [hq, ratSize_zero', ratSize_neg]; omega)
      (by simp [hq, ratSize_neg]; omega)
    simpa [Ex.nodes] using this
  have mc0 : c0.mem = s.mem ∧ c0.inPos = s.inPos ∧ c0.out = s.out ∧ c0.coins = s.coins ∧
      c0.halted = s.halted := by
    rw [hc0]; exact ⟨condS_mem _ _ _ _ we, condS_inPos _ _ _ _ we, condS_out _ _ _ _ we,
      condS_coins _ _ _ _ we, condS_halted _ _ _ _ we⟩
  have hqu : c0.regs u = q := by rw [e0 u hu', hq]
  clear_value c0
  rcases le_or_gt ((Ex.sub (.c 0) (.r u)).ev s) 0 with hle | hgt
  · have hq0 : 0 ≤ q := by simp [hq] at hle; linarith
    set c1 := outS inp ω (.c 0) c0 with hc1
    set c2 := setS inp ω a (.r u) c1 with hc2
    have ex : Exec inp ω (wrSign u a) s c2 := by
      apply exec_if_le _ we _ _ s c2 hle
      rw [← hc0]
      exact Exec.seq (exec_out _ c0 (by simp)) (exec_set a _ c1 (by simp (maxDischargeDepth := 8) [hu']) ha')
    have cc1 : c1.cost ≤ c0.cost + 1 * (2 * W + 6) + 1 := by
      have := outS_cost_le inp ω (.c 0) c0 (by simp) W (by simp [ratSize_zero']; omega)
      simpa [Ex.nodes] using this
    have cc2 : c2.cost ≤ c1.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω a (.r u) c1 (by simp (maxDischargeDepth := 8) [hu']) ha' W
        (by simp [hc1, hu', hqu]; omega)
      simpa [Ex.nodes] using this
    clear_value c1 c2
    refine ⟨c2, ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hqu, abs_of_nonneg hq0]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.1, not_lt.mpr hq0]
    · intro r hr hra
      simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hTB r hr, hra, e0 r (hTB r hr)]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.2, hh]
    · omega
  · have hq0 : q < 0 := by simp [hq] at hgt; linarith
    set c1 := outS inp ω (.c 1) c0 with hc1
    set c2 := setS inp ω a (.sub (.c 0) (.r u)) c1 with hc2
    have ex : Exec inp ω (wrSign u a) s (jmp c2) := by
      apply exec_if_gt _ we _ _ s c2 hgt
      rw [← hc0]
      exact Exec.seq (exec_out _ c0 (by simp)) (exec_set a _ c1 we ha')
    have cc1 : c1.cost ≤ c0.cost + 1 * (2 * W + 6) + 1 := by
      have := outS_cost_le inp ω (.c 1) c0 (by simp) W (by simp [ratSize_one']; omega)
      simpa [Ex.nodes] using this
    have cc2 : c2.cost ≤ c1.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω a _ c1 we ha' W
        (by simp [hc1, hu', hqu, ratSize_zero', ratSize_neg]; omega)
      simpa [Ex.nodes] using this
    clear_value c1 c2
    refine ⟨jmp c2, ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [jmp_regs _ _ ha]
      simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hqu, abs_of_neg hq0]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.1, hq0]
    · intro r hr hra
      rw [jmp_regs _ _ hr]
      simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hTB r hr, hra, e0 r (hTB r hr)]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.2, hh]
    · rw [jmp_cost']; omega

/-- Output `encRat q` for the rational `q` in register `u` (scratch `a x y t w`). -/
def wrRat (u a x y t w : ℕ) : St :=
  .seq (wrSign u a) (.seq (sSet x (.r a)) (.seq (sSet y (.c 1)) (.seq (sWhile (.r y) (euBody x y t))
    (.seq (sSet y (.div (.c 1) (.r x))) (.seq (sSet a (.mul (.r a) (.r y)))
      (.seq (wrNat a w) (wrNat y w)))))))

theorem ratSize_abs (q : ℚ) : ratSize |q| = ratSize q := by
  rcases abs_cases q with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; rw [ratSize_neg]

theorem abs_eq_natAbs_div (q : ℚ) : |q| = (q.num.natAbs : ℚ) / q.den := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Nat.cast_natAbs, Int.cast_abs, eq_div_iff hd]
  have h := Rat.mul_den_eq_num q
  rw [← h, abs_mul, abs_of_pos (show (0 : ℚ) < q.den by exact_mod_cast q.den_pos)]

theorem wrRat_aux (a b : ℕ) :
    20 * (a + b + 1) + 140 + (2 * (a + b + 1) + 6) + 12 + (2 + a + b) * (60 * (a + b) + 300) +
      4 * (2 * (a + b + 1 + 4) + 6) + 4 * (2 * (a + b + 1 + 4) + 6) + 400 * (a + 1) ^ 2 +
      400 * (b + 1) ^ 2 ≤ 1000 * (a + b + 1 + 1) ^ 2 := by nlinarith

theorem wrRat_spec (inp : List Bool) (ω : ℕ → Bool) (u a x y t w : ℕ) (hu : u < 1000)
    (ha : a < 1000) (hx : x < 1000) (hy : y < 1000) (ht : t < 1000) (hw : w < 1000)
    (hua : u ≠ a) (hux : u ≠ x) (huy : u ≠ y) (hut : u ≠ t) (huw : u ≠ w) (hax : a ≠ x)
    (hay : a ≠ y) (hat : a ≠ t) (haw : a ≠ w) (hxy : x ≠ y) (hxt : x ≠ t) (hxw : x ≠ w)
    (hyt : y ≠ t) (hyw : y ≠ w) (htw : t ≠ w) (q : ℚ) (s : State) (hq : s.regs u = q)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω (wrRat u a x y t w) s s' ∧ s'.out = s.out ++ encRat q ∧
      (∀ r < 1000, r ≠ a → r ≠ x → r ≠ y → r ≠ t → r ≠ w → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inPos = s.inPos ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (ratSize q + 1) ^ 2 := by
  have hTB : ∀ z < 1000, z < TB := fun z hz => by unfold TB; omega
  have ha' := hTB a ha
  have hx' := hTB x hx
  have hy' := hTB y hy
  set A := q.num.natAbs with hA
  set D := q.den with hD
  have hDpos : 0 < D := q.den_pos
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hS : ratSize q = Nat.size A + Nat.size D + 1 := rfl
  set W := ratSize q + 4 with hW
  -- 1. sign
  obtain ⟨s1, ex1, a1, o1, f1, m1, p1, k1, h1, c1⟩ := wrSign_spec inp ω u a hu ha hua q s hq hh
  -- 2. x := a
  set s2 := setS inp ω x (.r a) s1 with hs2
  have wf2 : (Ex.r a).wf TB := by simp (maxDischargeDepth := 8) [ha']
  have c2 : s2.cost ≤ s1.cost + 1 * (2 * ratSize q + 6) := by
    have := setS_cost_le inp ω x (.r a) s1 wf2 hx' (ratSize q) (by simp [a1, ratSize_abs])
    simpa [Ex.nodes] using this
  -- 3. y := 1
  set s3 := setS inp ω y (.c 1) s2 with hs3
  have c3 : s3.cost ≤ s2.cost + 12 := by
    rw [hs3, setS_cost _ _ _ _ _ (by simp) hy']; simp [Ex.cost, ratSize_one']
  have x3 : s3.regs x = (A : ℚ) / D := by
    simp (maxDischargeDepth := 8) [hs3, hs2, hx', hy', ha', hxy, a1]
    exact abs_eq_natAbs_div q
  have y3 : s3.regs y = (D : ℚ) / D := by
    simp (maxDischargeDepth := 8) [hs3, hy']; exact (div_self hDq).symm
  have hh3 : s3.halted = false := by simp (maxDischargeDepth := 8) [hs3, hs2, hx', hy', ha', h1]
  -- 4. Euclid
  have hcop : Nat.gcd A D = 1 := q.reduced
  obtain ⟨s4, ex4, x4, f4, m4, p4, o4, k4, h4, c4⟩ :=
    euclid_spec inp ω x y t hx hy ht hxy hxt hyt A D hDpos hcop s3 x3 y3 hh3
  -- 5. y := 1 / x
  set s5 := setS inp ω y (.div (.c 1) (.r x)) s4 with hs5
  have wf5 : (Ex.div (.c 1) (.r x)).wf TB := by simp (maxDischargeDepth := 8) [hx']
  have hinv : ratSize (1 / (D : ℚ)) ≤ W := by
    rw [one_div]; have := ratSize_inv_le (D : ℚ); rw [ratSize_natCast] at this; omega
  have c5 : s5.cost ≤ s4.cost + 4 * (2 * W + 6) := by
    have hinv' : ratSize ((D : ℚ)⁻¹) ≤ W := by rw [← one_div]; exact hinv
    have := setS_cost_le inp ω y _ s4 wf5 hy' W (by simp [x4, ratSize_one', hinv, hinv']; omega)
    simpa [Ex.nodes] using this
  have y5 : s5.regs y = (D : ℚ) := by
    simp (maxDischargeDepth := 8) [hs5, hy', hx', x4]
  -- 6. a := a * y
  have a4 : s4.regs a = |q| := by
    rw [f4 a ha hax hay hat]
    simp (maxDischargeDepth := 8) [hs3, hs2, hx', hy', ha', hax, hay, a1]
  set s6 := setS inp ω a (.mul (.r a) (.r y)) s5 with hs6
  have wf6 : (Ex.mul (.r a) (.r y)).wf TB := by simp (maxDischargeDepth := 8) [ha', hy']
  have a5 : s5.regs a = |q| := by
    simp (maxDischargeDepth := 8) [hs5, hy', hx', ha', hay, a4]
  have c6 : s6.cost ≤ s5.cost + 4 * (2 * W + 6) := by
    have hDs : ratSize (D : ℚ) ≤ W := by rw [ratSize_natCast]; omega
    have := setS_cost_le inp ω a _ s5 wf6 ha' W (by simp [a5, y5, ratSize_abs, hDs]; omega)
    simpa [Ex.nodes] using this
  have a6 : s6.regs a = (A : ℚ) := by
    simp (maxDischargeDepth := 8) [hs6, ha', hy', a5, y5]
    rw [abs_eq_natAbs_div q]; field_simp; rw [hA, hD]; ring
  have y6 : s6.regs y = (D : ℚ) := by
    simp (maxDischargeDepth := 8) [hs6, ha', hy', hay.symm, y5]
  have hh6 : s6.halted = false := by
    simp (maxDischargeDepth := 8) [hs6, hs5, ha', hy', hx', h4]
  -- 7. write num
  obtain ⟨s7, ex7, o7, f7, m7, p7, k7, h7, c7⟩ :=
    wrNat_spec inp ω a w ha hw haw A s6 a6 hh6
  -- 8. write den
  have y7 : s7.regs y = (D : ℚ) := by rw [f7 y hy (Ne.symm hay) hyw, y6]
  obtain ⟨s8, ex8, o8, f8, m8, p8, k8, h8, c8⟩ :=
    wrNat_spec inp ω y w hy hw hyw D s7 y7 h7
  have ex : Exec inp ω (wrRat u a x y t w) s s8 :=
    Exec.seq ex1 (Exec.seq (exec_set x _ s1 wf2 hx') (Exec.seq (exec_set y _ s2 (by simp) hy')
      (Exec.seq ex4 (Exec.seq (exec_set y _ s4 wf5 hy') (Exec.seq (exec_set a _ s5 wf6 ha')
        (Exec.seq ex7 ex8))))))
  have hm6 : s6.mem = s4.mem ∧ s6.inPos = s4.inPos ∧ s6.out = s4.out ∧ s6.coins = s4.coins := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs6, hs5, ha', hy', hx']
  have hm3 : s3.mem = s1.mem ∧ s3.inPos = s1.inPos ∧ s3.out = s1.out ∧ s3.coins = s1.coins := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs3, hs2, ha', hy', hx']
  refine ⟨s8, ex, ?_, ?_, ?_, ?_, ?_, h8, ?_⟩
  · rw [o8, o7, hm6.2.2.1, o4, hm3.2.2.1, o1]
    simp only [encRat, encInt, List.append_assoc, List.cons_append, List.nil_append]
    have : decide (q < 0) = decide (q.num < 0) := by simp [Rat.num_neg]
    rw [this]
  · intro r hr hra hrx hry hrt hrw
    rw [f8 r hr hry hrw, f7 r hr hra hrw]
    simp (maxDischargeDepth := 8) [hs6, hs5, ha', hy', hx', hTB r hr, hra, hry]
    rw [f4 r hr hrx hry hrt]
    simp (maxDischargeDepth := 8) [hs3, hs2, ha', hy', hx', hTB r hr, hrx, hry]
    exact f1 r hr hra
  · rw [m8, m7, hm6.1, m4, hm3.1, m1]
  · rw [p8, p7, hm6.2.1, p4, hm3.2.1, p1]
  · rw [k8, k7, hm6.2.2.2, k4, hm3.2.2.2, k1]
  · have hsA : Nat.size A ≤ Nat.size A := le_rfl
    clear_value s2 s3 s5 s6
    rw [hS] at c1 c2 hW ⊢
    rw [hW] at c5 c6 hinv
    have := wrRat_aux (Nat.size A) (Nat.size D)
    linarith

/-! ## Decoding -/

theorem encNat_prefix (a b : ℕ) (l l' : List Bool) (h : encNat a ++ l = encNat b ++ l') :
    a = b ∧ l = l' := by
  induction a using Nat.strong_induction_on generalizing b l l' with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
    · subst ha; subst hb; simpa [encNat_zero] using h
    · subst ha; rw [encNat_zero, encNat_pos hb] at h; simp at h
    · subst hb; rw [encNat_zero, encNat_pos ha] at h; simp at h
    · rw [encNat_pos ha, encNat_pos hb] at h
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hbit, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih (a / 2) (by omega) (b / 2) l l' hrest
      refine ⟨?_, h2⟩
      have : a % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h3 | h3 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h4 | h4 <;> simp_all
      omega

theorem encInt_prefix (a b : ℤ) (l l' : List Bool) (h : encInt a ++ l = encInt b ++ l') :
    a = b ∧ l = l' := by
  unfold encInt at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hs, hr⟩ := h
  obtain ⟨h1, h2⟩ := encNat_prefix _ _ _ _ hr
  refine ⟨?_, h2⟩
  rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3
  · exact h3
  · have : (a < 0 ↔ b < 0) := by simpa using hs
    omega

theorem encRat_prefix (a b : ℚ) (l l' : List Bool) (h : encRat a ++ l = encRat b ++ l') :
    a = b ∧ l = l' := by
  unfold encRat at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := encInt_prefix _ _ _ _ h
  obtain ⟨h3, h4⟩ := encNat_prefix _ _ _ _ h2
  exact ⟨Rat.ext h1 h3, h4⟩

theorem encRat_inj (a b : ℚ) (h : encRat a = encRat b) : a = b :=
  (encRat_prefix a b [] [] (by simpa using h)).1

theorem decodeArrival_enc (m : ℕ) (i : Fin m) (Q : ℚ) :
    OnlineSelfishLB.decodeArrival m (encNat i.val ++ encRat Q) = some (i, Q) := by
  unfold OnlineSelfishLB.decodeArrival
  have hex : ∃ o : Fin m × ℚ, encNat o.1.val ++ encRat o.2 = encNat i.val ++ encRat Q :=
    ⟨(i, Q), rfl⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := encNat_prefix _ _ _ _ hs
  have h3 := encRat_inj _ _ h2
  congr 1
  exact Prod.ext (Fin.ext h1) h3

theorem encRats_inj (l l' : List ℚ) (hl : l.length = l'.length) (h : encRats l = encRats l') :
    l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons q l ih => cases l' with
    | nil => simp at hl
    | cons q' l' =>
      simp only [encRats, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := encRat_prefix _ _ _ _ h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [h1, ih l' hl h2]

theorem decodeAlloc_enc (n : ℕ) (x : Fin n → ℚ) :
    decodeAlloc n (encRats (List.ofFn x)) = some x := by
  unfold decodeAlloc
  have hex : ∃ y : Fin n → ℚ, encRats (List.ofFn y) = encRats (List.ofFn x) := ⟨x, rfl⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  have := encRats_inj _ _ (by simp) hs
  congr 1
  exact List.ofFn_injective this

end RamKit

end

-- ===== Solutions.Work.RamWhile =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Counted while rule: an indexed invariant `I k`, at most `n0` iterations, each iteration
(condition, body, jump) costs at most `Bd`, and so does the final condition test. -/
theorem while_cnt {inp : List Bool} {ω : ℕ → Bool} (I : ℕ → State → Prop) (e : Ex)
    (he : e.wf TB) (body : St) (Bd n0 : ℕ)
    (hstep : ∀ k s, I k s → s.halted = false → 0 < e.ev s → k < n0 ∧
      ∃ s', Exec inp ω body (condS inp ω e s) s' ∧ I (k + 1) (jmp s') ∧
        (jmp s').cost ≤ s.cost + Bd)
    (hfin : ∀ k s, I k s → (condS inp ω e s).cost ≤ s.cost + Bd)
    (s : State) (hs : I 0 s) (hh : s.halted = false) :
    ∃ k s0, k ≤ n0 ∧ Exec inp ω (sWhile e body) s (condS inp ω e s0) ∧ I k s0 ∧
      e.ev s0 ≤ 0 ∧ (condS inp ω e s0).cost ≤ s.cost + (k + 1) * Bd := by
  suffices H : ∀ f k t, n0 - k = f → k ≤ n0 → I k t → t.halted = false →
      ∃ k' s0, k ≤ k' ∧ k' ≤ n0 ∧ Exec inp ω (sWhile e body) t (condS inp ω e s0) ∧ I k' s0 ∧
        e.ev s0 ≤ 0 ∧ (condS inp ω e s0).cost ≤ t.cost + (k' - k + 1) * Bd by
    obtain ⟨k', s0, -, h1, h2, h3, h4, h5⟩ := H _ 0 s rfl (Nat.zero_le _) hs hh
    exact ⟨k', s0, h1, h2, h3, h4, by simpa using h5⟩
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro k t hf hk hI hh
    obtain ⟨pa, va, sa, _⟩ := condS_spec inp ω e t he
    rcases le_or_gt (e.ev t) 0 with hle | hgt
    · exact ⟨k, t, le_rfl, hk, .wh_done pa (by rw [va]; exact hle), hI, hle,
        by have := hfin k t hI; simp only [Nat.sub_self, zero_add, one_mul]; exact this⟩
    · obtain ⟨hkn, t', ex, hI', hc'⟩ := hstep k t hI hh hgt
      have hh' : (jmp t').halted = false := by
        simp only [jmp]; rw [ex.halted, sa.halted]; exact hh
      obtain ⟨k', s0, hk1, hk2, ex2, hI2, hle2, hc2⟩ :=
        ih (n0 - (k + 1)) (by omega) (k + 1) (jmp t') rfl (by omega) hI' hh'
      refine ⟨k', s0, by omega, hk2, .wh_step pa (by rw [va]; exact hgt) ex ex2, hI2, hle2, ?_⟩
      have : (k' - k + 1) * Bd = (k' - (k + 1) + 1) * Bd + Bd := by
        rw [show k' - k + 1 = (k' - (k + 1) + 1) + 1 by omega, add_mul, one_mul]
      omega

end RamKit

end

-- ===== Solutions.Work.RamPow =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem zpow_two_le_iff (a b : ℤ) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b ↔ a ≤ b :=
  zpow_le_zpow_iff_right₀ (by norm_num)

theorem zpow_two_lt_iff (a b : ℤ) : (2 : ℚ) ^ a < (2 : ℚ) ^ b ↔ a < b :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

theorem log_le_self (q : ℚ) (hq : 0 < q) : (2 : ℚ) ^ Int.log 2 q ≤ q :=
  Int.zpow_log_le_self (by norm_num) hq

theorem lt_log_succ (q : ℚ) (hq : 0 < q) : q < (2 : ℚ) ^ (Int.log 2 q + 1) :=
  Int.lt_zpow_succ_log_self (by norm_num) q

theorem log_eq_of (q : ℚ) (hq : 0 < q) (y : ℤ) (h1 : (2 : ℚ) ^ y ≤ q)
    (h2 : q < (2 : ℚ) ^ (y + 1)) : Int.log 2 q = y := by
  have a1 : y ≤ Int.log 2 q := by
    by_contra h; push_neg at h
    have := lt_log_succ q hq
    have : (2 : ℚ) ^ (Int.log 2 q + 1) ≤ (2 : ℚ) ^ y := (zpow_two_le_iff _ _).mpr (by omega)
    linarith
  have a2 : Int.log 2 q ≤ y := by
    by_contra h; push_neg at h
    have := log_le_self q hq
    have : (2 : ℚ) ^ (y + 1) ≤ (2 : ℚ) ^ Int.log 2 q := (zpow_two_le_iff _ _).mpr (by omega)
    linarith
  omega

/-- `|log₂ q| ≤ ratSize q`. -/
theorem log_natAbs_le (q : ℚ) (hq : 0 < q) : (Int.log 2 q).natAbs + 1 ≤ ratSize q := by
  set L := Int.log 2 q with hL
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hden := q.den_pos
  unfold ratSize
  rcases le_or_gt 0 L with h0 | h0
  · -- 2^L ≤ q ≤ num < 2^(size num)
    have h1 := log_le_self q hq
    have hqn : q ≤ (q.num.natAbs : ℚ) := by
      have : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have e : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnum)]
      rw [e, this]
      have : (1 : ℚ) ≤ q.den := by exact_mod_cast hden
      nlinarith
    have h3 : ((q.num.natAbs : ℕ) : ℚ) < (2 : ℚ) ^ (Nat.size q.num.natAbs : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast Nat.lt_size_self _
    have := (zpow_two_lt_iff _ _).mp (lt_of_le_of_lt (h1.trans hqn) h3)
    omega
  · -- 2^(-size den) < 1/den ≤ q < 2^(L+1)
    have h1 := lt_log_succ q hq
    have hq1 : (1 : ℚ) / q.den ≤ q := by
      rw [div_le_iff₀ (by exact_mod_cast hden)]
      have : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      rw [← this]; exact_mod_cast hnum
    have h3 : (2 : ℚ) ^ (-(Nat.size q.den : ℤ)) < 1 / q.den := by
      rw [zpow_neg, zpow_natCast, one_div]
      apply inv_strictAnti₀ (by exact_mod_cast hden)
      exact_mod_cast Nat.lt_size_self _
    have := (zpow_two_lt_iff _ _).mp (lt_of_lt_of_le h3 hq1 |>.trans h1)
    omega

/-- `r := 2^⌊log₂ x⌋` (`x > 0` in register `x`). -/
def rpow (x r : ℕ) : St :=
  .seq (sSet r (.c 1)) (.seq (sWhile (.sub (.r r) (.r x)) (sSet r (.div (.r r) (.c 2))))
    (sWhile (.fl (.div (.r x) (.mul (.c 2) (.r r)))) (sSet r (.mul (.c 2) (.r r)))))

end RamKit

namespace RamKit

/-- Frame of `rpow`: everything except register `r` is unchanged and the machine runs. -/
def FrR (r : ℕ) (s t : State) : Prop :=
  (∀ k < 1000, k ≠ r → t.regs k = s.regs k) ∧ t.mem = s.mem ∧ t.inPos = s.inPos ∧
    t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false

theorem FrR_set (r : ℕ) (hr : r < 1000) (e : Ex) (he : e.wf TB) (inp : List Bool)
    (ω : ℕ → Bool) (s t : State) (h : FrR r s t) : FrR r s (setS inp ω r e t) := by
  obtain ⟨_, _, fr, m, p, o, c, hl, _⟩ := setS_spec inp ω r e t he (by unfold TB; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr => (fr k (by unfold TB; omega) hkr).trans (h1 k hk hkr),
    m.trans h2, p.trans h3, o.trans h4, c.trans h5, hl.trans h6⟩

theorem FrR_cond (r : ℕ) (e : Ex) (he : e.wf TB) (inp : List Bool) (ω : ℕ → Bool)
    (s t : State) (h : FrR r s t) : FrR r s (condS inp ω e t) := by
  obtain ⟨_, _, sa, _⟩ := condS_spec inp ω e t he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr => (sa.regs k (by unfold TB; omega)).trans (h1 k hk hkr),
    sa.mem.trans h2, sa.inPos.trans h3, sa.out.trans h4, sa.coins.trans h5, sa.halted.trans h6⟩

theorem FrR_jmp (r : ℕ) (s t : State) (h : FrR r s t) : FrR r s (jmp t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr => (jmp_regs t k hk).trans (h1 k hk hkr), h2, h3, h4, h5, h6⟩

theorem size_two' : Nat.size 2 = 2 := by
  have := Nat.size_pow (n := 1); simpa using this

theorem ratSize_two : ratSize (2 : ℚ) = 4 := by
  have := ratSize_nat 2; rw [size_two'] at this; exact_mod_cast this

theorem ratSize_zpow_le (z : ℤ) (B : ℕ) (h : z.natAbs ≤ B) : ratSize ((2 : ℚ) ^ z) ≤ B + 3 := by
  rw [ratSize_two_zpow]; omega

theorem aux_rpow (rs k1 k2 Bd : ℕ) (h1 : k1 ≤ rs) (h2 : k2 ≤ 2 * rs)
    (hBd : Bd = 25 * (4 * rs + 20) + 79) :
    4 + (k1 + 1) * Bd + (k2 + 1) * Bd ≤ 2000 * (rs + 1) ^ 2 := by
  subst hBd
  have := Nat.mul_le_mul_right (25 * (4 * rs + 20) + 79) (show k1 + 1 ≤ rs + 1 by omega)
  have := Nat.mul_le_mul_right (25 * (4 * rs + 20) + 79) (show k2 + 1 ≤ 2 * rs + 1 by omega)
  nlinarith

theorem rpow_spec (inp : List Bool) (ω : ℕ → Bool) (x r : ℕ) (hx : x < 1000) (hr : r < 1000)
    (hxr : x ≠ r) (q : ℚ) (hq : 0 < q) (s : State) (hsx : s.regs x = q)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω (rpow x r) s s' ∧ s'.regs r = (2 : ℚ) ^ Int.log 2 q ∧ FrR r s s' ∧
      s'.cost ≤ s.cost + 2000 * (ratSize q + 1) ^ 2 := by
  have hTB : ∀ y < 1000, y < TB := fun y hy => by unfold TB; omega
  set L := Int.log 2 q with hL
  set rs := ratSize q with hrs
  have hLb := log_natAbs_le q hq
  rw [← hL, ← hrs] at hLb
  set W := 4 * rs + 20 with hW
  set Bd := 25 * W + 79 with hBd
  have hFr0 : FrR r s s := ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, hh⟩
  -- R := 1
  have hc1 : (Ex.c 1).wf TB := by simp
  set s1 := setS inp ω r (.c 1) s with hs1
  have ex1 : Exec inp ω (sSet r (.c 1)) s s1 := exec_set r _ s hc1 (hTB r hr)
  obtain ⟨_, v1, _, _, _, _, _, _, cost1⟩ := setS_spec inp ω r (.c 1) s hc1 (hTB r hr)
  have hF1 : FrR r s s1 := FrR_set r hr _ hc1 inp ω s s hFr0
  -- loop 1
  let e1 : Ex := .sub (.r r) (.r x)
  have he1 : e1.wf TB := by simp (maxDischargeDepth := 8) [e1, hTB, hr, hx]
  let b1 : Ex := .div (.r r) (.c 2)
  have hb1 : b1.wf TB := by simp (maxDischargeDepth := 8) [b1, hTB, hr]
  let I1 : ℕ → State → Prop := fun k t => FrR r s t ∧ t.regs r = (2 : ℚ) ^ (-(k : ℤ)) ∧
    (k : ℤ) ≤ max 0 (-L)
  have hxval : ∀ t, FrR r s t → t.regs x = q := fun t h => (h.1 x hx hxr).trans hsx
  have hk_rs : ∀ k : ℕ, (k : ℤ) ≤ max 0 (-L) → k ≤ rs := by
    intro k hk; have : (k : ℤ) ≤ L.natAbs := by omega
    omega
  have hstep1 : ∀ k t, I1 k t → t.halted = false → 0 < e1.ev t → k < (max 0 (-L)).toNat ∧
      ∃ t', Exec inp ω (sSet r b1) (condS inp ω e1 t) t' ∧ I1 (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩ _ hpos
    have hqx := hxval t hF
    simp only [e1, ev_sub, ev_r, hR, hqx, sub_pos] at hpos
    have hlt : -(k : ℤ) > L := by
      by_contra hc; push_neg at hc
      have := (zpow_two_le_iff _ _).mpr hc
      have := log_le_self q hq
      linarith
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω e1 t with ht0
    obtain ⟨_, _, sa, c0⟩ := condS_spec inp ω e1 t he1
    have r0 : t0.regs r = (2 : ℚ) ^ (-(k : ℤ)) := (sa.regs r (hTB r hr)).trans hR
    set t' := setS inp ω r b1 t0 with ht'
    obtain ⟨_, v', _, _, _, _, _, _, c'⟩ := setS_spec inp ω r b1 t0 hb1 (hTB r hr)
    refine ⟨t', exec_set r _ t0 hb1 (hTB r hr), ⟨FrR_jmp r s t' (FrR_set r hr _ hb1 inp ω s t0
      (FrR_cond r _ he1 inp ω s t hF)), ?_, by omega⟩, ?_⟩
    · rw [jmp_regs _ _ hr, v']
      simp only [b1, ev_div, ev_r, ev_c, r0]
      rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num),
        zpow_one]
    · have hkr := hk_rs k hk
      have sR : ratSize ((2 : ℚ) ^ (-(k : ℤ))) ≤ rs + 3 := ratSize_zpow_le _ _ (by omega)
      have sR2 : ratSize ((2 : ℚ) ^ (-(k : ℤ)) / 2) ≤ rs + 4 := by
        rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num)]; exact (ratSize_zpow_le _ (rs + 1) (by omega)).trans (by omega)
      have sD : ratSize ((2 : ℚ) ^ (-(k : ℤ)) - q) ≤ W := by
        have := ratSize_sub_le ((2 : ℚ) ^ (-(k : ℤ))) q; omega
      have hz1 : e1.SzLe t W := by
        simp only [e1, SzLe_sub, SzLe_r, ev_r, hR, hqx]; refine ⟨by omega, by omega, by omega, by omega⟩
      have hz2 : b1.SzLe t0 W := by
        simp only [b1, SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c, r0, ratSize_two]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hc0 := Ex.condCost_le e1 t W hz1 (by simp only [e1, ev_sub, ev_r, hR, hqx]; exact sD)
      have hcb := Ex.cost_le b1 t0 W hz2
      have n1 : e1.nodes = 4 := rfl
      have n2 : b1.nodes = 4 := rfl
      rw [n1] at hc0; rw [n2] at hcb
      rw [jmp_cost', c', c0]
      omega
  have hfin1 : ∀ k t, I1 k t → (condS inp ω e1 t).cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩
    have hqx := hxval t hF
    obtain ⟨_, _, _, c0⟩ := condS_spec inp ω e1 t he1
    have hkr := hk_rs k hk
    have sR : ratSize ((2 : ℚ) ^ (-(k : ℤ))) ≤ rs + 3 := ratSize_zpow_le _ _ (by omega)
    have sD : ratSize ((2 : ℚ) ^ (-(k : ℤ)) - q) ≤ W := by
      have := ratSize_sub_le ((2 : ℚ) ^ (-(k : ℤ))) q; omega
    have hz1 : e1.SzLe t W := by
      simp only [e1, SzLe_sub, SzLe_r, ev_r, hR, hqx]; refine ⟨by omega, by omega, by omega, by omega⟩
    have hc0 := Ex.condCost_le e1 t W hz1 (by simp only [e1, ev_sub, ev_r, hR, hqx]; exact sD)
    have n1 : e1.nodes = 4 := rfl
    rw [n1] at hc0; rw [c0]; omega
  have hI10 : I1 0 s1 := ⟨hF1, by rw [v1]; simp, by simp⟩
  obtain ⟨k1, u, hk1, exL1, ⟨hFu, hRu, hku⟩, hle1, hcu⟩ :=
    while_cnt I1 e1 he1 (sSet r b1) Bd _ hstep1 hfin1 s1 hI10 (by rw [hF1.2.2.2.2.2])
  -- after loop 1: R = 2^(-k1) ≤ q
  set u1 := condS inp ω e1 u with hu1
  obtain ⟨_, _, sau, _⟩ := condS_spec inp ω e1 u he1
  have hFu1 : FrR r s u1 := FrR_cond r _ he1 inp ω s u hFu
  have hRu1 : u1.regs r = (2 : ℚ) ^ (-(k1 : ℤ)) := (sau.regs r (hTB r hr)).trans hRu
  have hRle : (2 : ℚ) ^ (-(k1 : ℤ)) ≤ q := by
    simp only [e1, ev_sub, ev_r, hRu, hxval u hFu, sub_nonpos] at hle1; exact hle1
  have hy0L : -(k1 : ℤ) ≤ L := by
    by_contra hc; push_neg at hc
    have := lt_log_succ q hq
    have : (2 : ℚ) ^ (L + 1) ≤ (2 : ℚ) ^ (-(k1 : ℤ)) := (zpow_two_le_iff _ _).mpr (by omega)
    linarith
  -- loop 2
  let e2 : Ex := .fl (.div (.r x) (.mul (.c 2) (.r r)))
  have he2 : e2.wf TB := by simp (maxDischargeDepth := 8) [e2, hTB, hr, hx]
  let b2 : Ex := .mul (.c 2) (.r r)
  have hb2 : b2.wf TB := by simp (maxDischargeDepth := 8) [b2, hTB, hr]
  set y0 : ℤ := -(k1 : ℤ) with hy0
  let I2 : ℕ → State → Prop := fun k t => FrR r s t ∧ t.regs r = (2 : ℚ) ^ (y0 + k) ∧
    y0 + k ≤ L
  have hk1rs := hk_rs k1 hku
  have hyb : ∀ k : ℕ, y0 + k ≤ L → (y0 + k).natAbs ≤ rs ∧ (y0 + k + 1).natAbs ≤ rs + 1 := by
    intro k hk; constructor <;> omega
  have sz2 : ∀ k : ℕ, y0 + k ≤ L → ratSize ((2 : ℚ) ^ (y0 + k)) ≤ rs + 3 ∧
      ratSize (2 * (2 : ℚ) ^ (y0 + k)) ≤ rs + 4 ∧
      ratSize (q / (2 * (2 : ℚ) ^ (y0 + k))) ≤ 2 * rs + 4 ∧
      ratSize ((⌊q / (2 * (2 : ℚ) ^ (y0 + k))⌋ : ℚ)) ≤ 2 * rs + 5 := by
    intro k hk
    obtain ⟨a1, a2⟩ := hyb k hk
    have h2 : 2 * (2 : ℚ) ^ (y0 + k) = (2 : ℚ) ^ (y0 + k + 1) := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    have b1' := ratSize_zpow_le (y0 + k) rs a1
    have b2' : ratSize (2 * (2 : ℚ) ^ (y0 + k)) ≤ rs + 4 := by
      rw [h2]; exact (ratSize_zpow_le _ (rs + 1) a2).trans (by omega)
    have b3 : ratSize (q / (2 * (2 : ℚ) ^ (y0 + k))) ≤ 2 * rs + 4 := by
      have := ratSize_div_le q (2 * (2 : ℚ) ^ (y0 + k)); omega
    exact ⟨b1', b2', b3, (ratSize_floor_le _).trans (by omega)⟩
  have hstep2 : ∀ k t, I2 k t → t.halted = false → 0 < e2.ev t → k < (L - y0).toNat ∧
      ∃ t', Exec inp ω (sSet r b2) (condS inp ω e2 t) t' ∧ I2 (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩ _ hpos
    have hqx := hxval t hF
    simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx] at hpos
    have hge : (2 : ℚ) ^ (y0 + k + 1) ≤ q := by
      have h1 : (1 : ℤ) ≤ ⌊q / (2 * (2 : ℚ) ^ (y0 + k))⌋ := by exact_mod_cast hpos
      have h2 := Int.floor_le (q / (2 * (2 : ℚ) ^ (y0 + k)))
      have h3 : (1 : ℚ) ≤ q / (2 * (2 : ℚ) ^ (y0 + k)) := by
        have : ((1 : ℤ) : ℚ) ≤ (⌊q / (2 * (2 : ℚ) ^ (y0 + k))⌋ : ℚ) := by exact_mod_cast h1
        push_cast at this; linarith
      rw [le_div_iff₀ (by positivity), one_mul] at h3
      rw [zpow_add_one₀ (by norm_num)]; linarith
    have hlt : y0 + k + 1 ≤ L := by
      by_contra hc; push_neg at hc
      have := lt_log_succ q hq
      have : (2 : ℚ) ^ (L + 1) ≤ (2 : ℚ) ^ (y0 + k + 1) := (zpow_two_le_iff _ _).mpr (by omega)
      linarith
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω e2 t with ht0
    obtain ⟨_, _, sa, c0⟩ := condS_spec inp ω e2 t he2
    have r0 : t0.regs r = (2 : ℚ) ^ (y0 + k) := (sa.regs r (hTB r hr)).trans hR
    set t' := setS inp ω r b2 t0 with ht'
    obtain ⟨_, v', _, _, _, _, _, _, c'⟩ := setS_spec inp ω r b2 t0 hb2 (hTB r hr)
    refine ⟨t', exec_set r _ t0 hb2 (hTB r hr), ⟨FrR_jmp r s t' (FrR_set r hr _ hb2 inp ω s t0
      (FrR_cond r _ he2 inp ω s t hF)), ?_, by push_cast; omega⟩, ?_⟩
    · rw [jmp_regs _ _ hr, v']
      simp only [b2, ev_mul, ev_r, ev_c, r0]
      rw [show y0 + ((k + 1 : ℕ) : ℤ) = y0 + k + 1 by push_cast; ring, zpow_add_one₀ (by norm_num)]
      ring
    · obtain ⟨z1, z2, z3, z4⟩ := sz2 k hk
      have hz1 : e2.SzLe t W := by
        simp only [e2, SzLe_fl, SzLe_div, SzLe_mul, SzLe_r, SzLe_c, ev_div, ev_mul, ev_c, ev_r,
          hR, hqx, ratSize_two]
        refine ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      have hz2 : b2.SzLe t0 W := by
        simp only [b2, SzLe_mul, SzLe_r, SzLe_c, ev_r, ev_c, r0, ratSize_two]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hc0 := Ex.condCost_le e2 t W hz1 (by
        simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx]; omega)
      have hcb := Ex.cost_le b2 t0 W hz2
      have n1 : e2.nodes = 8 := rfl
      have n2 : b2.nodes = 4 := rfl
      rw [n1] at hc0; rw [n2] at hcb
      rw [jmp_cost', c', c0]
      omega
  have hfin2 : ∀ k t, I2 k t → (condS inp ω e2 t).cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩
    have hqx := hxval t hF
    obtain ⟨_, _, _, c0⟩ := condS_spec inp ω e2 t he2
    obtain ⟨z1, z2, z3, z4⟩ := sz2 k hk
    have hz1 : e2.SzLe t W := by
      simp only [e2, SzLe_fl, SzLe_div, SzLe_mul, SzLe_r, SzLe_c, ev_div, ev_mul, ev_c, ev_r,
        hR, hqx, ratSize_two]
      refine ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    have hc0 := Ex.condCost_le e2 t W hz1 (by
      simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx]; omega)
    have n1 : e2.nodes = 8 := rfl
    rw [n1] at hc0; rw [c0]; omega
  have hI20 : I2 0 u1 := ⟨hFu1, by rw [hRu1]; simp [hy0], by simp; omega⟩
  obtain ⟨k2, w, hk2, exL2, ⟨hFw, hRw, hkw⟩, hle2, hcw⟩ :=
    while_cnt I2 e2 he2 (sSet r b2) Bd _ hstep2 hfin2 u1 hI20 (by rw [hFu1.2.2.2.2.2])
  set w1 := condS inp ω e2 w with hw1
  obtain ⟨_, _, saw, _⟩ := condS_spec inp ω e2 w he2
  have hRw1 : w1.regs r = (2 : ℚ) ^ (y0 + k2) := (saw.regs r (hTB r hr)).trans hRw
  have hfinal : y0 + k2 = L := by
    have hqx := hxval w hFw
    simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hRw, hqx] at hle2
    have h1 : ⌊q / (2 * (2 : ℚ) ^ (y0 + k2))⌋ ≤ 0 := by exact_mod_cast hle2
    have h2 : q / (2 * (2 : ℚ) ^ (y0 + k2)) < 1 := by
      have := Int.lt_floor_add_one (q / (2 * (2 : ℚ) ^ (y0 + k2)))
      have h3 : (⌊q / (2 * (2 : ℚ) ^ (y0 + k2))⌋ : ℚ) ≤ 0 := by exact_mod_cast h1
      linarith
    rw [div_lt_one (by positivity)] at h2
    have h4 : q < (2 : ℚ) ^ (y0 + k2 + 1) := by rw [zpow_add_one₀ (by norm_num)]; linarith
    have h5 : (2 : ℚ) ^ (y0 + k2) ≤ q := by
      have := log_le_self q hq
      exact le_trans ((zpow_two_le_iff _ _).mpr hkw) this
    exact (log_eq_of q hq _ h5 h4).symm
  refine ⟨w1, .seq ex1 (.seq exL1 exL2), ?_, FrR_cond r _ he2 inp ω s w hFw, ?_⟩
  · rw [hRw1, hfinal]
  · have hk2' : k2 ≤ 2 * rs := by omega
    have := aux_rpow rs k1 k2 Bd hk1rs hk2' (by omega)
    have e1c : s1.cost = s.cost + 4 := by
      rw [cost1]; simp [Ex.cost, ratSize]
    omega

end RamKit

end

-- ===== Solutions.Work.RamParse =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Code of a list of naturals. -/
def encNs (L : List ℕ) : List Bool := L.flatMap encNat

theorem encNs_take_succ (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    encNs (L.take (k + 1)) = encNs (L.take k) ++ encNat L[k] := by
  unfold encNs
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  simp

theorem encNs_split (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    encNs L = encNs (L.take k) ++ (encNat L[k] ++ encNs (L.drop (k + 1))) := by
  unfold encNs
  conv_lhs => rw [← List.take_append_drop k L]
  rw [List.flatMap_append, List.drop_eq_getElem_cons hk, List.flatMap_cons]

theorem size_le_encNs (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    Nat.size L[k] ≤ (encNs L).length := by
  rw [encNs_split L k hk]
  have := encNat_length L[k]
  simp only [List.length_append]; omega

theorem length_le_encNs (L : List ℕ) : L.length ≤ (encNs L).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [encNs, List.flatMap_cons, List.length_append, List.length_cons, encNat_length] at *
    omega

theorem length_le_encRats (L : List ℚ) : L.length ≤ (encRats L).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [encRats, List.flatMap_cons, List.length_append, List.length_cons] at *
    have := encRat_length_ge a
    have : 1 ≤ ratSize a := by unfold ratSize; omega
    omega

/-- Read `r[nr]` naturals into `M[stride * i + off]`; loop counter `ir`. -/
def rdNats (ir nr stride off : ℕ) : St :=
  sFor ir nr (.seq RN (sStore (addrE stride off ir) (.r 0)))

theorem aux_rdnats (Lb A : ℕ) :
    60 * (Lb + 1) ^ 2 + (7 * (2 * (A + 2) + 6) + 1 + (A + 2) + (Lb + 2)) ≤
      300 * (Lb + A + 3) ^ 2 := by nlinarith

theorem rdNats_spec (inp : List Bool) (ω : ℕ → Bool) (ir nr stride off : ℕ) (hir : ir < 1000)
    (hnr : nr < 1000) (hir4 : 4 ≤ ir) (hnr4 : 4 ≤ nr) (hne : ir ≠ nr) (hst : 0 < stride)
    (L : List ℕ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encNs L ++ rest) (hh : s.halted = false)
    (hN : s.regs nr = L.length) :
    ∃ s', Exec inp ω (rdNats ir nr stride off) s s' ∧
      (∀ i (hi : i < L.length), s'.mem ((stride * i + off : ℕ) : ℤ) = (L[i] : ℚ)) ∧
      (∀ a : ℤ, (∀ i < L.length, a ≠ ((stride * i + off : ℕ) : ℤ)) → s'.mem a = s.mem a) ∧
      s'.inPos = s.inPos + (encNs L).length ∧
      (∀ r < 1000, 4 ≤ r → r ≠ ir → s'.regs r = s.regs r) ∧ s'.regs nr = L.length ∧
      s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + (L.length + 1) * (300 * ((encNs L).length +
        Nat.size (stride * L.length + off) + 3) ^ 2 + 4 * Nat.size L.length + 26) +
        3 * Nat.size L.length + 11 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set N := L.length with hNdef
  set Lb := (encNs L).length with hLb
  set A := Nat.size (stride * N + off) with hA
  let J : ℕ → State → Prop := fun k t =>
    t.inPos = s.inPos + (encNs (L.take k)).length ∧
    (∀ i (hi : i < N), i < k → t.mem ((stride * i + off : ℕ) : ℤ) = (L[i] : ℚ)) ∧
    (∀ a : ℤ, (∀ i < k, a ≠ ((stride * i + off : ℕ) : ℤ)) → t.mem a = s.mem a) ∧
    (∀ r < 1000, 4 ≤ r → r ≠ ir → t.regs r = s.regs r) ∧ t.out = s.out ∧ t.coins = s.coins
  have hstJ : ∀ k, Stable ir (J k) := by
    intro k t t' hJ hr hm hp ho hc
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    refine ⟨hp ▸ j1, fun i hi hik => hm ▸ j2 i hi hik, fun a ha => hm ▸ j3 a ha,
      fun r hr1 hr7 hri => (hr r hr1 hri).trans (j4 r hr1 hr7 hri), ho ▸ j5, hc ▸ j6⟩
  have hbody : ∀ k < N, ∀ t, J k t → t.halted = false → t.regs ir = k → t.regs nr = N →
      ∃ t', Exec inp ω (.seq RN (sStore (addrE stride off ir) (.r 0))) t t' ∧ J (k + 1) t' ∧
        t'.regs ir = k ∧ t'.regs nr = N ∧
        t'.cost ≤ t.cost + 300 * (Lb + A + 3) ^ 2 := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6⟩ hht hik hnk
    have hin1 : inp.drop t.inPos = encNat L[k] ++ (encNs (L.drop (k + 1)) ++ rest) := by
      rw [j1, ← List.drop_drop, hin, encNs_split L k hk]
      simp only [List.append_assoc]
      rw [List.drop_left]
    obtain ⟨t1, e1, v1, p1, f1, m1, o1, c1, h1, cost1⟩ := RN_spec inp ω L[k] _ t hin1 hht
    have hawf : (addrE stride off ir).wf TB := by simp (maxDischargeDepth := 8) [addrE, hTB, hir]
    have hvwf : (Ex.r 0).wf TB := hTB 0 (by norm_num)
    obtain ⟨_, sr2, sm2, sp2, so2, sc2, sh2, scost2⟩ := storeS_spec inp ω (addrE stride off ir)
      (.r 0) t1 hawf hvwf
    set t2 := storeS inp ω (addrE stride off ir) (.r 0) t1 with ht2
    have e2 := exec_store (inp := inp) (ω := ω) (addrE stride off ir) (.r 0) t1 hawf hvwf
    have i1 : t1.regs ir = k := by rw [f1 ir hir hir4, hik]
    have n1 : t1.regs nr = N := by rw [f1 nr hnr hnr4, hnk]
    have hav : (addrE stride off ir).ev t1 = ((stride * k + off : ℕ) : ℚ) := addrE_ev _ _ _ _ k i1
    have hmem2 : t2.mem = t1.mem.update ((stride * k + off : ℕ) : ℤ) (L[k] : ℚ) := by
      rw [sm2, hav, floor_natCast_q]; simp [v1]
    have hinj : ∀ i, ((stride * i + off : ℕ) : ℤ) = ((stride * k + off : ℕ) : ℤ) → i = k := by
      intro i h
      have h' : stride * i + off = stride * k + off := by exact_mod_cast h
      have : stride * i = stride * k := by omega
      exact Nat.eq_of_mul_eq_mul_left hst this
    refine ⟨t2, .seq e1 e2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [sp2, p1, j1, encNs_take_succ L k hk, List.length_append]; ring
    · intro i hi hik1
      rw [hmem2, Finsupp.update_apply]
      split_ifs with heq
      · have := hinj i heq; subst this; rfl
      · rw [m1]; exact j2 i hi (by
          rcases Nat.lt_or_ge i k with h | h
          · exact h
          · exfalso; have : i = k := by omega
            subst this; exact heq rfl)
    · intro a ha
      rw [hmem2, Finsupp.update_apply, if_neg (ha k (by omega)), m1]
      exact j3 a (fun i hi => ha i (by omega))
    · intro r hr hr7 hri
      rw [sr2 r (hTB r hr), f1 r hr hr7]; exact j4 r hr hr7 hri
    · rw [so2, o1, j5]
    · rw [sc2, c1, j6]
    · rw [sr2 ir (hTB ir hir), i1]
    · rw [sr2 nr (hTB nr hnr), n1]
    · -- cost
      have hsz : (addrE stride off ir).SzLe t1 (A + 2) := by
        obtain ⟨hk', hsk, hst'⟩ := aux_addr stride N k off hst hk
        simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, i1]
        have e1 : ratSize ((stride : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ hst'
        have e2 : ratSize ((k : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ hk'
        have e3 : ratSize ((off : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ (by omega)
        have e4 : ratSize (((stride : ℕ) : ℚ) * ((k : ℕ) : ℚ)) ≤ A + 2 := by
          rw [← Nat.cast_mul]; exact ratSize_nat_le _ _ hsk
        exact ⟨⟨e1, e2, e1, e2⟩, e3, e4, e3⟩
      have hac := Ex.cost_le _ t1 _ hsz
      have hnodes : (addrE stride off ir).nodes = 7 := rfl
      have hop := Ex.opCost_le (addrE stride off ir) t1 ((addrE stride off ir).cost t1)
      have hav' : ratSize ((addrE stride off ir).ev t1) ≤ A + 2 := by
        rw [hav]; exact ratSize_nat_le _ _ (aux_addr2 stride N k off hk)
      have hsk := size_le_encNs L k hk
      have hvv : ratSize ((Ex.r 0).ev t1) ≤ Lb + 2 := by
        simp only [ev_r, v1, ratSize_nat]; omega
      have hop0 : (Ex.r 0).opCost t1 ((Ex.r 0).cost t1) = 0 := rfl
      have := aux_rdnats Lb A
      have h1' : (Nat.size L[k] + 1) ^ 2 ≤ (Lb + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hnodes] at hac
      rw [scost2]
      omega
  have hJ0 : J 0 s := ⟨by simp [encNs], fun i _ h => absurd h (by omega),
    fun a _ => rfl, fun r _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨s', ex, hJ, hiN, hnN, hcost⟩ := for_spec ir nr hir hnr hne N _ J _ hstJ hbody s hJ0 hh hN
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
  refine ⟨s', ex, fun i hi => j2 i hi hi, fun a ha => j3 a ha, ?_, j4, hnN, j5, j6, ?_, ?_⟩
  · rw [j1, List.take_length]
  · rw [ex.halted, hh]
  · have : N * (300 * (Lb + A + 3) ^ 2 + 4 * Nat.size N + 26) ≤
        (N + 1) * (300 * (Lb + A + 3) ^ 2 + 4 * Nat.size N + 26) := by nlinarith
    rw [← hNdef]
    omega

/-- Generic cubic bound for the array loops. -/
theorem loop_cost_le (N Lb T off : ℕ) (hN : N ≤ T) (hL : Lb ≤ T) (hoff : off ≤ 7) :
    (N + 1) * (300 * (Lb + Nat.size (8 * N + off) + 3) ^ 2 + 4 * Nat.size N + 26) +
      3 * Nat.size N + 11 ≤ 40000 * (T + 1) ^ 3 := by
  have h1 := size_le_self (8 * N + off)
  have h2 := size_le_self N
  set X := Lb + Nat.size (8 * N + off) + 3 with hX
  have hX' : X ≤ 10 * (T + 1) := by omega
  have hX2 : X ^ 2 ≤ 100 * (T + 1) ^ 2 := by
    calc X ^ 2 ≤ (10 * (T + 1)) ^ 2 := Nat.pow_le_pow_left hX' 2
      _ = 100 * (T + 1) ^ 2 := by ring
  have hin : 300 * X ^ 2 + 4 * Nat.size N + 26 ≤ 30030 * (T + 1) ^ 2 := by nlinarith
  have hm : (N + 1) * (300 * X ^ 2 + 4 * Nat.size N + 26) ≤ (T + 1) * (30030 * (T + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) hin
  nlinarith

/-- Parser of the arrival input. -/
def readArr : St :=
  .seq RN (.seq (sSet 10 (.r 0)) (.seq (rdRats 7 10 8 0) (.seq RN (.seq (sSet 11 (.r 0))
    (.seq (sSet 12 (.add (.r 0) (.c 1))) (.seq (rdRats 8 12 8 1) (rdNats 9 11 8 2)))))))

theorem drop_after {inp : List Bool} {p : ℕ} {a r : List Bool} (h : inp.drop p = a ++ r) :
    inp.drop (p + a.length) = r := by
  rw [← List.drop_drop, h, List.drop_left]

theorem cost_set_r (k : ℕ) (t : State) : (Ex.r k).cost t = 6 + ratSize (t.regs k) := rfl

theorem cost_set_add1 (t : State) :
    (Ex.add (.r 0) (.c 1)).cost t = 8 + ratSize (t.regs 0) := by
  simp [Ex.cost, Ex.opCost, Ex.isR, ratSize]; ring

theorem size_le_encNat (k : ℕ) : Nat.size k ≤ (encNat k).length := by
  rw [encNat_length]; omega

theorem aux_rn (a T : ℕ) (h : a ≤ T) : 60 * (a + 1) ^ 2 + (6 + (a + 2)) ≤ 100 * (T + 1) ^ 3 := by
  have : (a + 1) ^ 2 ≤ (T + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : (T + 1) ^ 2 ≤ (T + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem readArr_spec (inp : List Bool) (ω : ℕ → Bool) (m j : ℕ) (b : Fin m → ℚ)
    (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = OnlineSelfishLB.arrivalCode m j b pre past ++ rest)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω readArr s s' ∧ s'.regs 10 = m ∧ s'.regs 11 = j ∧
      (∀ i : Fin m, s'.mem ((8 * i.val : ℕ) : ℤ) = b i) ∧
      (∀ l : Fin (j + 1), s'.mem ((8 * l.val + 1 : ℕ) : ℤ) = pre l) ∧
      (∀ l : Fin j, s'.mem ((8 * l.val + 2 : ℕ) : ℤ) = ((past l).val : ℚ)) ∧
      s'.inPos = s.inPos + (OnlineSelfishLB.arrivalCode m j b pre past).length ∧
      (∀ r < 1000, 13 ≤ r → s'.regs r = s.regs r) ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.halted = false ∧
      s'.cost ≤ s.cost + 200000 * ((OnlineSelfishLB.arrivalCode m j b pre past).length + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set Lb := List.ofFn b with hLb
  set Lp := List.ofFn pre with hLp
  set Lq := (List.ofFn past).map Fin.val with hLq
  have hcode : OnlineSelfishLB.arrivalCode m j b pre past =
      encNat m ++ (encRats Lb ++ (encNat j ++ (encRats Lp ++ encNs Lq))) := by
    simp only [OnlineSelfishLB.arrivalCode, encNs, hLq, List.flatMap_map, List.append_assoc]
    rfl
  set T := (OnlineSelfishLB.arrivalCode m j b pre past).length with hT
  have hTlen : T = (encNat m).length + (encRats Lb).length + (encNat j).length +
      (encRats Lp).length + (encNs Lq).length := by
    rw [hT, hcode]; simp only [List.length_append]; ring
  have hin0 : inp.drop s.inPos = encNat m ++ (encRats Lb ++ (encNat j ++ (encRats Lp ++
      (encNs Lq ++ rest)))) := by
    rw [hin, hcode]; simp only [List.append_assoc]
  -- RN m
  obtain ⟨s1, e1, v1, p1, f1, m1, o1, c1, h1, cost1⟩ := RN_spec inp ω m _ s hin0 hh
  have hin1 := drop_after hin0; rw [← p1] at hin1
  -- r10 := m
  have w0 : (Ex.r 0).wf TB := hTB 0 (by norm_num)
  obtain ⟨_, v2, fr2, m2, p2, o2, c2, hl2, cost2⟩ := setS_spec inp ω 10 (.r 0) s1 w0
    (hTB 10 (by norm_num))
  set s2 := setS inp ω 10 (.r 0) s1 with hs2
  have e2 : Exec inp ω (sSet 10 (.r 0)) s1 s2 := exec_set 10 _ s1 w0 (hTB 10 (by norm_num))
  have hin2 : inp.drop s2.inPos = encRats Lb ++ (encNat j ++ (encRats Lp ++ (encNs Lq ++ rest))) := by
    rw [p2]; exact hin1
  have r2 : s2.regs 10 = (Lb.length : ℚ) := by
    rw [v2]; simp [v1, hLb]
  -- rdRats b
  obtain ⟨s3, e3, mb3, mf3, p3, f3, n3, o3, c3, h3, cost3⟩ := rdRats_spec inp ω 7 10 8 0
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) Lb _ s2 hin2
    (by rw [hl2, h1, hh]) r2
  have hin3 := drop_after hin2; rw [← p3] at hin3
  -- RN j
  obtain ⟨s4, e4, v4, p4, f4, m4, o4, c4, h4, cost4⟩ := RN_spec inp ω j _ s3 hin3 h3
  have hin4 := drop_after hin3; rw [← p4] at hin4
  -- r11 := j
  obtain ⟨_, v5, fr5, m5, p5, o5, c5, hl5, cost5⟩ := setS_spec inp ω 11 (.r 0) s4 w0
    (hTB 11 (by norm_num))
  set s5 := setS inp ω 11 (.r 0) s4 with hs5
  have e5 : Exec inp ω (sSet 11 (.r 0)) s4 s5 := exec_set 11 _ s4 w0 (hTB 11 (by norm_num))
  -- r12 := j + 1
  have wa : (Ex.add (.r 0) (.c 1)).wf TB := ⟨hTB 0 (by norm_num), trivial⟩
  obtain ⟨_, v6, fr6, m6, p6, o6, c6, hl6, cost6⟩ := setS_spec inp ω 12 (.add (.r 0) (.c 1)) s5
    wa (hTB 12 (by norm_num))
  set s6 := setS inp ω 12 (.add (.r 0) (.c 1)) s5 with hs6
  have e6 : Exec inp ω (sSet 12 (.add (.r 0) (.c 1))) s5 s6 :=
    exec_set 12 _ s5 wa (hTB 12 (by norm_num))
  have r50 : s5.regs 0 = j := by rw [fr5 0 (hTB 0 (by norm_num)) (by norm_num), v4]
  have hin6 : inp.drop s6.inPos = encRats Lp ++ (encNs Lq ++ rest) := by
    rw [p6, p5]; exact hin4
  have r6 : s6.regs 12 = (Lp.length : ℚ) := by
    rw [v6]; simp [r50, hLp]
  -- rdRats pre
  obtain ⟨s7, e7, mb7, mf7, p7, f7, n7, o7, c7, h7, cost7⟩ := rdRats_spec inp ω 8 12 8 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Lp _ s6
    hin6 (by rw [hl6, hl5, h4, h3]) r6
  have hin7 := drop_after hin6; rw [← p7] at hin7
  have r7 : s7.regs 11 = (Lq.length : ℚ) := by
    rw [f7 11 (by norm_num) (by norm_num) (by norm_num), fr6 11 (hTB 11 (by norm_num))
      (by norm_num), v5]
    simp [v4, hLq]
  -- rdNats past
  obtain ⟨s8, e8, mb8, mf8, p8, f8, n8, o8, c8, h8, cost8⟩ := rdNats_spec inp ω 9 11 8 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Lq _ s7
    hin7 h7 r7
  -- frames
  have reg_chain : ∀ r < 1000, 13 ≤ r → s8.regs r = s.regs r := by
    intro r hr h13
    rw [f8 r hr (by omega) (by omega), f7 r hr (by omega) (by omega),
      fr6 r (hTB r hr) (by omega), fr5 r (hTB r hr) (by omega), f4 r hr (by omega),
      f3 r hr (by omega) (by omega), fr2 r (hTB r hr) (by omega), f1 r hr (by omega)]
  refine ⟨s8, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 e8)))))), ?_, ?_, ?_,
    ?_, ?_, ?_, reg_chain, ?_, ?_, h8, ?_⟩
  · rw [f8 10 (by norm_num) (by norm_num) (by norm_num), f7 10 (by norm_num) (by norm_num)
      (by norm_num), fr6 10 (hTB 10 (by norm_num)) (by norm_num),
      fr5 10 (hTB 10 (by norm_num)) (by norm_num), f4 10 (by norm_num) (by norm_num), n3]
    simp [hLb]
  · rw [n8]; simp [hLq]
  · intro i
    have hi : i.val < Lb.length := by simp [hLb]
    have hb3 := mb3 i.val hi
    simp only [hLb, List.getElem_ofFn, Nat.add_zero] at hb3
    rw [mf8 _ (fun l _ => by push_cast; omega), mf7 _ (fun l _ => by push_cast; omega), m6, m5,
      m4]
    simpa using hb3
  · intro l
    have hl : l.val < Lp.length := by simp [hLp]; omega
    have hp7 := mb7 l.val hl
    simp only [hLp, List.getElem_ofFn] at hp7
    rw [mf8 _ (fun l' _ => by push_cast; omega)]
    simpa using hp7
  · intro l
    have hl : l.val < Lq.length := by simp [hLq]
    have hq8 := mb8 l.val hl
    simp only [hLq, List.getElem_map, List.getElem_ofFn] at hq8
    simpa using hq8
  · rw [p8, p7, p6, p5, p4, p3, p2, p1, hTlen]; ring
  · rw [o8, o7, o6, o5, o4, o3, o2, o1]
  · rw [c8, c7, c6, c5, c4, c3, c2, c1]
  · -- cost
    have hLbT : (encRats Lb).length ≤ T := by omega
    have hLpT : (encRats Lp).length ≤ T := by omega
    have hLqT : (encNs Lq).length ≤ T := by omega
    have hNb := length_le_encRats Lb
    have hNp := length_le_encRats Lp
    have hNq := length_le_encNs Lq
    have hb3 := loop_cost_le Lb.length (encRats Lb).length T 0 (by omega) hLbT (by norm_num)
    have hb7 := loop_cost_le Lp.length (encRats Lp).length T 1 (by omega) hLpT (by norm_num)
    have hb8 := loop_cost_le Lq.length (encNs Lq).length T 2 (by omega) hLqT (by norm_num)
    have sm := size_le_encNat m
    have sj := size_le_encNat j
    have a1 := aux_rn (Nat.size m) T (by omega)
    have a2 := aux_rn (Nat.size j) T (by omega)
    have c2' : s2.cost = s1.cost + (6 + (Nat.size m + 2)) := by
      rw [cost2, cost_set_r, v1, ratSize_nat]
    have c5' : s5.cost = s4.cost + (6 + (Nat.size j + 2)) := by
      rw [cost5, cost_set_r, v4, ratSize_nat]
    have c6' : s6.cost = s5.cost + (8 + (Nat.size j + 2)) := by
      rw [cost6, cost_set_add1, r50, ratSize_nat]
    have hT3 : (T + 1) ^ 2 ≤ (T + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hT1 : 1 ≤ (T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hsT : Nat.size j ≤ T := by omega
    simp only [Nat.mul_zero, Nat.add_zero] at cost3 hb3
    omega

/-- Parser of the payment input. -/
def readPay : St :=
  .seq RN (.seq (sSet 10 (.r 0)) (.seq (rdRats 7 10 8 0) (.seq RN (.seq (sSet 11 (.r 0))
    (rdRats 8 11 8 1)))))

theorem readPay_spec (inp : List Bool) (ω : ℕ → Bool) (m n : ℕ) (b : Fin m → ℚ)
    (p : Fin n → ℚ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = OnlineSelfishLB.paymentCode m n b p ++ rest)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω readPay s s' ∧ s'.regs 10 = m ∧ s'.regs 11 = n ∧
      (∀ i : Fin m, s'.mem ((8 * i.val : ℕ) : ℤ) = b i) ∧
      (∀ l : Fin n, s'.mem ((8 * l.val + 1 : ℕ) : ℤ) = p l) ∧
      s'.inPos = s.inPos + (OnlineSelfishLB.paymentCode m n b p).length ∧
      (∀ r < 1000, 13 ≤ r → s'.regs r = s.regs r) ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.halted = false ∧
      s'.cost ≤ s.cost + 200000 * ((OnlineSelfishLB.paymentCode m n b p).length + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set Lb := List.ofFn b with hLb
  set Lp := List.ofFn p with hLp
  have hcode : OnlineSelfishLB.paymentCode m n b p =
      encNat m ++ (encRats Lb ++ (encNat n ++ encRats Lp)) := by
    simp only [OnlineSelfishLB.paymentCode, List.append_assoc]
    rfl
  set T := (OnlineSelfishLB.paymentCode m n b p).length with hT
  have hTlen : T = (encNat m).length + (encRats Lb).length + (encNat n).length +
      (encRats Lp).length := by
    rw [hT, hcode]; simp only [List.length_append]; ring
  have hin0 : inp.drop s.inPos = encNat m ++ (encRats Lb ++ (encNat n ++ (encRats Lp ++ rest))) := by
    rw [hin, hcode]; simp only [List.append_assoc]
  obtain ⟨s1, e1, v1, p1, f1, m1, o1, c1, h1, cost1⟩ := RN_spec inp ω m _ s hin0 hh
  have hin1 := drop_after hin0; rw [← p1] at hin1
  have w0 : (Ex.r 0).wf TB := hTB 0 (by norm_num)
  obtain ⟨_, v2, fr2, m2, p2, o2, c2, hl2, cost2⟩ := setS_spec inp ω 10 (.r 0) s1 w0
    (hTB 10 (by norm_num))
  set s2 := setS inp ω 10 (.r 0) s1 with hs2
  have e2 : Exec inp ω (sSet 10 (.r 0)) s1 s2 := exec_set 10 _ s1 w0 (hTB 10 (by norm_num))
  have hin2 : inp.drop s2.inPos = encRats Lb ++ (encNat n ++ (encRats Lp ++ rest)) := by
    rw [p2]; exact hin1
  have r2 : s2.regs 10 = (Lb.length : ℚ) := by
    rw [v2]; simp [v1, hLb]
  obtain ⟨s3, e3, mb3, mf3, p3, f3, n3, o3, c3, h3, cost3⟩ := rdRats_spec inp ω 7 10 8 0
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) Lb _ s2 hin2
    (by rw [hl2, h1, hh]) r2
  have hin3 := drop_after hin2; rw [← p3] at hin3
  obtain ⟨s4, e4, v4, p4, f4, m4, o4, c4, h4, cost4⟩ := RN_spec inp ω n _ s3 hin3 h3
  have hin4 := drop_after hin3; rw [← p4] at hin4
  obtain ⟨_, v5, fr5, m5, p5, o5, c5, hl5, cost5⟩ := setS_spec inp ω 11 (.r 0) s4 w0
    (hTB 11 (by norm_num))
  set s5 := setS inp ω 11 (.r 0) s4 with hs5
  have e5 : Exec inp ω (sSet 11 (.r 0)) s4 s5 := exec_set 11 _ s4 w0 (hTB 11 (by norm_num))
  have hin5 : inp.drop s5.inPos = encRats Lp ++ rest := by rw [p5]; exact hin4
  have r5 : s5.regs 11 = (Lp.length : ℚ) := by rw [v5]; simp [v4, hLp]
  obtain ⟨s6, e6, mb6, mf6, p6, f6, n6, o6, c6, h6, cost6⟩ := rdRats_spec inp ω 8 11 8 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Lp _ s5
    hin5 (by rw [hl5, h4, h3]) r5
  refine ⟨s6, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 e6)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, h6, ?_⟩
  · rw [f6 10 (by norm_num) (by norm_num) (by norm_num), fr5 10 (hTB 10 (by norm_num))
      (by norm_num), f4 10 (by norm_num) (by norm_num), n3]
    simp [hLb]
  · rw [n6]; simp [hLp]
  · intro i
    have hi : i.val < Lb.length := by simp [hLb]
    have hb3 := mb3 i.val hi
    simp only [hLb, List.getElem_ofFn, Nat.add_zero] at hb3
    rw [mf6 _ (fun l _ => by push_cast; omega), m5, m4]
    simpa using hb3
  · intro l
    have hl : l.val < Lp.length := by simp [hLp]
    have hp6 := mb6 l.val hl
    simp only [hLp, List.getElem_ofFn] at hp6
    simpa using hp6
  · rw [p6, p5, p4, p3, p2, p1, hTlen]; ring
  · intro r hr h13
    rw [f6 r hr (by omega) (by omega), fr5 r (hTB r hr) (by omega), f4 r hr (by omega),
      f3 r hr (by omega) (by omega), fr2 r (hTB r hr) (by omega), f1 r hr (by omega)]
  · rw [o6, o5, o4, o3, o2, o1]
  · rw [c6, c5, c4, c3, c2, c1]
  · have hLbT : (encRats Lb).length ≤ T := by omega
    have hLpT : (encRats Lp).length ≤ T := by omega
    have hNb := length_le_encRats Lb
    have hNp := length_le_encRats Lp
    have hb3 := loop_cost_le Lb.length (encRats Lb).length T 0 (by omega) hLbT (by norm_num)
    have hb6 := loop_cost_le Lp.length (encRats Lp).length T 1 (by omega) hLpT (by norm_num)
    have sm := size_le_encNat m
    have sn := size_le_encNat n
    have a1 := aux_rn (Nat.size m) T (by omega)
    have a2 := aux_rn (Nat.size n) T (by omega)
    have c2' : s2.cost = s1.cost + (6 + (Nat.size m + 2)) := by
      rw [cost2, cost_set_r, v1, ratSize_nat]
    have c5' : s5.cost = s4.cost + (6 + (Nat.size n + 2)) := by
      rw [cost5, cost_set_r, v4, ratSize_nat]
    have hT1 : 1 ≤ (T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at cost3 hb3
    omega

end RamKit

end

-- ===== Solutions.Work.CertA =====
section
open OnlineSelfishLB Finset

namespace CMProof

/-! ## Exponents of rounded speeds -/

theorem two_zpow_pos' (z : ℤ) : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z

theorem roundSpeed_eq (s : ℝ) : roundSpeed s = (2 : ℝ) ^ Int.log 2 s := rfl

theorem roundSpeed_pos (s : ℝ) : 0 < roundSpeed s := two_zpow_pos' _

theorem roundSpeed_le {s : ℝ} (hs : 0 < s) : roundSpeed s ≤ s := by
  have := Int.zpow_log_le_self (b := 2) (by norm_num) hs
  simpa [roundSpeed] using this

theorem lt_two_roundSpeed (s : ℝ) : s < 2 * roundSpeed s := by
  have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) s
  rw [zpow_add_one₀ (by norm_num)] at this
  simp only [Nat.cast_ofNat] at this
  rw [roundSpeed]; linarith

/-- `2^x ≤ s ↔ x ≤ log₂ s`. -/
theorem zpow_le_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : (2 : ℝ) ^ x ≤ s ↔ x ≤ Int.log 2 s := by
  have := Int.zpow_le_iff_le_log (b := 2) (by norm_num) (x := x) hs
  simpa using this

/-- `s ≤ 2^x ↔ clog₂ s ≤ x`. -/
theorem le_zpow_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : s ≤ (2 : ℝ) ^ x ↔ Int.clog 2 s ≤ x := by
  have := Int.le_zpow_iff_clog_le (b := 2) (by norm_num) (x := x) hs
  simpa using this

theorem zpow_le_zpow_iff' (x y : ℤ) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y ↔ x ≤ y :=
  zpow_le_zpow_iff_right₀ (by norm_num)

theorem zpow_lt_zpow_iff' (x y : ℤ) : (2 : ℝ) ^ x < (2 : ℝ) ^ y ↔ x < y :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

variable {m : ℕ}

/-- Exponent of the rounded speed of machine `i`. -/
noncomputable def ex (b : Fin m → ℝ) (i : Fin m) : ℤ := Int.log 2 (b i)

/-- Exponent of the rounded top speed. -/
noncomputable def topEx (b : Fin m → ℝ) : ℤ := Int.log 2 (⨆ i, b i)

theorem roundSpeed_b (b : Fin m → ℝ) (i : Fin m) : roundSpeed (b i) = (2 : ℝ) ^ ex b i := rfl

theorem topSpeed_eq (b : Fin m → ℝ) : topSpeed b = (2 : ℝ) ^ topEx b := rfl

theorem exists_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, b i0 = ⨆ i, b i := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciSup_of_finite

theorem le_sup_b (b : Fin m → ℝ) (i : Fin m) : b i ≤ ⨆ i, b i :=
  le_ciSup (Finite.bddAbove_range b) i

theorem ex_le_top (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) : ex b i ≤ topEx b :=
  Int.log_mono_right (hb i) (le_sup_b b i)

theorem exists_ex_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, ex b i0 = topEx b := by
  obtain ⟨i0, h⟩ := exists_top hm b
  exact ⟨i0, by simp [ex, topEx, h]⟩

theorem sup_pos (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) : 0 < ⨆ i, b i := by
  obtain ⟨i0, h⟩ := exists_top hm b
  rw [← h]; exact hb i0

/-- `b i < 2^(ex i + 1)`. -/
theorem b_lt (b : Fin m → ℝ) (i : Fin m) : b i < (2 : ℝ) ^ (ex b i + 1) := by
  have := lt_two_roundSpeed (b i)
  rw [zpow_add_one₀ (by norm_num), roundSpeed_b] at *
  linarith

theorem two_ex_le (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) : (2 : ℝ) ^ ex b i ≤ b i :=
  roundSpeed_le (hb i)

theorem sup_lt (b : Fin m → ℝ) : (⨆ i, b i) < (2 : ℝ) ^ (topEx b + 1) := by
  have := lt_two_roundSpeed (⨆ i, b i)
  rw [zpow_add_one₀ (by norm_num)]
  simp only [roundSpeed] at this
  unfold topEx; linarith

theorem groupSpeed_eq (b : Fin m → ℝ) (k : ℕ) :
    groupSpeed b k = (2 : ℝ) ^ (topEx b - ((k - 1 : ℕ) : ℤ)) := by
  rw [groupSpeed, topSpeed_eq, zpow_sub₀ (by norm_num)]
  simp

theorem groupSpeed_pos (b : Fin m → ℝ) (k : ℕ) : 0 < groupSpeed b k := by
  rw [groupSpeed_eq]; exact two_zpow_pos' _

theorem mem_feasibleSet (b : Fin m → ℝ) (k : ℕ) (i : Fin m) :
    i ∈ feasibleSet b k ↔ topEx b - ((k - 1 : ℕ) : ℤ) ≤ ex b i := by
  unfold feasibleSet
  simp only [mem_filter, mem_univ, true_and]
  rw [groupSpeed_eq, roundSpeed_b, zpow_le_zpow_iff']

theorem levelCap_eq (b : Fin m → ℝ) (k : ℕ) :
    levelCap b k = ∑ i ∈ feasibleSet b k, (2 : ℝ) ^ ex b i := rfl

theorem levelCap_nonneg (b : Fin m → ℝ) (k : ℕ) : 0 ≤ levelCap b k :=
  Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)

/-- The level cap contains a machine of rounded speed `2^E`, hence `r_k ≤ 2^E ≤ S_k`. -/
theorem top_le_levelCap (hm : 0 < m) (b : Fin m → ℝ) (k : ℕ) :
    (2 : ℝ) ^ topEx b ≤ levelCap b k := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  have hmem : i0 ∈ feasibleSet b k := by
    rw [mem_feasibleSet, h0]; omega
  rw [levelCap_eq, ← h0]
  exact Finset.single_le_sum (f := fun i => (2 : ℝ) ^ ex b i)
    (fun i _ => (two_zpow_pos' _).le) hmem

theorem groupSpeed_le_levelCap (hm : 0 < m) (b : Fin m → ℝ) (k : ℕ) :
    groupSpeed b k ≤ levelCap b k := by
  refine le_trans ?_ (top_le_levelCap hm b k)
  rw [groupSpeed_eq, zpow_le_zpow_iff']; omega

/-! ## The certificate test: monotonicity in `T`, domination, shift -/

theorem certOK_mono_T (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l < j, 0 ≤ p l)
    {T T' : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T') (h : certOK b p j T) : certOK b p j T' := by
  obtain ⟨h0, hk⟩ := h
  refine ⟨fun l hl => le_trans (h0 l hl)
      (mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b 1).le), ?_⟩
  intro k hk1 hkK
  have hsub : (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l) ⊆
      (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) := by
    intro l hl
    simp only [mem_filter, mem_range] at hl ⊢
    refine ⟨hl.1, lt_of_le_of_lt ?_ hl.2⟩
    exact mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b _).le
  calc ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l
      ≤ ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro l hl _
        simp only [mem_filter, mem_range] at hl
        exact hp l hl.1
    _ ≤ T * levelCap b k := hk k hk1 hkK
    _ ≤ T' * levelCap b k := mul_le_mul_of_nonneg_right hTT (levelCap_nonneg b k)

/-- Domination: raising rounded speeds keeps the test passing. -/
theorem certOK_dom (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (h : certOK b p j T) : certOK b' p j T := by
  obtain ⟨h0, hk⟩ := h
  have hE : topEx b ≤ topEx b' := by
    obtain ⟨i0, h0'⟩ := exists_ex_top hm b
    rw [← h0']; exact le_trans (hex i0) (ex_le_top b' hb' i0)
  have hg1 : groupSpeed b 1 ≤ groupSpeed b' 1 := by
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (h0 l hl) (mul_le_mul_of_nonneg_right hg1 hT), ?_⟩
  intro k hk1 hkK
  set d := topEx b' - topEx b with hd
  by_cases hkd : (k : ℤ) ≤ d
  · -- every earlier job is at most `r_1 T ≤ r'_{k+1} T`: the sum is empty
    have hempty : (range j).filter (fun l => groupSpeed b' (k + 1) * T < p l) = ∅ := by
      ext l
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hl
      refine le_trans (h0 l hl) (mul_le_mul_of_nonneg_right ?_ hT)
      rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']
      push_cast; omega
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg hT (levelCap_nonneg b' k)
  · push Not at hkd
    set k' := k - d.toNat with hk'
    have hk'1 : 1 ≤ k' := by omega
    have hg : groupSpeed b' (k + 1) = groupSpeed b (k' + 1) := by
      rw [groupSpeed_eq, groupSpeed_eq]; congr 1; push_cast; omega
    have hcap : levelCap b k' ≤ levelCap b' k := by
      rw [levelCap_eq, levelCap_eq]
      calc ∑ i ∈ feasibleSet b k', (2 : ℝ) ^ ex b i
          ≤ ∑ i ∈ feasibleSet b k', (2 : ℝ) ^ ex b' i :=
            Finset.sum_le_sum (fun i _ => (zpow_le_zpow_iff' _ _).mpr (hex i))
        _ ≤ ∑ i ∈ feasibleSet b' k, (2 : ℝ) ^ ex b' i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              rw [mem_feasibleSet] at hi ⊢
              have := hex i
              omega
            · intro i _ _; exact (two_zpow_pos' _).le
    rw [hg]
    calc ∑ l ∈ (range j).filter (fun l => groupSpeed b (k' + 1) * T < p l), p l
        ≤ T * levelCap b k' := hk k' hk'1 (by omega)
      _ ≤ T * levelCap b' k := mul_le_mul_of_nonneg_left hcap hT

/-- Shifting every exponent by `a` rescales the test by `2^a`. -/
theorem certOK_shift (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (T : ℝ) : certOK b' p j T ↔ certOK b p j ((2 : ℝ) ^ a * T) := by
  have hE : topEx b' = topEx b + a := by
    apply le_antisymm
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b'
      rw [← h0, hex i0]; have := ex_le_top b hb i0; omega
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b
      rw [← h0]; have := ex_le_top b' hb' i0; rw [hex i0] at this; omega
  have hg : ∀ k, groupSpeed b' k * T = groupSpeed b k * ((2 : ℝ) ^ a * T) := by
    intro k
    rw [groupSpeed_eq, groupSpeed_eq, ← mul_assoc, ← zpow_add₀ (by norm_num), hE]
    congr 2; ring
  have hfs : ∀ k, feasibleSet b' k = feasibleSet b k := by
    intro k; ext i
    rw [mem_feasibleSet, mem_feasibleSet, hE, hex i]; omega
  have hcap : ∀ k, T * levelCap b' k = (2 : ℝ) ^ a * T * levelCap b k := by
    intro k
    rw [levelCap_eq, levelCap_eq, hfs, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [hex i, zpow_add₀ (by norm_num)]; ring
  unfold certOK
  simp only [hg, hcap]

/-! ## The least passing exponent -/

theorem certOK_large (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hbig : ∀ l < j, p l ≤ groupSpeed b (numGroups m) * T) : certOK b p j T := by
  have hgK : ∀ k, 1 ≤ k → k ≤ numGroups m → groupSpeed b (numGroups m) ≤ groupSpeed b k := by
    intro k hk hkK
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (hbig l hl) (mul_le_mul_of_nonneg_right
    (hgK 1 le_rfl (by unfold numGroups; omega)) hT), ?_⟩
  intro k hk1 hkK
  have hempty : (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) = ∅ := by
    ext l
    simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hl
    exact le_trans (hbig l hl) (mul_le_mul_of_nonneg_right (hgK (k + 1) (by omega) hkK) hT)
  rw [hempty, Finset.sum_empty]
  exact mul_nonneg hT (levelCap_nonneg b k)

/-- The set of passing exponents. -/
def zset (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : Set ℤ := {z : ℤ | certOK b p j ((2 : ℝ) ^ z)}

theorem zset_nonempty (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    (zset b p j).Nonempty := by
  set M := ∑ l ∈ range j, |p l| with hM
  have hg := groupSpeed_pos b (numGroups m)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hpos : 0 < (M + 1) / groupSpeed b (numGroups m) := div_pos (by linarith) hg
  set z := Int.clog 2 ((M + 1) / groupSpeed b (numGroups m)) with hz
  have hz' := (le_zpow_iff hpos z).mpr le_rfl
  refine ⟨z, certOK_large hm b p j _ (two_zpow_pos' z).le ?_⟩
  intro l hl
  have h1 : p l ≤ M := by
    calc p l ≤ |p l| := le_abs_self _
      _ ≤ M := Finset.single_le_sum (f := fun l => |p l|) (fun l _ => abs_nonneg _)
          (mem_range.mpr hl)
  rw [div_le_iff₀ hg] at hz'
  linarith

theorem zset_bddBelow (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0) :
    BddBelow (zset b p j) := by
  refine ⟨Int.clog 2 (p 0 / groupSpeed b 1), ?_⟩
  intro z hz
  have h := hz.1 0 hj
  have hg := groupSpeed_pos b 1
  rw [← le_zpow_iff (div_pos hp0 hg), div_le_iff₀ hg]
  linarith

theorem certZ_mem (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp0 : 0 < p 0) : certOK b p j ((2 : ℝ) ^ certZ b p j) :=
  Int.csInf_mem (zset_nonempty hm b p j) (zset_bddBelow b p j hj hp0)

theorem certZ_le (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0) (z : ℤ)
    (hz : certOK b p j ((2 : ℝ) ^ z)) : certZ b p j ≤ z :=
  csInf_le (zset_bddBelow b p j hj hp0) hz

theorem certOK_iff_le (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) (z : ℤ) :
    certOK b p j ((2 : ℝ) ^ z) ↔ certZ b p j ≤ z := by
  have hp0 : 0 < p 0 := hp 0 hj
  constructor
  · exact certZ_le b p j hj hp0 z
  · intro h
    exact certOK_mono_T b p j (fun l hl => (hp l hl).le) (two_zpow_pos' _).le
      ((zpow_le_zpow_iff' _ _).mpr h) (certZ_mem hm b p j hj hp0)

theorem certZ_dom (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) : certZ b' p j ≤ certZ b p j := by
  apply certZ_le b' p j hj (hp 0 hj)
  exact certOK_dom hm b b' hb hb' hex p j (two_zpow_pos' _).le
    (certZ_mem hm b p j hj (hp 0 hj))

theorem certZ_shift (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp : ∀ l < j, 0 < p l) : certZ b' p j = certZ b p j - a := by
  have key : ∀ z : ℤ, certOK b' p j ((2 : ℝ) ^ z) ↔ certOK b p j ((2 : ℝ) ^ (z + a)) := by
    intro z
    rw [certOK_shift hm b b' hb hb' a hex p j, ← zpow_add₀ (by norm_num), add_comm a z]
  apply le_antisymm
  · rw [← certOK_iff_le hm b' p j hj hp, key, sub_add_cancel]
    exact certZ_mem hm b p j hj (hp 0 hj)
  · have h := certZ_mem hm b' p j hj (hp 0 hj)
    rw [key, certOK_iff_le hm b p j hj hp] at h
    omega

/-! ## Levels and feasible sets as exponent thresholds -/

theorem numGroups_pos (m : ℕ) : 1 ≤ numGroups m := by unfold numGroups; omega

theorem jobLevel_spec (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) :
    ((jobLevel b ((2 : ℝ) ^ z) p : ℕ) : ℤ) =
      max 1 (min (numGroups m : ℤ) (topEx b + 1 + z - Int.clog 2 p)) := by
  have hP : ∀ k : ℕ, p ≤ groupSpeed b k * (2 : ℝ) ^ z ↔
      Int.clog 2 p ≤ topEx b - ((k - 1 : ℕ) : ℤ) + z := by
    intro k
    rw [groupSpeed_eq, ← zpow_add₀ (by norm_num), le_zpow_iff hp]
  set t := topEx b + 1 + z - Int.clog 2 p with ht
  set K := numGroups m with hK
  have hK1 : 1 ≤ K := numGroups_pos m
  unfold jobLevel
  set G := Nat.findGreatest (fun k => p ≤ groupSpeed b k * (2 : ℝ) ^ z) K with hG
  have hGval : (G : ℤ) = if 1 ≤ t then min (K : ℤ) t else 0 := by
    by_cases h1 : 1 ≤ t
    · rw [if_pos h1]
      have : G = (min (K : ℤ) t).toNat := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, ?_, ?_⟩
        · intro _
          rw [hP]; omega
        · intro n hn hnK
          rw [hP]; omega
      rw [this]; omega
    · rw [if_neg h1]
      have : G = 0 := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, by simp, ?_⟩
        intro n hn hnK
        rw [hP]; omega
      rw [this]; simp
  have : ((max 1 G : ℕ) : ℤ) = max 1 (G : ℤ) := by push_cast; rfl
  rw [this, hGval]
  split_ifs with h1 <;> omega

/-- Feasible set of a job of size `p` under the guess `2^z`: the machines whose exponent is at
least `max(E + 1 − K, min(E, clog₂ p − z))`. -/
theorem mem_fs_level (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b ((2 : ℝ) ^ z) p) ↔
      max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 p - z)) ≤ ex b i := by
  rw [mem_feasibleSet]
  have h := jobLevel_spec b z p hp
  have hK1 := numGroups_pos m
  have hL1 : 1 ≤ jobLevel b ((2 : ℝ) ^ z) p := by
    unfold jobLevel; exact le_max_left _ _
  have : (((jobLevel b ((2 : ℝ) ^ z) p) - 1 : ℕ) : ℤ) = (jobLevel b ((2 : ℝ) ^ z) p : ℤ) - 1 := by
    omega
  rw [this, h]
  constructor <;> intro hh <;> omega

theorem jobLevel_zero (b : Fin m → ℝ) (p : ℝ) (hp : 0 < p) : jobLevel b 0 p = 1 := by
  unfold jobLevel
  have : Nat.findGreatest (fun k => p ≤ groupSpeed b k * 0) (numGroups m) = 0 := by
    rw [Nat.findGreatest_eq_zero_iff]
    intro n _ _
    simp [hp]
  rw [this]; rfl

theorem mem_fs_one (b : Fin m → ℝ) (i : Fin m) :
    i ∈ feasibleSet b 1 ↔ topEx b ≤ ex b i := by
  rw [mem_feasibleSet]; simp

/-! ## Thresholds and shares -/

theorem log_zpow_mul (a : ℤ) {x : ℝ} (hx : 0 < x) :
    Int.log 2 ((2 : ℝ) ^ a * x) = Int.log 2 x + a := by
  have hx' : 0 < (2 : ℝ) ^ a * x := mul_pos (two_zpow_pos' a) hx
  have key : ∀ k : ℤ, k ≤ Int.log 2 ((2 : ℝ) ^ a * x) ↔ k - a ≤ Int.log 2 x := by
    intro k
    rw [← zpow_le_iff hx', ← zpow_le_iff hx, zpow_sub₀ (by norm_num),
      div_le_iff₀ (two_zpow_pos' a), mul_comm]
  apply le_antisymm
  · have := (key _).mp le_rfl; omega
  · have := (key (Int.log 2 x + a)).mpr (by omega); exact this

/-- The exponent threshold of job `j`. -/
noncomputable def thr (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  if j = 0 then topEx b
  else max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 (p j) - certZ b p j))

theorem thr_le_top (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : thr b p j ≤ topEx b := by
  unfold thr; have := numGroups_pos m; split_ifs <;> omega

theorem mem_fs_cert (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b (certLam b p j) (p j)) ↔ thr b p j ≤ ex b i := by
  unfold certLam thr
  by_cases hj : j = 0
  · simp only [hj, if_true]
    rw [jobLevel_zero b _ (hj ▸ hpj), mem_fs_one]
  · simp only [hj, if_false]
    exact mem_fs_level b _ _ hpj i

/-- The feasible machines above an exponent threshold. -/
noncomputable def fsT (b : Fin m → ℝ) (θ : ℤ) : Finset (Fin m) := univ.filter (fun i => θ ≤ ex b i)

theorem fs_cert_eq (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    feasibleSet b (jobLevel b (certLam b p j) (p j)) = fsT b (thr b p j) := by
  ext i; rw [mem_fs_cert b p j hpj]; simp [fsT]

/-- Total rounded speed above a threshold. -/
noncomputable def capT (b : Fin m → ℝ) (θ : ℤ) : ℝ := ∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i

theorem capT_pos (hm : 0 < m) (b : Fin m → ℝ) (θ : ℤ) (hθ : θ ≤ topEx b) : 0 < capT b θ := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  apply Finset.sum_pos (fun i _ => two_zpow_pos' _)
  exact ⟨i0, by simp [fsT]; omega⟩

theorem certFrac_eq (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    certFrac b p j i =
      if thr b p j ≤ ex b i then (2 : ℝ) ^ ex b i / capT b (thr b p j) else 0 := by
  unfold certFrac propShare
  rw [fs_cert_eq b p j hpj]
  simp only [fsT, mem_filter, mem_univ, true_and]
  rfl

theorem certFrac_nonneg (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    0 ≤ certFrac b p j i := by
  rw [certFrac_eq b p j hpj]
  split_ifs
  · exact div_nonneg (two_zpow_pos' _).le
      (Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le))
  · exact le_rfl

theorem certFrac_sum (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    ∑ i, certFrac b p j i = 1 := by
  simp_rw [certFrac_eq b p j hpj]
  rw [← Finset.sum_filter]
  have : univ.filter (fun i => thr b p j ≤ ex b i) = fsT b (thr b p j) := rfl
  rw [this, ← Finset.sum_div]
  exact div_self (capT_pos hm b _ (thr_le_top b p j)).ne'

/-! ## Dependence on the earlier sizes only -/

theorem certOK_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) (T : ℝ) :
    certOK b p j T ↔ certOK b q j T := by
  unfold certOK
  have hs : ∀ k, ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l =
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < q l), q l := by
    intro k
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    rw [h l (mem_range.mp hl)]
  simp only [hs]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => h l hl ▸ h0 l hl, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => (h l hl).symm ▸ h0 l hl, h1⟩

theorem certZ_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) :
    certZ b p j = certZ b q j := by
  unfold certZ
  congr 1
  ext z
  exact certOK_congr b p q j h _

theorem thr_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l ≤ j, p l = q l) :
    thr b p j = thr b q j := by
  unfold thr
  rw [certZ_congr b p q j (fun l hl => h l hl.le), h j le_rfl]

theorem certFrac_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l ≤ j, p l = q l) :
    certFrac b p j = certFrac b q j := by
  unfold certFrac certLam
  rw [certZ_congr b p q j (fun l hl => h l hl.le), h j le_rfl]

/-! ## Machine-side monotonicity of one job's share -/

theorem topEx_mono (hm : 0 < m) (b b' : Fin m → ℝ) (hb' : ∀ i, 0 < b' i)
    (hex : ∀ i, ex b i ≤ ex b' i) : topEx b ≤ topEx b' := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  rw [← h0]; exact le_trans (hex i0) (ex_le_top b' hb' i0)

theorem certFrac_machine_mono (hm : 0 < m) (β β' : Fin m → ℝ) (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (istar : Fin m) (a : ℤ) (ha : 0 ≤ a)
    (hs : ex β' istar = ex β istar + a) (ho : ∀ i, i ≠ istar → ex β' i = ex β i)
    (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l ≤ j, 0 < p l) :
    certFrac β p j istar ≤ certFrac β' p j istar := by
  have hpj : 0 < p j := hp j le_rfl
  have hdom : ∀ i, ex β i ≤ ex β' i := by
    intro i; by_cases hi : i = istar
    · subst hi; omega
    · rw [ho i hi]
  have hE := topEx_mono hm β β' hβ' hdom
  have hEcase : ex β' istar = topEx β' ∨ topEx β' = topEx β := by
    by_cases h : ex β' istar = topEx β'
    · exact Or.inl h
    · right
      obtain ⟨i0, h0⟩ := exists_ex_top hm β'
      have hi0 : i0 ≠ istar := by rintro rfl; exact h h0
      have := ex_le_top β hβ i0
      rw [ho i0 hi0] at h0
      omega
  have hK := numGroups_pos m
  -- bounds on the new exponent
  have hz : 0 < j → certZ β' p j ≤ certZ β p j ∧ certZ β p j - a ≤ certZ β' p j := by
    intro hj
    have hpl : ∀ l < j, 0 < p l := fun l hl => hp l hl.le
    refine ⟨certZ_dom hm β β' hβ hβ' hdom p j hj hpl, ?_⟩
    set γ : Fin m → ℝ := fun i => (2 : ℝ) ^ a * β i with hγ
    have hγpos : ∀ i, 0 < γ i := fun i => mul_pos (two_zpow_pos' a) (hβ i)
    have hexγ : ∀ i, ex γ i = ex β i + a := fun i => log_zpow_mul a (hβ i)
    have h1 := certZ_shift hm β γ hβ hγpos a hexγ p j hj hpl
    have h2 := certZ_dom hm β' γ hβ' hγpos (fun i => by
      rw [hexγ i]; by_cases hi : i = istar
      · subst hi; omega
      · rw [ho i hi]; omega) p j hj hpl
    omega
  have hthr : thr β p j ≤ thr β' p j := by
    unfold thr
    by_cases hj : j = 0
    · simp [hj, hE]
    · simp only [hj, if_false]
      have := (hz (Nat.pos_of_ne_zero hj)).1
      omega
  have hmem : thr β p j ≤ ex β istar → thr β' p j ≤ ex β' istar := by
    intro h
    have htop := thr_le_top β' p j
    rcases hEcase with h1 | h1
    · omega
    · unfold thr at h ⊢
      by_cases hj : j = 0
      · simp only [hj, if_true] at h ⊢; omega
      · simp only [hj, if_false] at h ⊢
        have := (hz (Nat.pos_of_ne_zero hj)).2
        omega
  by_cases hin : thr β p j ≤ ex β istar
  · have hin' := hmem hin
    rw [certFrac_eq β p j hpj, certFrac_eq β' p j hpj, if_pos hin, if_pos hin']
    set C := capT β (thr β p j) with hC
    set C' := capT β' (thr β' p j) with hC'
    have hm1 : istar ∈ fsT β (thr β p j) := by simp [fsT]; exact hin
    have hm2 : istar ∈ fsT β' (thr β' p j) := by simp [fsT]; exact hin'
    have hCsplit : C = (2 : ℝ) ^ ex β istar +
        ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
      rw [hC, capT]; exact (Finset.add_sum_erase _ _ hm1).symm
    have hC'split : C' = (2 : ℝ) ^ ex β' istar +
        ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i := by
      rw [hC', capT]; exact (Finset.add_sum_erase _ _ hm2).symm
    have hrest : ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i ≤
        ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
      calc ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i
          = ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β i := by
            apply Finset.sum_congr rfl; intro i hi
            rw [ho i (Finset.ne_of_mem_erase hi)]
        _ ≤ ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              simp only [Finset.mem_erase, fsT, mem_filter, mem_univ, true_and] at hi ⊢
              refine ⟨hi.1, ?_⟩
              have := ho i hi.1
              omega
            · intro i _ _; exact (two_zpow_pos' _).le
    set A := (2 : ℝ) ^ ex β istar
    set A' := (2 : ℝ) ^ ex β' istar
    set R := ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i
    have hA : 0 < A := two_zpow_pos' _
    have hAA : A ≤ A' := (zpow_le_zpow_iff' _ _).mpr (hdom istar)
    have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)
    have hCpos : 0 < C := by rw [hCsplit]; linarith
    have hC'pos : 0 < C' := capT_pos hm β' _ (thr_le_top β' p j)
    rw [div_le_div_iff₀ hCpos hC'pos]
    have : C' ≤ A' + R := by rw [hC'split]; linarith
    rw [hCsplit]
    nlinarith
  · rw [certFrac_eq β p j hpj, if_neg hin]
    exact certFrac_nonneg β' p j hpj istar

/-! ## Job-side monotonicity: averages over shrinking feasible sets -/

theorem avg_anti (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (θ θ' : ℤ) (h : θ ≤ θ')
    (hpos : 0 < capT b θ') :
    (∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i / b i) / capT b θ' ≤
      (∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i / b i) / capT b θ := by
  have hsub : fsT b θ' ⊆ fsT b θ := by
    intro i hi; simp only [fsT, mem_filter, mem_univ, true_and] at hi ⊢; omega
  set μ := (2 : ℝ) ^ (-θ') with hμ
  have hμpos : 0 < μ := two_zpow_pos' _
  set N' := ∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i / b i
  set W' := capT b θ'
  set NR := ∑ i ∈ fsT b θ \ fsT b θ', (2 : ℝ) ^ ex b i / b i
  set WR := ∑ i ∈ fsT b θ \ fsT b θ', (2 : ℝ) ^ ex b i
  have hN : ∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i / b i = NR + N' := (Finset.sum_sdiff hsub).symm
  have hW : capT b θ = WR + W' := (Finset.sum_sdiff hsub).symm
  have hN'le : N' ≤ μ * W' := by
    rw [show W' = ∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [fsT, mem_filter, mem_univ, true_and] at hi
    have hbi : (2 : ℝ) ^ θ' ≤ b i :=
      le_trans ((zpow_le_zpow_iff' _ _).mpr hi) (two_ex_le b hb i)
    rw [div_le_iff₀ (hb i)]
    have : μ * (2 : ℝ) ^ θ' = 1 := by
      rw [hμ, ← zpow_add₀ (by norm_num)]; simp
    have h2 := two_zpow_pos' (ex b i)
    have h1 : 1 ≤ μ * b i := by rw [← this]; exact mul_le_mul_of_nonneg_left hbi hμpos.le
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hNRge : μ * WR ≤ NR := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_sdiff, fsT, mem_filter, mem_univ, true_and, not_le] at hi
    have hbi : b i < (2 : ℝ) ^ θ' :=
      lt_of_lt_of_le (b_lt b i) ((zpow_le_zpow_iff' _ _).mpr (by omega))
    rw [le_div_iff₀ (hb i)]
    have : μ * (2 : ℝ) ^ θ' = 1 := by
      rw [hμ, ← zpow_add₀ (by norm_num)]; simp
    have h2 := two_zpow_pos' (ex b i)
    have h1 : μ * b i ≤ 1 := by rw [← this]; exact mul_le_mul_of_nonneg_left hbi.le hμpos.le
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hWR : 0 ≤ WR := Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)
  rw [hN, hW, div_le_div_iff₀ hpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hN'le hWR, mul_le_mul_of_nonneg_left hNRge hpos.le]

/-! ## The online algorithm: validity, law, expected loads, monotonicity -/

theorem extendSeq_snoc_lt {j : ℕ} (pre : Fin j → ℝ) (t : ℝ) (l : ℕ) (hl : l < j) :
    extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) l = pre ⟨l, hl⟩ := by
  unfold extendSeq
  rw [dif_pos (by omega)]
  simp [Fin.snoc, hl]

theorem extendSeq_snoc_last {j : ℕ} (pre : Fin j → ℝ) (t : ℝ) :
    extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) j = t := by
  unfold extendSeq
  rw [dif_pos (by omega)]
  simp [Fin.snoc]

theorem extendSeq_pos {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (l : ℕ) (hl : l < n) :
    0 < extendSeq p l := by
  unfold extendSeq; rw [dif_pos hl]; exact hp _

theorem certAlg_valid (hm : 0 < m) : IsValid (certAlg (m := m)) := by
  intro b hb j pre past hpre
  have hpj : 0 < extendSeq pre j := extendSeq_pos pre hpre j (by omega)
  exact ⟨fun i => certFrac_nonneg b _ j hpj i, certFrac_sum hm b _ j hpj⟩

theorem extendSeq_prefixOf {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (l : ℕ) (hl : l ≤ j.val) :
    extendSeq (prefixOf p j) l = extendSeq p l := by
  unfold extendSeq prefixOf
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem outcomeProb_cert {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) (ω : Fin n → Fin m) :
    outcomeProb (certAlg (m := m)) b p ω = roundProb (certX b p) ω := by
  unfold outcomeProb roundProb certX certAlg
  apply Finset.prod_congr rfl
  intro j _
  simp only
  rw [certFrac_congr b (extendSeq (prefixOf p j)) (extendSeq p) j.val
    (fun l hl => extendSeq_prefixOf p j l hl)]

theorem sum_prod_fact {n : ℕ} (f : Fin n → Fin m → ℝ) :
    ∑ ω : Fin n → Fin m, ∏ j, f j (ω j) = ∏ j, ∑ i, f j i := by
  rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]

theorem sum_prod_marg {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ j, ∑ i, x i j = 1)
    (j : Fin n) (i : Fin m) :
    ∑ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) = x i j := by
  have e : ∀ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) =
      ∏ k, (x (ω k) k * (if k = j then (if ω k = i then 1 else 0) else 1)) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [sum_prod_fact (fun k l => x l k * (if k = j then (if l = i then 1 else 0) else 1))]
  have e2 : ∀ k, ∑ l, x l k * (if k = j then (if l = i then 1 else 0) else 1) =
      if k = j then x i j else 1 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hx k]
  simp_rw [e2]
  rw [Finset.prod_ite_eq' univ j]
  simp

/-- Expected load of the independent rounding: `E[L_i] = ∑_j p_j x_ij`. -/
theorem expLoad_cert (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (certAlg (m := m)) b p i = ∑ j, p j * certX b p i j := by
  have hx : ∀ j, ∑ i, certX b p i j = 1 := fun j =>
    certFrac_sum hm b _ j.val (extendSeq_pos p hp j.val j.isLt)
  unfold expLoad
  simp_rw [outcomeProb_cert]
  unfold load roundProb
  have e : ∀ ω : Fin n → Fin m, (∏ k, certX b p (ω k) k) *
      ∑ j ∈ univ.filter (fun j => ω j = i), p j =
      ∑ j, p j * ((∏ k, certX b p (ω k) k) * (if ω j = i then 1 else 0)) := by
    intro ω
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_prod_marg _ hx j i]

theorem certAlg_machineMonotone (hm : 0 < m) : MachineMonotone (certAlg (m := m)) := by
  intro n p hp b hb i σ σ' hσ hσσ'
  have hσ' : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  set β := Function.update b i σ with hβdef
  set β' := Function.update b i σ' with hβ'def
  have hβ : ∀ k, 0 < β k := by
    intro k; by_cases hk : k = i
    · subst hk; simp [β, hσ]
    · simp [β, hk, hb k]
  have hβ' : ∀ k, 0 < β' k := by
    intro k; by_cases hk : k = i
    · subst hk; simp [β', hσ']
    · simp [β', hk, hb k]
  rw [expLoad_cert hm β p hp i, expLoad_cert hm β' p hp i]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j).le
  unfold certX
  have hle : ex β i ≤ ex β' i := by
    unfold ex; simp only [β, β', Function.update_self]
    exact Int.log_mono_right hσ hσσ'
  apply certFrac_machine_mono hm β β' hβ hβ' i (ex β' i - ex β i) (by omega) (by ring)
  · intro k hk; simp [ex, β, β', hk]
  · intro l hl; exact extendSeq_pos p hp l (by omega)

theorem certAlg_jobMonotone (hm : 0 < m) : JobMonotone (certAlg (m := m)) := by
  intro b hb j pre hpre past t t' ht htt'
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  set q := extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) with hq
  set q' := extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ) with hq'
  have hqj : q j = t := extendSeq_snoc_last pre t
  have hq'j : q' j = t' := extendSeq_snoc_last pre t'
  have hqq : ∀ l < j, q l = q' l := by
    intro l hl; rw [hq, hq', extendSeq_snoc_lt pre t l hl, extendSeq_snoc_lt pre t' l hl]
  have hut : ∀ (r : ℝ) (qq : ℕ → ℝ), qq = extendSeq (Fin.snoc pre r : Fin (j + 1) → ℝ) →
      0 < r → unitTime (certAlg (m := m)) b j pre past r =
        (∑ i ∈ fsT b (thr b qq j), (2 : ℝ) ^ ex b i / b i) / capT b (thr b qq j) := by
    intro r qq hqq' hr
    have hqqj : qq j = r := by rw [hqq']; exact extendSeq_snoc_last pre r
    unfold unitTime certAlg
    simp only
    rw [← hqq']
    simp_rw [certFrac_eq b qq j (by rw [hqqj]; exact hr)]
    have e : ∀ x : Fin m, (if thr b qq j ≤ ex b x then (2 : ℝ) ^ ex b x / capT b (thr b qq j)
        else 0) / b x = if thr b qq j ≤ ex b x then (2 : ℝ) ^ ex b x / b x / capT b (thr b qq j)
        else 0 := by
      intro x; split_ifs
      · rw [div_div, div_div, mul_comm]
      · simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_div]
    rfl
  rw [hut t' q' hq' ht', hut t q hq ht]
  apply avg_anti b hb
  · unfold thr
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, if_false]
      rw [certZ_congr b q q' j hqq, hqj, hq'j]
      have := Int.clog_mono_right (b := 2) ht htt'
      omega
  · exact capT_pos hm b _ (thr_le_top b q' j)

/-! ## OPT facts -/

theorem le_makespan' (C : Fin m → ℝ) (i : Fin m) : C i ≤ makespan C :=
  le_ciSup (Finite.bddAbove_range C) i

theorem makespan_le' (hm : 0 < m) (C : Fin m → ℝ) (B : ℝ) (h : ∀ i, C i ≤ B) :
    makespan C ≤ B := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ciSup_le h

theorem opt_attained (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) :
    ∃ A : Fin n → Fin m, makespan (completion s p A) = optMakespan s p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciInf_of_finite

theorem sum_eq_sum_load {n : ℕ} (p : Fin n → ℝ) (A : Fin n → Fin m) :
    ∑ j, p j = ∑ i, load p A i := by
  unfold load
  rw [← Finset.sum_fiberwise (s := univ) (g := A) (f := p)]

theorem load_le_opt (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (A : Fin n → Fin m) (hA : makespan (completion s p A) = optMakespan s p) (i : Fin m) :
    load p A i ≤ s i * optMakespan s p := by
  have h := le_makespan' (completion s p A) i
  have e : completion s p A i = load p A i / s i := rfl
  rw [e, hA, div_le_iff₀ (hs i)] at h
  linarith

theorem size_le_opt (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) (A : Fin n → Fin m)
    (hA : makespan (completion s p A) = optMakespan s p) (j : Fin n) :
    p j ≤ s (A j) * optMakespan s p := by
  refine le_trans ?_ (load_le_opt hm s p hs A hA (A j))
  unfold load
  exact Finset.single_le_sum (f := p) (fun l _ => (hp l).le) (by simp)

theorem opt_nonneg (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) : 0 ≤ optMakespan s p := by
  obtain ⟨A, hA⟩ := opt_attained hm s p
  rw [← hA]
  refine le_trans ?_ (le_makespan' _ ⟨0, hm⟩)
  unfold completion load
  exact div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le)) (hs _).le

theorem sum_le_opt_mul (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) : ∑ j, p j ≤ optMakespan s p * ∑ i, s i := by
  obtain ⟨A, hA⟩ := opt_attained hm s p
  rw [sum_eq_sum_load p A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := load_le_opt hm s p hs A hA i
  linarith

/-- Sums over `ℕ`-indices below `n` of `extendSeq p` are sums over `Fin n`. -/
theorem sum_extendSeq {n : ℕ} (p : Fin n → ℝ) (T : Finset ℕ) (hT : T ⊆ range n) :
    ∑ l ∈ T, extendSeq p l = ∑ l ∈ univ.filter (fun l : Fin n => l.val ∈ T), p l := by
  have hmap : (univ.filter (fun l : Fin n => l.val ∈ T)).map Fin.valEmbedding = T := by
    ext l
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hl
      exact ⟨⟨l, mem_range.mp (hT hl)⟩, hl, rfl⟩
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro l _
  simp [extendSeq, l.isLt]

/-- Every schedule of makespan at most `T/2` passes the certificate test. -/
theorem certOK_of_opt (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (j : ℕ) (hj : j ≤ n) (T : ℝ)
    (hT : 2 * optMakespan b p ≤ T) : certOK b (extendSeq p) j T := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  set OPT := optMakespan b p with hOPT
  have hOPT0 : 0 ≤ OPT := opt_nonneg hm b p hb hp
  have hsz : ∀ l : Fin n, p l < (2 : ℝ) ^ (ex b (A l) + 1) * OPT ∨ p l ≤ 0 := by
    intro l
    have h1 := size_le_opt hm b p hb hp A hA l
    rw [← hOPT] at h1
    rcases lt_or_eq_of_le hOPT0 with h | h
    · left
      calc p l ≤ b (A l) * OPT := h1
        _ < (2 : ℝ) ^ (ex b (A l) + 1) * OPT := mul_lt_mul_of_pos_right (b_lt b _) h
    · right; rw [← h] at h1; simpa using h1
  have hE : ∀ i, (2 : ℝ) ^ (ex b i + 1) ≤ (2 : ℝ) ^ (topEx b + 1) := fun i =>
    (zpow_le_zpow_iff' _ _).mpr (by have := ex_le_top b hb i; omega)
  have hg1 : groupSpeed b 1 = (2 : ℝ) ^ topEx b := by rw [groupSpeed_eq]; simp
  refine ⟨?_, ?_⟩
  · intro l hl
    have hln : l < n := by omega
    have e : extendSeq p l = p ⟨l, hln⟩ := by simp [extendSeq, hln]
    rw [e, hg1]
    rcases hsz ⟨l, hln⟩ with h | h
    · have : (2 : ℝ) ^ (ex b (A ⟨l, hln⟩) + 1) * OPT ≤ (2 : ℝ) ^ (topEx b + 1) * OPT :=
        mul_le_mul_of_nonneg_right (hE _) hOPT0
      have e2 : (2 : ℝ) ^ (topEx b + 1) * OPT = (2 : ℝ) ^ topEx b * (2 * OPT) := by
        rw [zpow_add_one₀ (by norm_num)]; ring
      have : (2 : ℝ) ^ topEx b * (2 * OPT) ≤ (2 : ℝ) ^ topEx b * T :=
        mul_le_mul_of_nonneg_left hT (two_zpow_pos' _).le
      linarith
    · have := hp ⟨l, hln⟩; linarith
  · intro k hk1 hkK
    set S := (range j).filter (fun l => groupSpeed b (k + 1) * T < extendSeq p l) with hS
    have hSsub : S ⊆ range n := fun l hl => by
      simp only [hS, mem_filter, mem_range] at hl; exact mem_range.mpr (by omega)
    rw [sum_extendSeq p S hSsub]
    -- every such job sits on a machine of `M_[k]` in the optimal schedule
    have hmaps : ∀ l ∈ univ.filter (fun l : Fin n => l.val ∈ S), A l ∈ feasibleSet b k := by
      intro l hl
      simp only [mem_filter, mem_univ, true_and, hS, mem_range] at hl
      have hlt := hl.2
      have e : extendSeq p l.val = p l := by simp [extendSeq, l.isLt]
      rw [e] at hlt
      rw [mem_feasibleSet]
      rcases hsz l with h | h
      · have hg : groupSpeed b (k + 1) * T ≥ (2 : ℝ) ^ (topEx b - k + 1) * OPT := by
          rw [groupSpeed_eq]
          have : (2 : ℝ) ^ (topEx b - k + 1) * OPT = (2 : ℝ) ^ (topEx b - k) * (2 * OPT) := by
            rw [zpow_add_one₀ (by norm_num)]; ring
          rw [this]
          have e3 : (((k + 1 - 1 : ℕ)) : ℤ) = k := by simp
          rw [e3]
          exact mul_le_mul_of_nonneg_left hT (two_zpow_pos' _).le
        have hlt2 : (2 : ℝ) ^ (topEx b - k + 1) * OPT < (2 : ℝ) ^ (ex b (A l) + 1) * OPT := by
          linarith
        have hOPTpos : 0 < OPT := by
          by_contra hc
          have : OPT = 0 := le_antisymm (not_lt.mp hc) hOPT0
          rw [this] at hlt2; simp at hlt2
        have := (zpow_lt_zpow_iff' _ _).mp (lt_of_mul_lt_mul_right hlt2 hOPTpos.le)
        omega
      · have := hp l; linarith
    calc ∑ l ∈ univ.filter (fun l : Fin n => l.val ∈ S), p l
        = ∑ i ∈ feasibleSet b k, ∑ l ∈ (univ.filter (fun l : Fin n => l.val ∈ S)).filter
            (fun l => A l = i), p l :=
          (Finset.sum_fiberwise_of_maps_to hmaps p).symm
      _ ≤ ∑ i ∈ feasibleSet b k, load p A i := by
          apply Finset.sum_le_sum
          intro i _
          unfold load
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl; simp only [mem_filter] at hl ⊢; exact ⟨mem_univ _, hl.2⟩
          · intro l _ _; exact (hp l).le
      _ ≤ ∑ i ∈ feasibleSet b k, (2 : ℝ) ^ ex b i * (2 * OPT) := by
          apply Finset.sum_le_sum
          intro i _
          have h1 := load_le_opt hm b p hb A hA i
          have h2 : b i ≤ 2 * (2 : ℝ) ^ ex b i := by
            have := b_lt b i; rw [zpow_add_one₀ (by norm_num)] at this; linarith
          nlinarith
      _ = (2 * OPT) * levelCap b k := by
          rw [levelCap_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ T * levelCap b k := mul_le_mul_of_nonneg_right hT (levelCap_nonneg b k)

/-- `Λ_j ≤ 4·OPT`: the least passing exponent is at most `clog₂ (2 OPT)`. -/
theorem certZ_le_opt (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    (2 : ℝ) ^ certZ b (extendSeq p) j < 4 * optMakespan b p := by
  have hn : 0 < n := by omega
  have hOPT : 0 < optMakespan b p := by
    obtain ⟨A, hA⟩ := opt_attained hm b p
    have h1 := size_le_opt hm b p hb hp A hA ⟨0, hn⟩
    have := hp ⟨0, hn⟩
    by_contra hc
    have : optMakespan b p ≤ 0 := not_lt.mp hc
    nlinarith [hb (A ⟨0, hn⟩)]
  set z0 := Int.clog 2 (2 * optMakespan b p) with hz0
  have hz0a : 2 * optMakespan b p ≤ (2 : ℝ) ^ z0 := (le_zpow_iff (by positivity) z0).mpr le_rfl
  have hz0b : (2 : ℝ) ^ (z0 - 1) < 2 * optMakespan b p := by
    have := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) (show 0 < 2 * optMakespan b p by positivity)
    simpa using this
  have hp0 : 0 < extendSeq p 0 := extendSeq_pos p hp 0 hn
  have hle : certZ b (extendSeq p) j ≤ z0 :=
    certZ_le b _ j hj hp0 z0 (certOK_of_opt hm b hb p hp j hjn _ hz0a)
  have : (2 : ℝ) ^ certZ b (extendSeq p) j ≤ (2 : ℝ) ^ z0 := (zpow_le_zpow_iff' _ _).mpr hle
  have e : (2 : ℝ) ^ z0 = 2 * (2 : ℝ) ^ (z0 - 1) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  linarith

/-! ## Speed-size feasibility -/

theorem thr_low (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    topEx b + 1 - numGroups m ≤ thr b p j := by
  unfold thr; have := numGroups_pos m; split_ifs <;> omega

theorem two_pow_K_le (hm : 0 < m) : (2 : ℝ) ^ ((numGroups m : ℤ) - 1) ≤ m := by
  have h := Nat.pow_log_le_self 2 hm.ne'
  have e : (numGroups m : ℤ) - 1 = ((Nat.log 2 m : ℕ) : ℤ) := by unfold numGroups; push_cast; ring
  rw [e, zpow_natCast]
  exact_mod_cast h

theorem opt_pos (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hn : 0 < n) : 0 < optMakespan b p := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  have h1 := size_le_opt hm b p hb hp A hA ⟨0, hn⟩
  have := hp ⟨0, hn⟩
  by_contra hc
  have : optMakespan b p ≤ 0 := not_lt.mp hc
  nlinarith [hb (A ⟨0, hn⟩)]

theorem size_lt_top (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (j : Fin n) :
    p j < (2 : ℝ) ^ (topEx b + 1) * optMakespan b p := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  have h1 := size_le_opt hm b p hb hp A hA j
  have hO := opt_pos hm b hb p hp (Fin.pos_iff_nonempty.mpr ⟨j⟩)
  have h2 : b (A j) ≤ ⨆ i, b i := le_sup_b b _
  have h3 := sup_lt b
  calc p j ≤ b (A j) * optMakespan b p := h1
    _ ≤ (⨆ i, b i) * optMakespan b p := mul_le_mul_of_nonneg_right h2 hO.le
    _ < (2 : ℝ) ^ (topEx b + 1) * optMakespan b p := mul_lt_mul_of_pos_right h3 hO

theorem certX_ssf (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) :
    SpeedSizeFeasible 8 b p (certX b p) (optMakespan b p) := by
  intro i j hx
  have hpj : 0 < extendSeq p j.val := extendSeq_pos p hp j.val j.isLt
  unfold certX at hx
  rw [certFrac_eq b _ _ hpj] at hx
  have hin : thr b (extendSeq p) j.val ≤ ex b i := by
    by_contra hc; rw [if_neg hc] at hx; exact lt_irrefl _ hx
  have hlow := thr_low b (extendSeq p) j.val
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hO := opt_pos hm b hb p hp (Fin.pos_iff_nonempty.mpr ⟨j⟩)
  set E := topEx b
  set K := numGroups m
  have hbi : (2 : ℝ) ^ ex b i ≤ b i := two_ex_le b hb i
  constructor
  · have hsz : p j < (2 : ℝ) ^ (E + 1) * optMakespan b p := size_lt_top hm b hb p hp j
    by_cases hEi : E ≤ ex b i
    · have h5 : (2 : ℝ) ^ (E + 1) ≤ 2 * b i := by
        rw [zpow_add_one₀ (by norm_num)]
        have := (zpow_le_zpow_iff' _ _).mpr hEi
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hO.le
      nlinarith [hb i]
    · -- the job is not super-large: `clog p_j - z_j ≤ ex i`
      have hj0 : j.val ≠ 0 := by
        intro h0; unfold thr at hin; rw [if_pos h0] at hin; exact hEi hin
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hth : Int.clog 2 (extendSeq p j.val) - certZ b (extendSeq p) j.val ≤ ex b i := by
        unfold thr at hin; rw [if_neg hj0] at hin; push Not at hEi; omega
      have h1 : extendSeq p j.val ≤ (2 : ℝ) ^ (ex b i + certZ b (extendSeq p) j.val) :=
        (le_zpow_iff hpj _).mpr (by omega)
      have h2 := certZ_le_opt hm b hb p hp j.val hjpos j.isLt.le
      have e : extendSeq p j.val = p j := by simp [extendSeq, j.isLt]
      rw [e, zpow_add₀ (by norm_num)] at h1
      have h3 : (2 : ℝ) ^ ex b i * (2 : ℝ) ^ certZ b (extendSeq p) j.val ≤
          b i * (4 * optMakespan b p) :=
        mul_le_mul hbi h2.le (two_zpow_pos' _).le (hb i).le
      nlinarith
  · have h1 : (⨆ i', b i') < (2 : ℝ) ^ (E + 1) := sup_lt b
    have h2 : (2 : ℝ) ^ (E + 1 - K) ≤ (2 : ℝ) ^ ex b i :=
      (zpow_le_zpow_iff' _ _).mpr (le_trans hlow hin)
    have h3 := two_pow_K_le hm
    have e : (2 : ℝ) ^ (E + 1) = (2 : ℝ) ^ (E + 1 - K) * (2 : ℝ) ^ ((K : ℤ) - 1) * 2 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]; congr 1; ring
    rw [div_le_iff₀ (by positivity)]
    have h4 : (2 : ℝ) ^ (E + 1) ≤ (2 : ℝ) ^ ex b i * m * 2 := by
      rw [e]
      have := two_zpow_pos' (E + 1 - K)
      have := two_zpow_pos' ((K : ℤ) - 1)
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right hbi hmr.le
    have h6 : 0 ≤ b i * m := by have := hb i; positivity
    have h7 : b i * (8 * m) = 8 * (b i * m) := by ring
    have h8 : (2 : ℝ) ^ ex b i * ↑m * 2 = 2 * ((2 : ℝ) ^ ex b i * ↑m) := by ring
    rw [h7]; rw [h8] at h4
    linarith

end CMProof

end

-- ===== Solutions.Work.CertCalc =====
section
open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-! ## Levels as thresholds on the reported size -/

theorem groupSpeed_anti (b : Fin m → ℝ) (k k' : ℕ) (h : k ≤ k') :
    groupSpeed b k' ≤ groupSpeed b k := by
  rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega

/-- For `t > 0`, `Λ ≥ 0` and `2 ≤ k ≤ K`: `k ≤ k(t)` iff `t ≤ r_k Λ`. -/
theorem le_jobLevel_iff (b : Fin m → ℝ) (lam t : ℝ) (hlam : 0 ≤ lam) (k : ℕ) (hk : 2 ≤ k)
    (hkK : k ≤ numGroups m) : k ≤ jobLevel b lam t ↔ t ≤ groupSpeed b k * lam := by
  unfold jobLevel
  constructor
  · intro h
    have hG : k ≤ Nat.findGreatest (fun k => t ≤ groupSpeed b k * lam) (numGroups m) := by
      rcases le_total 1 (Nat.findGreatest (fun k => t ≤ groupSpeed b k * lam) (numGroups m))
        with h1 | h1
      · rwa [max_eq_right h1] at h
      · rw [max_eq_left h1] at h; omega
    have hspec := Nat.findGreatest_spec (P := fun k => t ≤ groupSpeed b k * lam)
      (m := k) (n := numGroups m) hkK
    by_contra hc
    have hne : Nat.findGreatest (fun k => t ≤ groupSpeed b k * lam) (numGroups m) ≠ 0 := by
      omega
    have hs := Nat.findGreatest_spec (P := fun k => t ≤ groupSpeed b k * lam)
      (Nat.findGreatest_le (numGroups m)) (Nat.findGreatest_eq_zero_iff.not.mp hne |> fun _ => by
        exact (Nat.findGreatest_eq_iff.mp rfl).2.1 hne)
    apply hc
    exact le_trans hs (mul_le_mul_of_nonneg_right (groupSpeed_anti b _ _ hG) hlam)
  · intro h
    exact le_trans (Nat.le_findGreatest hkK h) (le_max_right _ _)


/-- The value `V_k = (∑_{i ∈ M_[k]} s̄_i / b_i) / S_k` of the unit processing time at level `k`. -/
noncomputable def lvV (b : Fin m → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ feasibleSet b k, roundSpeed (b i) / b i) / levelCap b k

theorem certLam_snoc {j : ℕ} (b : Fin m → ℝ) (pre : Fin j → ℝ) (t t' : ℝ) :
    certLam b (extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ)) j =
      certLam b (extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ)) j := by
  unfold certLam
  rw [certZ_congr b _ (extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ)) j
    (fun l hl => by rw [extendSeq_snoc_lt pre t l hl, extendSeq_snoc_lt pre t' l hl])]

theorem sum_propShare_div (b : Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ i, propShare (fun x => x) b S i / b i =
      (∑ i ∈ S, roundSpeed (b i) / b i) / ∑ t ∈ S, roundSpeed (b t) := by
  unfold propShare
  have e : ∀ x : Fin m, (if x ∈ S then roundSpeed (b x) / ∑ t ∈ S, roundSpeed (b t) else 0) / b x
      = if x ∈ S then roundSpeed (b x) / b x / ∑ t ∈ S, roundSpeed (b t) else 0 := by
    intro x; split_ifs
    · rw [div_div, div_div, mul_comm]
    · simp
  simp_rw [e]
  rw [← Finset.sum_filter, Finset.sum_div, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The unit processing time of job `j` reporting `t`: `V_{k(t)}` with `Λ_j` fixed. -/
theorem unitTime_cert {j : ℕ} (b : Fin m → ℝ) (pre : Fin j → ℝ) (past : Fin j → Fin m)
    (t t0 : ℝ) :
    unitTime (certAlg (m := m)) b j pre past t =
      lvV b (jobLevel b (certLam b (extendSeq (Fin.snoc pre t0 : Fin (j + 1) → ℝ)) j) t) := by
  unfold unitTime certAlg certFrac
  simp only
  rw [extendSeq_snoc_last, certLam_snoc b pre t t0, sum_propShare_div]
  rfl

/-- `V_{k(t)} = V_1 + ∑_{k=2}^{K} (V_k − V_{k−1}) [t ≤ r_k Λ]` for `t > 0`, `Λ ≥ 0`. -/
theorem lvV_level (b : Fin m → ℝ) (lam t : ℝ) (hlam : 0 ≤ lam) :
    lvV b (jobLevel b lam t) = lvV b 1 + ∑ k ∈ Finset.Icc 2 (numGroups m),
      (if t ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0) := by
  have hL1 : 1 ≤ jobLevel b lam t := le_max_left _ _
  have hLK : jobLevel b lam t ≤ numGroups m := by
    unfold jobLevel
    exact max_le (numGroups_pos m) (Nat.findGreatest_le _)
  have e : ∀ k ∈ Finset.Icc 2 (numGroups m),
      (if t ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0) =
      (if k ≤ jobLevel b lam t then lvV b k - lvV b (k - 1) else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := le_jobLevel_iff b lam t hlam k hk.1 hk.2
    split_ifs <;> tauto
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  have hf : (Finset.Icc 2 (numGroups m)).filter (fun k => k ≤ jobLevel b lam t) =
      Finset.Icc 2 (jobLevel b lam t) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hf]
  generalize jobLevel b lam t = L at hL1 hLK ⊢
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp
    · rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih h0 (by omega)]
      simp

/-- `∫_0^p [t ≤ a] dt = min p a` for `p, a ≥ 0`. -/
theorem integral_ind_le (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    ∫ t in (0 : ℝ)..p, (if t ≤ a then (1 : ℝ) else 0) = min p a := by
  have e : (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) = Set.indicator (Set.Iic a) 1 := by
    ext t; simp [Set.indicator, Set.mem_Iic]
  rw [e, intervalIntegral.integral_of_le hp, MeasureTheory.integral_indicator_one measurableSet_Iic]
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic a ∩ Set.Ioc 0 p = Set.Ioc 0 (min p a) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]; tauto
  rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (by simp [hp, ha])]
  ring

theorem ind_intervalIntegrable (a x y : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) MeasureTheory.volume x y := by
  apply Antitone.intervalIntegrable
  intro u v huv
  simp only
  split_ifs with h1 h2 <;> (try push_neg at *) <;> first | linarith | norm_num

/-- `∫_0^p V_{k(t)} dt = p V_1 + ∑_{k=2}^{K} (V_k − V_{k−1}) min(p, r_k Λ)`. -/
theorem integral_lvV (b : Fin m → ℝ) (lam p : ℝ) (hlam : 0 ≤ lam) (hp : 0 ≤ p) :
    ∫ t in (0 : ℝ)..p, lvV b (jobLevel b lam t) =
      p * lvV b 1 + ∑ k ∈ Finset.Icc 2 (numGroups m),
        (lvV b k - lvV b (k - 1)) * min p (groupSpeed b k * lam) := by
  simp_rw [lvV_level b lam _ hlam]
  have e : ∀ t : ℝ, ∑ k ∈ Finset.Icc 2 (numGroups m),
      (if t ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0) =
      ∑ k ∈ Finset.Icc 2 (numGroups m),
        (lvV b k - lvV b (k - 1)) * (if t ≤ groupSpeed b k * lam then (1 : ℝ) else 0) := by
    intro t; apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
  simp_rw [e]
  have hg : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.Icc 2 (numGroups m),
      (lvV b k - lvV b (k - 1)) * (if t ≤ groupSpeed b k * lam then (1 : ℝ) else 0))
      MeasureTheory.volume 0 p := by
    have := IntervalIntegrable.sum (Finset.Icc 2 (numGroups m))
      (fun k _ => (ind_intervalIntegrable (groupSpeed b k * lam) 0 p).const_mul
        (lvV b k - lvV b (k - 1)))
    rw [Finset.sum_fn] at this; exact this
  rw [intervalIntegral.integral_add intervalIntegrable_const hg,
    intervalIntegral.integral_finsetSum (fun k _ => (ind_intervalIntegrable _ _ _).const_mul _)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    sub_zero]
  rw [mul_comm p]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_ind_le p _ hp (mul_nonneg (groupSpeed_pos b k).le hlam)]

theorem certLam_nonneg (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : 0 ≤ certLam b p j := by
  unfold certLam; split_ifs
  · exact le_rfl
  · exact (two_zpow_pos' _).le

/-- **Closed form of the Myerson fee of `certAlg`** (Lemma 18's formula evaluated):
`Q_j = −∑_i C_i x_ij + ∑_{k=2}^{K} [r_k Λ_j < p_j] (V_k − V_{k−1}) r_k Λ_j`. -/
theorem myersonFee_cert (b : Fin m → ℝ) (j : ℕ) (pre' : Fin (j + 1) → ℝ)
    (past : Fin j → Fin m) (hp : 0 < pre' (Fin.last j)) :
    myersonFee (certAlg (m := m)) b j pre' past =
      -(∑ i, curCompletion b (Fin.init pre') past i * certFrac b (extendSeq pre') j i) +
        ∑ k ∈ Finset.Icc 2 (numGroups m),
          (if groupSpeed b k * certLam b (extendSeq pre') j < pre' (Fin.last j) then
            (lvV b k - lvV b (k - 1)) * (groupSpeed b k * certLam b (extendSeq pre') j)
          else 0) := by
  set p := pre' (Fin.last j) with hpdef
  set lam := certLam b (extendSeq pre') j with hlam
  have hsnoc : (Fin.snoc (Fin.init pre') p : Fin (j + 1) → ℝ) = pre' := Fin.snoc_init_self pre'
  have hU : ∀ t, unitTime (certAlg (m := m)) b j (Fin.init pre') past t =
      lvV b (jobLevel b lam t) := by
    intro t
    rw [unitTime_cert b (Fin.init pre') past t p, hsnoc]
  have hl0 : 0 ≤ lam := certLam_nonneg _ _ _
  unfold myersonFee
  rw [← hpdef, hsnoc]
  simp_rw [hU]
  rw [integral_lvV b lam p hl0 hp.le, lvV_level b lam p hl0]
  have hA : ∀ i, (certAlg (m := m)).alloc b j pre' past i = certFrac b (extendSeq pre') j i :=
    fun i => rfl
  simp only [hA]
  have e : ∀ k ∈ Finset.Icc 2 (numGroups m),
      (if groupSpeed b k * lam < p then
        (lvV b k - lvV b (k - 1)) * (groupSpeed b k * lam) else 0) =
      -(p * (if p ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0)) +
        (lvV b k - lvV b (k - 1)) * min p (groupSpeed b k * lam) := by
    intro k _
    split_ifs with h1 h2 h2
    · linarith
    · rw [min_eq_right h1.le]; ring
    · rw [min_eq_left h2]; ring
    · push_neg at h1 h2; linarith
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-! ## Machine payments: the Archer–Tardos integral as a finite sum -/

/-- `certFrac` depends on the speeds only through the exponents of the rounded speeds. -/
theorem certFrac_ex_congr (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i = ex b' i) (p : ℕ → ℝ) (j : ℕ)
    (hp : ∀ l ≤ j, 0 < p l) : certFrac b p j = certFrac b' p j := by
  have hE : topEx b = topEx b' := le_antisymm
    (topEx_mono hm b b' hb' (fun i => (hex i).le)) (topEx_mono hm b' b hb (fun i => (hex i).ge))
  have hthr : thr b p j = thr b' p j := by
    unfold thr
    by_cases hj : j = 0
    · simp [hj, hE]
    · simp only [hj, if_false]
      have hz : certZ b p j = certZ b' p j := le_antisymm
        (certZ_dom hm b' b hb' hb (fun i => (hex i).ge) p j (by omega)
          (fun l hl => hp l hl.le))
        (certZ_dom hm b b' hb hb' (fun i => (hex i).le) p j (by omega)
          (fun l hl => hp l hl.le))
      rw [hz, hE]
  have hcap : ∀ θ, capT b θ = capT b' θ := by
    intro θ; unfold capT fsT; simp only [hex]
  ext i
  rw [certFrac_eq b p j (hp j le_rfl), certFrac_eq b' p j (hp j le_rfl), hthr, hcap, hex]

theorem ex_update_self (b : Fin m → ℝ) (i : Fin m) (x : ℝ) :
    ex (Function.update b i x) i = Int.log 2 x := by
  simp [ex]

theorem ex_update_ne (b : Fin m → ℝ) (i k : Fin m) (x : ℝ) (h : k ≠ i) :
    ex (Function.update b i x) k = ex b k := by
  simp [ex, h]

theorem update_pos (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) (x : ℝ) (hx : 0 < x) :
    ∀ k, 0 < Function.update b i x k := by
  intro k; by_cases hk : k = i
  · subst hk; simp [hx]
  · simp [hk, hb k]

/-- `L(u) = L(2^{⌈log₂ u⌉})`: the expected load is constant on the dyadic pieces `(2^{a−1}, 2^a]`. -/
theorem atLoad_round (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (i : Fin m) (u : ℝ) (hu : 0 < u) :
    atLoad (certAlg (m := m)) b p i u = atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ Int.clog 2 u) := by
  unfold atLoad
  have h1 := update_pos b hb i (1 / u) (by positivity)
  have h2 := update_pos b hb i (1 / (2 : ℝ) ^ Int.clog 2 u) (by positivity)
  rw [expLoad_cert hm _ p hp, expLoad_cert hm _ p hp]
  apply Finset.sum_congr rfl
  intro j _
  unfold certX
  rw [certFrac_ex_congr hm _ _ h1 h2 _ _ j.val (fun l hl => extendSeq_pos p hp l (by omega))]
  intro k
  by_cases hk : k = i
  · subst hk
    have hc : Int.clog 2 ((2 : ℝ) ^ Int.clog 2 u) = Int.clog 2 u := by
      have := Int.clog_zpow (R := ℝ) (b := 2) (by norm_num) (Int.clog 2 u)
      simpa using this
    rw [ex_update_self, ex_update_self, one_div, one_div, Int.log_inv, Int.log_inv, hc]
  · rw [ex_update_ne _ _ _ _ hk, ex_update_ne _ _ _ _ hk]

theorem clog_eq_of (a : ℤ) (u : ℝ) (hu : 0 < u) (h1 : (2 : ℝ) ^ (a - 1) < u)
    (h2 : u ≤ (2 : ℝ) ^ a) : Int.clog 2 u = a := by
  have e1 := (le_zpow_iff hu a).mp h2
  have e2 : ¬ Int.clog 2 u ≤ a - 1 := fun h => (not_le.mpr h1) ((le_zpow_iff hu _).mpr h)
  omega

/-- `L` is antitone in the cost-per-unit variable `u` (machine-side monotonicity). -/
theorem atLoad_antitoneOn (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    AntitoneOn (atLoad (certAlg (m := m)) b p i) (Set.Ioi 0) := by
  intro u hu v hv huv
  unfold atLoad
  have hu' : (0 : ℝ) < u := hu
  have hv' : (0 : ℝ) < v := hv
  have := certAlg_machineMonotone hm n p hp b hb i (1 / v) (1 / u) (by positivity)
    (one_div_le_one_div_of_le hu' huv)
  exact this

theorem atLoad_intervalIntegrable (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (atLoad (certAlg (m := m)) b p i) MeasureTheory.volume x y := by
  apply AntitoneOn.intervalIntegrable
  apply (atLoad_antitoneOn hm b hb p hp i).mono
  intro t ht
  rw [Set.mem_uIcc] at ht
  simp only [Set.mem_Ioi]
  rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- On a dyadic piece `2^{a−1} ≤ x ≤ y ≤ 2^a`: `∫_x^y L = L(2^a) (y − x)`. -/
theorem integral_atLoad_piece (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (a : ℤ) (x y : ℝ)
    (hx : (2 : ℝ) ^ (a - 1) ≤ x) (hxy : x ≤ y) (hy : y ≤ (2 : ℝ) ^ a) :
    ∫ u in x..y, atLoad (certAlg (m := m)) b p i u =
      atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ a) * (y - x) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (a - 1) := two_zpow_pos' _
  rw [intervalIntegral.integral_congr_ae (g := fun _ => atLoad (certAlg (m := m)) b p i
    ((2 : ℝ) ^ a))]
  · simp [mul_comm]
  · refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le hxy] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [atLoad_round hm b hb p hp i u hu0, clog_eq_of a u hu0 (by linarith [hu.1])
      (le_trans hu.2 hy)]

theorem lt_zpow_of_lt_clog (c : ℝ) (hc : 0 < c) (k : ℤ) (h : k < Int.clog 2 c) :
    (2 : ℝ) ^ k < c := by
  by_contra h'
  push_neg at h'
  have := (le_zpow_iff hc k).mp h'
  omega

/-- `∫_1^c L` as a finite sum over the dyadic pieces between `1` and `c`. -/
theorem integral_atLoad (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (c : ℝ) (hc : 0 < c) :
    ∫ u in (1 : ℝ)..c, atLoad (certAlg (m := m)) b p i u =
      if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ ((k : ℤ) + 1)) *
            (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ (-(k : ℤ))) *
            ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1))) := by
  have hcl := (le_zpow_iff hc (Int.clog 2 c)).mpr le_rfl
  split_ifs with h1
  · have hA : 0 ≤ Int.clog 2 c := by
      by_contra hneg
      push_neg at hneg
      have h2 : (2 : ℝ) ^ Int.clog 2 c ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h2
      linarith
    set A := (Int.clog 2 c).toNat with hAdef
    have hAA : (A : ℤ) = Int.clog 2 c := Int.toNat_of_nonneg hA
    let a : ℕ → ℝ := fun k => min c ((2 : ℝ) ^ (k : ℤ))
    have ha0 : a 0 = 1 := by simp [a, h1]
    have haA : a A = c := by simp only [a]; rw [hAA]; exact min_eq_left hcl
    have hak : ∀ k < A, a k = (2 : ℝ) ^ (k : ℤ) := by
      intro k hk
      exact min_eq_right (lt_zpow_of_lt_clog c hc k (by omega)).le
    have hint : ∀ k < A, IntervalIntegrable (atLoad (certAlg (m := m)) b p i)
        MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k _
      apply atLoad_intervalIntegrable hm b hb p hp i <;> simp only [a] <;>
        exact lt_min hc (two_zpow_pos' _)
    have hI : ∫ u in (1 : ℝ)..c, atLoad (certAlg (m := m)) b p i u =
        ∫ u in a 0..a A, atLoad (certAlg (m := m)) b p i u := by rw [ha0, haA]
    rw [hI, ← intervalIntegral.sum_integral_adjacent_intervals hint]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hak k hk]
    have e : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
    simp only [a]
    rw [e]
    apply integral_atLoad_piece hm b hb p hp i ((k : ℤ) + 1)
    · simp
    · exact le_min (lt_zpow_of_lt_clog c hc k (by omega)).le
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact min_le_right _ _
  · push_neg at h1
    have hA : Int.clog 2 c ≤ 0 := (le_zpow_iff hc 0).mp (by simpa using h1.le)
    set N := (1 - Int.clog 2 c).toNat with hNdef
    have hNN : (N : ℤ) = 1 - Int.clog 2 c := Int.toNat_of_nonneg (by omega)
    let a : ℕ → ℝ := fun k => max c ((2 : ℝ) ^ (-(k : ℤ)))
    have ha0 : a 0 = 1 := by simp [a, h1.le]
    have haN : a N = c := by
      simp only [a]; rw [hNN]
      apply max_eq_left
      have := lt_zpow_of_lt_clog c hc (Int.clog 2 c - 1) (by omega)
      have e : -(1 - Int.clog 2 c) = Int.clog 2 c - 1 := by ring
      rw [e]; exact this.le
    have hak : ∀ k < N, a k = (2 : ℝ) ^ (-(k : ℤ)) := by
      intro k hk
      exact max_eq_right ((le_zpow_iff hc _).mpr (by omega))
    have hint : ∀ k < N, IntervalIntegrable (atLoad (certAlg (m := m)) b p i)
        MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k _
      apply atLoad_intervalIntegrable hm b hb p hp i <;> simp only [a] <;>
        exact lt_max_of_lt_left hc
    have hI : ∫ u in (1 : ℝ)..c, atLoad (certAlg (m := m)) b p i u =
        ∫ u in a 0..a N, atLoad (certAlg (m := m)) b p i u := by rw [ha0, haN]
    rw [hI, ← intervalIntegral.sum_integral_adjacent_intervals hint, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hak k hk, intervalIntegral.integral_symm]
    have e : (-(((k + 1 : ℕ) : ℤ))) = -(k : ℤ) - 1 := by push_cast; ring
    simp only [a]
    rw [e]
    congr 1
    apply integral_atLoad_piece hm b hb p hp i (-(k : ℤ))
    · exact le_max_right _ _
    · exact max_le ((le_zpow_iff hc _).mpr (by omega))
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact le_rfl

/-- Published form: closed form of the job fee of `certMech`. -/
theorem fee_closed_pub {m : ℕ} (b : Fin m → ℝ) (j : ℕ) (pre' : Fin (j + 1) → ℝ)
    (past : Fin j → Fin m) (hp : 0 < pre' (Fin.last j)) :
    let V : ℕ → ℝ := fun k => (∑ i ∈ feasibleSet b k, roundSpeed (b i) / b i) / levelCap b k
    let lam : ℝ := certLam b (extendSeq pre') j
    (certMech m).fee b j pre' past =
      -(∑ i, curCompletion b (Fin.init pre') past i * certFrac b (extendSeq pre') j i) +
        ∑ k ∈ Finset.Icc 2 (numGroups m),
          (if groupSpeed b k * lam < pre' (Fin.last j) then
            (V k - V (k - 1)) * (groupSpeed b k * lam) else 0) := by
  intro V lam
  exact myersonFee_cert b j pre' past hp

/-- Published form: closed form of the machine payment of `certMech`. -/
theorem pay_closed_pub {m : ℕ} (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (n : ℕ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    let L : ℝ → ℝ := fun u => atLoad (certAlg (m := m)) b p i u
    let c : ℝ := 1 / b i
    (certMech m).pay b n p i = c * L c -
      (if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ ((k : ℤ) + 1)) * (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ (-(k : ℤ))) * ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1)))) := by
  intro L c
  show atPay certAlg b n p i = _
  unfold atPay
  rw [integral_atLoad hm b hb p hp i (1 / b i) (by have := hb i; positivity)]

end CMProof

end

-- ===== Solutions.Work.CertRef =====
section
/-!
# A rational reference implementation of `certMech`'s allocation

Everything is indexed by `ℕ` (as the RAM's memory is): rounded speeds `sb : ℕ → ℚ` for machines
`0, …, m−1` and sizes `P : ℕ → ℚ`.
-/

open OnlineSelfishLB Finset

namespace CMProof

/-- Prefix maximum (with `0`): `pmax f k = max(0, f 0, …, f (k−1))`. -/
def pmax (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => max (pmax f k) (f k)

theorem le_pmax (f : ℕ → ℚ) (k i : ℕ) (hi : i < k) : f i ≤ pmax f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [pmax]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact le_trans (ih h) (le_max_left _ _)
    · subst h; exact le_max_right _ _

theorem pmax_mem (f : ℕ → ℚ) (k : ℕ) : pmax f k = 0 ∨ ∃ i < k, pmax f k = f i := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    simp only [pmax]
    rcases le_total (pmax f k) (f k) with h | h
    · right; exact ⟨k, by omega, max_eq_right h⟩
    · rw [max_eq_left h]
      rcases ih with h0 | ⟨i, hi, he⟩
      · left; exact h0
      · right; exact ⟨i, by omega, he⟩

/-- `r_k = top / 2^(k−1)`. -/
def qr (top : ℚ) (k : ℕ) : ℚ := top / 2 ^ (k - 1)

/-- `∑_{i<m, thr ≤ sb i} sb i`. -/
def qS (m : ℕ) (sb : ℕ → ℚ) (thr : ℚ) : ℚ := ∑ i ∈ range m, if thr ≤ sb i then sb i else 0

/-- `∑_{l<j, thr < P l} P l`. -/
def qBig (P : ℕ → ℚ) (j : ℕ) (thr : ℚ) : ℚ := ∑ l ∈ range j, if thr < P l then P l else 0

/-- The certificate test in rational form. -/
def qOK (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (T : ℚ) : Prop :=
  (∀ l < j, P l ≤ qr (pmax sb m) 1 * T) ∧
    ∀ k, 1 ≤ k → k + 1 ≤ numGroups m →
      qBig P j (qr (pmax sb m) (k + 1) * T) ≤ T * qS m sb (qr (pmax sb m) k)

/-! ## Bridge to the real definitions -/

variable {m : ℕ}

theorem roundSpeed_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : roundSpeed x ≤ roundSpeed y := by
  unfold roundSpeed
  exact zpow_le_zpow_right₀ (by norm_num) (Int.log_mono_right hx h)

/-- Hypothesis: `sb` lists the rounded speeds of `β`. -/
def RoundOf (m : ℕ) (β : Fin m → ℝ) (sb : ℕ → ℚ) : Prop :=
  (∀ i, 0 < β i) ∧ ∀ i : Fin m, ((sb i.val : ℚ) : ℝ) = roundSpeed (β i)

theorem topSpeed_ref (hm : 0 < m) (β : Fin m → ℝ) (sb : ℕ → ℚ) (h : RoundOf m β sb) :
    ((pmax sb m : ℚ) : ℝ) = topSpeed β := by
  obtain ⟨i0, h0⟩ := exists_top hm β
  have hmono : ∀ i : Fin m, roundSpeed (β i) ≤ roundSpeed (β i0) := fun i =>
    roundSpeed_mono (h.1 i) (h0 ▸ le_sup_b β i)
  unfold topSpeed
  rw [← h0, ← h.2 i0]
  apply le_antisymm
  · rcases pmax_mem sb m with hz | ⟨i, hi, he⟩
    · rw [hz, h.2 i0]; push_cast; exact (roundSpeed_pos _).le
    · rw [he]
      have := hmono ⟨i, hi⟩
      rw [← h.2 ⟨i, hi⟩, ← h.2 i0] at this
      exact this
  · exact_mod_cast le_pmax sb m i0.val i0.isLt

theorem groupSpeed_ref (hm : 0 < m) (β : Fin m → ℝ) (sb : ℕ → ℚ) (h : RoundOf m β sb)
    (k : ℕ) : ((qr (pmax sb m) k : ℚ) : ℝ) = groupSpeed β k := by
  unfold qr groupSpeed
  push_cast
  rw [topSpeed_ref hm β sb h]

theorem levelCap_ref (hm : 0 < m) (β : Fin m → ℝ) (sb : ℕ → ℚ) (h : RoundOf m β sb)
    (k : ℕ) : ((qS m sb (qr (pmax sb m) k) : ℚ) : ℝ) = levelCap β k := by
  unfold qS levelCap feasibleSet
  rw [Finset.sum_filter]
  push_cast
  rw [Finset.sum_range (fun i => ((if qr (pmax sb m) k ≤ sb i then sb i else 0 : ℚ) : ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h.2 i, ← groupSpeed_ref hm β sb h k]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · simp

theorem certOK_ref (hm : 0 < m) (β : Fin m → ℝ) (sb P : ℕ → ℚ) (h : RoundOf m β sb) (j : ℕ)
    (T : ℚ) : certOK β (fun l => (P l : ℝ)) j (T : ℝ) ↔ qOK m sb P j T := by
  unfold certOK qOK
  have g : ∀ k, groupSpeed β k = ((qr (pmax sb m) k : ℚ) : ℝ) := fun k =>
    (groupSpeed_ref hm β sb h k).symm
  have c : ∀ k, levelCap β k = ((qS m sb (qr (pmax sb m) k) : ℚ) : ℝ) := fun k =>
    (levelCap_ref hm β sb h k).symm
  simp only [g, c]
  have hb : ∀ k, (∑ l ∈ (range j).filter (fun l => ((qr (pmax sb m) (k + 1) : ℚ) : ℝ) * (T : ℝ)
      < (P l : ℝ)), (P l : ℝ)) = ((qBig P j (qr (pmax sb m) (k + 1) * T) : ℚ) : ℝ) := by
    intro k
    unfold qBig
    rw [Finset.sum_filter]; push_cast
    apply Finset.sum_congr rfl; intro l _
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by exact_mod_cast h1)
    · exfalso; exact h1 (by exact_mod_cast h2)
    · simp
  simp only [hb]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => by exact_mod_cast h1 l hl, fun k hk hkK => by exact_mod_cast h2 k hk hkK⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => by exact_mod_cast h1 l hl, fun k hk hkK => by exact_mod_cast h2 k hk hkK⟩

/-- The least passing exponent (rational form). -/
noncomputable def qZ (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) : ℤ :=
  sInf {z : ℤ | qOK m sb P j ((2 : ℚ) ^ z)}

theorem certZ_ref (hm : 0 < m) (β : Fin m → ℝ) (sb P : ℕ → ℚ) (h : RoundOf m β sb) (j : ℕ) :
    certZ β (fun l => (P l : ℝ)) j = qZ m sb P j := by
  unfold certZ qZ
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  rw [← certOK_ref hm β sb P h j]
  push_cast; rfl

/-- `qOK (2^z) ↔ qZ ≤ z` (for `j ≥ 1` and positive sizes). -/
theorem qOK_iff (hm : 0 < m) (β : Fin m → ℝ) (sb P : ℕ → ℚ) (h : RoundOf m β sb) (j : ℕ)
    (hj : 0 < j) (hP : ∀ l < j, 0 < P l) (z : ℤ) :
    qOK m sb P j ((2 : ℚ) ^ z) ↔ qZ m sb P j ≤ z := by
  rw [← certOK_ref hm β sb P h j, ← certZ_ref hm β sb P h j]
  push_cast
  exact certOK_iff_le hm β _ j hj (fun l hl => by exact_mod_cast hP l hl) z

/-- The certified guess (rational form). -/
noncomputable def qLam (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) : ℚ :=
  if j = 0 then 0 else (2 : ℚ) ^ qZ m sb P j

theorem certLam_ref (hm : 0 < m) (β : Fin m → ℝ) (sb P : ℕ → ℚ) (h : RoundOf m β sb) (j : ℕ) :
    certLam β (fun l => (P l : ℝ)) j = ((qLam m sb P j : ℚ) : ℝ) := by
  unfold certLam qLam
  split_ifs
  · simp
  · rw [certZ_ref hm β sb P h j]; push_cast; rfl

/-- The level loop: `qLevAux k` is the level found after testing levels `1, …, k`. -/
def qLevAux (top lam p : ℚ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if p ≤ qr top (k + 1) * lam then k + 1 else qLevAux top lam p k

theorem qLevAux_eq (top lam p : ℚ) (k : ℕ) :
    qLevAux top lam p k = max 1 (Nat.findGreatest (fun k => p ≤ qr top k * lam) k) := by
  induction k with
  | zero => simp [qLevAux]
  | succ k ih =>
    simp only [qLevAux]
    split_ifs with h
    · rw [Nat.findGreatest_eq h]; omega
    · rw [Nat.findGreatest_of_not h, ih]

theorem jobLevel_ref (hm : 0 < m) (β : Fin m → ℝ) (sb : ℕ → ℚ) (h : RoundOf m β sb)
    (lam p : ℚ) :
    jobLevel β (lam : ℝ) (p : ℝ) = qLevAux (pmax sb m) lam p (numGroups m) := by
  rw [qLevAux_eq]
  unfold jobLevel
  congr 2
  ext k
  rw [← groupSpeed_ref hm β sb h k]
  constructor <;> intro hh <;> exact_mod_cast hh

/-- The share of machine `i` (rational form). -/
noncomputable def qFrac (m : ℕ) (sb P : ℕ → ℚ) (j i : ℕ) : ℚ :=
  let lev := qLevAux (pmax sb m) (qLam m sb P j) (P j) (numGroups m)
  if qr (pmax sb m) lev ≤ sb i then sb i / qS m sb (qr (pmax sb m) lev) else 0

theorem certFrac_ref (hm : 0 < m) (β : Fin m → ℝ) (sb P : ℕ → ℚ) (h : RoundOf m β sb) (j : ℕ)
    (i : Fin m) :
    certFrac β (fun l => (P l : ℝ)) j i = ((qFrac m sb P j i.val : ℚ) : ℝ) := by
  unfold certFrac propShare qFrac
  simp only
  rw [certLam_ref hm β sb P h j, jobLevel_ref hm β sb h]
  set lev := qLevAux (pmax sb m) (qLam m sb P j) (P j) (numGroups m)
  rw [show ∑ t ∈ feasibleSet β lev, roundSpeed (β t) = levelCap β lev from rfl,
    ← levelCap_ref hm β sb h lev]
  unfold feasibleSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← groupSpeed_ref hm β sb h lev, ← h.2 i]
  split_ifs with h1 h2 h2
  · push_cast; rfl
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · simp

/-! ## The search for `qZ` -/

/-- The second half of the certificate test (the program's loop test). -/
def qOK2 (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (T : ℚ) : Prop :=
  ∀ k, 1 ≤ k → k + 1 ≤ numGroups m →
    qBig P j (qr (pmax sb m) (k + 1) * T) ≤ T * qS m sb (qr (pmax sb m) k)

theorem pmax_nonneg (f : ℕ → ℚ) (k : ℕ) : 0 ≤ pmax f k := by
  induction k with
  | zero => simp [pmax]
  | succ k ih => simp only [pmax]; exact le_trans ih (le_max_left _ _)

theorem pmax_le_iff (f : ℕ → ℚ) (k : ℕ) (X : ℚ) (hX : 0 ≤ X) :
    pmax f k ≤ X ↔ ∀ l < k, f l ≤ X := by
  constructor
  · intro h l hl; exact le_trans (le_pmax f k l hl) h
  · intro h
    rcases pmax_mem f k with h0 | ⟨i, hi, he⟩
    · rw [h0]; exact hX
    · rw [he]; exact h i hi

theorem pmax_pos (f : ℕ → ℚ) (k : ℕ) (hk : 0 < k) (h0 : 0 < f 0) : 0 < pmax f k :=
  lt_of_lt_of_le h0 (le_pmax f k 0 hk)

/-- The start exponent `z₀ = ⌈log₂ (max_{l<j} P_l / top)⌉`. -/
noncomputable def qz0 (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) : ℤ := Int.clog 2 (pmax P j / pmax sb m)

theorem qr_one (top : ℚ) : qr top 1 = top := by simp [qr]

theorem cond1_iff (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (hj : 0 < j) (hP0 : 0 < P 0)
    (htop : 0 < pmax sb m) (z : ℤ) :
    (∀ l < j, P l ≤ qr (pmax sb m) 1 * (2 : ℚ) ^ z) ↔ qz0 m sb P j ≤ z := by
  rw [qr_one, ← pmax_le_iff P j _ (by positivity), qz0, ← div_le_iff₀' htop]
  have := Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) (by norm_num)
    (div_pos (pmax_pos P j hj hP0) htop) (x := z)
  push_cast at this
  exact this

theorem qOK_iff_qOK2 (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (hj : 0 < j) (hP0 : 0 < P 0)
    (htop : 0 < pmax sb m) (z : ℤ) (hz : qz0 m sb P j ≤ z) :
    qOK m sb P j ((2 : ℚ) ^ z) ↔ qOK2 m sb P j ((2 : ℚ) ^ z) := by
  unfold qOK qOK2
  rw [cond1_iff m sb P j hj hP0 htop z]
  tauto

theorem qS_nonneg (m : ℕ) (sb : ℕ → ℚ) (thr : ℚ) (hsb : ∀ i < m, 0 ≤ sb i) :
    0 ≤ qS m sb thr := by
  unfold qS
  apply Finset.sum_nonneg; intro i hi
  split_ifs
  · exact hsb i (Finset.mem_range.mp hi)
  · exact le_rfl

theorem qOK_large (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (hj : 0 < j) (hP0 : 0 < P 0)
    (htop : 0 < pmax sb m) (hsb : ∀ i < m, 0 ≤ sb i) :
    qOK m sb P j ((2 : ℚ) ^ (qz0 m sb P j + (numGroups m - 1 : ℕ))) := by
  set z0 := qz0 m sb P j
  have h1 := (cond1_iff m sb P j hj hP0 htop z0).mpr le_rfl
  rw [qr_one] at h1
  refine ⟨?_, ?_⟩
  · rw [cond1_iff m sb P j hj hP0 htop]; omega
  · intro k hk hkK
    have hz : qBig P j (qr (pmax sb m) (k + 1) * (2 : ℚ) ^ (z0 + (numGroups m - 1 : ℕ))) = 0 := by
      unfold qBig
      apply Finset.sum_eq_zero
      intro l hl
      rw [if_neg]
      push_neg
      refine le_trans (h1 l (Finset.mem_range.mp hl)) ?_
      · unfold qr
        rw [zpow_add₀ (by norm_num), zpow_natCast]
        have e : (2 : ℚ) ^ (numGroups m - 1) = 2 ^ (k + 1 - 1) * 2 ^ (numGroups m - 1 - k) := by
          rw [← pow_add]; congr 1; omega
        rw [e]
        have : (1 : ℚ) ≤ 2 ^ (numGroups m - 1 - k) := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℚ) < 2 ^ (k + 1 - 1) := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        have h3 : 0 < pmax sb m * (2 : ℚ) ^ z0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos h3 h2))]
    rw [hz]
    exact mul_nonneg (by positivity) (qS_nonneg m sb _ hsb)

/-- Bounds on `qZ`: `z₀ ≤ qZ ≤ z₀ + K − 1`. -/
theorem qZ_bounds (hm : 0 < m) (β : Fin m → ℝ) (sb P : ℕ → ℚ) (h : RoundOf m β sb) (j : ℕ)
    (hj : 0 < j) (hP : ∀ l < j, 0 < P l) (htop : 0 < pmax sb m) (hsb : ∀ i < m, 0 ≤ sb i) :
    qz0 m sb P j ≤ qZ m sb P j ∧ qZ m sb P j ≤ qz0 m sb P j + (numGroups m - 1 : ℕ) := by
  have hP0 := hP 0 hj
  constructor
  · have := (qOK_iff hm β sb P h j hj hP (qZ m sb P j)).mpr le_rfl
    exact (cond1_iff m sb P j hj hP0 htop _).mp this.1
  · exact (qOK_iff hm β sb P h j hj hP _).mp (qOK_large m sb P j hj hP0 htop hsb)

/-- `2^{⌈log₂ x⌉} = 1 / 2^{⌊log₂ (1/x)⌋}`. -/
theorem cpow_eq (x : ℚ) : (2 : ℚ) ^ Int.clog 2 x = 1 / (2 : ℚ) ^ Int.log 2 (1 / x) := by
  rw [one_div x, Int.log_inv, zpow_neg, one_div, inv_inv]

/-! ## Rational speeds -/

theorem int_log_cast (q : ℚ) (hq : 0 < q) : Int.log 2 ((q : ℚ) : ℝ) = Int.log 2 q := by
  set L := Int.log 2 q
  have h1 : (2 : ℚ) ^ L ≤ q := Int.zpow_log_le_self (by norm_num) hq
  have h2 : q < (2 : ℚ) ^ (L + 1) := Int.lt_zpow_succ_log_self (by norm_num) q
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have r1 : (2 : ℝ) ^ L ≤ (q : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h1; rwa [Rat.cast_zpow, Rat.cast_ofNat] at this
  have r2 : (q : ℝ) < (2 : ℝ) ^ (L + 1) := by
    have := (Rat.cast_lt (K := ℝ)).mpr h2; rwa [Rat.cast_zpow, Rat.cast_ofNat] at this
  have a1 := (zpow_le_iff hq' L).mp r1
  have a2 : ¬ (L + 1 ≤ Int.log 2 (q : ℝ)) := fun h =>
    (not_le.mpr r2) ((zpow_le_iff hq' _).mpr h)
  omega

/-- The ℕ-indexed extension of a speed vector (`1` outside `0, …, m−1`). -/
def extN {m : ℕ} (b : Fin m → ℚ) : ℕ → ℚ := fun i => if h : i < m then b ⟨i, h⟩ else 1

/-- Rounded speeds `2^⌊log₂ b_i⌋`. -/
noncomputable def rsbN {m : ℕ} (b : Fin m → ℚ) : ℕ → ℚ := fun i => (2 : ℚ) ^ Int.log 2 (extN b i)

theorem roundOf_rat {m : ℕ} (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) :
    RoundOf m (fun i => (b i : ℝ)) (rsbN b) := by
  refine ⟨fun i => by simp only; exact_mod_cast hb i, fun i => ?_⟩
  simp only [rsbN, extN, dif_pos i.isLt, roundSpeed]
  rw [int_log_cast _ (hb i)]
  push_cast; rfl

theorem rsbN_pos {m : ℕ} (b : Fin m → ℚ) (i : ℕ) : 0 < rsbN b i := by
  unfold rsbN; positivity

/-! ## The fee in rational form -/

/-- ℕ-indexed sizes (`0` beyond the end), as `extendSeq`. -/
def seqN {n : ℕ} (pre : Fin n → ℚ) : ℕ → ℚ := fun k => if h : k < n then pre ⟨k, h⟩ else 0

theorem extendSeq_cast {n : ℕ} (pre : Fin n → ℚ) :
    extendSeq (fun k => (pre k : ℝ)) = fun l => ((seqN pre l : ℚ) : ℝ) := by
  ext l; unfold extendSeq seqN; split_ifs <;> simp

/-- ℕ-indexed machines of the earlier jobs. -/
def pastN {m j : ℕ} (past : Fin j → Fin m) : ℕ → ℕ := fun l => if h : l < j then (past ⟨l, h⟩).val else 0

/-- `V_k` in rational form. -/
noncomputable def qV (m : ℕ) (bN sb : ℕ → ℚ) (k : ℕ) : ℚ :=
  (∑ i ∈ range m, if qr (pmax sb m) k ≤ sb i then sb i / bN i else 0) / qS m sb (qr (pmax sb m) k)

theorem lvV_ref (hm : 0 < m) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (k : ℕ) :
    lvV (fun i => (b i : ℝ)) k = ((qV m (extN b) (rsbN b) k : ℚ) : ℝ) := by
  have h := roundOf_rat b hb
  unfold lvV qV
  push_cast
  rw [levelCap_ref hm _ _ h k]
  congr 1
  unfold feasibleSet
  rw [Finset.sum_filter, Finset.sum_range (fun i => ((if qr (pmax (rsbN b) m) k ≤ rsbN b i then
    rsbN b i / extN b i else 0 : ℚ) : ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← groupSpeed_ref hm _ _ h k, ← h.2 i]
  have e : extN b i.val = b i := by simp [extN, i.isLt]
  split_ifs with h1 h2 h2
  · push_cast; rw [e]
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · simp

/-- The fee charged to job `j`, in rational form. -/
noncomputable def qFee (m j : ℕ) (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m) : ℚ :=
  -(∑ i ∈ range m, ((∑ l ∈ range j, if pastN past l = i then seqN pre l else 0) / extN b i) *
      qFrac m (rsbN b) (seqN pre) j i) +
    ∑ k ∈ Finset.Icc 2 (numGroups m),
      (if qr (pmax (rsbN b) m) k * qLam m (rsbN b) (seqN pre) j < seqN pre j then
        (qV m (extN b) (rsbN b) k - qV m (extN b) (rsbN b) (k - 1)) *
          (qr (pmax (rsbN b) m) k * qLam m (rsbN b) (seqN pre) j)
      else 0)

theorem fee_ref (hm : 0 < m) (j : ℕ) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i)
    (pre : Fin (j + 1) → ℚ) (hpre : ∀ k, 0 < pre k) (past : Fin j → Fin m) :
    (certMech m).fee (fun i => (b i : ℝ)) j (fun k => (pre k : ℝ)) past =
      ((qFee m j b pre past : ℚ) : ℝ) := by
  have h := roundOf_rat b hb
  show myersonFee certAlg _ j _ past = _
  rw [myersonFee_cert _ j _ past (by exact_mod_cast hpre (Fin.last j))]
  rw [extendSeq_cast pre]
  unfold qFee
  push_cast
  have hlast : ((pre (Fin.last j) : ℚ) : ℝ) = ((seqN pre j : ℚ) : ℝ) := by
    simp [seqN]; rfl
  congr 1
  · congr 1
    conv_rhs => rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [certFrac_ref hm _ _ _ h j i]
    congr 1
    unfold curCompletion
    have e : extN b i.val = b i := by simp [extN, i.isLt]
    rw [e]
    congr 1
    rw [Finset.sum_filter]
    conv_rhs => rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro l _
    have e1 : pastN past l.val = (past l).val := by simp [pastN, l.isLt]
    have e2 : seqN pre l.val = pre (Fin.castSucc l) := by
      simp [seqN, show l.val < j + 1 by omega]; rfl
    rw [e1, e2]
    simp only [Fin.init, Fin.val_inj]
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro k _
    rw [groupSpeed_ref hm _ _ h k |>.symm, certLam_ref hm _ _ _ h j, lvV_ref hm b hb k,
      lvV_ref hm b hb (k - 1), hlast]
    split_ifs with h1 h2 h2
    · push_cast; rfl
    · exfalso; exact h2 (by exact_mod_cast h1)
    · exfalso; exact h1 (by exact_mod_cast h2)
    · simp

theorem alloc_ref (hm : 0 < m) (j : ℕ) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i)
    (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m) (i : Fin m) :
    (certMech m).alg.alloc (fun i => (b i : ℝ)) j (fun k => (pre k : ℝ)) past i =
      ((qFrac m (rsbN b) (seqN pre) j i.val : ℚ) : ℝ) := by
  show certFrac _ (extendSeq _) j i = _
  rw [extendSeq_cast pre]
  exact certFrac_ref hm _ _ _ (roundOf_rat b hb) j i

end CMProof

end

-- ===== Solutions.Work.RamScan =====
section
/-!
# Loops scanning memory arrays (stride 8)
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof

namespace RamKit

/-! ## Size of a sum -/

theorem size_add_le2 (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  have := size_add_le' a b
  have h1 : 1 ≤ Nat.size a := Nat.size_pos.mpr ha
  have h2 : 1 ≤ Nat.size b := Nat.size_pos.mpr hb
  omega

theorem size_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    Nat.size (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Nat.size (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (size_add_le2 _ _).trans (by omega)

theorem size_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    Nat.size (∏ i ∈ s, a i) ≤ ∑ i ∈ s, Nat.size (a i) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.size_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (size_mul_le' _ _).trans (by omega)

theorem ratSize_sum_le {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    ratSize (∑ i ∈ s, q i) ≤ 2 * ∑ i ∈ s, ratSize (q i) + 3 := by
  set D := ∏ i ∈ s, (q i).den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hdvd : ∀ i ∈ s, (q i).den ∣ D := fun i hi => Finset.dvd_prod_of_mem _ hi
  set z : ℤ := ∑ i ∈ s, (q i).num * ((D / (q i).den : ℕ) : ℤ) with hz
  have hxz : (∑ i ∈ s, q i) * (D : ℚ) = (z : ℚ) := by
    rw [Finset.sum_mul, hz]; simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    apply Finset.sum_congr rfl; intro i hi
    have e : (D : ℚ) = ((q i).den : ℚ) * ((D / (q i).den : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i hi)]
    rw [e, ← mul_assoc, Rat.mul_den_eq_num]
  have hb := ratSize_le_of_mul _ D z hDpos hxz
  have hzle : z.natAbs ≤ (∑ i ∈ s, (q i).num.natAbs) * D := by
    rw [hz]
    refine (Int.natAbs_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i hi
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have h1 := (size_mono hzle).trans (size_mul_le' _ _)
  have h2 := size_sum_le s (fun i => (q i).num.natAbs)
  have h3 : Nat.size D ≤ ∑ i ∈ s, Nat.size (q i).den + 1 := size_prod_le s _
  have h4 : ∑ i ∈ s, Nat.size (q i).num.natAbs + 2 * ∑ i ∈ s, Nat.size (q i).den ≤
      2 * ∑ i ∈ s, ratSize (q i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    unfold ratSize; omega
  omega

/-! ## A generic accumulate loop -/

/-- `acc := init; for ir < r[nr]: if c ≤ 0 then acc := e1 else acc := e2`. -/
def ifLoop (ir nr acc : ℕ) (init : ℚ) (c e1 e2 : Ex) : St :=
  .seq (sSet acc (.c init)) (sFor ir nr (sIf c (sSet acc e1) (sSet acc e2)))

/-- The loop state at iteration `i`. -/
def Good (ir acc : ℕ) (A : ℕ → ℚ) (s0 t : State) (i : ℕ) : Prop :=
  t.regs ir = i ∧ t.regs acc = A i ∧ t.mem = s0.mem ∧
    ∀ r < 1000, r ≠ ir → r ≠ acc → t.regs r = s0.regs r

theorem ifLoop_spec (inp : List Bool) (ω : ℕ → Bool) (ir nr acc : ℕ) (hir : ir < 1000)
    (hnr : nr < 1000) (hacc : acc < 1000) (h1 : ir ≠ nr) (h2 : acc ≠ ir) (h3 : acc ≠ nr)
    (init : ℚ) (c e1 e2 : Ex) (hc : c.wf TB) (he1 : e1.wf TB) (he2 : e2.wf TB)
    (N : ℕ) (A : ℕ → ℚ) (hA0 : A 0 = init) (W : ℕ) (hW : ratSize init ≤ W) (s0 : State)
    (hN : s0.regs nr = N) (hh : s0.halted = false)
    (hstep : ∀ t i, i < N → Good ir acc A s0 t i →
      c.SzLe t W ∧ ratSize (c.ev t) ≤ W ∧ e1.SzLe t W ∧ e2.SzLe t W ∧
      (c.ev t ≤ 0 → e1.ev t = A (i + 1)) ∧ (0 < c.ev t → e2.ev t = A (i + 1))) :
    ∃ s', Exec inp ω (ifLoop ir nr acc init c e1 e2) s0 s' ∧ s'.regs acc = A N ∧
      (∀ r < 1000, r ≠ ir → r ≠ acc → s'.regs r = s0.regs r) ∧ s'.mem = s0.mem ∧
      s'.inPos = s0.inPos ∧ s'.out = s0.out ∧ s'.coins = s0.coins ∧ s'.halted = false ∧
      s'.cost ≤ s0.cost + (W + 1) + N * (((c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) + W + 7) +
        4 * Nat.size N + 26) + 3 * Nat.size N + 11 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set Bd := (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) + W + 7 with hBd
  have hci : (Ex.c init).wf TB := by simp
  set s1 := setS inp ω acc (.c init) s0 with hs1
  have ex1 : Exec inp ω (sSet acc (.c init)) s0 s1 := exec_set acc _ s0 hci (hTB acc hacc)
  obtain ⟨_, v1, f1, m1, p1, o1, c1, hl1, cost1⟩ := setS_spec inp ω acc (.c init) s0 hci (hTB acc hacc)
  let J : ℕ → State → Prop := fun k t => t.regs acc = A k ∧ t.mem = s0.mem ∧
    (∀ r < 1000, r ≠ ir → r ≠ acc → t.regs r = s0.regs r) ∧ t.inPos = s0.inPos ∧
    t.out = s0.out ∧ t.coins = s0.coins
  have hst : ∀ k, Stable ir (J k) := by
    intro k t t' ⟨j1, j2, j3, j4, j5, j6⟩ hr hm hp ho hcn
    exact ⟨(hr acc hacc h2).trans j1, hm.trans j2,
      fun r hr1 hri hra => (hr r hr1 hri).trans (j3 r hr1 hri hra), hp.trans j4, ho.trans j5,
      hcn.trans j6⟩
  have hbody : ∀ k < N, ∀ t, J k t → t.halted = false → t.regs ir = k → t.regs nr = N →
      ∃ t', Exec inp ω (sIf c (sSet acc e1) (sSet acc e2)) t t' ∧ J (k + 1) t' ∧
        t'.regs ir = k ∧ t'.regs nr = N ∧ t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6⟩ _ hik hnk
    have hG : Good ir acc A s0 t k := ⟨hik, j1, j2, j3⟩
    obtain ⟨z1, z2, _, _, _, _⟩ := hstep t k hk hG
    set t0 := condS inp ω c t with ht0
    obtain ⟨_, _, sa, _⟩ := condS_spec inp ω c t hc
    have hG0 : Good ir acc A s0 t0 k := ⟨(sa.regs ir (hTB ir hir)).trans hik,
      (sa.regs acc (hTB acc hacc)).trans j1, sa.mem.trans j2,
      fun r hr hri hra => (sa.regs r (hTB r hr)).trans (j3 r hr hri hra)⟩
    obtain ⟨_, _, y1, y2, y3, y4⟩ := hstep t0 k hk hG0
    have hcev : c.ev t0 = c.ev t := Ex.ev_same hc sa
    have hc0 : t0.cost ≤ t.cost + c.nodes * (2 * W + 6) + W + 1 :=
      condS_cost_le inp ω c t hc W z1 z2
    have hfr : ∀ (e : Ex), e.wf TB → ∀ t' : State, t' = setS inp ω acc e t0 →
        e.ev t0 = A (k + 1) → J (k + 1) t' ∧ t'.regs ir = k ∧ t'.regs nr = N := by
      intro e he t' ht' hv
      obtain ⟨_, w1, w2, w3, w4, w5, w6, _, _⟩ := setS_spec inp ω acc e t0 he (hTB acc hacc)
      subst ht'
      refine ⟨⟨by rw [w1, hv], by rw [w3, hG0.2.2.1], fun r hr hri hra => by
        rw [w2 r (hTB r hr) hra]; exact hG0.2.2.2 r hr hri hra, by rw [w4, sa.inPos, j4],
        by rw [w5, sa.out, j5], by rw [w6, sa.coins, j6]⟩, ?_, ?_⟩
      · rw [w2 ir (hTB ir hir) (Ne.symm h2)]; exact hG0.1
      · rw [w2 nr (hTB nr hnr) (Ne.symm h3), sa.regs nr (hTB nr hnr)]; exact hnk
    rcases le_or_gt (c.ev t) 0 with hle | hgt
    · have ex := exec_if_le (inp := inp) (ω := ω) c hc (sSet acc e1) (sSet acc e2) t _ hle
        (exec_set acc e1 t0 he1 (hTB acc hacc))
      obtain ⟨a1, a2, a3⟩ := hfr e1 he1 _ rfl (y3 (hcev ▸ hle))
      refine ⟨_, ex, a1, a2, a3, ?_⟩
      have := setS_cost_le inp ω acc e1 t0 he1 (hTB acc hacc) W y1
      have : e1.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) - c.nodes * (2 * W + 6) := by
        rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have : c.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ex := exec_if_gt (inp := inp) (ω := ω) c hc (sSet acc e1) (sSet acc e2) t _ hgt
        (exec_set acc e2 t0 he2 (hTB acc hacc))
      obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := hfr e2 he2 _ rfl (y4 (hcev ▸ hgt))
      refine ⟨_, ex, ⟨by rw [jmp_regs _ _ hacc]; exact a1, by rw [jmp_mem]; exact a2,
        fun r hr hri hra => by rw [jmp_regs _ _ hr]; exact a3 r hr hri hra, a4, a5, a6⟩,
        by rw [jmp_regs _ _ hir]; exact a7, by rw [jmp_regs _ _ hnr]; exact a8, ?_⟩
      have := setS_cost_le inp ω acc e2 t0 he2 (hTB acc hacc) W y2
      have : e2.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) - c.nodes * (2 * W + 6) := by
        rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have : c.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [jmp_cost']
      omega
  have hJ0 : J 0 s1 := ⟨by rw [v1, hA0]; rfl, m1, fun r hr hri hra => f1 r (hTB r hr) hra, p1, o1, c1⟩
  have hN1 : s1.regs nr = N := by rw [f1 nr (hTB nr hnr) (Ne.symm h3), hN]
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6⟩, hiN, _, hcost⟩ :=
    for_spec ir nr hir hnr h1 N _ J Bd hst hbody s1 hJ0 (by rw [hl1, hh]) hN1
  refine ⟨s', .seq ex1 ex, j1, j3, j2, j4, j5, j6, by rw [ex.halted, hl1, hh], ?_⟩
  have : s1.cost ≤ s0.cost + (W + 1) := by rw [cost1]; simp only [Ex.cost]; omega
  omega

/-! ## Helpers for the instances -/

theorem ratSize_two_le (q : ℚ) : 2 ≤ ratSize q := by
  have := ratSize_den_le q; have := Nat.size_pos.mpr q.den_pos; omega

theorem ratSize_nat_small (n : ℕ) : ratSize (n : ℚ) ≤ n + 2 := by
  rw [ratSize_nat]; have := size_le_self n; omega

theorem ratSize_ite_le (p : Prop) [Decidable p] (x : ℚ) :
    ratSize (if p then x else 0) ≤ ratSize x := by
  split_ifs
  · exact le_rfl
  · rw [ratSize_zero']; exact ratSize_two_le x

theorem psum_size (f : ℕ → ℚ) (k B : ℕ) (hf : ∀ i < k, ratSize (f i) ≤ B) :
    ratSize (∑ i ∈ Finset.range k, f i) ≤ 2 * (k * B) + 3 := by
  have h := ratSize_sum_le (Finset.range k) f
  have : ∑ i ∈ Finset.range k, ratSize (f i) ≤ ∑ _i ∈ Finset.range k, B :=
    Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem ld_addr (t : State) (stride off ir i : ℕ) (v : ℚ) (W : ℕ) (hi : t.regs ir = i)
    (hs1 : 1 ≤ stride) (hW : stride * i + off + stride + 2 ≤ W)
    (hv : t.mem ((stride * i + off : ℕ) : ℤ) = v) (hvW : ratSize v ≤ W) :
    (Ex.ld (addrE stride off ir)).ev t = v ∧ (Ex.ld (addrE stride off ir)).SzLe t W := by
  have hav := addrE_ev stride off ir t i hi
  have hev : (Ex.ld (addrE stride off ir)).ev t = v := by rw [ev_ld, hav, floor_natCast_q, hv]
  refine ⟨hev, ?_⟩
  rw [SzLe_ld]
  have h1 := ratSize_nat_small stride
  have h2 := ratSize_nat_small i
  have h3 := ratSize_nat_small off
  have h4 := ratSize_nat_small (stride * i)
  have h5 := ratSize_nat_small (stride * i + off)
  have : i ≤ stride * i := Nat.le_mul_of_pos_left i hs1
  refine ⟨?_, by rw [hav]; omega, by rw [← ev_ld, hev]; exact hvW⟩
  simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, hi]
  rw [← Nat.cast_mul]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

theorem loop_cost (c0 B N n W : ℕ) (hN : N ≤ B) (hn : n ≤ 40) (hW : W = 8 * (B + 1) ^ 2) :
    c0 + (W + 1) + N * ((n * (2 * W + 6) + W + 7) + 4 * Nat.size N + 26) + 3 * Nat.size N + 11
      ≤ c0 + 1000 * (B + 1) ^ 3 := by
  have hs := size_le_self N
  set X := B + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hY : X ^ 3 = X * X ^ 2 := by ring
  have e1 : n * (2 * W + 6) ≤ 40 * (2 * W + 6) := Nat.mul_le_mul_right _ hn
  have e2 : (n * (2 * W + 6) + W + 7) + 4 * Nat.size N + 26 ≤ 945 * X ^ 2 := by omega
  have e3 : N * ((n * (2 * W + 6) + W + 7) + 4 * Nat.size N + 26) ≤ 945 * (X * X ^ 2) :=
    (Nat.mul_le_mul (show N ≤ X by omega) e2).trans (le_of_eq (by ring))
  have e4 : X ^ 2 ≤ X * X ^ 2 := Nat.le_mul_of_pos_left _ hX1
  rw [hY]; omega

/-! ## `sLoop`: `r[res] := qS m sb r[thr]` -/

def sC (thr : ℕ) : Ex := .sub (.r thr) (.ld (addrE 8 3 20))
def sE (res : ℕ) : Ex := .add (.r res) (.ld (addrE 8 3 20))

def sLoop (thr res : ℕ) : St := ifLoop 20 10 res 0 (sC thr) (sE res) (.r res)

theorem sLoop_spec (inp : List Bool) (ω : ℕ → Bool) (thr res : ℕ) (hthr : thr < 1000)
    (hres : res < 1000) (h1 : thr ≠ 20) (h2 : res ≠ 20) (h3 : res ≠ 10) (h4 : thr ≠ res)
    (m B : ℕ) (sb : ℕ → ℚ) (s : State) (hm : s.regs 10 = m) (hmB : m ≤ B)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (hthB : ratSize (s.regs thr) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sLoop thr res) s s' ∧ s'.regs res = qS m sb (s.regs thr) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ res → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set th := s.regs thr with hth
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  let A : ℕ → ℚ := fun k => ∑ i ∈ Finset.range k, if th ≤ sb i then sb i else 0
  have sA : ∀ k ≤ m, ratSize (A k) ≤ 2 * (B + 1) ^ 2 + 3 := by
    intro k hk
    have := psum_size (fun i => if th ≤ sb i then sb i else 0) k B
      (fun i hi => (ratSize_ite_le _ _).trans (hsbB i (by omega)))
    have : k * B ≤ (B + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [A]; omega
  have hcwf : (sC thr).wf TB := by simp (maxDischargeDepth := 8) [sC, addrE, Ex.wf, hTB, hthr]
  have hewf : (sE res).wf TB := by simp (maxDischargeDepth := 8) [sE, addrE, Ex.wf, hTB, hres]
  have hrwf : (Ex.r res).wf TB := by simp [Ex.wf, hTB, hres]
  have key := ifLoop_spec inp ω 20 10 res (by norm_num) (by norm_num) hres (by norm_num) h2 h3 0
      (sC thr) (sE res) (.r res) hcwf hewf hrwf m A (by simp [A]) (8 * (B + 1) ^ 2)
      (by rw [ratSize_zero']; omega) s hm hh ?_
  · obtain ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost⟩ := key
    refine ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B m _ _ hmB
      (by simp [sC, sE, Ex.nodes, addrE]) rfl)⟩
  · intro t i hi ⟨g1, g2, g3, g4⟩
    have ht : t.regs thr = th := g4 thr hthr h1 h4
    have hmem : t.mem ((8 * i + 3 : ℕ) : ℤ) = sb i := by rw [g3]; exact hsb i hi
    obtain ⟨lev, lsz⟩ := ld_addr t 8 3 20 i (sb i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem (by have := hsbB i hi; omega)
    have hAi := sA i (by omega)
    have hAi1 := sA (i + 1) (by omega)
    have hsbi := hsbB i hi
    have hsub := ratSize_sub_le th (sb i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sC, SzLe_sub]
      exact ⟨by rw [SzLe_r, ht]; omega, lsz, by rw [ev_r, ht]; omega, by rw [lev]; omega⟩
    · rw [sC, ev_sub, ev_r, ht, lev]; omega
    · rw [sE, SzLe_add]
      exact ⟨by rw [SzLe_r, g2]; omega, lsz, by rw [ev_r, g2]; omega, by rw [lev]; omega⟩
    · rw [SzLe_r, g2]; omega
    · intro hc
      rw [sC, ev_sub, ev_r, ht, lev] at hc
      rw [sE, ev_add, ev_r, g2, lev]
      simp only [A, Finset.sum_range_succ]
      rw [if_pos (by linarith)]
    · intro hc
      rw [sC, ev_sub, ev_r, ht, lev] at hc
      rw [ev_r, g2]
      simp only [A, Finset.sum_range_succ]
      rw [if_neg (not_le.mpr (by linarith)), add_zero]

/-! ## `uLoop`: `r[res] := ∑_{i<m, thr ≤ sb i} sb i / b i` -/

def uE (res : ℕ) : Ex := .add (.r res) (.div (.ld (addrE 8 3 20)) (.ld (addrE 8 0 20)))

def uLoop (thr res : ℕ) : St := ifLoop 20 10 res 0 (sC thr) (uE res) (.r res)

theorem uLoop_spec (inp : List Bool) (ω : ℕ → Bool) (thr res : ℕ) (hthr : thr < 1000)
    (hres : res < 1000) (h1 : thr ≠ 20) (h2 : res ≠ 20) (h3 : res ≠ 10) (h4 : thr ≠ res)
    (m B : ℕ) (b sb : ℕ → ℚ) (s : State) (hm : s.regs 10 = m) (hmB : m ≤ B)
    (hb : ∀ i < m, s.mem ((8 * i : ℕ) : ℤ) = b i) (hbB : ∀ i < m, ratSize (b i) ≤ B)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (hthB : ratSize (s.regs thr) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (uLoop thr res) s s' ∧
      s'.regs res = ∑ i ∈ Finset.range m, (if s.regs thr ≤ sb i then sb i / b i else 0) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ res → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set th := s.regs thr with hth
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  let A : ℕ → ℚ := fun k => ∑ i ∈ Finset.range k, if th ≤ sb i then sb i / b i else 0
  have sA : ∀ k ≤ m, ratSize (A k) ≤ 4 * (B + 1) ^ 2 + 3 := by
    intro k hk
    have := psum_size (fun i => if th ≤ sb i then sb i / b i else 0) k (2 * B)
      (fun i hi => (ratSize_ite_le _ _).trans ((ratSize_div_le _ _).trans
        (by have := hsbB i (by omega); have := hbB i (by omega); omega)))
    have : k * B ≤ (B + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have : k * (2 * B) = 2 * (k * B) := by ring
    simp only [A]; omega
  have hcwf : (sC thr).wf TB := by simp (maxDischargeDepth := 8) [sC, addrE, Ex.wf, hTB, hthr]
  have hewf : (uE res).wf TB := by simp (maxDischargeDepth := 8) [uE, addrE, Ex.wf, hTB, hres]
  have hrwf : (Ex.r res).wf TB := by simp [Ex.wf, hTB, hres]
  have key := ifLoop_spec inp ω 20 10 res (by norm_num) (by norm_num) hres (by norm_num) h2 h3 0
      (sC thr) (uE res) (.r res) hcwf hewf hrwf m A (by simp [A]) (8 * (B + 1) ^ 2)
      (by rw [ratSize_zero']; omega) s hm hh ?_
  · obtain ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost⟩ := key
    refine ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B m _ _ hmB
      (by simp [sC, uE, Ex.nodes, addrE]) rfl)⟩
  · intro t i hi ⟨g1, g2, g3, g4⟩
    have ht : t.regs thr = th := g4 thr hthr h1 h4
    have hmem : t.mem ((8 * i + 3 : ℕ) : ℤ) = sb i := by rw [g3]; exact hsb i hi
    have hmem0 : t.mem ((8 * i + 0 : ℕ) : ℤ) = b i := by rw [g3]; exact hb i hi
    have hsbi := hsbB i hi
    have hbi := hbB i hi
    obtain ⟨lev, lsz⟩ := ld_addr t 8 3 20 i (sb i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem (by omega)
    obtain ⟨lev0, lsz0⟩ := ld_addr t 8 0 20 i (b i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem0 (by omega)
    have hAi := sA i (by omega)
    have hAi1 := sA (i + 1) (by omega)
    have hsub := ratSize_sub_le th (sb i)
    have hdiv := ratSize_div_le (sb i) (b i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sC, SzLe_sub]
      exact ⟨by rw [SzLe_r, ht]; omega, lsz, by rw [ev_r, ht]; omega, by rw [lev]; omega⟩
    · rw [sC, ev_sub, ev_r, ht, lev]; omega
    · rw [uE, SzLe_add, SzLe_div, ev_div, lev, lev0]
      exact ⟨by rw [SzLe_r, g2]; omega, ⟨lsz, lsz0, by omega, by omega⟩, by rw [ev_r, g2]; omega,
        by omega⟩
    · rw [SzLe_r, g2]; omega
    · intro hc
      rw [sC, ev_sub, ev_r, ht, lev] at hc
      rw [uE, ev_add, ev_div, ev_r, g2, lev, lev0]
      simp only [A, Finset.sum_range_succ]
      rw [if_pos (by linarith)]
    · intro hc
      rw [sC, ev_sub, ev_r, ht, lev] at hc
      rw [ev_r, g2]
      simp only [A, Finset.sum_range_succ]
      rw [if_neg (not_le.mpr (by linarith)), add_zero]

/-! ## `bigLoop`: `r[res] := qBig P j r[thr]` -/

def bC (thr : ℕ) : Ex := .sub (.ld (addrE 8 1 20)) (.r thr)
def bE (res : ℕ) : Ex := .add (.r res) (.ld (addrE 8 1 20))

def bigLoop (thr res : ℕ) : St := ifLoop 20 11 res 0 (bC thr) (.r res) (bE res)

theorem bigLoop_spec (inp : List Bool) (ω : ℕ → Bool) (thr res : ℕ) (hthr : thr < 1000)
    (hres : res < 1000) (h1 : thr ≠ 20) (h2 : res ≠ 20) (h3 : res ≠ 11) (h4 : thr ≠ res)
    (j B : ℕ) (P : ℕ → ℚ) (s : State) (hj : s.regs 11 = j) (hjB : j ≤ B)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hthB : ratSize (s.regs thr) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (bigLoop thr res) s s' ∧ s'.regs res = qBig P j (s.regs thr) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ res → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set th := s.regs thr with hth
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  let A : ℕ → ℚ := fun k => ∑ l ∈ Finset.range k, if th < P l then P l else 0
  have sA : ∀ k ≤ j, ratSize (A k) ≤ 2 * (B + 1) ^ 2 + 3 := by
    intro k hk
    have := psum_size (fun l => if th < P l then P l else 0) k B
      (fun l hl => (ratSize_ite_le _ _).trans (hPB l (by omega)))
    have : k * B ≤ (B + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [A]; omega
  have hcwf : (bC thr).wf TB := by simp (maxDischargeDepth := 8) [bC, addrE, Ex.wf, hTB, hthr]
  have hewf : (bE res).wf TB := by simp (maxDischargeDepth := 8) [bE, addrE, Ex.wf, hTB, hres]
  have hrwf : (Ex.r res).wf TB := by simp [Ex.wf, hTB, hres]
  have key := ifLoop_spec inp ω 20 11 res (by norm_num) (by norm_num) hres (by norm_num) h2 h3 0
      (bC thr) (.r res) (bE res) hcwf hrwf hewf j A (by simp [A]) (8 * (B + 1) ^ 2)
      (by rw [ratSize_zero']; omega) s hj hh ?_
  · obtain ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost⟩ := key
    refine ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B j _ _ hjB
      (by simp [bC, bE, Ex.nodes, addrE]) rfl)⟩
  · intro t i hi ⟨g1, g2, g3, g4⟩
    have ht : t.regs thr = th := g4 thr hthr h1 h4
    have hmem : t.mem ((8 * i + 1 : ℕ) : ℤ) = P i := by rw [g3]; exact hP i hi
    have hPi := hPB i hi
    obtain ⟨lev, lsz⟩ := ld_addr t 8 1 20 i (P i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem (by omega)
    have hAi := sA i (by omega)
    have hAi1 := sA (i + 1) (by omega)
    have hsub := ratSize_sub_le (P i) th
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bC, SzLe_sub]
      exact ⟨lsz, by rw [SzLe_r, ht]; omega, by rw [lev]; omega, by rw [ev_r, ht]; omega⟩
    · rw [bC, ev_sub, ev_r, ht, lev]; omega
    · rw [SzLe_r, g2]; omega
    · rw [bE, SzLe_add]
      exact ⟨by rw [SzLe_r, g2]; omega, lsz, by rw [ev_r, g2]; omega, by rw [lev]; omega⟩
    · intro hc
      rw [bC, ev_sub, ev_r, ht, lev] at hc
      rw [ev_r, g2]
      simp only [A, Finset.sum_range_succ]
      rw [if_neg (not_lt.mpr (by linarith)), add_zero]
    · intro hc
      rw [bC, ev_sub, ev_r, ht, lev] at hc
      rw [bE, ev_add, ev_r, g2, lev]
      simp only [A, Finset.sum_range_succ]
      rw [if_pos (by linarith)]

/-! ## `mxLoop`: `r[res] := pmax f N` (`f i` at memory `8i+off`, `N` in `r[nr]`) -/

def mC (off res : ℕ) : Ex := .sub (.ld (addrE 8 off 20)) (.r res)

def mxLoop (off nr res : ℕ) : St :=
  ifLoop 20 nr res 0 (mC off res) (.r res) (.ld (addrE 8 off 20))

theorem pmax_size (f : ℕ → ℚ) (N B : ℕ) (hf : ∀ i < N, ratSize (f i) ≤ B) :
    ∀ k ≤ N, ratSize (pmax f k) ≤ B + 2 := by
  intro k hk
  rcases pmax_mem f k with h | ⟨i, hi, he⟩
  · rw [h, ratSize_zero']; omega
  · rw [he]; have := hf i (by omega); omega

theorem mxLoop_spec (inp : List Bool) (ω : ℕ → Bool) (off nr res : ℕ) (hoff : off ≤ 7)
    (hnr : nr < 1000) (hres : res < 1000) (h1 : nr ≠ 20) (h2 : res ≠ 20) (h3 : res ≠ nr)
    (N B : ℕ) (f : ℕ → ℚ) (s : State) (hN : s.regs nr = N) (hNB : N ≤ B)
    (hf : ∀ i < N, s.mem ((8 * i + off : ℕ) : ℤ) = f i) (hfB : ∀ i < N, ratSize (f i) ≤ B)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω (mxLoop off nr res) s s' ∧ s'.regs res = pmax f N ∧
      (∀ r < 1000, r ≠ 20 → r ≠ res → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have sA := pmax_size f N B hfB
  have hX2 : 2 * (B + 1) ≤ (B + 1) ^ 2 + 1 := by nlinarith
  have hcwf : (mC off res).wf TB := by simp (maxDischargeDepth := 8) [mC, addrE, Ex.wf, hTB, hres]
  have hewf : (Ex.ld (addrE 8 off 20)).wf TB := by
    simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hrwf : (Ex.r res).wf TB := by simp [Ex.wf, hTB, hres]
  have key := ifLoop_spec inp ω 20 nr res (by norm_num) hnr hres (Ne.symm h1) h2 h3 0
      (mC off res) (.r res) (.ld (addrE 8 off 20)) hcwf hrwf hewf N (pmax f) rfl
      (8 * (B + 1) ^ 2) (by rw [ratSize_zero']; omega) s hN hh ?_
  · obtain ⟨s', ex, hv, hf', hm', hp, ho, hc, hl, hcost⟩ := key
    refine ⟨s', ex, hv, hf', hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B N _ _ hNB
      (by simp [mC, Ex.nodes, addrE]) rfl)⟩
  · intro t i hi ⟨g1, g2, g3, _⟩
    have hmem : t.mem ((8 * i + off : ℕ) : ℤ) = f i := by rw [g3]; exact hf i hi
    have hfi := hfB i hi
    obtain ⟨lev, lsz⟩ := ld_addr t 8 off 20 i (f i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem (by omega)
    have hAi := sA i (by omega)
    have hsub := ratSize_sub_le (f i) (pmax f i)
    refine ⟨?_, ?_, ?_, lsz, ?_, ?_⟩
    · rw [mC, SzLe_sub]
      exact ⟨lsz, by rw [SzLe_r, g2]; omega, by rw [lev]; omega, by rw [ev_r, g2]; omega⟩
    · rw [mC, ev_sub, ev_r, g2, lev]; omega
    · rw [SzLe_r, g2]; omega
    · intro hc
      rw [mC, ev_sub, ev_r, g2, lev] at hc
      rw [ev_r, g2, pmax, max_eq_left (by linarith)]
    · intro hc
      rw [mC, ev_sub, ev_r, g2, lev] at hc
      rw [lev, pmax, max_eq_right (by linarith)]

/-- `topLoop`: `r13 := pmax sb m`. -/
def topLoop : St := mxLoop 3 10 13

/-- `pmaxLoop res`: `r[res] := pmax P j`. -/
def pmaxLoop (res : ℕ) : St := mxLoop 1 11 res

/-! ## `kLoop`: `r14 := numGroups m = Nat.log 2 m + 1` (uses `r21`) -/

def kC : Ex := .sub (.add (.r 10) (.c 1)) (.r 21)
def kB : St := .seq (sSet 21 (.mul (.c 2) (.r 21))) (sSet 14 (.add (.r 14) (.c 1)))

def kLoop : St := .seq (sSet 14 (.c 0)) (.seq (sSet 21 (.c 1)) (sWhile kC kB))

theorem kLoop_cost_aux (B k : ℕ) (hk : k ≤ B) (c0 : ℕ) :
    c0 + 3 + 4 + (k + 1) * (15 * (2 * (4 * B + 20) + 6) + (4 * B + 20) + 20) ≤
      c0 + 1000 * (B + 1) ^ 2 := by
  have : (k + 1) * (15 * (2 * (4 * B + 20) + 6) + (4 * B + 20) + 20) ≤
      (B + 1) * (730 * (B + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (B + 1) * (730 * (B + 1)) = 730 * (B + 1) ^ 2 := by ring
  have h3 : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem kLoop_spec (inp : List Bool) (ω : ℕ → Bool) (m B : ℕ) (s : State)
    (hm : s.regs 10 = m) (hm1 : 1 ≤ m) (hmB : m ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω kLoop s s' ∧ s'.regs 14 = ((OnlineSelfishLB.numGroups m : ℕ) : ℚ) ∧
      (∀ r < 1000, r ≠ 14 → r ≠ 21 → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set L := Nat.log 2 m with hL
  have hLm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  set W := 4 * B + 20 with hW
  set Bd := 15 * (2 * W + 6) + W + 20 with hBd
  have hc0 : (Ex.c 0).wf TB := by simp [Ex.wf]
  have hc1 : (Ex.c 1).wf TB := by simp [Ex.wf]
  have hkC : kC.wf TB := by simp (maxDischargeDepth := 8) [kC, Ex.wf, hTB]
  have hm1e : (Ex.mul (.c 2) (.r 21)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  have ha1e : (Ex.add (.r 14) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  -- initial sets
  set s1 := setS inp ω 14 (.c 0) s with hs1
  obtain ⟨_, v1, f1, m1, p1, o1, c1, hl1, cost1⟩ := setS_spec inp ω 14 (.c 0) s hc0 (hTB 14 (by norm_num))
  set s2 := setS inp ω 21 (.c 1) s1 with hs2
  obtain ⟨_, v2, f2, m2, p2, o2, c2, hl2, cost2⟩ := setS_spec inp ω 21 (.c 1) s1 hc1 (hTB 21 (by norm_num))
  let I : ℕ → State → Prop := fun k t => t.regs 21 = (2 : ℚ) ^ k ∧ t.regs 14 = (k : ℚ) ∧
    k ≤ L + 1 ∧ t.mem = s.mem ∧ (∀ r < 1000, r ≠ 14 → r ≠ 21 → t.regs r = s.regs r) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false
  have hkm : ∀ k ≤ L + 1, k ≤ m := fun k hk => by omega
  -- size facts
  have szC : ∀ k t, I k t → kC.SzLe t W ∧ ratSize (kC.ev t) ≤ W := by
    intro k t ⟨i1, i2, i3, _, i5, _⟩
    have h10 : t.regs 10 = m := (i5 10 (by norm_num) (by norm_num) (by norm_num)).trans hm
    have sm : ratSize (m : ℚ) ≤ B + 2 := (ratSize_nat_small m).trans (by omega)
    have sm1 : ratSize ((m : ℚ) + 1) ≤ B + 3 := by
      have := ratSize_nat_small (m + 1); push_cast at this; omega
    have sp : ratSize ((2 : ℚ) ^ k) ≤ B + 3 := by rw [ratSize_two_pow]; have := hkm k i3; omega
    have := ratSize_sub_le ((m : ℚ) + 1) ((2 : ℚ) ^ k)
    simp only [kC, SzLe_sub, SzLe_add, SzLe_r, SzLe_c, ev_sub, ev_add, ev_r, ev_c, h10, i1,
      ratSize_one']
    refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩
  have hfin : ∀ k t, I k t → (condS inp ω kC t).cost ≤ t.cost + Bd := by
    intro k t hI
    obtain ⟨z1, z2⟩ := szC k t hI
    obtain ⟨_, _, _, cc⟩ := condS_spec inp ω kC t hkC
    have := Ex.condCost_le kC t W z1 z2
    have hn : kC.nodes = 7 := rfl
    rw [hn] at this; rw [cc]
    have : 7 * (2 * W + 6) ≤ 15 * (2 * W + 6) := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hstep : ∀ k t, I k t → t.halted = false → 0 < kC.ev t → k < L + 1 ∧
      ∃ t', Exec inp ω kB (condS inp ω kC t) t' ∧ I (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t hI _ hpos
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI
    obtain ⟨z1, z2⟩ := szC k t ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have h10 : t.regs 10 = m := (i5 10 (by norm_num) (by norm_num) (by norm_num)).trans hm
    have hlt : 2 ^ k < m + 1 := by
      have : (2 : ℚ) ^ k < (m : ℚ) + 1 := by
        simp only [kC, ev_sub, ev_add, ev_r, ev_c, h10, i1] at hpos; linarith
      exact_mod_cast this
    have hkL : k ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω kC t with ht0
    obtain ⟨_, _, sa, cc⟩ := condS_spec inp ω kC t hkC
    set t1 := setS inp ω 21 (.mul (.c 2) (.r 21)) t0 with ht1
    obtain ⟨_, w1, g1, n1, q1, o1', d1, l1, k1⟩ :=
      setS_spec inp ω 21 (.mul (.c 2) (.r 21)) t0 hm1e (hTB 21 (by norm_num))
    set t2 := setS inp ω 14 (.add (.r 14) (.c 1)) t1 with ht2
    obtain ⟨_, w2, g2, n2, q2, o2', d2, l2, k2⟩ :=
      setS_spec inp ω 14 (.add (.r 14) (.c 1)) t1 ha1e (hTB 14 (by norm_num))
    have r21 : t0.regs 21 = (2 : ℚ) ^ k := (sa.regs 21 (hTB 21 (by norm_num))).trans i1
    have r14 : t1.regs 14 = (k : ℚ) := by
      rw [g1 14 (hTB 14 (by norm_num)) (by norm_num), sa.regs 14 (hTB 14 (by norm_num)), i2]
    refine ⟨t2, .seq (exec_set 21 _ t0 hm1e (hTB 21 (by norm_num)))
      (exec_set 14 _ t1 ha1e (hTB 14 (by norm_num))), ⟨?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), g2 21 (hTB 21 (by norm_num)) (by norm_num), w1]
      simp only [ev_mul, ev_c, ev_r, r21]; ring
    · rw [jmp_regs _ _ (by norm_num), w2]; simp only [ev_add, ev_c, ev_r, r14]; push_cast; ring
    · rw [jmp_mem, n2, n1, sa.mem, i4]
    · intro r hr h14 h21
      rw [jmp_regs _ _ hr, g2 r (hTB r hr) h14, g1 r (hTB r hr) h21, sa.regs r (hTB r hr)]
      exact i5 r hr h14 h21
    · rw [jmp_inPos, q2, q1, sa.inPos, i6]
    · rw [jmp_out, o2', o1', sa.out, i7]
    · rw [jmp_coins, d2, d1, sa.coins, i8]
    · rw [jmp_halted, l2, l1, sa.halted, i9]
    · -- cost
      have hcc := Ex.condCost_le kC t W z1 z2
      have hn : kC.nodes = 7 := rfl
      rw [hn] at hcc
      have sk : ratSize ((2 : ℚ) ^ k) ≤ W := by rw [ratSize_two_pow]; omega
      have sk2 : ratSize ((k : ℚ)) ≤ W := (ratSize_nat_small k).trans (by omega)
      have hz1 : (Ex.mul (.c 2) (.r 21)).SzLe t0 W := by
        simp only [SzLe_mul, SzLe_c, SzLe_r, ev_c, ev_r, r21, ratSize_two']
        exact ⟨by omega, by omega, by omega, by omega⟩
      have hz2 : (Ex.add (.r 14) (.c 1)).SzLe t1 W := by
        simp only [SzLe_add, SzLe_c, SzLe_r, ev_c, ev_r, r14, ratSize_one']
        exact ⟨by omega, by omega, by omega, by omega⟩
      have e1 := Ex.cost_le _ t0 W hz1
      have e2 := Ex.cost_le _ t1 W hz2
      have hn1 : (Ex.mul (.c 2) (.r 21)).nodes = 4 := rfl
      have hn2 : (Ex.add (.r 14) (.c 1)).nodes = 4 := rfl
      rw [hn1] at e1; rw [hn2] at e2
      rw [jmp_cost', k2, k1, cc]
      omega
  have hI0 : I 0 s2 := by
    refine ⟨by rw [v2]; simp, by rw [f2 14 (hTB 14 (by norm_num)) (by norm_num), v1]; simp,
      by omega, by rw [m2, m1], fun r hr h14 h21 => ?_, by rw [p2, p1], by rw [o2, o1],
      by rw [c2, c1], by rw [hl2, hl1, hh]⟩
    rw [f2 r (hTB r hr) h21, f1 r (hTB r hr) h14]
  obtain ⟨k, u, hk, exW, hIu, hle, hcu⟩ :=
    while_cnt I kC hkC kB Bd (L + 1) hstep hfin s2 hI0 hI0.2.2.2.2.2.2.2.2
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hIu
  obtain ⟨_, _, sa, _⟩ := condS_spec inp ω kC u hkC
  have h10 : u.regs 10 = m := (u5 10 (by norm_num) (by norm_num) (by norm_num)).trans hm
  have hkeq : k = L + 1 := by
    have : (m : ℚ) + 1 ≤ (2 : ℚ) ^ k := by
      simp only [kC, ev_sub, ev_add, ev_r, ev_c, h10, u1] at hle; linarith
    have h2 : m + 1 ≤ 2 ^ k := by exact_mod_cast this
    have : L < k := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega
  refine ⟨_, .seq (exec_set 14 _ s hc0 (hTB 14 (by norm_num)))
    (.seq (exec_set 21 _ s1 hc1 (hTB 21 (by norm_num))) exW), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sa.regs 14 (hTB 14 (by norm_num)), u2, hkeq]; rfl
  · intro r hr h14 h21; rw [sa.regs r (hTB r hr)]; exact u5 r hr h14 h21
  · rw [sa.mem, u4]
  · rw [sa.inPos, u6]
  · rw [sa.out, u7]
  · rw [sa.coins, u8]
  · rw [sa.halted, u9]
  · have hk' : k ≤ B := by omega
    have := kLoop_cost_aux B k hk' s.cost
    rw [← hW, ← hBd] at this
    have e1 : s1.cost = s.cost + 3 := by rw [cost1]; simp [Ex.cost, ratSize_zero']
    have e2 : s2.cost = s1.cost + 4 := by rw [cost2]; simp [Ex.cost, ratSize_one']
    omega

/-! ## `roundAll`: `M[8i+3] := 2^⌊log₂ M[8i]⌋` for `i < m` (uses `r20, r22, r23`) -/

theorem addr_sz (t : State) (stride off ir i : ℕ) (W : ℕ) (hi : t.regs ir = i)
    (hs1 : 1 ≤ stride) (hW : stride * i + off + stride + 2 ≤ W) :
    (addrE stride off ir).SzLe t W ∧ ratSize ((addrE stride off ir).ev t) ≤ W := by
  have hav := addrE_ev stride off ir t i hi
  have h1 := ratSize_nat_small stride
  have h2 := ratSize_nat_small i
  have h3 := ratSize_nat_small off
  have h4 := ratSize_nat_small (stride * i)
  have h5 := ratSize_nat_small (stride * i + off)
  have : i ≤ stride * i := Nat.le_mul_of_pos_left i hs1
  refine ⟨?_, by rw [hav]; omega⟩
  simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, hi]
  rw [← Nat.cast_mul]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

def rB : St :=
  .seq (sSet 22 (.ld (addrE 8 0 20))) (.seq (rpow 22 23) (sStore (addrE 8 3 20) (.r 23)))

def roundAll : St := sFor 20 10 rB

theorem roundAll_cost_aux (B N c0 Bd W : ℕ) (hN : N ≤ B) (hW : W = 8 * (B + 1) ^ 2)
    (hBd : Bd = 2000 * (B + 1) ^ 2 + 20 * (2 * W + 6) + 4 * W + 50) :
    c0 + N * (Bd + 4 * Nat.size N + 26) + 3 * Nat.size N + 11 ≤ c0 + 3000 * (B + 1) ^ 3 := by
  have hs := size_le_self N
  set X := B + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hY : X ^ 3 = X * X ^ 2 := by ring
  have e2 : Bd + 4 * Nat.size N + 26 ≤ 2600 * X ^ 2 := by subst hBd hW; omega
  have e3 : N * (Bd + 4 * Nat.size N + 26) ≤ 2600 * (X * X ^ 2) :=
    (Nat.mul_le_mul (show N ≤ X by omega) e2).trans (le_of_eq (by ring))
  have e4 : X ^ 2 ≤ X * X ^ 2 := Nat.le_mul_of_pos_left _ hX1
  rw [hY]; omega

theorem roundAll_spec (inp : List Bool) (ω : ℕ → Bool) (m B : ℕ) (b : ℕ → ℚ) (s : State)
    (hm : s.regs 10 = m) (hmB : m ≤ B) (hb : ∀ i < m, s.mem ((8 * i : ℕ) : ℤ) = b i)
    (hbpos : ∀ i < m, 0 < b i) (hbB : ∀ i < m, ratSize (b i) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω roundAll s s' ∧
      (∀ i < m, s'.mem ((8 * i + 3 : ℕ) : ℤ) = (2 : ℚ) ^ Int.log 2 (b i)) ∧
      (∀ z : ℤ, (∀ i < m, z ≠ ((8 * i + 3 : ℕ) : ℤ)) → s'.mem z = s.mem z) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ 22 → r ≠ 23 → s'.regs r = s.regs r) ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 3000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := 8 * (B + 1) ^ 2 with hW
  set Bd := 2000 * (B + 1) ^ 2 + 20 * (2 * W + 6) + 4 * W + 50 with hBd
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX2 : 2 * (B + 1) ≤ (B + 1) ^ 2 + 1 := by nlinarith
  have hldwf : (Ex.ld (addrE 8 0 20)).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hawf : (addrE 8 3 20).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hvwf : (Ex.r 23).wf TB := by simp [Ex.wf, hTB]
  have hne : ∀ k i : ℕ, ((8 * k + 0 : ℕ) : ℤ) ≠ ((8 * i + 3 : ℕ) : ℤ) := by
    intro k i h; have : 8 * k + 0 = 8 * i + 3 := by exact_mod_cast h
    omega
  let J : ℕ → State → Prop := fun k t =>
    (∀ i < k, t.mem ((8 * i + 3 : ℕ) : ℤ) = (2 : ℚ) ^ Int.log 2 (b i)) ∧
    (∀ z : ℤ, (∀ i < k, z ≠ ((8 * i + 3 : ℕ) : ℤ)) → t.mem z = s.mem z) ∧
    (∀ r < 1000, r ≠ 20 → r ≠ 22 → r ≠ 23 → t.regs r = s.regs r) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 20 (J k) := by
    intro k t t' ⟨j1, j2, j3, j4, j5, j6⟩ hr hm' hp ho hc
    exact ⟨fun i hi => hm' ▸ j1 i hi, fun z hz => hm' ▸ j2 z hz,
      fun r hr1 h20 h22 h23 => (hr r hr1 h20).trans (j3 r hr1 h20 h22 h23), hp.trans j4,
      ho.trans j5, hc.trans j6⟩
  have hbody : ∀ k < m, ∀ t, J k t → t.halted = false → t.regs 20 = k → t.regs 10 = m →
      ∃ t', Exec inp ω rB t t' ∧ J (k + 1) t' ∧ t'.regs 20 = k ∧ t'.regs 10 = m ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6⟩ hht hik hmk
    have hbk := hbB k hk
    have hmem0 : t.mem ((8 * k + 0 : ℕ) : ℤ) = b k := by
      rw [j2 _ (fun i _ => hne k i)]; exact hb k hk
    obtain ⟨lev, lsz⟩ := ld_addr t 8 0 20 k (b k) W hik (by norm_num) (by omega) hmem0 (by omega)
    -- step 1
    obtain ⟨_, v1, f1, m1, p1, o1, c1, l1, k1⟩ :=
      setS_spec inp ω 22 (.ld (addrE 8 0 20)) t hldwf (hTB 22 (by norm_num))
    set t1 := setS inp ω 22 (.ld (addrE 8 0 20)) t with ht1
    have ex1 : Exec inp ω (sSet 22 (.ld (addrE 8 0 20))) t t1 :=
      exec_set 22 _ t hldwf (hTB 22 (by norm_num))
    -- step 2
    obtain ⟨t2, ex2, v2, ⟨g2, m2, p2, o2, c2, l2⟩, k2⟩ :=
      rpow_spec inp ω 22 23 (by norm_num) (by norm_num) (by norm_num) (b k) (hbpos k hk) t1
        (by rw [v1, lev]) (by rw [l1, hht])
    have i2 : t2.regs 20 = k := by
      rw [g2 20 (by norm_num) (by norm_num), f1 20 (hTB 20 (by norm_num)) (by norm_num), hik]
    -- step 3
    obtain ⟨_, sr3, sm3, sp3, so3, sc3, sh3, scost3⟩ :=
      storeS_spec inp ω (addrE 8 3 20) (.r 23) t2 hawf hvwf
    set t3 := storeS inp ω (addrE 8 3 20) (.r 23) t2 with ht3
    have ex3 := exec_store (inp := inp) (ω := ω) (addrE 8 3 20) (.r 23) t2 hawf hvwf
    have hav : (addrE 8 3 20).ev t2 = ((8 * k + 3 : ℕ) : ℚ) := addrE_ev _ _ _ _ k i2
    have hmem3 : t3.mem = t.mem.update ((8 * k + 3 : ℕ) : ℤ) ((2 : ℚ) ^ Int.log 2 (b k)) := by
      rw [sm3, hav, floor_natCast_q, m2, m1, ev_r, v2]
    have hinj : ∀ i, ((8 * i + 3 : ℕ) : ℤ) = ((8 * k + 3 : ℕ) : ℤ) → i = k := by
      intro i h; have : 8 * i + 3 = 8 * k + 3 := by exact_mod_cast h
      omega
    have hregs : ∀ r < 1000, r ≠ 22 → r ≠ 23 → t3.regs r = t.regs r := by
      intro r hr h22 h23
      rw [sr3 r (hTB r hr), g2 r hr h23, f1 r (hTB r hr) h22]
    refine ⟨t3, .seq ex1 (.seq ex2 ex3), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi
      rw [hmem3, Finsupp.update_apply]
      split_ifs with heq
      · rw [hinj i heq]
      · exact j1 i (by
          rcases Nat.lt_or_ge i k with h | h
          · exact h
          · exfalso; have : i = k := by omega
            subst this; exact heq rfl)
    · intro z hz
      rw [hmem3, Finsupp.update_apply, if_neg (hz k (by omega))]
      exact j2 z (fun i hi => hz i (by omega))
    · intro r hr h20 h22 h23
      rw [hregs r hr h22 h23]; exact j3 r hr h20 h22 h23
    · rw [sp3, p2, p1, j4]
    · rw [so3, o2, o1, j5]
    · rw [sc3, c2, c1, j6]
    · rw [hregs 20 (by norm_num) (by norm_num) (by norm_num), hik]
    · rw [hregs 10 (by norm_num) (by norm_num) (by norm_num), hmk]
    · -- cost
      have hc1 := Ex.cost_le _ t W lsz
      have hn1 : (Ex.ld (addrE 8 0 20)).nodes = 8 := rfl
      rw [hn1] at hc1
      obtain ⟨asz, aev⟩ := addr_sz t2 8 3 20 k W i2 (by norm_num) (by omega)
      have hc3 := Ex.cost_le _ t2 W asz
      have hn3 : (addrE 8 3 20).nodes = 7 := rfl
      rw [hn3] at hc3
      have hop := Ex.opCost_le (addrE 8 3 20) t2 ((addrE 8 3 20).cost t2)
      have hop23 : (Ex.r 23).opCost t2 ((Ex.r 23).cost t2) = 0 := rfl
      have hv23 : ratSize ((Ex.r 23).ev t2) ≤ B + 2 := by
        rw [ev_r, v2, ratSize_two_zpow]
        have := log_natAbs_le (b k) (hbpos k hk); omega
      have hk2' : 2000 * (ratSize (b k) + 1) ^ 2 ≤ 2000 * (B + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      have : 8 * (2 * W + 6) + 7 * (2 * W + 6) ≤ 20 * (2 * W + 6) := by omega
      rw [scost3]
      omega
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6⟩, _, _, hcost⟩ :=
    for_spec 20 10 (by norm_num) (by norm_num) (by norm_num) m rB J Bd hst hbody s
      ⟨fun i hi => absurd hi (by omega), fun z _ => rfl, fun r _ _ _ _ => rfl, rfl, rfl, rfl⟩
      hh hm
  refine ⟨s', ex, j1, j2, j3, j4, j5, j6, by rw [ex.halted, hh], ?_⟩
  exact hcost.trans (roundAll_cost_aux B m s.cost Bd W hmB hW hBd)

end RamKit

end

-- ===== Solutions.Work.RamJob =====
section
/-!
# `jobCore`: the certified guess `Λ_j`, the level of job `j`, its threshold and group speed

Inputs: `r10 = m`, `r11 = j`, `r13 = top`, `r14 = K`; `P l` at `8l+1`, `sb i` at `8i+3`.
Outputs: `r15 = Λ`, `r16 = lev`, `r17 = qr top lev`, `r18 = qS m sb (qr top lev)`.
Clobbers `15..18`, `20`, `41..52`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof

namespace RamKit

/-! ## Frames -/

/-- Registers satisfying `P` are kept; the rest of the non-register state too. -/
def Fk (P : ℕ → Prop) (s t : State) : Prop :=
  (∀ x < 1000, P x → t.regs x = s.regs x) ∧ t.mem = s.mem ∧ t.inPos = s.inPos ∧
    t.out = s.out ∧ t.coins = s.coins ∧ t.halted = s.halted

theorem Fk.refl (P : ℕ → Prop) (s : State) : Fk P s s := ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fk.trans {P : ℕ → Prop} {a b c : State} (h1 : Fk P a b) (h2 : Fk P b c) : Fk P a c :=
  ⟨fun x hx hp => (h2.1 x hx hp).trans (h1.1 x hx hp), h2.2.1.trans h1.2.1,
    h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem Fk.mono {P Q : ℕ → Prop} (hPQ : ∀ x, Q x → P x) {a b : State} (h : Fk P a b) : Fk Q a b :=
  ⟨fun x hx hq => h.1 x hx (hPQ x hq), h.2⟩

theorem Fk_set (P : ℕ → Prop) (inp : List Bool) (ω : ℕ → Bool) (d : ℕ) (hd : d < 1000)
    (hPd : ¬ P d) (e : Ex) (he : e.wf TB) (s : State) : Fk P s (setS inp ω d e s) := by
  obtain ⟨_, _, fr, m, p, o, c, hl, _⟩ := setS_spec inp ω d e s he (by unfold TB; omega)
  exact ⟨fun x hx hp => fr x (by unfold TB; omega) (fun h => hPd (h ▸ hp)), m, p, o, c, hl⟩

theorem Fk_cond (P : ℕ → Prop) (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (he : e.wf TB)
    (s : State) : Fk P s (condS inp ω e s) := by
  obtain ⟨_, _, sa, _⟩ := condS_spec inp ω e s he
  exact ⟨fun x hx _ => sa.regs x (by unfold TB; omega), sa.mem, sa.inPos, sa.out, sa.coins,
    sa.halted⟩

theorem Fk_jmp (P : ℕ → Prop) (s : State) : Fk P s (jmp s) :=
  ⟨fun x hx _ => jmp_regs s x hx, rfl, rfl, rfl, rfl, rfl⟩

/-- Build `Fk` from a scan-loop frame clobbering `20` and `res`. -/
theorem Fk_of_scan (P : ℕ → Prop) (res : ℕ) (h20 : ¬ P 20) (hres : ¬ P res) (s t : State)
    (h1 : ∀ r < 1000, r ≠ 20 → r ≠ res → t.regs r = s.regs r) (h2 : t.mem = s.mem)
    (h3 : t.inPos = s.inPos) (h4 : t.out = s.out) (h5 : t.coins = s.coins)
    (h6 : t.halted = false) (hs : s.halted = false) : Fk P s t :=
  ⟨fun x hx hp => h1 x hx (fun h => h20 (h ▸ hp)) (fun h => hres (h ▸ hp)), h2, h3, h4, h5,
    h6.trans hs.symm⟩

/-! ## Setting a flag on a condition -/

theorem flagIf_spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (he : e.wf TB) (d : ℕ)
    (hd : d < 1000) (t : State) (W : ℕ) (hW : e.SzLe t W) (hv : ratSize (e.ev t) ≤ W)
    (h1 : 3 ≤ W) :
    ∃ t', Exec inp ω (sIf e (.code []) (sSet d (.c 1))) t t' ∧
      t'.regs d = (if e.ev t ≤ 0 then t.regs d else 1) ∧ Fk (fun x => x ≠ d) t t' ∧
      t'.cost ≤ t.cost + (e.nodes + 1) * (2 * W + 6) + W + 7 := by
  have hdT : d < TB := by unfold TB; omega
  have w1 : (Ex.c 1).wf TB := trivial
  set u := condS inp ω e t with hu
  have cu : u.cost ≤ t.cost + e.nodes * (2 * W + 6) + W + 1 := condS_cost_le inp ω e t he W hW hv
  have fu : Fk (fun x => x ≠ d) t u := Fk_cond _ inp ω e he t
  by_cases hle : e.ev t ≤ 0
  · refine ⟨u, ?_, ?_, fu, ?_⟩
    · have := exec_if_le (inp := inp) (ω := ω) e he (.code []) (sSet d (.c 1)) t (runP inp ω [] u)
        hle (.code [] u (by simp))
      simpa [runP] using this
    · rw [if_pos hle, hu]; exact condS_regs _ _ _ _ he d hdT
    · have : (e.nodes + 1) * (2 * W + 6) = e.nodes * (2 * W + 6) + (2 * W + 6) := by ring
      omega
  · have hgt : 0 < e.ev t := lt_of_not_ge hle
    set z := setS inp ω d (.c 1) u with hz
    refine ⟨jmp z, exec_if_gt e he _ _ t z hgt (exec_set d _ u w1 hdT), ?_, ?_, ?_⟩
    · rw [if_neg hle, jmp_regs _ _ hd, hz, setS_regs_self _ _ _ _ _ w1 hdT, ev_c]
    · exact (fu.trans (Fk_set _ inp ω d hd (by simp) _ w1 u)).trans (Fk_jmp _ z)
    · have cz : z.cost ≤ u.cost + 1 * (2 * W + 6) :=
        setS_cost_le inp ω d _ u w1 hdT W (by simp [ratSize_one']; omega)
      rw [jmp_cost']
      have : (e.nodes + 1) * (2 * W + 6) = e.nodes * (2 * W + 6) + (2 * W + 6) := by ring
      omega

/-! ## One step of the certificate test -/

/-- Test step `k` (`r46 = qr top k`): flag `r44` if `qBig P j (r46/2 · T) > T · qS m sb r46`. -/
def okBody : St :=
  .seq (sSet 47 (.mul (.div (.r 46) (.c 2)) (.r 15))) (.seq (bigLoop 47 48) (.seq (sLoop 46 49)
    (.seq (sIf (.sub (.r 48) (.mul (.r 15) (.r 49))) (.code []) (sSet 44 (.c 1)))
      (.seq (sSet 46 (.div (.r 46) (.c 2))) (sSet 45 (.add (.r 45) (.c 1)))))))

def okKeep (x : ℕ) : Prop := x ≠ 20 ∧ x ≠ 44 ∧ x ≠ 45 ∧ x ≠ 46 ∧ x ≠ 47 ∧ x ≠ 48 ∧ x ≠ 49

theorem qBig_size (P : ℕ → ℚ) (j G : ℕ) (hPG : ∀ l < j, ratSize (P l) ≤ G) (th : ℚ) :
    ratSize (qBig P j th) ≤ 2 * (j * G) + 3 :=
  psum_size _ j G fun l hl => (ratSize_ite_le _ _).trans (hPG l hl)

theorem qS_size (m : ℕ) (sb : ℕ → ℚ) (G : ℕ) (hsbG : ∀ i < m, ratSize (sb i) ≤ G) (th : ℚ) :
    ratSize (qS m sb th) ≤ 2 * (m * G) + 3 :=
  psum_size _ m G fun i hi => (ratSize_ite_le _ _).trans (hsbG i hi)

theorem okBody_aux (G : ℕ) : 23 * (2 * (10 * (G + 2) ^ 2) + 6) + 10 * (G + 2) ^ 2 + 7 +
    2 * (1000 * (G + 1) ^ 3) ≤ 3000 * (G + 2) ^ 3 := by
  have h1 : (G + 1) ^ 3 ≤ (G + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 2 * (G + 2) ^ 2 ≤ (G + 2) ^ 3 := by
    have : (G + 2) ^ 3 = (G + 2) * (G + 2) ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 8 ≤ (G + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (G + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    simpa using this
  omega

theorem okBody_spec (inp : List Bool) (ω : ℕ → Bool) (m j G k : ℕ) (P sb : ℕ → ℚ) (t : State)
    (hm : t.regs 10 = m) (hj : t.regs 11 = j) (hmG : m ≤ G) (hjG : j ≤ G)
    (hP : ∀ l < j, t.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPG : ∀ l < j, ratSize (P l) ≤ G)
    (hsb : ∀ i < m, t.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbG : ∀ i < m, ratSize (sb i) ≤ G)
    (hR : ratSize (t.regs 46) ≤ G) (hT : ratSize (t.regs 15) ≤ G)
    (hRT : ratSize (t.regs 46 / 2 * t.regs 15) ≤ G) (h45 : t.regs 45 = k) (hkG : k + 1 ≤ G)
    (hh : t.halted = false) :
    ∃ t', Exec inp ω okBody t t' ∧
      t'.regs 44 = (if qBig P j (t.regs 46 / 2 * t.regs 15) ≤ t.regs 15 * qS m sb (t.regs 46)
        then t.regs 44 else 1) ∧
      t'.regs 46 = t.regs 46 / 2 ∧ t'.regs 45 = ((k + 1 : ℕ) : ℚ) ∧ Fk okKeep t t' ∧
      t'.cost ≤ t.cost + 3000 * (G + 2) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := 10 * (G + 2) ^ 2 with hW
  have hGW : G + 4 ≤ W := by nlinarith
  have hGGW : 2 * (2 * (G * G) + 3 + (G + 2 * (G * G) + 3)) ≤ W := by nlinarith
  have w1 : (Ex.mul (.div (.r 46) (.c 2)) (.r 15)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w2 : (Ex.sub (.r 48) (.mul (.r 15) (.r 49))).wf TB := by
    simp (maxDischargeDepth := 8) [hTB]
  have w3 : (Ex.div (.r 46) (.c 2)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w4 : (Ex.add (.r 45) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have hR2 : ratSize (t.regs 46 / 2) ≤ G + 4 := by have := ratSize_div_le (t.regs 46) 2; rw [ratSize_two] at this; omega
  -- step 1
  set t1 := setS inp ω 47 (.mul (.div (.r 46) (.c 2)) (.r 15)) t with ht1
  have g1 : Fk (· ≠ 47) t t1 := Fk_set _ inp ω 47 (by norm_num) (by simp) _ w1 t
  have v1 : t1.regs 47 = t.regs 46 / 2 * t.regs 15 := by
    rw [ht1, setS_regs_self _ _ _ _ _ w1 (hTB 47 (by norm_num))]; simp
  have c1 : t1.cost ≤ t.cost + 7 * (2 * W + 6) := by
    have := setS_cost_le inp ω 47 _ t w1 (hTB 47 (by norm_num)) W
      (by simp only [SzLe_mul, SzLe_div, SzLe_r, SzLe_c, ev_div, ev_r, ev_c]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try rw [ratSize_two]) <;> omega)
    simpa [Ex.nodes] using this
  have hh1 : t1.halted = false := by rw [g1.2.2.2.2.2, hh]
  -- step 2: bigLoop
  obtain ⟨t2, ex2, v2, fr2, m2, p2, o2, c2', hl2, cost2⟩ := bigLoop_spec inp ω 47 48 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j G P t1
    (by rw [g1.1 11 (by norm_num) (by norm_num), hj]) hjG
    (fun l hl => by rw [g1.2.1]; exact hP l hl) hPG (by rw [v1]; exact hRT) hh1
  have g2 : Fk (fun x => x ≠ 20 ∧ x ≠ 48) t1 t2 :=
    Fk_of_scan _ 48 (by simp) (by simp) t1 t2 fr2 m2 p2 o2 c2' hl2 hh1
  rw [v1] at v2
  -- step 3: sLoop
  obtain ⟨t3, ex3, v3, fr3, m3, p3, o3, c3', hl3, cost3⟩ := sLoop_spec inp ω 46 49 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m G sb t2
    (by rw [g2.1 10 (by norm_num) (by norm_num), g1.1 10 (by norm_num) (by norm_num), hm]) hmG
    (fun i hi => by rw [g2.2.1, g1.2.1]; exact hsb i hi) hsbG
    (by rw [g2.1 46 (by norm_num) (by norm_num), g1.1 46 (by norm_num) (by norm_num)]; exact hR) hl2
  have g3 : Fk (fun x => x ≠ 20 ∧ x ≠ 49) t2 t3 :=
    Fk_of_scan _ 49 (by simp) (by simp) t2 t3 fr3 m3 p3 o3 c3' hl3 hl2
  have e46 : t2.regs 46 = t.regs 46 := by
    rw [g2.1 46 (by norm_num) (by norm_num), g1.1 46 (by norm_num) (by norm_num)]
  rw [e46] at v3
  have r3 : ∀ x < 1000, x ≠ 20 → x ≠ 47 → x ≠ 48 → x ≠ 49 → t3.regs x = t.regs x := by
    intro x hx a b c d
    rw [g3.1 x hx ⟨a, d⟩, g2.1 x hx ⟨a, c⟩, g1.1 x hx b]
  have v48 : t3.regs 48 = qBig P j (t.regs 46 / 2 * t.regs 15) := by
    rw [g3.1 48 (by norm_num) (by norm_num), v2]
  have v15 : t3.regs 15 = t.regs 15 := r3 15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  -- step 4: flag
  have sBig := qBig_size P j G hPG (t.regs 46 / 2 * t.regs 15)
  have sS := qS_size m sb G hsbG (t.regs 46)
  have hjj : j * G ≤ G * G := Nat.mul_le_mul_right _ hjG
  have hmm : m * G ≤ G * G := Nat.mul_le_mul_right _ hmG
  have sTS := ratSize_mul_le (t.regs 15) (qS m sb (t.regs 46))
  have sD := ratSize_sub_le (qBig P j (t.regs 46 / 2 * t.regs 15))
    (t.regs 15 * qS m sb (t.regs 46))
  obtain ⟨t4, ex4, v4, g4, cost4⟩ := flagIf_spec inp ω _ w2 44 (by norm_num) t3 W
    (by simp only [SzLe_sub, SzLe_mul, SzLe_r, ev_mul, ev_r]
        rw [v48, v15, v3]
        refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega)
    (by simp only [ev_sub, ev_mul, ev_r]; rw [v48, v15, v3]; omega) (by omega)
  -- step 5, 6
  have hh4 : t4.halted = false := by rw [g4.2.2.2.2.2, g3.2.2.2.2.2, hl2]
  set t5 := setS inp ω 46 (.div (.r 46) (.c 2)) t4 with ht5
  have g5 : Fk (· ≠ 46) t4 t5 := Fk_set _ inp ω 46 (by norm_num) (by simp) _ w3 t4
  have e46' : t4.regs 46 = t.regs 46 := by
    rw [g4.1 46 (by norm_num) (by norm_num)]
    exact r3 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c5 : t5.cost ≤ t4.cost + 4 * (2 * W + 6) := by
    have := setS_cost_le inp ω 46 _ t4 w3 (hTB 46 (by norm_num)) W
      (by simp only [SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e46', ratSize_two]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    simpa [Ex.nodes] using this
  set t6 := setS inp ω 45 (.add (.r 45) (.c 1)) t5 with ht6
  have g6 : Fk (· ≠ 45) t5 t6 := Fk_set _ inp ω 45 (by norm_num) (by simp) _ w4 t5
  have e45 : t5.regs 45 = k := by
    rw [g5.1 45 (by norm_num) (by norm_num), g4.1 45 (by norm_num) (by norm_num),
      r3 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h45]
  have c6 : t6.cost ≤ t5.cost + 4 * (2 * W + 6) := by
    have hk := ratSize_nat_small k
    have := setS_cost_le inp ω 45 _ t5 w4 (hTB 45 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e45, ratSize_one']
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    simpa [Ex.nodes] using this
  have hex : Exec inp ω okBody t t6 :=
    Exec.seq (exec_set 47 _ t w1 (hTB 47 (by norm_num))) (Exec.seq ex2 (Exec.seq ex3
      (Exec.seq ex4 (Exec.seq (exec_set 46 _ t4 w3 (hTB 46 (by norm_num)))
        (exec_set 45 _ t5 w4 (hTB 45 (by norm_num)))))))
  refine ⟨t6, hex, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g6.1 44 (by norm_num) (by norm_num), g5.1 44 (by norm_num) (by norm_num), v4]
    simp only [ev_sub, ev_mul, ev_r]
    have hc : t3.regs 48 - t3.regs 15 * t3.regs 49 ≤ 0 ↔
        qBig P j (t.regs 46 / 2 * t.regs 15) ≤ t.regs 15 * qS m sb (t.regs 46) := by
      rw [v48, v15, v3, sub_nonpos]
    have e44 : t3.regs 44 = t.regs 44 :=
      r3 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [hc, e44]
  · rw [g6.1 46 (by norm_num) (by norm_num), ht5, setS_regs_self _ _ _ _ _ w3 (hTB 46 (by norm_num))]
    simp [e46']
  · rw [ht6, setS_regs_self _ _ _ _ _ w4 (hTB 45 (by norm_num))]
    simp [e45]
  · have q1 : Fk okKeep t t1 := Fk.mono (fun x hx => hx.2.2.2.2.1) g1
    have q2 : Fk okKeep t1 t2 := Fk.mono (fun x hx => ⟨hx.1, hx.2.2.2.2.2.1⟩) g2
    have q3 : Fk okKeep t2 t3 := Fk.mono (fun x hx => ⟨hx.1, hx.2.2.2.2.2.2⟩) g3
    have q4 : Fk okKeep t3 t4 := Fk.mono (fun x hx => hx.2.1) g4
    have q5 : Fk okKeep t4 t5 := Fk.mono (fun x hx => hx.2.2.2.1) g5
    have q6 : Fk okKeep t5 t6 := Fk.mono (fun x hx => hx.2.2.1) g6
    exact ((((q1.trans q2).trans q3).trans q4).trans q5).trans q6
  · have := okBody_aux G
    rw [← hW] at this
    simp only [Ex.nodes] at cost4
    omega

/-! ## The certificate test `qOK2` -/

def okTest : St :=
  .seq (sSet 44 (.c 0)) (.seq (sSet 45 (.c 1)) (.seq (sSet 46 (.r 13))
    (sWhile (.sub (.r 14) (.r 45)) okBody)))

theorem qr_succ (top : ℚ) (k : ℕ) (hk : 1 ≤ k) : qr top (k + 1) = qr top k / 2 := by
  unfold qr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left, show 1 + n + 1 - 1 = n + 1 by omega, pow_succ]
  rw [div_div]

theorem qr_size (top : ℚ) (B k : ℕ) (hk : k ≤ B + 1) (ht : ratSize top ≤ B) :
    ratSize (qr top k) ≤ 2 * B + 3 := by
  unfold qr
  have h1 := ratSize_div_le top ((2 : ℚ) ^ (k - 1))
  have h2 : ratSize ((2 : ℚ) ^ (k - 1)) = (k - 1) + 3 := by
    have := ratSize_two_zpow ((k - 1 : ℕ) : ℤ)
    rw [zpow_natCast] at this; rw [this]; simp
  omega

theorem okTest_cost_aux (G : ℕ) : 3000 * (G + 2) ^ 3 + 9 * (10 * (G + 2) ^ 2) + 31 ≤
    3100 * (G + 2) ^ 3 := by
  have h2 : 2 * (G + 2) ^ 2 ≤ (G + 2) ^ 3 := by
    have : (G + 2) ^ 3 = (G + 2) * (G + 2) ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 8 ≤ (G + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (G + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    simpa using this
  omega

open Classical in
theorem okTest_spec (inp : List Bool) (ω : ℕ → Bool) (m j K B : ℕ) (top : ℚ) (P sb : ℕ → ℚ)
    (s : State) (hm : s.regs 10 = m) (hj : s.regs 11 = j) (htopr : s.regs 13 = top)
    (hKr : s.regs 14 = K) (hK : K = OnlineSelfishLB.numGroups m) (htop : top = pmax sb m) (hK1 : 1 ≤ K)
    (hKB : K ≤ B) (hmB : m ≤ B) (hjB : j ≤ B)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (htopB : ratSize top ≤ B) (hT : ratSize (s.regs 15) ≤ 4 * B + 5) (hh : s.halted = false) :
    ∃ t', Exec inp ω okTest s t' ∧
      t'.regs 44 = (if qOK2 m sb P j (s.regs 15) then 0 else 1) ∧ Fk okKeep s t' ∧
      t'.cost ≤ s.cost + (B + 2) * (3100 * (10 * B + 22) ^ 3) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨G, hG⟩ : ∃ G, G = 10 * B + 20 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 10 * (G + 2) ^ 2 := ⟨_, rfl⟩
  have hGW : G + 4 ≤ W := by rw [hW]; nlinarith
  let okk : ℕ → Prop := fun k => qBig P j (qr top (k + 1) * s.regs 15) ≤ s.regs 15 * qS m sb (qr top k)
  have w0 : (Ex.c 0).wf TB := trivial
  have w1 : (Ex.c 1).wf TB := trivial
  have w13 : (Ex.r 13).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have we : (Ex.sub (.r 14) (.r 45)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set u1 := setS inp ω 44 (.c 0) s with hu1
  set u2 := setS inp ω 45 (.c 1) u1 with hu2
  set u3 := setS inp ω 46 (.r 13) u2 with hu3
  have fu : Fk okKeep s u3 :=
    ((Fk_set _ inp ω 44 (by norm_num) (by simp [okKeep]) _ w0 s).trans
      (Fk_set _ inp ω 45 (by norm_num) (by simp [okKeep]) _ w1 u1)).trans
      (Fk_set _ inp ω 46 (by norm_num) (by simp [okKeep]) _ w13 u2)
  have cu : u3.cost ≤ s.cost + 3 * (2 * W + 6) := by
    have c1 : u1.cost ≤ s.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 44 _ s w0 (hTB 44 (by norm_num)) W (by simp [ratSize_zero']; omega)
    have c2 : u2.cost ≤ u1.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 45 _ u1 w1 (hTB 45 (by norm_num)) W (by simp [ratSize_one']; omega)
    have c3 : u3.cost ≤ u2.cost + 1 * (2 * W + 6) := by
      apply setS_cost_le inp ω 46 _ u2 w13 (hTB 46 (by norm_num)) W
      have : u2.regs 13 = top := by simp (maxDischargeDepth := 8) [hu2, hu1, hTB, htopr]
      simp only [SzLe_r, this]; omega
    omega
  have v44 : u3.regs 44 = 0 := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB]
  have v45 : u3.regs 45 = 1 := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB]
  have v46 : u3.regs 46 = top := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB, htopr]
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 3100 * (G + 2) ^ 3 := ⟨_, rfl⟩
  let I : ℕ → State → Prop := fun i t => i + 1 ≤ K ∧ t.regs 45 = ((i + 1 : ℕ) : ℚ) ∧
    t.regs 46 = qr top (i + 1) ∧
    t.regs 44 = (if ∀ k', 1 ≤ k' → k' < i + 1 → okk k' then 0 else 1) ∧ Fk okKeep s t
  have hI0 : I 0 u3 := ⟨by omega, by rw [v45]; simp, by rw [v46, qr_one],
    by rw [v44, if_pos (fun k' h1 h2 => by omega)], fu⟩
  have hcond : ∀ i t, I i t → (condS inp ω (.sub (.r 14) (.r 45)) t).cost ≤ t.cost + 9 * W + 25 := by
    intro i t ⟨hi, h45, _, _, hf⟩
    have e14 : t.regs 14 = K := by rw [hf.1 14 (by norm_num) (by simp [okKeep]), hKr]
    have s14 : ratSize (t.regs 14) ≤ W := by
      rw [e14]; have := ratSize_nat_small K; omega
    have s45 : ratSize (t.regs 45) ≤ W := by
      rw [h45]; have := ratSize_nat_small (i + 1); omega
    have sd := ratSize_sub_le (t.regs 14) (t.regs 45)
    have := condS_cost_le inp ω _ t we W
      (by simp only [SzLe_sub, SzLe_r, ev_r]; exact ⟨s14, s45, s14, s45⟩)
      (by simp only [ev_sub, ev_r]; rw [e14, h45]
          have := ratSize_nat_small K; have := ratSize_nat_small (i + 1)
          rw [e14, h45] at sd; nlinarith)
    simp only [Ex.nodes] at this
    omega
  have hstep : ∀ i t, I i t → t.halted = false → 0 < (Ex.sub (.r 14) (.r 45)).ev t → i < K - 1 ∧
      ∃ t', Exec inp ω okBody (condS inp ω (.sub (.r 14) (.r 45)) t) t' ∧ I (i + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro i t hI hth hgt
    obtain ⟨hi, h45, h46, h44, hf⟩ := hI
    have e14 : t.regs 14 = K := by rw [hf.1 14 (by norm_num) (by simp [okKeep]), hKr]
    have hiK : i + 1 < K := by
      simp only [ev_sub, ev_r, e14, h45] at hgt
      have : ((i + 1 : ℕ) : ℚ) < K := by linarith
      exact_mod_cast this
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω (.sub (.r 14) (.r 45)) t with ht0
    have f0 : Fk okKeep t t0 := Fk_cond _ inp ω _ we t
    have r0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ we x (hTB x hx)
    have ef : ∀ x < 1000, okKeep x → t0.regs x = s.regs x := fun x hx hk =>
      (r0 x hx).trans (hf.1 x hx hk)
    have sR := qr_size top B (i + 1) (by omega) htopB
    have sR2 := qr_size top B (i + 2) (by omega) htopB
    have hR2 : t0.regs 46 / 2 = qr top (i + 2) := by
      rw [r0 46 (by norm_num), h46, qr_succ top (i + 1) (by omega)]
    obtain ⟨t', ex', v44', v46', v45', fk', cost'⟩ := okBody_spec inp ω m j G (i + 1) P sb t0
      (by rw [ef 10 (by norm_num) (by simp [okKeep]), hm])
      (by rw [ef 11 (by norm_num) (by simp [okKeep]), hj]) (by omega) (by omega)
      (fun l hl => by rw [f0.2.1, hf.2.1]; exact hP l hl) (fun l hl => (hPB l hl).trans (by omega))
      (fun i hi => by rw [f0.2.1, hf.2.1]; exact hsb i hi) (fun i hi => (hsbB i hi).trans (by omega))
      (by rw [r0 46 (by norm_num), h46]; omega)
      (by rw [ef 15 (by norm_num) (by simp [okKeep])]; omega)
      (by rw [hR2, ef 15 (by norm_num) (by simp [okKeep])]
          have := ratSize_mul_le (qr top (i + 2)) (s.regs 15)
          omega)
      (by rw [r0 45 (by norm_num), h45]) (by omega)
      (by rw [f0.2.2.2.2.2, hf.2.2.2.2.2, hh])
    refine ⟨t', ex', ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), v45']
    · rw [jmp_regs _ _ (by norm_num), v46', hR2]
    · rw [jmp_regs _ _ (by norm_num), v44', hR2, r0 44 (by norm_num), h44,
        ef 15 (by norm_num) (by simp [okKeep]), r0 46 (by norm_num), h46]
      by_cases hok : okk (i + 1)
      · have hok' : qBig P j (qr top (i + 2) * s.regs 15) ≤ s.regs 15 * qS m sb (qr top (i + 1)) := hok
        rw [if_pos hok']
        congr 1
        apply propext
        constructor
        · intro h k' h1 h2
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with h3 | h3
          · exact h k' h1 h3
          · subst h3; exact hok
        · intro h k' h1 h2; exact h k' h1 (by omega)
      · have hok' : ¬ qBig P j (qr top (i + 2) * s.regs 15) ≤ s.regs 15 * qS m sb (qr top (i + 1)) := hok
        rw [if_neg hok', if_neg]
        intro h; exact hok (h (i + 1) (by omega) (by omega))
    · exact (hf.trans f0).trans (fk'.trans (Fk_jmp _ t'))
    · rw [jmp_cost']
      have hc0 := hcond i t ⟨hi, h45, h46, h44, hf⟩
      rw [← ht0] at hc0
      have := okTest_cost_aux G
      rw [← hW] at this
      omega
  obtain ⟨i, s0, hin, hex, ⟨hi, h45, h46, h44, hf⟩, hle, hcost⟩ :=
    while_cnt I (.sub (.r 14) (.r 45)) we okBody Bd (K - 1) hstep
      (fun i t hI => (hcond i t hI).trans (by
        have := okTest_cost_aux G; rw [← hW] at this; omega)) u3 hI0
      (by rw [fu.2.2.2.2.2, hh])
  have hiK : i + 1 = K := by
    have e14 : s0.regs 14 = K := by rw [hf.1 14 (by norm_num) (by simp [okKeep]), hKr]
    simp only [ev_sub, ev_r, e14, h45] at hle
    have : (K : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := by linarith
    have : K ≤ i + 1 := by exact_mod_cast this
    omega
  refine ⟨_, .seq (exec_set 44 _ s w0 (hTB 44 (by norm_num))) (.seq (exec_set 45 _ u1 w1
    (hTB 45 (by norm_num))) (.seq (exec_set 46 _ u2 w13 (hTB 46 (by norm_num))) hex)), ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ we 44 (hTB 44 (by norm_num)), h44, hiK]
    congr 1
    apply propext
    unfold qOK2
    rw [← hK, ← htop]
    constructor
    · intro h k h1 h2; exact h k h1 (by omega)
    · intro h k h1 h2; exact h k h1 (by omega)
  · exact hf.trans (Fk_cond _ inp ω _ we s0)
  · have hBdG : Bd ≤ 3100 * (10 * B + 22) ^ 3 := by rw [hBd, hG]
    have h1 : (i + 1) * Bd ≤ B * Bd := Nat.mul_le_mul_right _ (by omega)
    have h2 : 3 * (2 * W + 6) ≤ Bd := by
      rw [hBd, hW]
      have : (G + 2) ^ 2 ≤ (G + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h8 : 1 ≤ (G + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    have h3 : (B + 2) * Bd ≤ (B + 2) * (3100 * (10 * B + 22) ^ 3) := Nat.mul_le_mul_left _ hBdG
    have h4 : (B + 2) * Bd = B * Bd + Bd + Bd := by ring
    omega

/-! ## The search for `Λ_j = 2^Z` -/

def search : St :=
  .seq (pmaxLoop 41) (.seq (sSet 42 (.div (.r 13) (.r 41))) (.seq (rpow 42 43)
    (.seq (sSet 15 (.div (.c 1) (.r 43))) (.seq okTest
      (sWhile (.r 44) (.seq (sSet 15 (.mul (.c 2) (.r 15))) okTest))))))

def searchKeep (x : ℕ) : Prop := x ≠ 15 ∧ x ≠ 20 ∧ (x < 41 ∨ 49 < x)

theorem Fk_of_FrR (P : ℕ → Prop) (r : ℕ) (hr : ¬ P r) (s t : State) (h : FrR r s t)
    (hs : s.halted = false) : Fk P s t :=
  ⟨fun x hx hp => h.1 x hx (fun e => hr (e ▸ hp)), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.trans hs.symm⟩

theorem okKeep_of_search (x : ℕ) (h : searchKeep x) : okKeep x := by
  unfold searchKeep at h; unfold okKeep; omega

theorem search_cost_aux (B X a b c d e f : ℕ) (hX : X = (10 * B + 22) ^ 3)
    (ha : a ≤ 1000 * (B + 1) ^ 3) (hb : b ≤ 2000 * (2 * B + 3) ^ 2) (hc : c ≤ X)
    (hd : d ≤ (B + 2) * (3100 * X)) (he : e ≤ (B + 1) * ((B + 3) * (3200 * X))) (hf : f ≤ X) :
    a + b + c + d + e + f ≤ (B + 3) ^ 2 * (4000 * X) := by
  have h1 : (B + 1) ^ 3 ≤ X := by
    rw [hX]; exact Nat.pow_le_pow_left (by omega) 3
  have h2 : (2 * B + 3) ^ 2 ≤ X := by
    rw [hX]
    calc (2 * B + 3) ^ 2 ≤ (10 * B + 22) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (10 * B + 22) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : (B + 3) ^ 2 * (4000 * X) = (B + 1) * ((B + 3) * (3200 * X)) +
      (B + 3) * (800 * X) * (B + 3) + (B + 3) * (3200 * X) * 2 := by ring
  have e2 : (B + 2) * (3100 * X) ≤ (B + 3) * (3200 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e3 : 4000 * X ≤ (B + 3) * (800 * X) * (B + 3) := by
    have : 1 * (800 * X) * 1 ≤ (B + 3) * (800 * X) * (B + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
    have h5 : 5 * (800 * X) ≤ (B + 3) * (800 * X) * (B + 3) := by
      have : (5 : ℕ) ≤ (B + 3) * (B + 3) := by nlinarith
      calc 5 * (800 * X) ≤ ((B + 3) * (B + 3)) * (800 * X) := Nat.mul_le_mul_right _ this
        _ = (B + 3) * (800 * X) * (B + 3) := by ring
    omega
  omega

open Classical in
theorem search_spec (inp : List Bool) (ω : ℕ → Bool) (m j K B : ℕ) (top : ℚ) (P sb : ℕ → ℚ)
    (Z : ℤ) (s : State) (hm : s.regs 10 = m) (hj : s.regs 11 = j) (htopr : s.regs 13 = top)
    (hKr : s.regs 14 = K) (hK : K = OnlineSelfishLB.numGroups m) (htop : top = pmax sb m)
    (hK1 : 1 ≤ K) (hKB : K ≤ B) (hmB : m ≤ B) (hjB : j ≤ B) (hj0 : 0 < j)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hPpos : ∀ l < j, 0 < P l)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (htopB : ratSize top ≤ B) (htop0 : 0 < top)
    (hZ1 : qz0 m sb P j ≤ Z) (hZ2 : Z ≤ qz0 m sb P j + (K - 1 : ℕ))
    (hZ : ∀ z, qz0 m sb P j ≤ z → (qOK2 m sb P j ((2 : ℚ) ^ z) ↔ Z ≤ z))
    (hh : s.halted = false) :
    ∃ t', Exec inp ω search s t' ∧ t'.regs 15 = (2 : ℚ) ^ Z ∧ Fk searchKeep s t' ∧
      t'.cost ≤ s.cost + (B + 3) ^ 2 * (4000 * (10 * B + 22) ^ 3) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨X, hX⟩ : ∃ X, X = (10 * B + 22) ^ 3 := ⟨_, rfl⟩
  -- pmax P j
  obtain ⟨s1, ex1, v1, fr1, m1, p1, o1, c1', hl1, cost1⟩ := mxLoop_spec inp ω 1 11 41 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j B P s hj hjB hP hPB hh
  have g1 : Fk searchKeep s s1 :=
    Fk_of_scan _ 41 (by simp [searchKeep]) (by simp [searchKeep]) s s1 fr1 m1 p1 o1 c1' hl1 hh
  set pm := pmax P j with hpm
  have hpm0 : 0 < pm := pmax_pos P j hj0 (hPpos 0 hj0)
  have hpmB : ratSize pm ≤ B + 2 := pmax_size P j B hPB j le_rfl
  -- q = top / pm
  have w2 : (Ex.div (.r 13) (.r 41)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set s2 := setS inp ω 42 (.div (.r 13) (.r 41)) s1 with hs2
  have g2 : Fk searchKeep s1 s2 := Fk_set _ inp ω 42 (by norm_num) (by simp [searchKeep]) _ w2 s1
  have e13 : s1.regs 13 = top := by rw [g1.1 13 (by norm_num) (by simp [searchKeep]), htopr]
  have v2 : s2.regs 42 = top / pm := by
    rw [hs2, setS_regs_self _ _ _ _ _ w2 (hTB 42 (by norm_num))]; simp [e13, v1, hpm]
  have hqB : ratSize (top / pm) ≤ 2 * B + 2 := by have := ratSize_div_le top pm; omega
  have hq0 : 0 < top / pm := div_pos htop0 hpm0
  have c2 : s2.cost ≤ s1.cost + 4 * (2 * (2 * B + 2) + 6) := by
    have := setS_cost_le inp ω 42 _ s1 w2 (hTB 42 (by norm_num)) (2 * B + 2)
      (by simp only [SzLe_div, SzLe_r, ev_r]; rw [e13, v1]; exact ⟨by omega, by omega, by omega, by omega⟩)
    simpa [Ex.nodes] using this
  have hh2 : s2.halted = false := by rw [g2.2.2.2.2.2, g1.2.2.2.2.2, hh]
  -- rpow
  obtain ⟨s3, ex3, v3, fr3, cost3⟩ := rpow_spec inp ω 42 43 (by norm_num) (by norm_num)
    (by norm_num) (top / pm) hq0 s2 v2 hh2
  have g3 : Fk searchKeep s2 s3 := Fk_of_FrR _ 43 (by simp [searchKeep]) s2 s3 fr3 hh2
  set L := Int.log 2 (top / pm) with hL
  have hLB := log_natAbs_le (top / pm) hq0
  rw [← hL] at hLB
  -- T0 = 1 / 2^L = 2^qz0
  have hz0 : qz0 m sb P j = -L := by
    unfold qz0
    rw [← htop, ← hpm, show pm / top = (top / pm)⁻¹ by rw [inv_div], Int.clog_inv]
  have w4 : (Ex.div (.c 1) (.r 43)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set s4 := setS inp ω 15 (.div (.c 1) (.r 43)) s3 with hs4
  have g4 : Fk searchKeep s3 s4 := Fk_set _ inp ω 15 (by norm_num) (by simp [searchKeep]) _ w4 s3
  have v4 : s4.regs 15 = (2 : ℚ) ^ qz0 m sb P j := by
    rw [hs4, setS_regs_self _ _ _ _ _ w4 (hTB 15 (by norm_num))]
    simp only [ev_div, ev_c, ev_r]
    rw [v3, hz0, zpow_neg, one_div]
  have c4 : s4.cost ≤ s3.cost + 4 * (2 * (2 * B + 6) + 6) := by
    have hs43 : ratSize ((2 : ℚ) ^ L) ≤ 2 * B + 6 := by rw [ratSize_two_zpow]; omega
    have hs41 : ratSize (1 / (2 : ℚ) ^ L) ≤ 2 * B + 6 := by
      rw [one_div, ← zpow_neg, ratSize_two_zpow]; omega
    have := setS_cost_le inp ω 15 _ s3 w4 (hTB 15 (by norm_num)) (2 * B + 6)
      (by simp only [SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c]; rw [v3, ratSize_one']
          exact ⟨by omega, hs43, by omega, hs43⟩)
    simpa [Ex.nodes] using this
  have g04 : Fk searchKeep s s4 := ((g1.trans g2).trans g3).trans g4
  have hh4 : s4.halted = false := by rw [g04.2.2.2.2.2, hh]
  obtain ⟨z0, hz0def⟩ : ∃ z0, z0 = qz0 m sb P j := ⟨_, rfl⟩
  rw [← hz0def] at hZ1 hZ2 v4 hz0
  have hZ' : ∀ z, z0 ≤ z → (qOK2 m sb P j ((2 : ℚ) ^ z) ↔ Z ≤ z) := by
    intro z hz; rw [hz0def] at hz; exact hZ z hz
  clear hZ
  have hz0abs : z0.natAbs ≤ 2 * B + 1 := by rw [hz0]; simp; omega
  -- first test
  have ek : ∀ x < 1000, searchKeep x → s4.regs x = s.regs x := g04.1
  have hTsz : ∀ k : ℕ, k ≤ K - 1 → ratSize ((2 : ℚ) ^ (z0 + k)) ≤ 4 * B + 5 := by
    intro k hk; rw [ratSize_two_zpow]; omega
  obtain ⟨s5, ex5, v5, g5, cost5⟩ := okTest_spec inp ω m j K B top P sb s4
    (by rw [ek 10 (by norm_num) (by simp [searchKeep]), hm])
    (by rw [ek 11 (by norm_num) (by simp [searchKeep]), hj])
    (by rw [ek 13 (by norm_num) (by simp [searchKeep]), htopr])
    (by rw [ek 14 (by norm_num) (by simp [searchKeep]), hKr]) hK htop hK1 hKB hmB hjB
    (fun l hl => by rw [g04.2.1]; exact hP l hl) hPB (fun i hi => by rw [g04.2.1]; exact hsb i hi)
    hsbB htopB (by rw [v4]; have := hTsz 0 (by omega); simpa using this) hh4
  rw [v4] at v5
  -- the loop
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = (B + 3) * (3200 * X) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = Z - z0 := ⟨(Z - z0).toNat, by omega⟩
  have hn0K : n0 ≤ K - 1 := by omega
  have w15 : (Ex.mul (.c 2) (.r 15)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w44 : (Ex.r 44).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  let I : ℕ → State → Prop := fun k t => k ≤ n0 ∧ t.regs 15 = (2 : ℚ) ^ (z0 + k) ∧
    t.regs 44 = (if qOK2 m sb P j ((2 : ℚ) ^ (z0 + k)) then 0 else 1) ∧ Fk searchKeep s t
  have hI0 : I 0 s5 := by
    refine ⟨by omega, ?_, ?_, g04.trans (Fk.mono okKeep_of_search g5)⟩
    · show s5.regs 15 = (2 : ℚ) ^ (z0 + ((0 : ℕ) : ℤ))
      rw [g5.1 15 (by norm_num) (by simp [okKeep]), v4]; simp
    · show s5.regs 44 = (if qOK2 m sb P j ((2 : ℚ) ^ (z0 + ((0 : ℕ) : ℤ))) then 0 else 1)
      simpa using v5
  have hcond : ∀ k t, I k t → (condS inp ω (.r 44) t).cost ≤ t.cost + 16 := by
    intro k t ⟨_, _, h44, _⟩
    have h3 : ratSize (t.regs 44) ≤ 3 := by
      rw [h44]; split_ifs <;> simp [ratSize_zero', ratSize_one']
    have := condS_cost_le inp ω (.r 44) t w44 3 (by simpa using h3) (by simpa using h3)
    simp only [Ex.nodes] at this
    omega
  have hXlin : 22 * 22 * (10 * B + 22) ≤ X := by
    have h1 : 22 * 22 ≤ (10 * B + 22) ^ 2 := by
      have := Nat.pow_le_pow_left (show 22 ≤ 10 * B + 22 by omega) 2; simpa [sq] using this
    have h2 : (10 * B + 22) ^ 3 = (10 * B + 22) ^ 2 * (10 * B + 22) := by ring
    have h3 : 22 * 22 * (10 * B + 22) ≤ (10 * B + 22) ^ 2 * (10 * B + 22) :=
      Nat.mul_le_mul_right _ h1
    omega
  have hX8 : 16 + 6 + 4 * (2 * (4 * B + 9) + 6) ≤ X := by omega
  have hXBd : 3200 * X ≤ Bd := by rw [hBd]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hstep : ∀ k t, I k t → t.halted = false → 0 < (Ex.r 44).ev t → k < n0 ∧
      ∃ t', Exec inp ω (.seq (sSet 15 (.mul (.c 2) (.r 15))) okTest)
        (condS inp ω (.r 44) t) t' ∧ I (k + 1) (jmp t') ∧ (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hk, h15, h44, hf⟩ hth hgt
    have hnot : ¬ qOK2 m sb P j ((2 : ℚ) ^ (z0 + k)) := by
      intro hq; simp only [ev_r] at hgt; rw [h44, if_pos hq] at hgt; simp at hgt
    have hlt : z0 + k < Z := by
      by_contra hc; exact hnot ((hZ' (z0 + k) (by omega)).mpr (by omega))
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω (.r 44) t with ht0
    have f0 : Fk searchKeep t t0 := Fk_cond _ inp ω _ w44 t
    have r0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ w44 x (hTB x hx)
    set t1 := setS inp ω 15 (.mul (.c 2) (.r 15)) t0 with ht1
    have f1 : Fk (fun x => okKeep x ∧ x ≠ 15) t0 t1 :=
      Fk_set _ inp ω 15 (by norm_num) (by simp) _ w15 t0
    have v15 : t1.regs 15 = (2 : ℚ) ^ (z0 + (k + 1 : ℕ)) := by
      rw [ht1, setS_regs_self _ _ _ _ _ w15 (hTB 15 (by norm_num))]
      simp only [ev_mul, ev_c, ev_r]
      rw [r0 15 (by norm_num), h15, Nat.cast_succ, ← add_assoc, zpow_add_one₀ two_ne_zero]
      ring
    have c1 : t1.cost ≤ t0.cost + 4 * (2 * (4 * B + 9) + 6) := by
      have hs := hTsz k (by omega)
      have := setS_cost_le inp ω 15 _ t0 w15 (hTB 15 (by norm_num)) (4 * B + 9)
        (by simp only [SzLe_mul, SzLe_r, SzLe_c, ev_r, ev_c]; rw [r0 15 (by norm_num), h15, ratSize_two]
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    have ek' : ∀ x < 1000, okKeep x → x ≠ 15 → searchKeep x → t1.regs x = s.regs x := by
      intro x hx hk hx15 hs
      rw [f1.1 x hx ⟨hk, hx15⟩, f0.1 x hx hs, hf.1 x hx hs]
    have hth1 : t1.halted = false := by rw [f1.2.2.2.2.2, f0.2.2.2.2.2, hth]
    obtain ⟨t2, ex2, v2, g2', cost2⟩ := okTest_spec inp ω m j K B top P sb t1
      (by rw [ek' 10 (by norm_num) (by simp [okKeep]) (by norm_num) (by simp [searchKeep]), hm])
      (by rw [ek' 11 (by norm_num) (by simp [okKeep]) (by norm_num) (by simp [searchKeep]), hj])
      (by rw [ek' 13 (by norm_num) (by simp [okKeep]) (by norm_num) (by simp [searchKeep]), htopr])
      (by rw [ek' 14 (by norm_num) (by simp [okKeep]) (by norm_num) (by simp [searchKeep]), hKr])
      hK htop hK1 hKB hmB hjB (fun l hl => by rw [f1.2.1, f0.2.1, hf.2.1]; exact hP l hl) hPB
      (fun i hi => by rw [f1.2.1, f0.2.1, hf.2.1]; exact hsb i hi) hsbB htopB
      (by rw [v15]; exact hTsz (k + 1) (by omega)) hth1
    rw [v15] at v2
    refine ⟨t2, .seq (exec_set 15 _ t0 w15 (hTB 15 (by norm_num))) ex2, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), g2'.1 15 (by norm_num) (by simp [okKeep]), v15]
    · rw [jmp_regs _ _ (by norm_num), v2]
    · have fs : Fk searchKeep t0 t1 := Fk_set _ inp ω 15 (by norm_num) (by simp [searchKeep]) _ w15 t0
      exact ((hf.trans f0).trans fs).trans ((Fk.mono okKeep_of_search g2').trans (Fk_jmp _ t2))
    · rw [jmp_cost']
      have hc0 := hcond k t ⟨hk, h15, h44, hf⟩
      rw [← ht0] at hc0
      have hBd' : (B + 2) * (3100 * (10 * B + 22) ^ 3) + X ≤ Bd := by
        rw [hBd, ← hX]
        have e : (B + 3) * (3200 * X) = (B + 2) * (3100 * X) + (B + 2) * (100 * X) + 3200 * X := by
          ring
        omega
      rw [← hX] at cost2 hBd'
      omega
  obtain ⟨k, s0, hkn, hex, ⟨hk, h15, h44, hf⟩, hle, hcost⟩ :=
    while_cnt I (.r 44) w44 _ Bd n0 hstep
      (fun k t hI => (hcond k t hI).trans (by
        omega)) s5 hI0 (by rw [g5.2.2.2.2.2, hh4])
  have hok : qOK2 m sb P j ((2 : ℚ) ^ (z0 + k)) := by
    by_contra hc
    simp only [ev_r, h44, if_neg hc] at hle; norm_num at hle
  have hZk : z0 + k = Z := by
    have := (hZ' (z0 + k) (by omega)).mp hok
    omega
  refine ⟨_, .seq ex1 (.seq (exec_set 42 _ s1 w2 (hTB 42 (by norm_num))) (.seq ex3
    (.seq (exec_set 15 _ s3 w4 (hTB 15 (by norm_num))) (.seq ex5 hex)))), ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ w44 15 (hTB 15 (by norm_num)), h15, hZk]
  · exact hf.trans (Fk_cond _ inp ω _ w44 s0)
  · have hcc : (k + 1) * Bd ≤ (B + 1) * Bd := Nat.mul_le_mul_right _ (by omega)
    rw [hBd] at hcc
    have hrp : 2000 * (ratSize (top / pm) + 1) ^ 2 ≤ 2000 * (2 * B + 3) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hsm : 4 * (2 * (2 * B + 2) + 6) + 4 * (2 * (2 * B + 6) + 6) ≤ X := by omega
    have := search_cost_aux B X (s1.cost - s.cost) (s3.cost - s2.cost)
      (s2.cost - s1.cost + (s4.cost - s3.cost)) (s5.cost - s4.cost)
      ((condS inp ω (Ex.r 44) s0).cost - s5.cost) 0 hX (by omega) (by omega) (by omega)
      (by rw [← hX] at cost5; omega) (by rw [hBd] at hcost; omega) (by omega)
    rw [← hX]
    omega

/-! ## The level of job `j` -/

def levBody : St :=
  .seq (sIf (.sub (.r 50) (.mul (.r 52) (.r 15))) (.seq (sSet 16 (.r 51)) (sSet 17 (.r 52))) (.code []))
    (.seq (sSet 52 (.div (.r 52) (.c 2))) (sSet 51 (.add (.r 51) (.c 1))))

def levLoop : St :=
  .seq (sSet 16 (.c 1)) (.seq (sSet 17 (.r 13)) (.seq (sSet 51 (.c 1)) (.seq (sSet 52 (.r 13))
    (sWhile (.sub (.add (.r 14) (.c 1)) (.r 51)) levBody))))

def levKeep (x : ℕ) : Prop := x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 51 ∧ x ≠ 52

theorem levLoop_spec (inp : List Bool) (ω : ℕ → Bool) (K B : ℕ) (top lam pj : ℚ) (s : State)
    (htopr : s.regs 13 = top) (hKr : s.regs 14 = K) (h15 : s.regs 15 = lam)
    (h50 : s.regs 50 = pj) (hKB : K ≤ B) (htopB : ratSize top ≤ B)
    (hlamB : ratSize lam ≤ 4 * B + 5) (hpjB : ratSize pj ≤ B) (hh : s.halted = false) :
    ∃ t', Exec inp ω levLoop s t' ∧ t'.regs 16 = (qLevAux top lam pj K : ℚ) ∧
      t'.regs 17 = qr top (qLevAux top lam pj K) ∧ Fk levKeep s t' ∧
      t'.cost ≤ s.cost + (B + 2) * (3000 * (B + 2)) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W, hW⟩ : ∃ W, W = 20 * B + 40 := ⟨_, rfl⟩
  have w1 : (Ex.c 1).wf TB := trivial
  have w13 : (Ex.r 13).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have we : (Ex.sub (.add (.r 14) (.c 1)) (.r 51)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wc : (Ex.sub (.r 50) (.mul (.r 52) (.r 15))).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w51 : (Ex.r 51).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w52 : (Ex.r 52).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wd : (Ex.div (.r 52) (.c 2)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wa : (Ex.add (.r 51) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set u1 := setS inp ω 16 (.c 1) s with hu1
  set u2 := setS inp ω 17 (.r 13) u1 with hu2
  set u3 := setS inp ω 51 (.c 1) u2 with hu3
  set u4 := setS inp ω 52 (.r 13) u3 with hu4
  have fu : Fk levKeep s u4 :=
    (((Fk_set _ inp ω 16 (by norm_num) (by simp [levKeep]) _ w1 s).trans
      (Fk_set _ inp ω 17 (by norm_num) (by simp [levKeep]) _ w13 u1)).trans
      (Fk_set _ inp ω 51 (by norm_num) (by simp [levKeep]) _ w1 u2)).trans
      (Fk_set _ inp ω 52 (by norm_num) (by simp [levKeep]) _ w13 u3)
  have e13 : u1.regs 13 = top := by simp (maxDischargeDepth := 8) [hu1, hTB, htopr]
  have e13' : u3.regs 13 = top := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB, htopr]
  have cu : u4.cost ≤ s.cost + 4 * (2 * W + 6) := by
    have c1 : u1.cost ≤ s.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 16 _ s w1 (hTB 16 (by norm_num)) W (by simp [ratSize_one']; omega)
    have c2 : u2.cost ≤ u1.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 17 _ u1 w13 (hTB 17 (by norm_num)) W (by simp only [SzLe_r, e13]; omega)
    have c3 : u3.cost ≤ u2.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 51 _ u2 w1 (hTB 51 (by norm_num)) W (by simp [ratSize_one']; omega)
    have c4 : u4.cost ≤ u3.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 52 _ u3 w13 (hTB 52 (by norm_num)) W (by simp only [SzLe_r, e13']; omega)
    omega
  have v16 : u4.regs 16 = 1 := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB]
  have v17 : u4.regs 17 = top := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB, htopr]
  have v51 : u4.regs 51 = 1 := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB]
  have v52 : u4.regs 52 = top := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB, htopr]
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 2500 * (B + 2) := ⟨_, rfl⟩
  let I : ℕ → State → Prop := fun i t => i ≤ K ∧ t.regs 51 = ((i + 1 : ℕ) : ℚ) ∧
    t.regs 52 = qr top (i + 1) ∧ t.regs 16 = (qLevAux top lam pj i : ℚ) ∧
    t.regs 17 = qr top (qLevAux top lam pj i) ∧ Fk levKeep s t
  have hI0 : I 0 u4 := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, fu⟩
    · show u4.regs 51 = ((0 + 1 : ℕ) : ℚ); rw [v51]; simp
    · show u4.regs 52 = qr top (0 + 1); rw [v52, qr_one]
    · show u4.regs 16 = (qLevAux top lam pj 0 : ℚ); rw [v16]; simp [qLevAux]
    · show u4.regs 17 = qr top (qLevAux top lam pj 0); rw [v17]; simp [qLevAux, qr_one]
  have hkeep : ∀ t, Fk levKeep s t → t.regs 14 = K ∧ t.regs 15 = lam ∧ t.regs 50 = pj := by
    intro t hf
    exact ⟨by rw [hf.1 14 (by norm_num) (by simp [levKeep]), hKr],
      by rw [hf.1 15 (by norm_num) (by simp [levKeep]), h15],
      by rw [hf.1 50 (by norm_num) (by simp [levKeep]), h50]⟩
  have hcond : ∀ i t, I i t → (condS inp ω (.sub (.add (.r 14) (.c 1)) (.r 51)) t).cost ≤
      t.cost + 8 * (2 * W + 6) + W + 1 := by
    intro i t ⟨hi, h51, _, _, _, hf⟩
    obtain ⟨e14, _, _⟩ := hkeep t hf
    have sK := ratSize_nat_small K
    have sI := ratSize_nat_small (i + 1)
    have sK1 : ratSize ((K : ℚ) + 1) ≤ B + 3 := by
      have : ((K : ℚ) + 1) = ((K + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [this]; have := ratSize_nat_small (K + 1); omega
    have sD := ratSize_sub_le ((K : ℚ) + 1) ((i + 1 : ℕ) : ℚ)
    have := condS_cost_le inp ω _ t we W
      (by simp only [SzLe_sub, SzLe_add, SzLe_r, SzLe_c, ev_add, ev_r, ev_c]
          rw [e14, h51, ratSize_one']
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega)
      (by simp only [ev_sub, ev_add, ev_r, ev_c]; rw [e14, h51]; omega)
    simp only [Ex.nodes] at this
    omega
  have hstep : ∀ i t, I i t → t.halted = false →
      0 < (Ex.sub (.add (.r 14) (.c 1)) (.r 51)).ev t → i < K ∧
      ∃ t', Exec inp ω levBody (condS inp ω (.sub (.add (.r 14) (.c 1)) (.r 51)) t) t' ∧
        I (i + 1) (jmp t') ∧ (jmp t').cost ≤ t.cost + Bd := by
    intro i t ⟨hi, h51, h52, h16, h17, hf⟩ hth hgt
    obtain ⟨e14, e15, e50⟩ := hkeep t hf
    have hiK : i < K := by
      simp only [ev_sub, ev_add, ev_r, ev_c, e14, h51] at hgt
      push_cast at hgt
      have : (i : ℚ) < K := by linarith
      exact_mod_cast this
    refine ⟨hiK, ?_⟩
    set t0 := condS inp ω (.sub (.add (.r 14) (.c 1)) (.r 51)) t with ht0
    have f0 : Fk levKeep t t0 := Fk_cond _ inp ω _ we t
    have r0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ we x (hTB x hx)
    have hc0 := hcond i t ⟨hi, h51, h52, h16, h17, hf⟩
    rw [← ht0] at hc0
    have sR := qr_size top B (i + 1) (by omega) htopB
    have sR2 := qr_size top B (i + 2) (by omega) htopB
    have sRl := ratSize_mul_le (qr top (i + 1)) lam
    have sD := ratSize_sub_le pj (qr top (i + 1) * lam)
    have sI := ratSize_nat_small (i + 1)
    -- the conditional update
    obtain ⟨t1, ex1, v16', v17', f1, c1⟩ : ∃ t1, Exec inp ω
        (sIf (.sub (.r 50) (.mul (.r 52) (.r 15))) (.seq (sSet 16 (.r 51)) (sSet 17 (.r 52)))
          (.code [])) t0 t1 ∧
        t1.regs 16 = (qLevAux top lam pj (i + 1) : ℚ) ∧
        t1.regs 17 = qr top (qLevAux top lam pj (i + 1)) ∧
        Fk (fun x => x ≠ 16 ∧ x ≠ 17) t0 t1 ∧ t1.cost ≤ t0.cost + 9 * (2 * W + 6) + W + 7 := by
      have hcv : (Ex.sub (.r 50) (.mul (.r 52) (.r 15))).ev t0 = pj - qr top (i + 1) * lam := by
        simp only [ev_sub, ev_mul, ev_r]; rw [r0 50 (by norm_num), r0 52 (by norm_num),
          r0 15 (by norm_num), e50, h52, e15]
      set c0 := condS inp ω (.sub (.r 50) (.mul (.r 52) (.r 15))) t0 with hc0d
      have fc : Fk (fun x => x ≠ 16 ∧ x ≠ 17) t0 c0 := Fk_cond _ inp ω _ wc t0
      have rc : ∀ x < 1000, c0.regs x = t0.regs x := fun x hx => condS_regs _ _ _ _ wc x (hTB x hx)
      have cc : c0.cost ≤ t0.cost + 7 * (2 * W + 6) + W + 1 := by
        have := condS_cost_le inp ω _ t0 wc W
          (by simp only [SzLe_sub, SzLe_mul, SzLe_r, ev_mul, ev_r]
              rw [r0 50 (by norm_num), r0 52 (by norm_num), r0 15 (by norm_num), e50, h52, e15]
              refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega)
          (by rw [hcv]; omega)
        simpa [Ex.nodes] using this
      by_cases hle : pj ≤ qr top (i + 1) * lam
      · have hq : qLevAux top lam pj (i + 1) = i + 1 := by simp [qLevAux, hle]
        set c1 := setS inp ω 16 (.r 51) c0 with hc1
        set c2 := setS inp ω 17 (.r 52) c1 with hc2
        refine ⟨c2, exec_if_le _ wc _ _ t0 c2 (by rw [hcv]; linarith)
          (.seq (exec_set 16 _ c0 w51 (hTB 16 (by norm_num))) (exec_set 17 _ c1 w52 (hTB 17 (by norm_num)))),
          ?_, ?_, ?_, ?_⟩
        · rw [hq, hc2, setS_regs_ne _ _ _ _ _ w52 (hTB 17 (by norm_num)) 16 (hTB 16 (by norm_num))
            (by norm_num), hc1, setS_regs_self _ _ _ _ _ w51 (hTB 16 (by norm_num)), ev_r,
            rc 51 (by norm_num), r0 51 (by norm_num), h51]
        · rw [hq, hc2, setS_regs_self _ _ _ _ _ w52 (hTB 17 (by norm_num)), ev_r, hc1,
            setS_regs_ne _ _ _ _ _ w51 (hTB 16 (by norm_num)) 52 (hTB 52 (by norm_num)) (by norm_num),
            rc 52 (by norm_num), r0 52 (by norm_num), h52]
        · exact (fc.trans (Fk_set _ inp ω 16 (by norm_num) (by simp) _ w51 c0)).trans
            (Fk_set _ inp ω 17 (by norm_num) (by simp) _ w52 c1)
        · have k1 : c1.cost ≤ c0.cost + 1 * (2 * W + 6) :=
            setS_cost_le inp ω 16 _ c0 w51 (hTB 16 (by norm_num)) W
              (by simp only [SzLe_r]; rw [rc 51 (by norm_num), r0 51 (by norm_num), h51]; omega)
          have k2 : c2.cost ≤ c1.cost + 1 * (2 * W + 6) :=
            setS_cost_le inp ω 17 _ c1 w52 (hTB 17 (by norm_num)) W
              (by simp only [SzLe_r]
                  rw [hc1, setS_regs_ne _ _ _ _ _ w51 (hTB 16 (by norm_num)) 52 (hTB 52 (by norm_num))
                    (by norm_num), rc 52 (by norm_num), r0 52 (by norm_num), h52]; omega)
          omega
      · have hq : qLevAux top lam pj (i + 1) = qLevAux top lam pj i := by simp [qLevAux, hle]
        have hgt0 : 0 < (Ex.sub (.r 50) (.mul (.r 52) (.r 15))).ev t0 := by
          rw [hcv]; linarith [lt_of_not_ge hle]
        refine ⟨jmp (runP inp ω [] c0), exec_if_gt _ wc _ _ t0 _ hgt0 (.code [] c0 (by simp)),
          ?_, ?_, ?_, ?_⟩
        · rw [hq, jmp_regs _ _ (by norm_num)]; simp only [runP]
          rw [rc 16 (by norm_num), r0 16 (by norm_num), h16]
        · rw [hq, jmp_regs _ _ (by norm_num)]; simp only [runP]
          rw [rc 17 (by norm_num), r0 17 (by norm_num), h17]
        · exact fc.trans (Fk_jmp _ _)
        · rw [jmp_cost']; simp only [runP]; omega
    -- R := R/2, k := k+1
    have e52 : t1.regs 52 = qr top (i + 1) := by
      rw [f1.1 52 (by norm_num) (by simp), r0 52 (by norm_num), h52]
    have e51 : t1.regs 51 = ((i + 1 : ℕ) : ℚ) := by
      rw [f1.1 51 (by norm_num) (by simp), r0 51 (by norm_num), h51]
    set t2 := setS inp ω 52 (.div (.r 52) (.c 2)) t1 with ht2
    set t3 := setS inp ω 51 (.add (.r 51) (.c 1)) t2 with ht3
    have e51' : t2.regs 51 = ((i + 1 : ℕ) : ℚ) := by
      rw [ht2, setS_regs_ne _ _ _ _ _ wd (hTB 52 (by norm_num)) 51 (hTB 51 (by norm_num))
        (by norm_num), e51]
    have c2 : t2.cost ≤ t1.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 52 _ t1 wd (hTB 52 (by norm_num)) W
        (by simp only [SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e52, ratSize_two]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
      simpa [Ex.nodes] using this
    have c3 : t3.cost ≤ t2.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 51 _ t2 wa (hTB 51 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e51', ratSize_one']
            refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
      simpa [Ex.nodes] using this
    refine ⟨t3, .seq ex1 (.seq (exec_set 52 _ t1 wd (hTB 52 (by norm_num)))
      (exec_set 51 _ t2 wa (hTB 51 (by norm_num)))), ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_self _ _ _ _ _ wa (hTB 51 (by norm_num))]
      simp only [ev_add, ev_r, ev_c]; rw [e51']; push_cast; ring
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_ne _ _ _ _ _ wa (hTB 51 (by norm_num)) 52
        (hTB 52 (by norm_num)) (by norm_num), ht2, setS_regs_self _ _ _ _ _ wd (hTB 52 (by norm_num))]
      simp only [ev_div, ev_r, ev_c]; rw [e52, qr_succ top (i + 1) (by omega)]
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_ne _ _ _ _ _ wa (hTB 51 (by norm_num)) 16
        (hTB 16 (by norm_num)) (by norm_num), ht2, setS_regs_ne _ _ _ _ _ wd (hTB 52 (by norm_num)) 16
        (hTB 16 (by norm_num)) (by norm_num), v16']
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_ne _ _ _ _ _ wa (hTB 51 (by norm_num)) 17
        (hTB 17 (by norm_num)) (by norm_num), ht2, setS_regs_ne _ _ _ _ _ wd (hTB 52 (by norm_num)) 17
        (hTB 17 (by norm_num)) (by norm_num), v17']
    · exact (((hf.trans f0).trans (Fk.mono (fun x hx => ⟨hx.1, hx.2.1⟩) f1)).trans
        ((Fk_set _ inp ω 52 (by norm_num) (by simp [levKeep]) _ wd t1).trans
          (Fk_set _ inp ω 51 (by norm_num) (by simp [levKeep]) _ wa t2))).trans (Fk_jmp _ t3)
    · rw [jmp_cost', hBd]; omega
  obtain ⟨i, s0, hin, hex, ⟨hi, h51, h52, h16, h17, hf⟩, hle, hcost⟩ :=
    while_cnt I _ we levBody Bd K hstep (fun i t hI => (hcond i t hI).trans (by rw [hBd]; omega))
      u4 hI0 (by rw [fu.2.2.2.2.2, hh])
  have hiK : i = K := by
    obtain ⟨e14, _, _⟩ := hkeep s0 hf
    simp only [ev_sub, ev_add, ev_r, ev_c, e14, h51] at hle
    push_cast at hle
    have : (K : ℚ) ≤ i := by linarith
    have : K ≤ i := by exact_mod_cast this
    omega
  subst hiK
  refine ⟨_, .seq (exec_set 16 _ s w1 (hTB 16 (by norm_num))) (.seq (exec_set 17 _ u1 w13
    (hTB 17 (by norm_num))) (.seq (exec_set 51 _ u2 w1 (hTB 51 (by norm_num)))
    (.seq (exec_set 52 _ u3 w13 (hTB 52 (by norm_num))) hex))), ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ we 16 (hTB 16 (by norm_num)), h16]
  · rw [condS_regs _ _ _ _ we 17 (hTB 17 (by norm_num)), h17]
  · exact hf.trans (Fk_cond _ inp ω _ we s0)
  · have hcc : (i + 1) * Bd ≤ (B + 1) * Bd := Nat.mul_le_mul_right _ (by omega)
    have e : (B + 2) * (3000 * (B + 2)) = (B + 1) * (2500 * (B + 2)) + 2500 * (B + 2) +
        (B + 2) * (500 * (B + 2)) := by ring
    have e2 : 4 * (2 * W + 6) ≤ (B + 2) * (500 * (B + 2)) := by
      rw [hW]; nlinarith
    rw [hBd] at hcc hcost
    omega

/-! ## `jobCore` -/

/-- `Λ_j`: `0` for the first job, `2^Z` otherwise. -/
noncomputable def lamOf (j : ℕ) (Z : ℤ) : ℚ := if j = 0 then 0 else (2 : ℚ) ^ Z

def jobCore : St :=
  .seq (sSet 50 (.ld (addrE 8 1 11))) (.seq (sIf (.r 11) (sSet 15 (.c 0)) search)
    (.seq levLoop (sLoop 17 18)))

def jcKeep (x : ℕ) : Prop :=
  x ≠ 15 ∧ x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 18 ∧ x ≠ 20 ∧ (x < 41 ∨ 52 < x)

theorem qLevAux_le (top lam p : ℚ) (k : ℕ) : qLevAux top lam p k ≤ max 1 k := by
  induction k with
  | zero => simp [qLevAux]
  | succ k ih => simp only [qLevAux]; split_ifs <;> omega

theorem qLevAux_pos (top lam p : ℚ) (k : ℕ) : 1 ≤ qLevAux top lam p k := by
  induction k with
  | zero => simp [qLevAux]
  | succ k ih => simp only [qLevAux]; split_ifs <;> omega

theorem qz0_abs (m j B : ℕ) (sb P : ℕ → ℚ) (hpm0 : 0 < pmax P j) (hpmB : ratSize (pmax P j) ≤ B + 2)
    (htop0 : 0 < pmax sb m) (htopB : ratSize (pmax sb m) ≤ B) :
    (qz0 m sb P j).natAbs ≤ 2 * B + 1 := by
  have hq0 : 0 < pmax sb m / pmax P j := div_pos htop0 hpm0
  have hLB := log_natAbs_le _ hq0
  have hqB := ratSize_div_le (pmax sb m) (pmax P j)
  have : qz0 m sb P j = -Int.log 2 (pmax sb m / pmax P j) := by
    unfold qz0
    rw [show pmax P j / pmax sb m = (pmax sb m / pmax P j)⁻¹ by rw [inv_div], Int.clog_inv]
  rw [this, Int.natAbs_neg]; omega

theorem jobCore_cost_aux (B X a b c d e f : ℕ) (hX : X = (10 * B + 22) ^ 3) (ha : a ≤ X)
    (hb : b ≤ (B + 3) ^ 2 * (4000 * X)) (hc : c ≤ (B + 2) * (3000 * (B + 2)))
    (hd : d ≤ 1000 * (2 * B + 3 + 1) ^ 3) (he : e ≤ X) (hf : f ≤ X) :
    a + b + c + d + e + f ≤ (B + 3) ^ 2 * (5000 * X) := by
  have h1 : (B + 2) * (3000 * (B + 2)) ≤ 1000 * X := by
    have : (B + 2) * (B + 2) ≤ (10 * B + 22) ^ 3 := by
      calc (B + 2) * (B + 2) = (B + 2) ^ 2 := by ring
        _ ≤ (10 * B + 22) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (10 * B + 22) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hX]; nlinarith
  have h2 : 1000 * (2 * B + 3 + 1) ^ 3 ≤ 1000 * X := by
    rw [hX]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have h3 : 9 * (1000 * X) ≤ (B + 3) ^ 2 * (1000 * X) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have e : (B + 3) ^ 2 * (5000 * X) = (B + 3) ^ 2 * (4000 * X) + (B + 3) ^ 2 * (1000 * X) := by ring
  omega

open Classical in
theorem jobCore_spec (inp : List Bool) (ω : ℕ → Bool) (m j K B : ℕ) (top : ℚ) (P sb : ℕ → ℚ)
    (Z : ℤ) (s : State) (hm : s.regs 10 = m) (hj : s.regs 11 = j) (htopr : s.regs 13 = top)
    (hKr : s.regs 14 = K) (hK : K = OnlineSelfishLB.numGroups m) (htop : top = pmax sb m)
    (hK1 : 1 ≤ K) (hKB : K ≤ B) (hmB : m ≤ B) (hjB : j ≤ B)
    (hP : ∀ l ≤ j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l ≤ j, ratSize (P l) ≤ B)
    (hPpos : ∀ l < j, 0 < P l)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (htopB : ratSize top ≤ B) (htop0 : 0 < top)
    (hZ : 0 < j → qz0 m sb P j ≤ Z ∧ Z ≤ qz0 m sb P j + (K - 1 : ℕ) ∧
      ∀ z, qz0 m sb P j ≤ z → (qOK2 m sb P j ((2 : ℚ) ^ z) ↔ Z ≤ z))
    (hh : s.halted = false) :
    ∃ t', Exec inp ω jobCore s t' ∧
      t'.regs 15 = lamOf j Z ∧
      t'.regs 16 = (qLevAux top (lamOf j Z) (P j) K : ℚ) ∧
      t'.regs 17 = qr top (qLevAux top (lamOf j Z) (P j) K) ∧
      t'.regs 18 = qS m sb (qr top (qLevAux top (lamOf j Z) (P j) K)) ∧
      1 ≤ qLevAux top (lamOf j Z) (P j) K ∧ qLevAux top (lamOf j Z) (P j) K ≤ K ∧
      ratSize (lamOf j Z) ≤ 4 * B + 5 ∧
      ratSize (qr top (qLevAux top (lamOf j Z) (P j) K)) ≤ 2 * B + 3 ∧
      ratSize (qS m sb (qr top (qLevAux top (lamOf j Z) (P j) K))) ≤ 2 * (B * B) + 3 ∧
      Fk jcKeep s t' ∧
      t'.cost ≤ s.cost + (B + 3) ^ 2 * (5000 * (10 * B + 22) ^ 3) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨X, hX⟩ : ∃ X, X = (10 * B + 22) ^ 3 := ⟨_, rfl⟩
  have hXlin : 22 * 22 * (10 * B + 22) ≤ X := by
    have h1 : 22 * 22 ≤ (10 * B + 22) ^ 2 := by
      have := Nat.pow_le_pow_left (show 22 ≤ 10 * B + 22 by omega) 2; simpa [sq] using this
    have h2 : (10 * B + 22) ^ 3 = (10 * B + 22) ^ 2 * (10 * B + 22) := by ring
    have h3 : 22 * 22 * (10 * B + 22) ≤ (10 * B + 22) ^ 2 * (10 * B + 22) :=
      Nat.mul_le_mul_right _ h1
    omega
  obtain ⟨W, hW⟩ : ∃ W, W = 9 * B + 11 := ⟨_, rfl⟩
  -- lam size
  have hlamB : ratSize (lamOf j Z) ≤ 4 * B + 5 := by
    unfold lamOf
    split_ifs with hj0
    · rw [ratSize_zero']; omega
    · obtain ⟨h1, h2, _⟩ := hZ (Nat.pos_of_ne_zero hj0)
      have hpm0 : 0 < pmax P j := pmax_pos P j (Nat.pos_of_ne_zero hj0) (hPpos 0 (Nat.pos_of_ne_zero hj0))
      have hpmB : ratSize (pmax P j) ≤ B + 2 :=
        pmax_size P j B (fun l hl => hPB l hl.le) j le_rfl
      have := qz0_abs m j B sb P hpm0 hpmB (htop ▸ htop0) (htop ▸ htopB)
      rw [ratSize_two_zpow]; omega
  set lam := lamOf j Z with hlam
  set lev := qLevAux top lam (P j) K with hlev
  have hlev1 : 1 ≤ lev := qLevAux_pos _ _ _ _
  have hlevK : lev ≤ K := by have := qLevAux_le top lam (P j) K; omega
  have hthrB : ratSize (qr top lev) ≤ 2 * B + 3 := qr_size top B lev (by omega) htopB
  -- step a: r50 := P j
  have wl : (Ex.ld (addrE 8 1 11)).wf TB := by simp (maxDischargeDepth := 8) [addrE, hTB]
  set t1 := setS inp ω 50 (.ld (addrE 8 1 11)) s with ht1
  have f1 : Fk (· ≠ 50) s t1 := Fk_set _ inp ω 50 (by norm_num) (by simp) _ wl s
  obtain ⟨lev1, lsz1⟩ := ld_addr s 8 1 11 j (P j) W hj (by norm_num) (by omega) (hP j le_rfl)
    (by have := hPB j le_rfl; omega)
  have v50 : t1.regs 50 = P j := by
    rw [ht1, setS_regs_self _ _ _ _ _ wl (hTB 50 (by norm_num)), lev1]
  have c1 : t1.cost ≤ s.cost + 8 * (2 * W + 6) := by
    have := setS_cost_le inp ω 50 _ s wl (hTB 50 (by norm_num)) W lsz1
    rw [← ht1] at this
    simpa [Ex.nodes, addrE] using this
  have hh1 : t1.halted = false := by rw [f1.2.2.2.2.2, hh]
  -- step b: the guess
  have w11 : (Ex.r 11).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set c0 := condS inp ω (.r 11) t1 with hc0
  have fc : Fk (· ≠ 50) s c0 := f1.trans (Fk_cond _ inp ω _ w11 t1)
  have ek : ∀ x < 1000, x ≠ 50 → c0.regs x = s.regs x := fun x hx h => fc.1 x hx h
  have cc : c0.cost ≤ t1.cost + 1 * (2 * W + 6) + W + 1 := by
    have hs : ratSize (t1.regs 11) ≤ W := by
      rw [f1.1 11 (by norm_num) (by norm_num), hj]; have := ratSize_nat_small j; omega
    exact condS_cost_le inp ω _ t1 w11 W (by simpa using hs) (by simpa using hs)
  have hh0 : c0.halted = false := by rw [fc.2.2.2.2.2, hh]
  obtain ⟨t2, ex2, v15, f2, c2⟩ : ∃ t2, Exec inp ω (sIf (.r 11) (sSet 15 (.c 0)) search) t1 t2 ∧
      t2.regs 15 = lam ∧ Fk searchKeep t1 t2 ∧
      t2.cost ≤ c0.cost + (B + 3) ^ 2 * (4000 * X) + 6 := by
    by_cases hj0 : j = 0
    · have hle : (Ex.r 11).ev t1 ≤ 0 := by
        simp only [ev_r]; rw [f1.1 11 (by norm_num) (by norm_num), hj, hj0]; simp
      have w0 : (Ex.c 0).wf TB := trivial
      refine ⟨setS inp ω 15 (.c 0) c0, exec_if_le _ w11 _ _ t1 _ hle
        (exec_set 15 _ c0 w0 (hTB 15 (by norm_num))), ?_, ?_, ?_⟩
      · rw [setS_regs_self _ _ _ _ _ w0 (hTB 15 (by norm_num)), ev_c, hlam, lamOf, if_pos hj0]
      · exact (Fk_cond _ inp ω _ w11 t1).trans
          (Fk_set _ inp ω 15 (by norm_num) (by simp [searchKeep]) _ w0 c0)
      · have hcs := setS_cost_le inp ω 15 _ c0 w0 (hTB 15 (by norm_num)) W
          (by simp [ratSize_zero']; omega)
        simp only [Ex.nodes] at hcs
        have : 1 * (2 * W + 6) ≤ (B + 3) ^ 2 * (4000 * X) := by
          have : 1 ≤ (B + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
          have h4 : 2 * W + 6 ≤ 4000 * X := by omega
          nlinarith
        omega
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hgt : 0 < (Ex.r 11).ev t1 := by
        simp only [ev_r]; rw [f1.1 11 (by norm_num) (by norm_num), hj]; exact_mod_cast hjpos
      obtain ⟨hZ1, hZ2, hZ3⟩ := hZ hjpos
      obtain ⟨t', ex', v', f', c'⟩ := search_spec inp ω m j K B top P sb Z c0
        (by rw [ek 10 (by norm_num) (by norm_num), hm]) (by rw [ek 11 (by norm_num) (by norm_num), hj])
        (by rw [ek 13 (by norm_num) (by norm_num), htopr]) (by rw [ek 14 (by norm_num) (by norm_num), hKr])
        hK htop hK1 hKB hmB hjB hjpos (fun l hl => by rw [fc.2.1]; exact hP l hl.le)
        (fun l hl => hPB l hl.le) hPpos (fun i hi => by rw [fc.2.1]; exact hsb i hi) hsbB htopB
        htop0 hZ1 hZ2 hZ3 hh0
      refine ⟨jmp t', exec_if_gt _ w11 _ _ t1 t' hgt ex', ?_, ?_, ?_⟩
      · rw [jmp_regs _ _ (by norm_num), v', hlam, lamOf, if_neg hj0]
      · exact ((Fk_cond _ inp ω _ w11 t1).trans f').trans (Fk_jmp _ t')
      · rw [jmp_cost']; rw [← hX] at c'; omega
  -- step c: level
  have hh2 : t2.halted = false := by rw [f2.2.2.2.2.2, hh1]
  obtain ⟨t3, ex3, v16, v17, f3, c3⟩ := levLoop_spec inp ω K B top lam (P j) t2
    (by rw [f2.1 13 (by norm_num) (by simp [searchKeep]), f1.1 13 (by norm_num) (by norm_num), htopr])
    (by rw [f2.1 14 (by norm_num) (by simp [searchKeep]), f1.1 14 (by norm_num) (by norm_num), hKr]) v15
    (by rw [f2.1 50 (by norm_num) (by simp [searchKeep]), v50])
    hKB htopB hlamB (hPB j le_rfl) hh2
  rw [← hlev] at v16 v17
  -- step d: group speed
  have hh3 : t3.halted = false := by rw [f3.2.2.2.2.2, hh2]
  obtain ⟨t4, ex4, v18, fr4, m4, p4, o4, c4', hl4, cost4⟩ := sLoop_spec inp ω 17 18 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m (2 * B + 3) sb t3
    (by rw [f3.1 10 (by norm_num) (by simp [levKeep]), f2.1 10 (by norm_num) (by simp [searchKeep]),
      f1.1 10 (by norm_num) (by norm_num), hm]) (by omega)
    (fun i hi => by rw [f3.2.1, f2.2.1, f1.2.1]; exact hsb i hi)
    (fun i hi => (hsbB i hi).trans (by omega)) (by rw [v17]; exact hthrB) hh3
  have f4 : Fk (fun x => x ≠ 20 ∧ x ≠ 18) t3 t4 :=
    Fk_of_scan _ 18 (by simp) (by simp) t3 t4 fr4 m4 p4 o4 c4' hl4 hh3
  rw [v17] at v18
  refine ⟨t4, .seq (exec_set 50 _ s wl (hTB 50 (by norm_num))) (.seq ex2 (.seq ex3 ex4)),
    ?_, ?_, ?_, v18, hlev1, hlevK, hlamB, hthrB, ?_, ?_, ?_⟩
  · rw [f4.1 15 (by norm_num) (by simp), f3.1 15 (by norm_num) (by simp [levKeep]), v15]
  · rw [f4.1 16 (by norm_num) (by simp), v16]
  · rw [f4.1 17 (by norm_num) (by simp), v17]
  · have := qS_size m sb B hsbB (qr top lev)
    have : m * B ≤ B * B := Nat.mul_le_mul_right _ hmB
    omega
  · exact (((Fk.mono (fun x hx => by unfold jcKeep at hx; omega) f1).trans
      (Fk.mono (fun x hx => by unfold jcKeep at hx; unfold searchKeep; omega) f2)).trans
      (Fk.mono (fun x hx => by unfold jcKeep at hx; unfold levKeep; omega) f3)).trans
      (Fk.mono (fun x hx => by unfold jcKeep at hx; omega) f4)
  · have hsmall : 8 * (2 * W + 6) + (1 * (2 * W + 6) + W + 1) + 6 ≤ X := by omega
    have := jobCore_cost_aux B X (t1.cost - s.cost + (c0.cost - t1.cost) + 6)
      (t2.cost - c0.cost - 6) (t3.cost - t2.cost) (t4.cost - t3.cost) 0 0 hX (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← hX]
    omega

end RamKit

end

-- ===== Solutions.Work.RamD =====
section
/-!
# Bit length for the sampler: `r32 := D` with `N < 2^D ≤ 2N`, where `N = r31`. Scratch `63`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

def dCond : Ex := .sub (.add (.r 31) (.c 1)) (.r 63)
def dBody : St := .seq (sSet 63 (.add (.r 63) (.r 63))) (sSet 32 (.add (.r 32) (.c 1)))
def dLoop : St := .seq (sSet 32 (.c 1)) (.seq (sSet 63 (.c 2)) (sWhile dCond dBody))

theorem ratSize_nat_size_le (n B : ℕ) (h : Nat.size n ≤ B) : ratSize (n : ℚ) ≤ B + 2 := by
  rw [ratSize_nat]; omega

theorem size_lt_of_pow_le (k N : ℕ) (h : 2 ^ k ≤ N) : k < Nat.size N := by
  exact Nat.lt_size.2 h

theorem ratSize_sub_nat_le (a b M W : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hM : Nat.size M + 2 ≤ W) :
    ratSize ((a : ℚ) - b) ≤ W := by
  have : (a : ℚ) - (b : ℚ) = (((a : ℤ) - b : ℤ) : ℚ) := by push_cast; ring
  rw [this, ratSize_int]
  have h1 : ((a : ℤ) - b).natAbs ≤ M := by omega
  have := Nat.size_le_size h1
  omega

theorem dLoop_aux (B W Bd : ℕ) (hW : W = B + 4) (hBd : Bd = 15 * (2 * W + 6) + W + 7) :
    2 * (1 * (2 * W + 6)) + (B + 1) * Bd ≤ 300 * (B + 2) ^ 2 := by
  subst hW hBd; nlinarith

theorem dLoop_spec (inp : List Bool) (ω : ℕ → Bool) (N B : ℕ) (hN1 : 1 ≤ N)
    (hNB : Nat.size N + 1 ≤ B) (s : State) (h31 : s.regs 31 = (N : ℚ)) (hh : s.halted = false) :
    ∃ (s' : State) (D : ℕ), Exec inp ω dLoop s s' ∧ s'.regs 32 = (D : ℚ) ∧ 1 ≤ D ∧ N < 2 ^ D ∧ 2 ^ D ≤ 2 * N ∧
      D ≤ B ∧ (∀ x < 1000, x ≠ 32 → x ≠ 63 → s'.regs x = s.regs x) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 300 * (B + 2) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := B + 4 with hW
  have hsz2 : ∀ x : ℕ, x ≤ 2 * N → ratSize (x : ℚ) ≤ W := by
    intro x hx
    have := Nat.size_le_size hx
    rw [size_two_mul N (by omega)] at this
    rw [ratSize_nat]; omega
  have w31 : dCond.wf TB := by simp (maxDischargeDepth := 8) [dCond, hTB]
  have wa : (Ex.add (.r 63) (.r 63)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wb : (Ex.add (.r 32) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set s1 := setS inp ω 32 (.c 1) s with hs1
  set s2 := setS inp ω 63 (.c 2) s1 with hs2
  have r2 : ∀ x < 1000, x ≠ 32 → x ≠ 63 → s2.regs x = s.regs x := by
    intro x hx a b; simp (maxDischargeDepth := 8) [hs2, hs1, hTB, hx, a, b]
  have v32 : s2.regs 32 = 1 := by simp (maxDischargeDepth := 8) [hs2, hs1, hTB]
  have v63 : s2.regs 63 = 2 := by simp (maxDischargeDepth := 8) [hs2, hs1, hTB]
  have m2 : s2.mem = s.mem ∧ s2.inPos = s.inPos ∧ s2.out = s.out ∧ s2.coins = s.coins ∧
      s2.halted = s.halted := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs2, hs1, hTB]
  have c2 : s2.cost ≤ s.cost + 2 * (1 * (2 * W + 6)) := by
    have a1 : s1.cost ≤ s.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 32 (.c 1) s trivial
      (hTB 32 (by norm_num)) W (by simp [ratSize_one']; omega)
    have a2 : s2.cost ≤ s1.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 63 (.c 2) s1 trivial
      (hTB 63 (by norm_num)) W (by simp [ratSize_two']; omega)
    omega
  set Bd := 15 * (2 * W + 6) + W + 7 with hBd
  let I : ℕ → State → Prop := fun k t => 2 ^ k ≤ N ∧ t.regs 63 = ((2 ^ (k + 1) : ℕ) : ℚ) ∧
    t.regs 32 = ((k + 1 : ℕ) : ℚ) ∧ (∀ x < 1000, x ≠ 32 → x ≠ 63 → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false
  have hI0 : I 0 s2 := ⟨by simpa using hN1, by rw [v63]; norm_num, by rw [v32]; norm_num, r2,
    m2.1, m2.2.1, m2.2.2.1, m2.2.2.2.1, by rw [m2.2.2.2.2, hh]⟩
  have hcondP : ∀ k t, I k t → (condS inp ω dCond t).cost ≤ t.cost + (7 * (2 * W + 6) + W + 1) := by
    intro k t ⟨hk, h63, h32, hfr, _⟩
    have t31 : t.regs 31 = N := by rw [hfr 31 (by norm_num) (by norm_num) (by norm_num), h31]
    have hpk : 2 ^ (k + 1) ≤ 2 * N := by rw [pow_succ]; omega
    have := condS_cost_le inp ω dCond t w31 W
      (by simp only [dCond, SzLe_sub, SzLe_add, SzLe_r, SzLe_c, ev_add, ev_r, ev_c, t31, h63]
          refine ⟨⟨hsz2 N (by omega), by rw [ratSize_one']; omega, hsz2 N (by omega),
            by rw [ratSize_one']; omega⟩, hsz2 _ hpk, ?_, hsz2 _ hpk⟩
          have : (N : ℚ) + 1 = ((N + 1 : ℕ) : ℚ) := by push_cast; ring
          rw [this]; exact hsz2 _ (by omega))
      (by simp only [dCond, ev_sub, ev_add, ev_r, ev_c, t31, h63]
          have := ratSize_sub_nat_le (N + 1) (2 ^ (k + 1)) (2 * N) W (by omega) hpk
            (by rw [size_two_mul N (by omega)]; omega)
          push_cast at this ⊢; exact this)
    have hn : dCond.nodes = 7 := rfl
    rw [hn] at this
    omega
  have hcond : ∀ k t, I k t → (condS inp ω dCond t).cost ≤ t.cost + Bd := by
    intro k t hI
    have := hcondP k t hI
    omega
  have hstep : ∀ k t, I k t → t.halted = false → 0 < dCond.ev t → k < B ∧
      ∃ t', Exec inp ω dBody (condS inp ω dCond t) t' ∧ I (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hk, h63, h32, hfr, hm, hp, ho, hc, hth⟩ _ hgt
    have t31 : t.regs 31 = N := by rw [hfr 31 (by norm_num) (by norm_num) (by norm_num), h31]
    have hk1 : 2 ^ (k + 1) ≤ N := by
      simp only [dCond, ev_sub, ev_add, ev_r, ev_c, t31, h63] at hgt
      have : ((2 ^ (k + 1) : ℕ) : ℚ) < (N : ℚ) + 1 := by linarith
      exact_mod_cast (show 2 ^ (k + 1) < N + 1 by exact_mod_cast this) |> Nat.lt_succ_iff.mp
    have hkB : k < B := by have := size_lt_of_pow_le (k + 1) N hk1; omega
    refine ⟨hkB, ?_⟩
    set t0 := condS inp ω dCond t with ht0
    set t1 := setS inp ω 63 (.add (.r 63) (.r 63)) t0 with ht1
    set t2 := setS inp ω 32 (.add (.r 32) (.c 1)) t1 with ht2
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ w31 x hx
    have hex : Exec inp ω dBody t0 t2 :=
      Exec.seq (exec_set 63 _ t0 wa (hTB 63 (by norm_num))) (exec_set 32 _ t1 wb (hTB 32 (by norm_num)))
    have v63' : t2.regs 63 = ((2 ^ (k + 2) : ℕ) : ℚ) := by
      rw [ht2, setS_regs_ne _ _ _ _ _ wb (hTB 32 (by norm_num)) 63 (hTB 63 (by norm_num)) (by norm_num),
        ht1, setS_regs_self _ _ _ _ _ wa (hTB 63 (by norm_num))]
      simp only [ev_add, ev_r]; rw [e0 63 (hTB 63 (by norm_num)), h63]; push_cast; ring
    have v32' : t2.regs 32 = ((k + 2 : ℕ) : ℚ) := by
      rw [ht2, setS_regs_self _ _ _ _ _ wb (hTB 32 (by norm_num))]
      simp only [ev_add, ev_r, ev_c]
      rw [ht1, setS_regs_ne _ _ _ _ _ wa (hTB 63 (by norm_num)) 32 (hTB 32 (by norm_num)) (by norm_num),
        e0 32 (hTB 32 (by norm_num)), h32]; push_cast; ring
    have f2 : ∀ x < 1000, x ≠ 32 → x ≠ 63 → t2.regs x = t.regs x := by
      intro x hx a b
      rw [ht2, setS_regs_ne _ _ _ _ _ wb (hTB 32 (by norm_num)) x (hTB x hx) a,
        ht1, setS_regs_ne _ _ _ _ _ wa (hTB 63 (by norm_num)) x (hTB x hx) b, e0 x (hTB x hx)]
    have misc : t2.mem = t.mem ∧ t2.inPos = t.inPos ∧ t2.out = t.out ∧ t2.coins = t.coins ∧
        t2.halted = t.halted := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht2, ht1, ht0, hTB, wa, wb, w31]
    have hpk : 2 ^ (k + 2) ≤ 2 * N := by rw [pow_succ]; omega
    have c0 : t0.cost ≤ t.cost + (7 * (2 * W + 6) + W + 1) :=
      hcondP k t ⟨hk, h63, h32, hfr, hm, hp, ho, hc, hth⟩
    have t0_63 : t0.regs 63 = ((2 ^ (k + 1) : ℕ) : ℚ) := by rw [e0 63 (hTB 63 (by norm_num)), h63]
    have c1 : t1.cost ≤ t0.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 63 _ t0 wa (hTB 63 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_r, ev_r, t0_63]
            have h1 := hsz2 _ (show 2 ^ (k + 1) ≤ 2 * N by omega)
            exact ⟨h1, h1, h1, h1⟩)
      simpa [Ex.nodes] using this
    have t1_32 : t1.regs 32 = ((k + 1 : ℕ) : ℚ) := by
      rw [ht1, setS_regs_ne _ _ _ _ _ wa (hTB 63 (by norm_num)) 32 (hTB 32 (by norm_num)) (by norm_num),
        e0 32 (hTB 32 (by norm_num)), h32]
    have c2' : t2.cost ≤ t1.cost + 4 * (2 * W + 6) := by
      have hkN : k + 1 ≤ 2 * N := by
        have := Nat.lt_two_pow_self (n := k + 1); omega
      have := setS_cost_le inp ω 32 _ t1 wb (hTB 32 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_r, SzLe_c, ev_r, ev_c, t1_32]
            exact ⟨hsz2 _ hkN, by rw [ratSize_one']; omega, hsz2 _ hkN, by rw [ratSize_one']; omega⟩)
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2
    refine ⟨t2, hex, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), v63']
    · rw [jmp_regs _ _ (by norm_num), v32']
    · intro x hx a b; rw [jmp_regs _ _ hx, f2 x hx a b, hfr x hx a b]
    · rw [jmp_mem, misc.1, hm]
    · rw [jmp_inPos, misc.2.1, hp]
    · rw [jmp_out, misc.2.2.1, ho]
    · rw [jmp_coins, misc.2.2.2.1, hc]
    · rw [jmp_halted, misc.2.2.2.2, hth]
    · rw [jmp_cost']; omega
  obtain ⟨k, s0, hkn, hex, ⟨hk, h63, h32, hfr, hm, hp, ho, hc, hth⟩, hle, hcost⟩ :=
    while_cnt I dCond w31 dBody Bd B hstep hcond s2 hI0 (by rw [m2.2.2.2.2, hh])
  have t31 : s0.regs 31 = N := by rw [hfr 31 (by norm_num) (by norm_num) (by norm_num), h31]
  have hlt : N < 2 ^ (k + 1) := by
    simp only [dCond, ev_sub, ev_add, ev_r, ev_c, t31, h63] at hle
    have : (N : ℚ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by linarith
    have : N + 1 ≤ 2 ^ (k + 1) := by exact_mod_cast this
    omega
  refine ⟨condS inp ω dCond s0, k + 1, .seq (exec_set 32 _ s trivial (hTB 32 (by norm_num)))
    (.seq (exec_set 63 _ s1 trivial (hTB 63 (by norm_num))) hex), ?_, by omega, hlt, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ w31 32 (hTB 32 (by norm_num)), h32]
  · rw [pow_succ]; omega
  · have := size_lt_of_pow_le k N hk; omega
  · intro x hx a b; rw [condS_regs _ _ _ _ w31 x (hTB x hx), hfr x hx a b]
  · rw [condS_mem _ _ _ _ w31, hm]
  · rw [condS_inPos _ _ _ _ w31, hp]
  · rw [condS_out _ _ _ _ w31, ho]
  · rw [condS_coins _ _ _ _ w31, hc]
  · rw [condS_halted _ _ _ _ w31, hth]
  · have := dLoop_aux B W Bd hW hBd
    have hk' : (k + 1) * Bd ≤ (B + 1) * Bd := Nat.mul_le_mul_right _ (by omega)
    omega

end RamKit

end

-- ===== Solutions.Work.RamSel =====
section
/-!
# Conditional update, and the machine-selection loop of the sampler

`selLoop`: with `thr = r17`, the sample `V = r34`, rounded speeds `sb i` at cells `8i+3`
(`i < m = r10`): weights `w i = [thr ≤ sb i] sb i / thr`, prefix sums `C k = ∑_{i<k} w i`;
the selected machine is `r62 = #{i < m | C (i+1) ≤ V}`. Scratch registers `60, 61, 62`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- `if e ≤ 0 then r[d] := f`. -/
theorem ifSet_spec (inp : List Bool) (ω : ℕ → Bool) (e f : Ex) (d : ℕ) (he : e.wf TB)
    (hf : f.wf TB) (hd0 : d < 1000) (t : State) (hh : t.halted = false) (W : ℕ)
    (heW : e.SzLe t W) (hevW : ratSize (e.ev t) ≤ W) (hfW : f.SzLe t W) :
    ∃ t', Exec inp ω (sIf e (sSet d f) (.code [])) t t' ∧
      t'.regs d = (if e.ev t ≤ 0 then f.ev t else t.regs d) ∧
      (∀ x < 1000, x ≠ d → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧ t'.inPos = t.inPos ∧
      t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + (e.nodes + f.nodes) * (2 * W + 6) + W + 7 := by
  have hd : d < TB := by unfold TB; omega
  obtain ⟨pa, va, sa, ca⟩ := condS_spec inp ω e t he
  set u := condS inp ω e t with hu
  have cu := condS_cost_le inp ω e t he W heW hevW
  rw [← hu] at cu
  have hfu : f.ev u = f.ev t := Ex.ev_same hf sa
  have hcu : f.cost u = f.cost t := Ex.cost_same hf sa
  have hfc := Ex.cost_le f t W hfW
  by_cases hle : e.ev t ≤ 0
  · refine ⟨setS inp ω d f u, exec_if_le e he _ _ t _ hle (exec_set d f u hf hd), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_pos hle, setS_regs_self _ _ _ _ _ hf hd, hfu]
    · intro x hx hxd
      have hx' : x < TB := by unfold TB; omega
      rw [setS_regs_ne _ _ _ _ _ hf hd x hx' hxd]; exact sa.regs x hx'
    · rw [setS_mem _ _ _ _ _ hf hd]; exact sa.mem
    · rw [setS_inPos _ _ _ _ _ hf hd]; exact sa.inPos
    · rw [setS_out _ _ _ _ _ hf hd]; exact sa.out
    · rw [setS_coins _ _ _ _ _ hf hd]; exact sa.coins
    · rw [setS_halted _ _ _ _ _ hf hd, sa.halted, hh]
    · rw [setS_cost _ _ _ _ _ hf hd, hcu]
      have : (e.nodes + f.nodes) * (2 * W + 6) = e.nodes * (2 * W + 6) + f.nodes * (2 * W + 6) := by
        ring
      omega
  · have hgt : 0 < e.ev t := lt_of_not_ge hle
    have hx : Exec inp ω (sIf e (sSet d f) (.code [])) t (jmp (runP inp ω [] u)) :=
      exec_if_gt e he _ _ t _ hgt (.code [] u (by simp))
    simp only [runP] at hx
    refine ⟨jmp u, hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg hle]
      simp only [jmp, Finsupp.update_apply]
      have : d ≠ JR := by unfold JR; omega
      rw [if_neg this]; exact sa.regs d hd
    · intro x hx' _
      simp only [jmp, Finsupp.update_apply]
      have : x ≠ JR := by unfold JR; omega
      rw [if_neg this]; exact sa.regs x (by unfold TB; omega)
    · exact sa.mem
    · exact sa.inPos
    · exact sa.out
    · exact sa.coins
    · rw [jmp_halted, sa.halted, hh]
    · rw [jmp_cost']
      have : e.nodes * (2 * W + 6) ≤ (e.nodes + f.nodes) * (2 * W + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- Weight of machine `i`. -/
noncomputable def wq (thr : ℚ) (sb : ℕ → ℚ) (i : ℕ) : ℚ := if thr ≤ sb i then sb i / thr else 0

/-- Prefix sums of weights. -/
noncomputable def Cq (thr : ℚ) (sb : ℕ → ℚ) (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, wq thr sb i

/-- Number of prefix sums `C (i+1) ≤ V` for `i < k`. -/
noncomputable def selQ (thr : ℚ) (sb : ℕ → ℚ) (V : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, if Cq thr sb (i + 1) ≤ V then 1 else 0

def selE1 : Ex := .sub (.r 17) (.ld (addrE 8 3 60))
def selF1 : Ex := .add (.r 61) (.div (.ld (addrE 8 3 60)) (.r 17))
def selE2 : Ex := .sub (.r 61) (.r 34)
def selF2 : Ex := .add (.r 62) (.c 1)

def selBody : St := .seq (sIf selE1 (sSet 61 selF1) (.code [])) (sIf selE2 (sSet 62 selF2) (.code []))

def selLoop : St := .seq (sSet 61 (.c 0)) (.seq (sSet 62 (.c 0)) (sFor 60 10 selBody))

theorem sel_cost_aux (B m : ℕ) (hm : m ≤ B) :
    m * ((25 * (2 * (16 * (B + 1) ^ 2) + 6) + 16 * (B + 1) ^ 2 + 7 +
        (8 * (2 * (16 * (B + 1) ^ 2) + 6) + 16 * (B + 1) ^ 2 + 7)) + 4 * Nat.size m + 26) +
      3 * Nat.size m + 11 + 2 * (2 * (16 * (B + 1) ^ 2) + 6) ≤ 3000 * (B + 1) ^ 3 := by
  have hs : Nat.size m ≤ m := size_le_self m
  set X := B + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hmX : m ≤ X := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have e2 : (25 * (2 * (16 * X ^ 2) + 6) + 16 * X ^ 2 + 7 +
      (8 * (2 * (16 * X ^ 2) + 6) + 16 * X ^ 2 + 7)) + 4 * Nat.size m + 26 ≤ 1500 * X ^ 2 := by
    omega
  have e3 := Nat.mul_le_mul hmX e2
  have e4 : X * (1500 * X ^ 2) = 1500 * X ^ 3 := by ring
  have e5 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
  omega

theorem selLoop_spec (inp : List Bool) (ω : ℕ → Bool) (m B : ℕ) (sb : ℕ → ℚ) (thr V : ℚ)
    (s : State) (hm : s.regs 10 = m) (hmB : m ≤ B) (h17 : s.regs 17 = thr) (hthr : 0 < thr)
    (hthB : ratSize thr ≤ B) (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i)
    (hsbB : ∀ i < m, ratSize (sb i) ≤ B) (h34 : s.regs 34 = V) (hVB : ratSize V ≤ B)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω selLoop s s' ∧ s'.regs 62 = selQ thr sb V m ∧
      (∀ r < 1000, r ≠ 60 → r ≠ 61 → r ≠ 62 → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 3000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := 16 * (B + 1) ^ 2 with hW
  have hX : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hBW : B ≤ W := by omega
  -- sizes
  have sw : ∀ i < m, ratSize (wq thr sb i) ≤ 2 * B := by
    intro i hi
    unfold wq
    exact (ratSize_ite_le _ _).trans ((ratSize_div_le _ _).trans (by have := hsbB i hi; omega))
  have sC : ∀ k ≤ m, ratSize (Cq thr sb k) ≤ 4 * (B + 1) ^ 2 + 3 := by
    intro k hk
    have := psum_size (wq thr sb) k (2 * B) (fun i hi => sw i (by omega))
    have : k * (2 * B) ≤ 2 * (B + 1) ^ 2 := by
      rw [sq]; nlinarith
    unfold Cq; omega
  have sS : ∀ k ≤ m, ratSize (selQ thr sb V k) ≤ 6 * B + 3 := by
    intro k hk
    have := psum_size (fun i => if Cq thr sb (i + 1) ≤ V then (1 : ℚ) else 0) k 3
      (fun i _ => by split_ifs <;> simp [ratSize_one', ratSize_zero'])
    unfold selQ; omega
  -- initial sets
  set s1 := setS inp ω 61 (.c 0) s with hs1
  set s2 := setS inp ω 62 (.c 0) s1 with hs2
  have w0 : (Ex.c 0).wf TB := trivial
  have r2 : ∀ x < 1000, x ≠ 61 → x ≠ 62 → s2.regs x = s.regs x := by
    intro x hx a b; simp (maxDischargeDepth := 8) [hs2, hs1, hTB, hx, a, b]
  have m2 : s2.mem = s.mem ∧ s2.inPos = s.inPos ∧ s2.out = s.out ∧ s2.coins = s.coins ∧
      s2.halted = s.halted := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs2, hs1, hTB]
  have c2 : s2.cost ≤ s.cost + 2 * (2 * W + 6) := by
    have a1 : s1.cost ≤ s.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 61 (.c 0) s w0
      (hTB 61 (by norm_num)) W (by simp [ratSize_zero']; omega)
    have a2 : s2.cost ≤ s1.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 62 (.c 0) s1 w0
      (hTB 62 (by norm_num)) W (by simp [ratSize_zero']; omega)
    omega
  -- the for loop
  let J : ℕ → State → Prop := fun k t => t.regs 61 = Cq thr sb k ∧ t.regs 62 = selQ thr sb V k ∧
    (∀ x < 1000, x ≠ 60 → x ≠ 61 → x ≠ 62 → t.regs x = s.regs x) ∧ t.mem = s.mem ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 60 (J k) := by
    intro k a b ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp ho hc
    refine ⟨by rw [hr 61 (by norm_num) (by norm_num), j1], by rw [hr 62 (by norm_num) (by norm_num), j2],
      fun x hx h60 h61 h62 => by rw [hr x hx h60, j3 x hx h60 h61 h62], by rw [hm', j4],
      by rw [hp, j5], by rw [ho, j6], by rw [hc, j7]⟩
  have hJ0 : J 0 s2 := by
    refine ⟨?_, ?_, fun x hx _ h61 h62 => r2 x hx h61 h62, m2.1, m2.2.1, m2.2.2.1, m2.2.2.2.1⟩
    · simp (maxDischargeDepth := 8) [hs2, hs1, hTB, Cq]
    · simp (maxDischargeDepth := 8) [hs2, hTB, selQ]
  set Bd := 25 * (2 * W + 6) + W + 7 + (8 * (2 * W + 6) + W + 7) with hBd
  have hbody : ∀ k < m, ∀ t, J k t → t.halted = false → t.regs 60 = k → t.regs 10 = m →
      ∃ t', Exec inp ω selBody t t' ∧ J (k + 1) t' ∧ t'.regs 60 = k ∧ t'.regs 10 = m ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h60 h10
    have t17 : t.regs 17 = thr := by rw [j3 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h17]
    have t34 : t.regs 34 = V := by rw [j3 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h34]
    have hmem : t.mem ((8 * k + 3 : ℕ) : ℤ) = sb k := by rw [j4]; exact hsb k hk
    obtain ⟨lev, lsz⟩ := ld_addr t 8 3 60 k (sb k) W h60 (by norm_num) (by omega) hmem
      (by have := hsbB k hk; omega)
    have hCk := sC k hk.le
    have hCk1 := sC (k + 1) (by omega)
    have hsbk := hsbB k hk
    have hdiv : ratSize (sb k / thr) ≤ 2 * B := (ratSize_div_le _ _).trans (by omega)
    have we1 : selE1.wf TB := by simp (maxDischargeDepth := 8) [selE1, addrE, Ex.wf, hTB]
    have wf1 : selF1.wf TB := by simp (maxDischargeDepth := 8) [selF1, addrE, Ex.wf, hTB]
    have we2 : selE2.wf TB := by simp (maxDischargeDepth := 8) [selE2, Ex.wf, hTB]
    have wf2 : selF2.wf TB := by simp (maxDischargeDepth := 8) [selF2, Ex.wf, hTB]
    have ev1 : selE1.ev t = thr - sb k := by rw [selE1, ev_sub, ev_r, t17, lev]
    obtain ⟨t1, x1, v1, f1, m1, p1, o1, co1, hh1, c1⟩ := ifSet_spec inp ω selE1 selF1 61 we1 wf1
      (by norm_num) t hth W
      (by rw [selE1, SzLe_sub]
          exact ⟨by rw [SzLe_r, t17]; omega, lsz, by rw [ev_r, t17]; omega, by rw [lev]; omega⟩)
      (by rw [ev1]; have := ratSize_sub_le thr (sb k); omega)
      (by rw [selF1, SzLe_add, SzLe_div]
          refine ⟨by rw [SzLe_r, j1]; omega, ⟨lsz, by rw [SzLe_r, t17]; omega, by rw [lev]; omega,
            by rw [ev_r, t17]; omega⟩, by rw [ev_r, j1]; omega, ?_⟩
          rw [ev_div, lev, ev_r, t17]; omega)
    have v1' : t1.regs 61 = Cq thr sb (k + 1) := by
      rw [v1, ev1]
      simp only [Cq, Finset.sum_range_succ, wq]
      split_ifs with h1 h2 h2
      · rw [selF1, ev_add, ev_div, ev_r, ev_r, j1, lev, t17]; rfl
      · exact absurd (by linarith : thr ≤ sb k) h2
      · exact absurd (by linarith : thr - sb k ≤ 0) h1
      · rw [j1, add_zero]; rfl
    have t1_62 : t1.regs 62 = selQ thr sb V k := by
      rw [f1 62 (by norm_num) (by norm_num), j2]
    have t1_34 : t1.regs 34 = V := by rw [f1 34 (by norm_num) (by norm_num), t34]
    have ev2 : selE2.ev t1 = Cq thr sb (k + 1) - V := by rw [selE2, ev_sub, ev_r, ev_r, v1', t1_34]
    have hSk := sS k hk.le
    obtain ⟨t2, x2, v2, f2, m2', p2, o2, co2, hh2, c2'⟩ := ifSet_spec inp ω selE2 selF2 62 we2 wf2
      (by norm_num) t1 hh1 W
      (by rw [selE2, SzLe_sub]
          exact ⟨by rw [SzLe_r, v1']; omega, by rw [SzLe_r, t1_34]; omega, by rw [ev_r, v1']; omega,
            by rw [ev_r, t1_34]; omega⟩)
      (by rw [ev2]; have := ratSize_sub_le (Cq thr sb (k + 1)) V; nlinarith)
      (by rw [selF2, SzLe_add]
          exact ⟨by rw [SzLe_r, t1_62]; omega, by rw [SzLe_c, ratSize_one']; omega,
            by rw [ev_r, t1_62]; omega, by rw [ev_c, ratSize_one']; omega⟩)
    refine ⟨t2, Exec.seq x1 x2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [f2 61 (by norm_num) (by norm_num), v1']
    · rw [v2, ev2]
      simp only [selQ, Finset.sum_range_succ]
      split_ifs with h1 h2 h2
      · rw [selF2, ev_add, ev_r, ev_c, t1_62]; rfl
      · exact absurd (by linarith : Cq thr sb (k + 1) ≤ V) h2
      · exact absurd (by linarith : Cq thr sb (k + 1) - V ≤ 0) h1
      · rw [t1_62, add_zero]; rfl
    · intro x hx a b c
      rw [f2 x hx c, f1 x hx b, j3 x hx a b c]
    · rw [m2', m1, j4]
    · rw [p2, p1, j5]
    · rw [o2, o1, j6]
    · rw [co2, co1, j7]
    · rw [f2 60 (by norm_num) (by norm_num), f1 60 (by norm_num) (by norm_num), h60]
    · rw [f2 10 (by norm_num) (by norm_num), f1 10 (by norm_num) (by norm_num), h10]
    · have n1 : selE1.nodes + selF1.nodes = 25 := by simp [selE1, selF1, addrE, Ex.nodes]
      have n2 : selE2.nodes + selF2.nodes = 8 := by simp [selE2, selF2, Ex.nodes]
      rw [n1] at c1; rw [n2] at c2'
      omega
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 60 10 (by norm_num) (by norm_num) (by norm_num) m selBody J Bd hst
      hbody s2 hJ0 (by rw [m2.2.2.2.2, hh]) (by rw [r2 10 (by norm_num) (by norm_num) (by norm_num), hm])
  have hh' : s'.halted = false := by rw [ex.halted, m2.2.2.2.2, hh]
  refine ⟨s', .seq (exec_set 61 _ s w0 (hTB 61 (by norm_num))) (.seq (exec_set 62 _ s1 w0
    (hTB 62 (by norm_num))) ex), j2, fun x hx a b c => j3 x hx a b c, j4, j5, j6, j7, hh', ?_⟩
  have := sel_cost_aux B m hmB
  rw [← hW, ← hBd] at this
  omega

end RamKit

end

-- ===== Solutions.Work.SelMath =====
section
/-!
# Selection by prefix sums

With natural weights `w`, prefix sums `C k = ∑_{i<k} w i` and `sel V = #{i < m | C (i+1) ≤ V}`,
exactly `w i` values `V < C m` select `i`.
-/

namespace SelMath

open Finset

def C (w : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, w i

def sel (w : ℕ → ℕ) (m V : ℕ) : ℕ := ((range m).filter (fun i => C w (i + 1) ≤ V)).card

theorem C_mono (w : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : C w a ≤ C w b := by
  unfold C
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem C_succ (w : ℕ → ℕ) (k : ℕ) : C w (k + 1) = C w k + w k := by
  simp [C, Finset.sum_range_succ]

theorem sel_eq (w : ℕ → ℕ) (m V i : ℕ) (hi : i < m) (h1 : C w i ≤ V) (h2 : V < C w (i + 1)) :
    sel w m V = i := by
  unfold sel
  have : (range m).filter (fun i' => C w (i' + 1) ≤ V) = range i := by
    ext i'
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hc
      have := C_mono w (show i + 1 ≤ i' + 1 by omega)
      omega
    · intro h
      exact ⟨by omega, (C_mono w (show i' + 1 ≤ i by omega)).trans h1⟩
  rw [this, card_range]

/-- Every `V < C m` lies in a unique block `[C i, C (i+1))`. -/
theorem exists_block (w : ℕ → ℕ) (m V : ℕ) (hV : V < C w m) :
    ∃ i < m, C w i ≤ V ∧ V < C w (i + 1) := by
  induction m with
  | zero => simp [C] at hV
  | succ m ih =>
    by_cases h : V < C w m
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨m, by omega, not_lt.1 h, hV⟩

theorem sel_eq_iff (w : ℕ → ℕ) (m V i : ℕ) (hi : i < m) (hV : V < C w m) :
    sel w m V = i ↔ C w i ≤ V ∧ V < C w (i + 1) := by
  constructor
  · intro h
    obtain ⟨i', hi', h1, h2⟩ := exists_block w m V hV
    have := sel_eq w m V i' hi' h1 h2
    rw [h] at this
    subst this
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact sel_eq w m V i hi h1 h2

theorem card_sel (w : ℕ → ℕ) (m i : ℕ) (hi : i < m) :
    ((range (C w m)).filter (fun V => sel w m V = i)).card = w i := by
  have : (range (C w m)).filter (fun V => sel w m V = i) = Ico (C w i) (C w (i + 1)) := by
    ext V
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hV, h⟩; exact (sel_eq_iff w m V i hi hV).1 h
    · rintro ⟨h1, h2⟩
      have : C w (i + 1) ≤ C w m := C_mono w (by omega)
      exact ⟨by omega, (sel_eq_iff w m V i hi (by omega)).2 ⟨h1, h2⟩⟩
  rw [this, Nat.card_Ico, C_succ]
  omega

theorem sel_lt (w : ℕ → ℕ) (m V : ℕ) (hV : V < C w m) : sel w m V < m := by
  obtain ⟨i, hi, h1, h2⟩ := exists_block w m V hV
  rw [sel_eq w m V i hi h1 h2]; exact hi

end SelMath

end

-- ===== Solutions.Work.ArrMath =====
section
/-!
# Integer weights of the sampler

Rounded speeds are powers of two, so with `thr = qr top lev` every weight `sb i / thr` of a machine
with `thr ≤ sb i` is a natural number; the selection probabilities `w i / N` are the fractions
`qFrac`.
-/

open OnlineSelfishLB Finset RamKit

namespace CMProof

theorem zpow_div_zpow_two (a b : ℤ) : (2 : ℚ) ^ a / 2 ^ b = 2 ^ (a - b) := by
  rw [zpow_sub₀ (by norm_num)]

/-- If `2^b ≤ 2^a` then `2^a / 2^b` is a natural power of two. -/
theorem pow_ratio_nat (a b : ℤ) (h : (2 : ℚ) ^ b ≤ 2 ^ a) :
    (2 : ℚ) ^ a / 2 ^ b = ((2 ^ (a - b).toNat : ℕ) : ℚ) := by
  have hab : b ≤ a := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).1 h
  rw [zpow_div_zpow_two]
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]

/-- Natural weight. -/
noncomputable def wN (thr : ℚ) (sb : ℕ → ℚ) (i : ℕ) : ℕ := (⌊wq thr sb i⌋).toNat

section
variable (m : ℕ) (sb : ℕ → ℚ) (hsb : ∀ i < m, ∃ a : ℤ, sb i = 2 ^ a) (lev : ℕ) (hlev : 1 ≤ lev)
include hsb

theorem top_pow (hm : 0 < m) : ∃ t0 : ℤ, pmax sb m = 2 ^ t0 := by
  rcases pmax_mem sb m with h | ⟨i, hi, h⟩
  · exfalso
    obtain ⟨a, ha⟩ := hsb 0 hm
    have := le_pmax sb m 0 hm
    rw [h, ha] at this
    have : (0 : ℚ) < 2 ^ a := by positivity
    linarith
  · obtain ⟨a, ha⟩ := hsb i hi
    exact ⟨a, by rw [h, ha]⟩

theorem thr_pow (hm : 0 < m) : ∃ e : ℤ, qr (pmax sb m) lev = 2 ^ e := by
  obtain ⟨t0, hat⟩ := top_pow m sb hsb hm
  refine ⟨t0 - (lev - 1 : ℕ), ?_⟩
  rw [qr, hat, ← zpow_natCast, zpow_div_zpow_two]

theorem thr_pos (hm : 0 < m) : 0 < qr (pmax sb m) lev := by
  obtain ⟨e, he⟩ := thr_pow m sb hsb lev hm
  rw [he]; positivity

theorem wq_nat (hm : 0 < m) (i : ℕ) (hi : i < m) :
    wq (qr (pmax sb m) lev) sb i = (wN (qr (pmax sb m) lev) sb i : ℚ) := by
  obtain ⟨e, he⟩ := thr_pow m sb hsb lev hm
  obtain ⟨a, ha⟩ := hsb i hi
  unfold wN wq
  split_ifs with h
  · rw [he, ha] at h ⊢
    rw [pow_ratio_nat a e h, Int.floor_natCast, Int.toNat_natCast]
  · simp

theorem Cq_eq (hm : 0 < m) (k : ℕ) (hk : k ≤ m) :
    Cq (qr (pmax sb m) lev) sb k = (SelMath.C (wN (qr (pmax sb m) lev) sb) k : ℚ) := by
  unfold Cq SelMath.C
  push_cast
  exact Finset.sum_congr rfl fun i hi => wq_nat m sb hsb lev hm i (by simp at hi; omega)

theorem qS_eq (hm : 0 < m) :
    qS m sb (qr (pmax sb m) lev) =
      qr (pmax sb m) lev * (SelMath.C (wN (qr (pmax sb m) lev) sb) m : ℚ) := by
  have hthr := thr_pos m sb hsb lev hm
  rw [← Cq_eq m sb hsb lev hm m le_rfl]
  unfold qS Cq wq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · field_simp
  · simp

theorem N_pos (hm : 0 < m) : 1 ≤ SelMath.C (wN (qr (pmax sb m) lev) sb) m := by
  obtain ⟨t0, hat⟩ := top_pow m sb hsb hm
  rcases pmax_mem sb m with h | ⟨i0, hi0, h⟩
  · rw [hat] at h; exfalso; have : (0 : ℚ) < 2 ^ t0 := by positivity
    linarith
  have hthr := thr_pos m sb hsb lev hm
  have hle : qr (pmax sb m) lev ≤ sb i0 := by
    rw [← h]; unfold qr
    apply div_le_self (by rw [hat]; positivity)
    exact one_le_pow₀ (by norm_num)
  have hw : 1 ≤ wN (qr (pmax sb m) lev) sb i0 := by
    have := wq_nat m sb hsb lev hm i0 hi0
    have h1 : (1 : ℚ) ≤ wq (qr (pmax sb m) lev) sb i0 := by
      unfold wq; rw [if_pos hle, le_div_iff₀ hthr]; linarith
    rw [this] at h1; exact_mod_cast h1
  have : wN (qr (pmax sb m) lev) sb i0 ≤ SelMath.C (wN (qr (pmax sb m) lev) sb) m := by
    unfold SelMath.C
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi0)
  omega

/-- The fraction is weight over total weight. -/
theorem frac_eq (hm : 0 < m) (i : ℕ) (hi : i < m) :
    (if qr (pmax sb m) lev ≤ sb i then sb i / qS m sb (qr (pmax sb m) lev) else 0) =
      (wN (qr (pmax sb m) lev) sb i : ℚ) / (SelMath.C (wN (qr (pmax sb m) lev) sb) m : ℚ) := by
  rw [qS_eq m sb hsb lev hm, ← wq_nat m sb hsb lev hm i hi]
  have hthr := thr_pos m sb hsb lev hm
  have hN : (0 : ℚ) < (SelMath.C (wN (qr (pmax sb m) lev) sb) m : ℚ) := by
    exact_mod_cast (N_pos m sb hsb lev hm)
  unfold wq
  split_ifs
  · field_simp
  · simp

theorem selQ_eq (hm : 0 < m) (V : ℕ) :
    selQ (qr (pmax sb m) lev) sb (V : ℚ) m =
      (SelMath.sel (wN (qr (pmax sb m) lev) sb) m V : ℚ) := by
  unfold selQ SelMath.sel
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Cq_eq m sb hsb lev hm (i + 1) (by simp at hi; omega)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by exact_mod_cast h1) h2
  · exact absurd (by exact_mod_cast h2) h1
  · rfl

end

end CMProof

end

-- ===== Solutions.Work.ArrPre =====
section
/-!
# The deterministic prefix of the arrival program

`pre1`: parse the arrival input, round the speeds, compute `top`, `K`, then `jobCore`
(`Λ`, level, threshold, group sum), the total weight `N = S / thr` (r31) and the bit length `D`
(r32).
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof

namespace ArrProg

def pre1 : St :=
  .seq readArr (.seq roundAll (.seq topLoop (.seq kLoop (.seq jobCore
    (.seq (sSet 31 (.div (.r 18) (.r 17))) dLoop)))))

section sizes
variable {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m)

theorem m_le_len : m ≤ (arrivalCode m j b pre past).length := by
  have h1 : m ≤ (encRats (List.ofFn b)).length := by
    have : ∀ L : List ℚ, L.length ≤ (encRats L).length := by
      intro L
      induction L with
      | nil => simp [encRats]
      | cons q L ih =>
        simp only [encRats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        have : 1 ≤ (encRat q).length := by
          simp [encRat, encInt]
        omega
    simpa using this (List.ofFn b)
  simp only [arrivalCode, List.length_append]; omega

theorem j_lt_len : j + 1 ≤ (arrivalCode m j b pre past).length := by
  have h1 : j + 1 ≤ (encRats (List.ofFn pre)).length := by
    have : ∀ L : List ℚ, L.length ≤ (encRats L).length := by
      intro L
      induction L with
      | nil => simp [encRats]
      | cons q L ih =>
        simp only [encRats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        have : 1 ≤ (encRat q).length := by
          simp [encRat, encInt]
        omega
    simpa using this (List.ofFn pre)
  simp only [arrivalCode, List.length_append]; omega

theorem b_size_le (i : Fin m) : ratSize (b i) ≤ (arrivalCode m j b pre past).length := by
  have h := ratSize_le_encRats (List.ofFn b) i.val (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at h
  simp only [arrivalCode, List.length_append]; omega

theorem pre_size_le (l : Fin (j + 1)) : ratSize (pre l) ≤ (arrivalCode m j b pre past).length := by
  have h := ratSize_le_encRats (List.ofFn pre) l.val (by simp; omega)
  simp only [List.getElem_ofFn, Fin.eta] at h
  simp only [arrivalCode, List.length_append]; omega

end sizes

/-! ## Named quantities -/

noncomputable def topA {m : ℕ} (b : Fin m → ℚ) : ℚ := pmax (rsbN b) m
noncomputable def lamA {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) : ℚ :=
  qLam m (rsbN b) (seqN pre) j
noncomputable def levA {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) : ℕ :=
  qLevAux (topA b) (lamA b pre) (seqN pre j) (numGroups m)
noncomputable def thrA {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) : ℚ :=
  qr (topA b) (levA b pre)
noncomputable def SA {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) : ℚ :=
  qS m (rsbN b) (thrA b pre)
noncomputable def NA {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) : ℕ :=
  SelMath.C (wN (thrA b pre) (rsbN b)) m

/-- Size bound used throughout. -/
def Bof (L : ℕ) : ℕ := L + 4
def Wof (L : ℕ) : ℕ := 2 * (Bof L * Bof L) + 2 * Bof L + 8

def preCost (L : ℕ) : ℕ :=
  200000 * (L + 1) ^ 3 + 3000 * (Bof L + 1) ^ 3 + 1000 * (Bof L + 1) ^ 3 + 1000 * (Bof L + 1) ^ 2 +
    (Bof L + 3) ^ 2 * (5000 * (10 * Bof L + 22) ^ 3) + 4 * (2 * Wof L + 6) + 300 * (Wof L + 2) ^ 2

theorem rsb_size {m : ℕ} (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (L : ℕ)
    (hL : ∀ i : Fin m, ratSize (b i) ≤ L) (i : ℕ) (hi : i < m) : ratSize (rsbN b i) ≤ L + 2 := by
  unfold rsbN extN
  rw [dif_pos hi, ratSize_two_zpow]
  have := log_natAbs_le (b ⟨i, hi⟩) (hb _)
  have := hL ⟨i, hi⟩
  omega

theorem rsb_pow {m : ℕ} (b : Fin m → ℚ) (i : ℕ) : ∃ a : ℤ, rsbN b i = 2 ^ a := ⟨_, rfl⟩

theorem mem_ne (a b c d : ℕ) (h : c ≠ d) (hc : c < 8) (hd : d < 8) :
    ((8 * a + c : ℕ) : ℤ) ≠ ((8 * b + d : ℕ) : ℤ) := by
  intro h'; have := Nat.cast_injective (R := ℤ) h'; omega

theorem mem_ne0 (a b d : ℕ) (hd : d ≠ 0) (hd8 : d < 8) :
    ((8 * a : ℕ) : ℤ) ≠ ((8 * b + d : ℕ) : ℤ) := by
  intro h'; have := Nat.cast_injective (R := ℤ) h'; omega

theorem lamA_eq {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) :
    lamA b pre = lamOf j (qZ m (rsbN b) (seqN pre) j) := by
  unfold lamA qLam lamOf; rfl

open Classical in
theorem pre1_spec (ω : ℕ → Bool) {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ)
    (past : Fin j → Fin m) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k) :
    ∃ (a : State) (D : ℕ),
      Exec (arrivalCode m j b pre past) ω pre1 initState a ∧
      a.regs 10 = m ∧ a.regs 11 = j ∧ a.regs 13 = topA b ∧
      a.regs 14 = ((numGroups m : ℕ) : ℚ) ∧ a.regs 15 = lamA b pre ∧
      a.regs 16 = (levA b pre : ℚ) ∧ a.regs 17 = thrA b pre ∧ a.regs 18 = SA b pre ∧
      a.regs 31 = (NA b pre : ℚ) ∧ a.regs 32 = (D : ℚ) ∧
      (∀ i < m, a.mem ((8 * i : ℕ) : ℤ) = extN b i) ∧
      (∀ i < m, a.mem ((8 * i + 3 : ℕ) : ℤ) = rsbN b i) ∧
      (∀ l ≤ j, a.mem ((8 * l + 1 : ℕ) : ℤ) = seqN pre l) ∧
      (∀ l < j, a.mem ((8 * l + 2 : ℕ) : ℤ) = (pastN past l : ℚ)) ∧
      a.inPos = (arrivalCode m j b pre past).length ∧ a.out = [] ∧ a.coins = 0 ∧
      a.halted = false ∧
      1 ≤ levA b pre ∧ levA b pre ≤ numGroups m ∧
      1 ≤ NA b pre ∧ 1 ≤ D ∧ NA b pre < 2 ^ D ∧ 2 ^ D ≤ 2 * NA b pre ∧
      D ≤ Wof (arrivalCode m j b pre past).length ∧
      ratSize (lamA b pre) ≤ 4 * Bof (arrivalCode m j b pre past).length + 5 ∧
      ratSize (thrA b pre) ≤ 2 * Bof (arrivalCode m j b pre past).length + 3 ∧
      ratSize (topA b) ≤ Bof (arrivalCode m j b pre past).length ∧
      ratSize (SA b pre) ≤ 2 * (Bof (arrivalCode m j b pre past).length *
        Bof (arrivalCode m j b pre past).length) + 3 ∧
      a.cost ≤ preCost (arrivalCode m j b pre past).length := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set inp := arrivalCode m j b pre past with hinp
  set L := inp.length with hL
  set B := Bof L with hB
  set W6 := Wof L with hW6
  have hBL : B = L + 4 := rfl
  have hW6B : W6 = 2 * (B * B) + 2 * B + 8 := rfl
  have hmL := m_le_len b pre past
  have hjL := j_lt_len b pre past
  have hbL := b_size_le b pre past
  have hpL := pre_size_le b pre past
  rw [← hinp, ← hL] at hmL hjL
  simp only [← hinp, ← hL] at hbL hpL
  set sb := rsbN b with hsb
  set P := seqN pre with hP
  -- readArr
  obtain ⟨s1, e1, r10, r11, mb, mp, mq, p1, -, o1, c1, h1, cost1⟩ :=
    readArr_spec inp ω m j b pre past [] initState (by simp [initState, hinp]) rfl
  -- roundAll
  have hb1 : ∀ i < m, s1.mem ((8 * i : ℕ) : ℤ) = extN b i := by
    intro i hi; rw [mb ⟨i, hi⟩]; simp [extN, hi]
  have hbpos : ∀ i < m, 0 < extN b i := by intro i hi; simp [extN, hi, hb]
  have hbB : ∀ i < m, ratSize (extN b i) ≤ B := by
    intro i hi; have := hbL ⟨i, hi⟩; simp only [extN, dif_pos hi]; omega
  obtain ⟨s2, e2, msb, mkeep, rk2, p2, o2, c2, h2, cost2⟩ :=
    roundAll_spec inp ω m B (extN b) s1 r10 (by omega) hb1 hbpos hbB h1
  have hsb2 : ∀ i < m, s2.mem ((8 * i + 3 : ℕ) : ℤ) = sb i := by
    intro i hi; rw [msb i hi]; rfl
  have hsbB : ∀ i < m, ratSize (sb i) ≤ L + 2 := by
    intro i hi; exact rsb_size b hb L (fun i => hbL i) i hi
  have hsbB' : ∀ i < m, ratSize (sb i) ≤ B := fun i hi => by have := hsbB i hi; omega
  -- topLoop
  obtain ⟨s3, e3, r13, rk3, m3, p3, o3, c3, h3, cost3⟩ :=
    mxLoop_spec inp ω 3 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) m B sb s2 (by rw [rk2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r10])
      (by omega) hsb2 hsbB' h2
  -- kLoop
  have r10_3 : s3.regs 10 = m := by
    rw [rk3 10 (by norm_num) (by norm_num) (by norm_num),
      rk2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r10]
  obtain ⟨s4, e4, r14, rk4, m4, p4, o4, c4, h4, cost4⟩ := kLoop_spec inp ω m B s3 r10_3 hm (by omega) h3
  -- jobCore
  have hpowsb : ∀ i < m, ∃ a : ℤ, sb i = 2 ^ a := fun i _ => rsb_pow b i
  have htop0 : 0 < pmax sb m := by
    obtain ⟨t0, ht0⟩ := top_pow m sb hpowsb hm; rw [ht0]; positivity
  have htopB : ratSize (pmax sb m) ≤ B := by
    rcases pmax_mem sb m with h | ⟨i, hi, he⟩
    · rw [h, ratSize_zero']; omega
    · rw [he]; exact hsbB' i hi
  have hK1 : 1 ≤ numGroups m := by unfold numGroups; omega
  have hKm : numGroups m ≤ m := by
    unfold numGroups
    have := Nat.log_lt_self 2 (show m ≠ 0 by omega)
    omega
  have hmem4 : s4.mem = s2.mem := by rw [m4, m3]
  have hP4 : ∀ l ≤ j, s4.mem ((8 * l + 1 : ℕ) : ℤ) = P l := by
    intro l hl
    rw [hmem4, mkeep _ (fun i _ => mem_ne l i 1 3 (by norm_num) (by norm_num) (by norm_num)),
      mp ⟨l, by omega⟩]
    simp [hP, seqN, show l < j + 1 by omega]
  have hPB : ∀ l ≤ j, ratSize (P l) ≤ B := by
    intro l hl; have := hpL ⟨l, by omega⟩; simp only [hP, seqN, dif_pos (show l < j + 1 by omega)]
    omega
  have hPpos : ∀ l < j, 0 < P l := by
    intro l hl; simp only [hP, seqN, dif_pos (show l < j + 1 by omega)]; exact hpre _
  have hsb4 : ∀ i < m, s4.mem ((8 * i + 3 : ℕ) : ℤ) = sb i := by
    intro i hi; rw [hmem4]; exact hsb2 i hi
  have hround := roundOf_rat b hb
  have hZ : 0 < j → qz0 m sb P j ≤ qZ m sb P j ∧
      qZ m sb P j ≤ qz0 m sb P j + (numGroups m - 1 : ℕ) ∧
      ∀ z, qz0 m sb P j ≤ z → (qOK2 m sb P j ((2 : ℚ) ^ z) ↔ qZ m sb P j ≤ z) := by
    intro hj
    have hb' := qZ_bounds hm (fun i => (b i : ℝ)) sb P hround j hj hPpos htop0
      (fun i _ => le_of_lt (rsbN_pos b i))
    refine ⟨hb'.1, hb'.2, fun z hz => ?_⟩
    exact (qOK_iff_qOK2 m sb P j hj (hPpos 0 hj) htop0 z hz).symm.trans
      (qOK_iff hm (fun i => (b i : ℝ)) sb P hround j hj hPpos z)
  have r10_4 : s4.regs 10 = m := by rw [rk4 10 (by norm_num) (by norm_num) (by norm_num), r10_3]
  have r11_4 : s4.regs 11 = j := by
    rw [rk4 11 (by norm_num) (by norm_num) (by norm_num), rk3 11 (by norm_num) (by norm_num) (by norm_num),
      rk2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r11]
  have r13_4 : s4.regs 13 = pmax sb m := by rw [rk4 13 (by norm_num) (by norm_num) (by norm_num), r13]
  obtain ⟨s5, e5, r15, r16, r17, r18, hlev1, hlevK, hlamB, hthrB, hSB, fk5, cost5⟩ :=
    jobCore_spec inp ω m j (numGroups m) B (pmax sb m) P sb (qZ m sb P j) s4 r10_4 r11_4 r13_4 r14 rfl rfl
      hK1 (by omega) (by omega) (by omega) hP4 hPB hPpos hsb4 hsbB' htopB htop0 hZ h4
  have hlev : levA b pre = qLevAux (pmax sb m) (lamOf j (qZ m sb P j)) (P j) (numGroups m) := by
    rw [levA, lamA_eq]; rfl
  rw [← hlev] at r16 r17 r18 hthrB hSB hlev1 hlevK
  have hthr : qr (pmax sb m) (levA b pre) = thrA b pre := rfl
  have hS : qS m sb (thrA b pre) = SA b pre := rfl
  rw [hthr] at r17 r18 hthrB hSB
  rw [hS] at r18 hSB
  rw [← lamA_eq] at r15 hlamB
  have hthr0 : 0 < thrA b pre := thr_pos m sb hpowsb (levA b pre) hm
  have hSN : SA b pre / thrA b pre = (NA b pre : ℚ) := by
    rw [← hS, ← hthr, qS_eq m sb hpowsb (levA b pre) hm, hthr]
    field_simp; rfl
  have hN1 : 1 ≤ NA b pre := N_pos m sb hpowsb (levA b pre) hm
  -- r31 := S / thr
  have wd : (Ex.div (.r 18) (.r 17)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  set s6 := setS inp ω 31 (.div (.r 18) (.r 17)) s5 with hs6
  have r31 : s6.regs 31 = (NA b pre : ℚ) := by
    rw [hs6, setS_regs_self _ _ _ _ _ wd (hTB 31 (by norm_num))]
    simp only [ev_div, ev_r, r17, r18, hSN]
  have hNsz : Nat.size (NA b pre) + 1 ≤ W6 := by
    have h1 := ratSize_div_le (SA b pre) (thrA b pre)
    rw [hSN, ratSize_nat] at h1
    rw [hW6B]; omega
  have cost6 : s6.cost ≤ s5.cost + 4 * (2 * W6 + 6) := by
    have := setS_cost_le inp ω 31 _ s5 wd (hTB 31 (by norm_num)) W6
      (by simp only [SzLe_div, SzLe_r, ev_r, r17, r18]
          refine ⟨by rw [hW6B]; omega, by rw [hW6B]; omega, by rw [hW6B]; omega, by rw [hW6B]; omega⟩)
    have hn : (Ex.div (.r 18) (.r 17)).nodes ≤ 4 := by decide
    have : (Ex.div (.r 18) (.r 17)).nodes * (2 * W6 + 6) ≤ 4 * (2 * W6 + 6) :=
      Nat.mul_le_mul_right _ hn
    rw [hs6]; omega
  have h6 : s6.halted = false := by
    rw [hs6, (setS_spec inp ω 31 _ s5 wd (hTB 31 (by norm_num))).2.2.2.2.2.2.2.1, fk5.2.2.2.2.2, h4]
  obtain ⟨s7, D, e7, r32, hD1, hND, hDN, hDW, rk7, m7, p7, o7, c7, h7, cost7⟩ :=
    dLoop_spec inp ω (NA b pre) W6 hN1 hNsz s6 r31 h6
  obtain ⟨_, _, rk6, m6, p6, o6, c6, _, _⟩ := setS_spec inp ω 31 _ s5 wd (hTB 31 (by norm_num))
  have k7 : ∀ x < 1000, jcKeep x → x ≠ 31 → x ≠ 32 → x ≠ 63 → s7.regs x = s4.regs x := by
    intro x hx hk a b' c'
    rw [rk7 x hx b' c', hs6, rk6 x (hTB x hx) a, fk5.1 x hx hk]
  have k7' : ∀ x < 1000, x ≠ 31 → x ≠ 32 → x ≠ 63 → s7.regs x = s5.regs x := by
    intro x hx a b' c'
    rw [rk7 x hx b' c', hs6, rk6 x (hTB x hx) a]
  have hmem7 : s7.mem = s2.mem := by rw [m7, hs6, m6, fk5.2.1, hmem4]
  refine ⟨s7, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hlev1, hlevK, hN1, hD1, hND, hDN, hDW, hlamB, hthrB, htopB, hSB, ?_⟩
  · exact Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5
      (Exec.seq (exec_set 31 _ s5 wd (hTB 31 (by norm_num))) e7)))))
  · rw [k7 10 (by norm_num) (by simp [jcKeep]) (by norm_num) (by norm_num) (by norm_num), r10_4]
  · rw [k7 11 (by norm_num) (by simp [jcKeep]) (by norm_num) (by norm_num) (by norm_num), r11_4]
  · rw [k7 13 (by norm_num) (by simp [jcKeep]) (by norm_num) (by norm_num) (by norm_num), r13_4]; rfl
  · rw [k7 14 (by norm_num) (by simp [jcKeep]) (by norm_num) (by norm_num) (by norm_num), r14]
  · rw [k7' 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r15]
  · rw [k7' 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r16]
  · rw [k7' 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r17]
  · rw [k7' 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r18]
  · rw [rk7 31 (by norm_num) (by norm_num) (by norm_num), r31]
  · exact r32
  · intro i hi
    rw [hmem7, mkeep _ (fun i' _ => mem_ne0 i i' 3 (by norm_num) (by norm_num)), hb1 i hi]
  · intro i hi; rw [hmem7]; exact hsb2 i hi
  · intro l hl; rw [hmem7, ← hmem4]; exact hP4 l hl
  · intro l hl
    rw [hmem7, mkeep _ (fun i _ => mem_ne l i 2 3 (by norm_num) (by norm_num) (by norm_num)),
      mq ⟨l, hl⟩]
    simp [pastN, hl]
  · rw [p7, hs6, p6, fk5.2.2.1, p4, p3, p2, p1]; simp [initState, hL, hinp]
  · rw [o7, hs6, o6, fk5.2.2.2.1, o4, o3, o2, o1]; rfl
  · rw [c7, hs6, c6, fk5.2.2.2.2.1, c4, c3, c2, c1]; rfl
  · exact h7
  · change s1.cost ≤ 0 + 200000 * (L + 1) ^ 3 at cost1
    show s7.cost ≤ 200000 * (L + 1) ^ 3 + 3000 * (B + 1) ^ 3 + 1000 * (B + 1) ^ 3 +
      1000 * (B + 1) ^ 2 + (B + 3) ^ 2 * (5000 * (10 * B + 22) ^ 3) + 4 * (2 * W6 + 6) +
      300 * (W6 + 2) ^ 2
    omega

end ArrProg

end

-- ===== Solutions.Work.RamFee =====
section
/-!
# `feeCore`: the fee of job `j` in rational closed form

Inputs: `r10 = m`, `r11 = j`, `r13 = top`, `r14 = K`, `r15 = Λ`, `r17 = thr`, `r18 = S`;
`bN i` at `8i`, `sb i` at `8i+3`, `P l` at `8l+1`, `past l` at `8l+2`.
Output: `r70 = feeQ …`. Clobbers `20`, `70..82`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof

namespace RamKit

noncomputable def loadQ (P past : ℕ → ℚ) (j : ℕ) (i : ℕ) : ℚ :=
  ∑ l ∈ Finset.range j, if past l = (i : ℚ) then P l else 0

noncomputable def vQ (m : ℕ) (bN sb : ℕ → ℚ) (top : ℚ) (k : ℕ) : ℚ :=
  (∑ i ∈ Finset.range m, if qr top k ≤ sb i then sb i / bN i else 0) / qS m sb (qr top k)

noncomputable def feeQ (m j K : ℕ) (bN sb P past : ℕ → ℚ) (top lam thr S : ℚ) : ℚ :=
  -(∑ i ∈ Finset.range m, (loadQ P past j i / bN i) * (if thr ≤ sb i then sb i / S else 0)) +
    ∑ k ∈ Finset.Icc 2 K, (if qr top k * lam < P j then
      (vQ m bN sb top k - vQ m bN sb top (k - 1)) * (qr top k * lam) else 0)

/-! ## The load of machine `i` (register 71) over the earlier jobs -/

def lC : Ex := .mul (.sub (.ld (addrE 8 2 20)) (.r 71)) (.sub (.ld (addrE 8 2 20)) (.r 71))
def lE : Ex := .add (.r 72) (.ld (addrE 8 1 20))
def loadLoop : St := ifLoop 20 11 72 0 lC lE (.r 72)

theorem loadLoop_spec (inp : List Bool) (ω : ℕ → Bool) (j B : ℕ) (P past : ℕ → ℚ) (i : ℕ)
    (s : State) (hj : s.regs 11 = j) (hjB : j ≤ B) (hi : s.regs 71 = i) (hiB : i ≤ B)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hpa : ∀ l < j, s.mem ((8 * l + 2 : ℕ) : ℤ) = past l)
    (hpaB : ∀ l < j, ratSize (past l) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω loadLoop s s' ∧ s'.regs 72 = loadQ P past j i ∧
      (∀ r < 1000, r ≠ 20 → r ≠ 72 → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  let A : ℕ → ℚ := fun k => ∑ l ∈ Finset.range k, if past l = (i : ℚ) then P l else 0
  have sA : ∀ k ≤ j, ratSize (A k) ≤ 2 * (B + 1) ^ 2 + 3 := by
    intro k hk
    have := psum_size (fun l => if past l = (i : ℚ) then P l else 0) k B
      (fun l hl => (ratSize_ite_le _ _).trans (hPB l (by omega)))
    have : k * B ≤ (B + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [A]; omega
  have hcwf : lC.wf TB := by simp (maxDischargeDepth := 8) [lC, addrE, Ex.wf, hTB]
  have hewf : lE.wf TB := by simp (maxDischargeDepth := 8) [lE, addrE, Ex.wf, hTB]
  have hrwf : (Ex.r 72).wf TB := by simp [Ex.wf, hTB]
  have key := ifLoop_spec inp ω 20 11 72 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 0 lC lE (.r 72) hcwf hewf hrwf j A (by simp [A])
      (8 * (B + 1) ^ 2) (by rw [ratSize_zero']; omega) s hj hh ?_
  · obtain ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost⟩ := key
    exact ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B j _ _ hjB
      (by simp [lC, lE, Ex.nodes, addrE]) rfl)⟩
  · intro t l hl ⟨g1, g2, g3, g4⟩
    have ht : t.regs 71 = i := by rw [g4 71 (by norm_num) (by norm_num) (by norm_num), hi]
    obtain ⟨lev2, lsz2⟩ := ld_addr t 8 2 20 l (past l) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) (by rw [g3]; exact hpa l hl) (by have := hpaB l hl; omega)
    obtain ⟨lev1, lsz1⟩ := ld_addr t 8 1 20 l (P l) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) (by rw [g3]; exact hP l hl) (by have := hPB l hl; omega)
    have hAl := sA l (by omega)
    have hpl := hpaB l hl
    have hPl := hPB l hl
    have hiS : ratSize (i : ℚ) ≤ B + 2 := (ratSize_nat_small i).trans (by omega)
    have hsub := ratSize_sub_le (past l) (i : ℚ)
    have hmul := ratSize_mul_le (past l - i) (past l - i)
    have hadd := ratSize_add_le (A l) (P l)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lC, SzLe_mul, SzLe_sub]
      refine ⟨⟨lsz2, by rw [SzLe_r, ht]; omega, by rw [lev2]; omega, by rw [ev_r, ht]; omega⟩,
        ⟨lsz2, by rw [SzLe_r, ht]; omega, by rw [lev2]; omega, by rw [ev_r, ht]; omega⟩,
        by rw [ev_sub, lev2, ev_r, ht]; omega, by rw [ev_sub, lev2, ev_r, ht]; omega⟩
    · rw [lC, ev_mul, ev_sub, lev2, ev_r, ht]; omega
    · rw [lE, SzLe_add]
      exact ⟨by rw [SzLe_r, g2]; omega, lsz1, by rw [ev_r, g2]; omega, by rw [lev1]; omega⟩
    · rw [SzLe_r, g2]; omega
    · intro hc
      rw [lC, ev_mul, ev_sub, lev2, ev_r, ht] at hc
      have h0 : past l - i = 0 := by nlinarith [mul_self_nonneg (past l - (i : ℚ))]
      rw [lE, ev_add, ev_r, g2, lev1]
      simp only [A, Finset.sum_range_succ]
      rw [if_pos (by linarith)]
    · intro hc
      rw [lC, ev_mul, ev_sub, lev2, ev_r, ht] at hc
      have hne : past l ≠ i := by
        intro h; rw [h, sub_self, mul_zero] at hc; exact lt_irrefl _ hc
      rw [ev_r, g2]
      simp only [A, Finset.sum_range_succ]
      rw [if_neg hne, add_zero]

/-! ## Part A: `r81 = ∑_{i<m} (load_i / b_i) · x_i` -/

def aE : Ex := .sub (.r 17) (.ld (addrE 8 3 71))
def aF : Ex := .add (.r 81) (.mul (.div (.r 72) (.ld (addrE 8 0 71))) (.div (.ld (addrE 8 3 71)) (.r 18)))
def bodyA : St := .seq loadLoop (sIf aE (sSet 81 aF) (.code []))
def partA : St := .seq (sSet 81 (.c 0)) (sFor 71 10 bodyA)

noncomputable def Asum (j : ℕ) (bN sb P past : ℕ → ℚ) (thr S : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (loadQ P past j i / bN i) * (if thr ≤ sb i then sb i / S else 0)

theorem loadQ_size (P past : ℕ → ℚ) (j B i : ℕ) (hjB : j ≤ B) (hPB : ∀ l < j, ratSize (P l) ≤ B) :
    ratSize (loadQ P past j i) ≤ 2 * (B + 1) ^ 2 + 3 := by
  have := psum_size (fun l => if past l = (i : ℚ) then P l else 0) j B
    (fun l hl => (ratSize_ite_le _ _).trans (hPB l hl))
  have : j * B ≤ (B + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  unfold loadQ; omega

theorem partA_cost_aux (B m c0 : ℕ) (hm : m ≤ B) :
    c0 + 1 * (2 * (32 * (B + 1) ^ 3) + 6) + m * ((1000 * (B + 1) ^ 3 +
      (38 * (2 * (32 * (B + 1) ^ 3) + 6) + 32 * (B + 1) ^ 3 + 7)) + 4 * Nat.size m + 26) +
      3 * Nat.size m + 11 ≤ c0 + 5000 * (B + 1) ^ 4 := by
  have hs : Nat.size m ≤ m := size_le_self m
  set X := B + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hmX : m ≤ X := by omega
  have h23 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h12 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have h34 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have e2 : (1000 * X ^ 3 + (38 * (2 * (32 * X ^ 3) + 6) + 32 * X ^ 3 + 7)) +
      4 * Nat.size m + 26 ≤ 4000 * X ^ 3 := by omega
  have e3 := Nat.mul_le_mul hmX e2
  have e4 : X * (4000 * X ^ 3) = 4000 * X ^ 4 := by ring
  omega

theorem partA_spec (inp : List Bool) (ω : ℕ → Bool) (m j B : ℕ) (bN sb P past : ℕ → ℚ)
    (thr S : ℚ) (s : State) (hm : s.regs 10 = m) (hmB : m ≤ B) (hj : s.regs 11 = j)
    (hjB : j ≤ B) (h17 : s.regs 17 = thr) (hthB : ratSize thr ≤ B) (h18 : s.regs 18 = S)
    (hSB : ratSize S ≤ B)
    (hb : ∀ i < m, s.mem ((8 * i : ℕ) : ℤ) = bN i) (hbB : ∀ i < m, ratSize (bN i) ≤ B)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hpa : ∀ l < j, s.mem ((8 * l + 2 : ℕ) : ℤ) = past l)
    (hpaB : ∀ l < j, ratSize (past l) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω partA s s' ∧ s'.regs 81 = Asum j bN sb P past thr S m ∧
      (∀ r < 1000, r ≠ 20 → r ≠ 71 → r ≠ 72 → r ≠ 81 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.halted = false ∧ s'.cost ≤ s.cost + 5000 * (B + 1) ^ 4 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := 32 * (B + 1) ^ 3 with hW
  have hX1 : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX2 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hX3 : (B + 1) * (B + 1) ^ 2 = (B + 1) ^ 3 := by ring
  -- sizes
  have sT : ∀ i < m, ratSize ((loadQ P past j i / bN i) * (if thr ≤ sb i then sb i / S else 0))
      ≤ 5 * (B + 1) ^ 2 := by
    intro i hi
    have h1 := ratSize_mul_le (loadQ P past j i / bN i) (if thr ≤ sb i then sb i / S else 0)
    have h2 := ratSize_div_le (loadQ P past j i) (bN i)
    have h3 := (ratSize_ite_le (thr ≤ sb i) (sb i / S)).trans (ratSize_div_le (sb i) S)
    have := loadQ_size P past j B i hjB hPB
    have := hbB i hi; have := hsbB i hi
    omega
  have sA : ∀ k ≤ m, ratSize (Asum j bN sb P past thr S k) ≤ 10 * (B + 1) ^ 3 + 3 := by
    intro k hk
    have := psum_size _ k (5 * (B + 1) ^ 2) (fun i hi => sT i (by omega))
    have : k * (5 * (B + 1) ^ 2) ≤ 5 * (B + 1) ^ 3 := by
      calc k * (5 * (B + 1) ^ 2) ≤ (B + 1) * (5 * (B + 1) ^ 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 5 * (B + 1) ^ 3 := by ring
    unfold Asum; omega
  set s1 := setS inp ω 81 (.c 0) s with hs1
  have w0 : (Ex.c 0).wf TB := trivial
  have r1 : ∀ x < 1000, x ≠ 81 → s1.regs x = s.regs x := by
    intro x hx a; simp (maxDischargeDepth := 8) [hs1, hTB, hx, a]
  have m1 : s1.mem = s.mem ∧ s1.inPos = s.inPos ∧ s1.out = s.out ∧ s1.coins = s.coins ∧
      s1.halted = s.halted := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs1, hTB]
  have c1 : s1.cost ≤ s.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 81 (.c 0) s w0
      (hTB 81 (by norm_num)) W (by simp [ratSize_zero']; omega)
  let J : ℕ → State → Prop := fun k t => t.regs 81 = Asum j bN sb P past thr S k ∧
    (∀ x < 1000, x ≠ 71 → x ≠ 20 → x ≠ 72 → x ≠ 81 → t.regs x = s.regs x) ∧ t.mem = s.mem ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 71 (J k) := by
    intro k a b ⟨j1, j3, j4, j5, j6, j7⟩ hr hm' hp ho hc
    exact ⟨by rw [hr 81 (by norm_num) (by norm_num), j1],
      fun x hx h71 h20 h72 h81 => by rw [hr x hx h71, j3 x hx h71 h20 h72 h81], by rw [hm', j4],
      by rw [hp, j5], by rw [ho, j6], by rw [hc, j7]⟩
  have hJ0 : J 0 s1 := by
    refine ⟨?_, fun x hx _ _ _ h81 => r1 x hx h81, m1.1, m1.2.1, m1.2.2.1, m1.2.2.2.1⟩
    simp (maxDischargeDepth := 8) [hs1, hTB, Asum]
  set Bd := 1000 * (B + 1) ^ 3 + (38 * (2 * W + 6) + W + 7) with hBd
  have hbody : ∀ k < m, ∀ t, J k t → t.halted = false → t.regs 71 = k → t.regs 10 = m →
      ∃ t', Exec inp ω bodyA t t' ∧ J (k + 1) t' ∧ t'.regs 71 = k ∧ t'.regs 10 = m ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j3, j4, j5, j6, j7⟩ hth h71 h10
    have t11 : t.regs 11 = j := by
      rw [j3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hj]
    obtain ⟨t1, x1, v72, f1, m1', p1, o1, co1, hh1, c1'⟩ := loadLoop_spec inp ω j B P past k t t11
      hjB h71 (by omega) (fun l hl => by rw [j4]; exact hP l hl) hPB
      (fun l hl => by rw [j4]; exact hpa l hl) hpaB hth
    have t1r : ∀ x < 1000, x ≠ 20 → x ≠ 72 → t1.regs x = t.regs x := f1
    have u71 : t1.regs 71 = k := by rw [t1r 71 (by norm_num) (by norm_num) (by norm_num), h71]
    have u17 : t1.regs 17 = thr := by
      rw [t1r 17 (by norm_num) (by norm_num) (by norm_num),
        j3 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h17]
    have u18 : t1.regs 18 = S := by
      rw [t1r 18 (by norm_num) (by norm_num) (by norm_num),
        j3 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h18]
    have u81 : t1.regs 81 = Asum j bN sb P past thr S k := by
      rw [t1r 81 (by norm_num) (by norm_num) (by norm_num), j1]
    have umem : t1.mem = s.mem := by rw [m1', j4]
    obtain ⟨levs, lszs⟩ := ld_addr t1 8 3 71 k (sb k) W u71 (by norm_num) (by omega)
      (by rw [umem]; exact hsb k hk) (by have := hsbB k hk; omega)
    obtain ⟨levb, lszb⟩ := ld_addr t1 8 0 71 k (bN k) W u71 (by norm_num) (by omega)
      (by rw [umem]; exact hb k hk) (by have := hbB k hk; omega)
    have hL := loadQ_size P past j B k hjB hPB
    have hsbk := hsbB k hk
    have hbk := hbB k hk
    have hAk := sA k hk.le
    have hd1 := ratSize_div_le (loadQ P past j k) (bN k)
    have hd2 := ratSize_div_le (sb k) S
    have hml := ratSize_mul_le (loadQ P past j k / bN k) (sb k / S)
    have hsub := ratSize_sub_le thr (sb k)
    have we : aE.wf TB := by simp (maxDischargeDepth := 8) [aE, addrE, Ex.wf, hTB]
    have wf : aF.wf TB := by simp (maxDischargeDepth := 8) [aF, addrE, Ex.wf, hTB]
    have ev1 : aE.ev t1 = thr - sb k := by rw [aE, ev_sub, ev_r, u17, levs]
    obtain ⟨t2, x2, v2, f2, m2, p2, o2, co2, hh2, c2⟩ := ifSet_spec inp ω aE aF 81 we wf
      (by norm_num) t1 hh1 W
      (by rw [aE, SzLe_sub]
          exact ⟨by rw [SzLe_r, u17]; omega, lszs, by rw [ev_r, u17]; omega,
            by rw [levs]; omega⟩)
      (by rw [ev1]; omega)
      (by rw [aF, SzLe_add, SzLe_mul, SzLe_div, SzLe_div]
          refine ⟨by rw [SzLe_r, u81]; omega,
            ⟨⟨by rw [SzLe_r, v72]; omega, lszb, by rw [ev_r, v72]; omega,
              by rw [levb]; omega⟩,
             ⟨lszs, by rw [SzLe_r, u18]; omega, by rw [levs]; omega,
              by rw [ev_r, u18]; omega⟩,
             by rw [ev_div, ev_r, v72, levb]; omega,
             by rw [ev_div, ev_r, u18, levs]; omega⟩,
            by rw [ev_r, u81]; omega, ?_⟩
          rw [ev_mul, ev_div, ev_div, ev_r, ev_r, v72, levb, levs, u18]; omega)
    refine ⟨t2, Exec.seq x1 x2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [v2, ev1]
      simp only [Asum, Finset.sum_range_succ]
      split_ifs with h1 h2 h2
      · rw [aF, ev_add, ev_mul, ev_div, ev_div, ev_r, ev_r, ev_r, u81, v72, levb, levs, u18]; rfl
      · exact absurd (by linarith : thr ≤ sb k) h2
      · exact absurd (by linarith : thr - sb k ≤ 0) h1
      · rw [u81, mul_zero, add_zero]; rfl
    · intro x hx a b c d
      rw [f2 x hx d, t1r x hx b c, j3 x hx a b c d]
    · rw [m2, m1', j4]
    · rw [p2, p1, j5]
    · rw [o2, o1, j6]
    · rw [co2, co1, j7]
    · rw [f2 71 (by norm_num) (by norm_num), u71]
    · rw [f2 10 (by norm_num) (by norm_num), t1r 10 (by norm_num) (by norm_num) (by norm_num), h10]
    · have n : aE.nodes + aF.nodes = 38 := by simp [aE, aF, addrE, Ex.nodes]
      rw [n] at c2
      omega
  obtain ⟨s', ex, ⟨j1, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 71 10 (by norm_num) (by norm_num) (by norm_num) m bodyA J Bd
      hst hbody s1 hJ0 (by rw [m1.2.2.2.2, hh]) (by rw [r1 10 (by norm_num) (by norm_num), hm])
  have hh' : s'.halted = false := by rw [ex.halted, m1.2.2.2.2, hh]
  refine ⟨s', .seq (exec_set 81 _ s w0 (hTB 81 (by norm_num))) ex, j1,
    fun x hx a b c d => j3 x hx b a c d, j4, j5, j6, j7, hh', ?_⟩
  have := partA_cost_aux B m s.cost hmB
  rw [← hW, ← hBd] at this
  omega

/-! ## `if e > 0 then r[d] := f` -/

theorem ifSetGt_spec (inp : List Bool) (ω : ℕ → Bool) (e f : Ex) (d : ℕ) (he : e.wf TB)
    (hf : f.wf TB) (hd0 : d < 1000) (t : State) (hh : t.halted = false) (W : ℕ)
    (heW : e.SzLe t W) (hevW : ratSize (e.ev t) ≤ W) (hfW : f.SzLe t W) :
    ∃ t', Exec inp ω (sIf e (.code []) (sSet d f)) t t' ∧
      t'.regs d = (if 0 < e.ev t then f.ev t else t.regs d) ∧
      (∀ x < 1000, x ≠ d → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧ t'.inPos = t.inPos ∧
      t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + (e.nodes + f.nodes) * (2 * W + 6) + W + 7 := by
  have hd : d < TB := by unfold TB; omega
  obtain ⟨pa, va, sa, ca⟩ := condS_spec inp ω e t he
  set u := condS inp ω e t with hu
  have cu := condS_cost_le inp ω e t he W heW hevW
  rw [← hu] at cu
  have hfu : f.ev u = f.ev t := Ex.ev_same hf sa
  have hcu : f.cost u = f.cost t := Ex.cost_same hf sa
  have hfc := Ex.cost_le f t W hfW
  have hJ : ∀ x < 1000, (jmp (setS inp ω d f u)).regs x = (setS inp ω d f u).regs x :=
    fun x hx => jmp_regs _ x hx
  by_cases hgt : 0 < e.ev t
  · refine ⟨jmp (setS inp ω d f u), exec_if_gt e he _ _ t _ hgt (exec_set d f u hf hd), ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos hgt, hJ d hd0, setS_regs_self _ _ _ _ _ hf hd, hfu]
    · intro x hx hxd
      have hx' : x < TB := by unfold TB; omega
      rw [hJ x hx, setS_regs_ne _ _ _ _ _ hf hd x hx' hxd]; exact sa.regs x hx'
    · rw [jmp_mem, setS_mem _ _ _ _ _ hf hd]; exact sa.mem
    · rw [jmp_inPos, setS_inPos _ _ _ _ _ hf hd]; exact sa.inPos
    · rw [jmp_out, setS_out _ _ _ _ _ hf hd]; exact sa.out
    · rw [jmp_coins, setS_coins _ _ _ _ _ hf hd]; exact sa.coins
    · rw [jmp_halted, setS_halted _ _ _ _ _ hf hd, sa.halted, hh]
    · rw [jmp_cost', setS_cost _ _ _ _ _ hf hd, hcu]
      have : (e.nodes + f.nodes) * (2 * W + 6) = e.nodes * (2 * W + 6) + f.nodes * (2 * W + 6) := by
        ring
      omega
  · have hle : e.ev t ≤ 0 := le_of_not_gt hgt
    have hx : Exec inp ω (sIf e (.code []) (sSet d f)) t (runP inp ω [] u) :=
      exec_if_le e he _ _ t _ hle (.code [] u (by simp))
    simp only [runP] at hx
    refine ⟨u, hx, ?_, ?_, sa.mem, sa.inPos, sa.out, sa.coins, by rw [sa.halted, hh], ?_⟩
    · rw [if_neg hgt]; exact sa.regs d hd
    · intro x hx' _; exact sa.regs x (by unfold TB; omega)
    · have : e.nodes * (2 * W + 6) ≤ (e.nodes + f.nodes) * (2 * W + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-! ## Part B: `r80 = ∑_{k=2}^{K} [r_k Λ < p_j] (V_k − V_{k−1}) r_k Λ` -/

def pbE : Ex := .sub (.ld (addrE 8 1 11)) (.mul (.r 75) (.r 15))
def pbF : Ex := .add (.r 80) (.mul (.sub (.div (.r 78) (.r 79)) (.div (.r 76) (.r 77)))
  (.mul (.r 75) (.r 15)))
def bodyB : St :=
  .seq (sSet 75 (.div (.r 74) (.c 2))) (.seq (uLoop 74 76) (.seq (sLoop 74 77)
    (.seq (uLoop 75 78) (.seq (sLoop 75 79) (.seq (sIf pbE (.code []) (sSet 80 pbF))
      (sSet 74 (.r 75)))))))
def partB : St :=
  .seq (sSet 80 (.c 0)) (.seq (sSet 74 (.r 13)) (.seq (sSet 73 (.sub (.r 14) (.c 1)))
    (sFor 82 73 bodyB)))

/-- The numerator of `V_k`. -/
noncomputable def uQ (m : ℕ) (bN sb : ℕ → ℚ) (th : ℚ) : ℚ :=
  ∑ i ∈ Finset.range m, if th ≤ sb i then sb i / bN i else 0

noncomputable def gB (m j : ℕ) (bN sb P : ℕ → ℚ) (top lam : ℚ) (k : ℕ) : ℚ :=
  if qr top k * lam < P j then (vQ m bN sb top k - vQ m bN sb top (k - 1)) * (qr top k * lam)
  else 0

noncomputable def Bpart (m j : ℕ) (bN sb P : ℕ → ℚ) (top lam : ℚ) (n : ℕ) : ℚ :=
  ∑ x ∈ Finset.range n, gB m j bN sb P top lam (x + 2)

theorem sum_Icc_two (K : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 2 K, g k = ∑ x ∈ Finset.range (K - 1), g (x + 2) := by
  have : Finset.Icc 2 K = Finset.Ico 2 (K + 1) := by ext; simp
  rw [this, Finset.sum_Ico_eq_sum_range]
  rw [show K + 1 - 2 = K - 1 by omega]
  exact Finset.sum_congr rfl fun x _ => by rw [add_comm]

theorem uQ_size (m B : ℕ) (bN sb : ℕ → ℚ) (th : ℚ) (hmB : m ≤ B)
    (hbB : ∀ i < m, ratSize (bN i) ≤ B) (hsbB : ∀ i < m, ratSize (sb i) ≤ B) :
    ratSize (uQ m bN sb th) ≤ 4 * (B + 1) ^ 2 + 3 := by
  have := psum_size (fun i => if th ≤ sb i then sb i / bN i else 0) m (2 * B)
    (fun i hi => (ratSize_ite_le _ _).trans ((ratSize_div_le _ _).trans
      (by have := hbB i hi; have := hsbB i hi; omega)))
  have : m * (2 * B) ≤ 2 * (B + 1) ^ 2 := by
    rw [sq]; nlinarith
  unfold uQ; omega

theorem gB_size (m j B : ℕ) (bN sb P : ℕ → ℚ) (top lam : ℚ) (k : ℕ) (hk : 2 ≤ k)
    (hkB : k ≤ B + 1) (hmB : m ≤ B)
    (hbB : ∀ i < m, ratSize (bN i) ≤ B) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (htB : ratSize top ≤ B) (hlB : ratSize lam ≤ B) :
    ratSize (gB m j bN sb P top lam k) ≤ 60 * (B + 1) ^ 2 := by
  unfold gB
  refine (ratSize_ite_le _ _).trans ?_
  have hU1 := uQ_size m B bN sb (qr top k) hmB hbB hsbB
  have hU2 := uQ_size m B bN sb (qr top (k - 1)) hmB hbB hsbB
  have hS1 := qS_size m sb B hsbB (qr top k)
  have hS2 := qS_size m sb B hsbB (qr top (k - 1))
  have hmb : m * B ≤ (B + 1) ^ 2 := by
      calc m * B ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (B + 1) ^ 2 := (sq _).symm
  have hv1 := ratSize_div_le (uQ m bN sb (qr top k)) (qS m sb (qr top k))
  have hv2 := ratSize_div_le (uQ m bN sb (qr top (k - 1))) (qS m sb (qr top (k - 1)))
  have hd := ratSize_sub_le (vQ m bN sb top k) (vQ m bN sb top (k - 1))
  have hq := qr_size top B k hkB htB
  have hql := ratSize_mul_le (qr top k) lam
  have hm := ratSize_mul_le (vQ m bN sb top k - vQ m bN sb top (k - 1)) (qr top k * lam)
  unfold vQ at hd hm ⊢
  unfold uQ at hU1 hU2 hv1 hv2
  have hX : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

theorem partB_cost_aux (B N : ℕ) (hN : N ≤ B) :
    6 * (2 * (256 * (B + 1) ^ 3) + 6) + N * ((4 * (2 * (256 * (B + 1) ^ 3) + 6) +
      4 * (1000 * (2 * B + 3 + 1) ^ 3) + (33 * (2 * (256 * (B + 1) ^ 3) + 6) +
        256 * (B + 1) ^ 3 + 7) + 1 * (2 * (256 * (B + 1) ^ 3) + 6)) + 4 * Nat.size N + 26) +
      3 * Nat.size N + 11 ≤ 100000 * (B + 2) ^ 4 := by
  have hs : Nat.size N ≤ N := size_le_self N
  set Y := B + 2 with hY
  have hY1 : 1 ≤ Y := by omega
  have h1 : (B + 1) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (2 * B + 3 + 1) ^ 3 = 8 * Y ^ 3 := by rw [hY]; ring
  have h3 : Y ≤ Y ^ 3 := Nat.le_self_pow (by norm_num) _
  have h4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY1 (by norm_num)
  have e2 : (4 * (2 * (256 * (B + 1) ^ 3) + 6) + 4 * (1000 * (2 * B + 3 + 1) ^ 3) +
      (33 * (2 * (256 * (B + 1) ^ 3) + 6) + 256 * (B + 1) ^ 3 + 7) +
        1 * (2 * (256 * (B + 1) ^ 3) + 6)) + 4 * Nat.size N + 26 ≤ 60000 * Y ^ 3 := by omega
  have e3 := Nat.mul_le_mul (show N ≤ Y by omega) e2
  have e4 : Y * (60000 * Y ^ 3) = 60000 * Y ^ 4 := by ring
  omega

theorem partB_spec (inp : List Bool) (ω : ℕ → Bool) (m j K B : ℕ) (bN sb P : ℕ → ℚ)
    (top lam : ℚ) (s : State) (hm : s.regs 10 = m) (hmB : m ≤ B) (hj : s.regs 11 = j)
    (hjB : j ≤ B) (h13 : s.regs 13 = top) (htB : ratSize top ≤ B) (h14 : s.regs 14 = K)
    (hK1 : 1 ≤ K) (hKB : K ≤ B) (h15 : s.regs 15 = lam) (hlB : ratSize lam ≤ B)
    (hb : ∀ i < m, s.mem ((8 * i : ℕ) : ℤ) = bN i) (hbB : ∀ i < m, ratSize (bN i) ≤ B)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (hPj : s.mem ((8 * j + 1 : ℕ) : ℤ) = P j) (hPjB : ratSize (P j) ≤ B)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω partB s s' ∧ s'.regs 80 = Bpart m j bN sb P top lam (K - 1) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ 82 → (r < 73 ∨ 80 < r) → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.halted = false ∧ s'.cost ≤ s.cost + 100000 * (B + 2) ^ 4 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := 256 * (B + 1) ^ 3 with hW
  set B' := 2 * B + 3 with hB'
  have hX1 : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX2 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have sBp : ∀ n ≤ K - 1, ratSize (Bpart m j bN sb P top lam n) ≤ 120 * (B + 1) ^ 3 + 3 := by
    intro n hn
    have := psum_size (fun x => gB m j bN sb P top lam (x + 2)) n (60 * (B + 1) ^ 2)
      (fun x hx => gB_size m j B bN sb P top lam (x + 2) (by omega) (by omega) hmB hbB hsbB
        htB hlB)
    have : n * (60 * (B + 1) ^ 2) ≤ 60 * (B + 1) ^ 3 := by
      calc n * (60 * (B + 1) ^ 2) ≤ (B + 1) * (60 * (B + 1) ^ 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 60 * (B + 1) ^ 3 := by ring
    unfold Bpart; omega
  -- initial sets
  have w0 : (Ex.c 0).wf TB := trivial
  have w13 : (Ex.r 13).wf TB := by simp [Ex.wf, hTB]
  have w14 : (Ex.sub (.r 14) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set s1 := setS inp ω 80 (.c 0) s with hs1
  set s2 := setS inp ω 74 (.r 13) s1 with hs2
  set s3 := setS inp ω 73 (.sub (.r 14) (.c 1)) s2 with hs3
  have r3 : ∀ x < 1000, x ≠ 73 → x ≠ 74 → x ≠ 80 → s3.regs x = s.regs x := by
    intro x hx a b c; simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hTB, hx, a, b, c]
  have v74 : s3.regs 74 = top := by simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hTB, h13]
  have v80 : s3.regs 80 = 0 := by simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hTB]
  have v73 : s3.regs 73 = ((K - 1 : ℕ) : ℚ) := by
    simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hTB, h14]
    rw [Nat.cast_sub hK1]; simp
  have m3 : s3.mem = s.mem ∧ s3.inPos = s.inPos ∧ s3.out = s.out ∧ s3.coins = s.coins ∧
      s3.halted = s.halted := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hTB]
  have c3 : s3.cost ≤ s.cost + 6 * (2 * W + 6) := by
    have a1 : s1.cost ≤ s.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 80 (.c 0) s w0
      (hTB 80 (by norm_num)) W (by simp [ratSize_zero']; omega)
    have a2 : s2.cost ≤ s1.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 74 (.r 13) s1 w13
      (hTB 74 (by norm_num)) W (by
        have : s1.regs 13 = top := by simp (maxDischargeDepth := 8) [hs1, hTB, h13]
        simp only [SzLe_r, this]; omega)
    have hK' : ratSize (K : ℚ) ≤ B + 2 := (ratSize_nat_small K).trans (by omega)
    have hK'' : ratSize ((K : ℚ) - 1) ≤ 2 * (B + 2 + 3) := by
      have := ratSize_sub_le (K : ℚ) 1; rw [ratSize_one'] at this; omega
    have a3 : s3.cost ≤ s2.cost + 4 * (2 * W + 6) := by
      have h2 : s2.regs 14 = K := by simp (maxDischargeDepth := 8) [hs2, hs1, hTB, h14]
      have := setS_cost_le inp ω 73 (.sub (.r 14) (.c 1)) s2 w14 (hTB 73 (by norm_num)) W
        (by simp only [SzLe_sub, SzLe_r, SzLe_c, ev_r, ev_c, h2, ratSize_one']
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    omega
  let J : ℕ → State → Prop := fun kk t => t.regs 74 = qr top (kk + 1) ∧
    t.regs 80 = Bpart m j bN sb P top lam kk ∧
    (∀ x < 1000, x ≠ 82 → x ≠ 20 → (x < 73 ∨ 80 < x) → t.regs x = s.regs x) ∧ t.mem = s.mem ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 82 (J k) := by
    intro k a b ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp ho hc
    exact ⟨by rw [hr 74 (by norm_num) (by norm_num), j1], by rw [hr 80 (by norm_num) (by norm_num), j2],
      fun x hx h82 h20 hr' => by rw [hr x hx h82, j3 x hx h82 h20 hr'], by rw [hm', j4],
      by rw [hp, j5], by rw [ho, j6], by rw [hc, j7]⟩
  have hJ0 : J 0 s3 := by
    refine ⟨by rw [v74, zero_add, qr_one], by rw [v80]; simp [Bpart],
      fun x hx _ _ hr' => r3 x hx (by omega) (by omega) (by omega), m3.1, m3.2.1, m3.2.2.1,
      m3.2.2.2.1⟩
  set Bd := 4 * (2 * W + 6) + 4 * (1000 * (B' + 1) ^ 3) + (33 * (2 * W + 6) + W + 7) +
    1 * (2 * W + 6) with hBd
  have hbody : ∀ kk < K - 1, ∀ t, J kk t → t.halted = false → t.regs 82 = kk →
      t.regs 73 = (K - 1 : ℕ) →
      ∃ t', Exec inp ω bodyB t t' ∧ J (kk + 1) t' ∧ t'.regs 82 = kk ∧
        t'.regs 73 = (K - 1 : ℕ) ∧ t'.cost ≤ t.cost + Bd := by
    intro kk hkk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h82 h73
    have keep : ∀ x, x < 73 → x ≠ 20 → t.regs x = s.regs x := fun x hx h20 =>
      j3 x (by omega) (by omega) h20 (Or.inl hx)
    have hq1 := qr_size top B (kk + 1) (by omega) htB
    have hq2 := qr_size top B (kk + 2) (by omega) htB
    -- step 1
    have we1 : (Ex.div (.r 74) (.c 2)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
    set t1 := setS inp ω 75 (.div (.r 74) (.c 2)) t with ht1
    have v1 : t1.regs 75 = qr top (kk + 2) := by
      rw [ht1, setS_regs_self _ _ _ _ _ we1 (hTB 75 (by norm_num)), ev_div, ev_r, ev_c, j1,
        qr_succ top (kk + 1) (by omega)]
    have f1 : ∀ x < 1000, x ≠ 75 → t1.regs x = t.regs x := fun x hx a => by
      rw [ht1, setS_regs_ne _ _ _ _ _ we1 (hTB 75 (by norm_num)) x (hTB x hx) a]
    have m1 : t1.mem = t.mem ∧ t1.inPos = t.inPos ∧ t1.out = t.out ∧ t1.coins = t.coins ∧
        t1.halted = t.halted := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [ht1, hTB]
    have c1 : t1.cost ≤ t.cost + 4 * (2 * W + 6) := by
      have hdv := ratSize_div_le (qr top (kk + 1)) 2
      rw [ratSize_two'] at hdv
      have := setS_cost_le inp ω 75 _ t we1 (hTB 75 (by norm_num)) W
        (by simp only [SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c, j1, ratSize_two']
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    have t1_10 : t1.regs 10 = m := by rw [f1 10 (by norm_num) (by norm_num), keep 10 (by norm_num) (by norm_num), hm]
    have t1_74 : t1.regs 74 = qr top (kk + 1) := by rw [f1 74 (by norm_num) (by norm_num), j1]
    have t1mem : t1.mem = s.mem := by rw [m1.1, j4]
    have hbB' : ∀ i < m, ratSize (bN i) ≤ B' := fun i hi => by have := hbB i hi; omega
    have hsbB' : ∀ i < m, ratSize (sb i) ≤ B' := fun i hi => by have := hsbB i hi; omega
    -- steps 2-5: scans
    obtain ⟨t2, x2, u2, f2, m2, p2, o2, co2, hh2, c2⟩ := uLoop_spec inp ω 74 76 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m B' bN sb t1 t1_10
      (by omega) (fun i hi => by rw [t1mem]; exact hb i hi) hbB'
      (fun i hi => by rw [t1mem]; exact hsb i hi) hsbB' (by rw [t1_74]; omega)
      (by rw [m1.2.2.2.2, hth])
    obtain ⟨t3, x3, u3, f3, m3', p3, o3, co3, hh3, c3'⟩ := sLoop_spec inp ω 74 77 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m B' sb t2
      (by rw [f2 10 (by norm_num) (by norm_num) (by norm_num), t1_10]) (by omega)
      (fun i hi => by rw [m2, t1mem]; exact hsb i hi) hsbB'
      (by rw [f2 74 (by norm_num) (by norm_num) (by norm_num), t1_74]; omega) hh2
    have t3_75 : t3.regs 75 = qr top (kk + 2) := by
      rw [f3 75 (by norm_num) (by norm_num) (by norm_num),
        f2 75 (by norm_num) (by norm_num) (by norm_num), v1]
    obtain ⟨t4, x4, u4, f4, m4, p4, o4, co4, hh4, c4⟩ := uLoop_spec inp ω 75 78 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m B' bN sb t3
      (by rw [f3 10 (by norm_num) (by norm_num) (by norm_num),
        f2 10 (by norm_num) (by norm_num) (by norm_num), t1_10]) (by omega)
      (fun i hi => by rw [m3', m2, t1mem]; exact hb i hi) hbB'
      (fun i hi => by rw [m3', m2, t1mem]; exact hsb i hi) hsbB' (by rw [t3_75]; omega) hh3
    obtain ⟨t5, x5, u5, f5, m5, p5, o5, co5, hh5, c5⟩ := sLoop_spec inp ω 75 79 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m B' sb t4
      (by rw [f4 10 (by norm_num) (by norm_num) (by norm_num),
        f3 10 (by norm_num) (by norm_num) (by norm_num),
        f2 10 (by norm_num) (by norm_num) (by norm_num), t1_10]) (by omega)
      (fun i hi => by rw [m4, m3', m2, t1mem]; exact hsb i hi) hsbB'
      (by rw [f4 75 (by norm_num) (by norm_num) (by norm_num), t3_75]; omega) hh4
    -- values at t5
    have fr25 : ∀ x < 1000, x ≠ 20 → x ≠ 76 → x ≠ 77 → x ≠ 78 → x ≠ 79 →
        t5.regs x = t1.regs x := fun x hx a b c d e => by
      rw [f5 x hx a e, f4 x hx a d, f3 x hx a c, f2 x hx a b]
    have w75 : t5.regs 75 = qr top (kk + 2) := by
      rw [f5 75 (by norm_num) (by norm_num) (by norm_num),
        f4 75 (by norm_num) (by norm_num) (by norm_num), t3_75]
    have w76 : t5.regs 76 = uQ m bN sb (qr top (kk + 1)) := by
      rw [f5 76 (by norm_num) (by norm_num) (by norm_num),
        f4 76 (by norm_num) (by norm_num) (by norm_num),
        f3 76 (by norm_num) (by norm_num) (by norm_num), u2, t1_74]; rfl
    have w77 : t5.regs 77 = qS m sb (qr top (kk + 1)) := by
      rw [f5 77 (by norm_num) (by norm_num) (by norm_num),
        f4 77 (by norm_num) (by norm_num) (by norm_num), u3,
        f2 74 (by norm_num) (by norm_num) (by norm_num), t1_74]
    have w78 : t5.regs 78 = uQ m bN sb (qr top (kk + 2)) := by
      rw [f5 78 (by norm_num) (by norm_num) (by norm_num), u4, t3_75]; rfl
    have w79 : t5.regs 79 = qS m sb (qr top (kk + 2)) := by
      rw [u5, f4 75 (by norm_num) (by norm_num) (by norm_num), t3_75]
    have w15 : t5.regs 15 = lam := by
      rw [fr25 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), f1 15 (by norm_num) (by norm_num), keep 15 (by norm_num) (by norm_num), h15]
    have w11 : t5.regs 11 = j := by
      rw [fr25 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), f1 11 (by norm_num) (by norm_num), keep 11 (by norm_num) (by norm_num), hj]
    have w80 : t5.regs 80 = Bpart m j bN sb P top lam kk := by
      rw [fr25 80 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), f1 80 (by norm_num) (by norm_num), j2]
    have t5mem : t5.mem = s.mem := by rw [m5, m4, m3', m2, t1mem]
    -- step 6
    obtain ⟨levP, lszP⟩ := ld_addr t5 8 1 11 j (P j) W w11 (by norm_num) (by omega)
      (by rw [t5mem]; exact hPj) (by omega)
    have hU1 := uQ_size m B bN sb (qr top (kk + 1)) hmB hbB hsbB
    have hU2 := uQ_size m B bN sb (qr top (kk + 2)) hmB hbB hsbB
    have hS1 := qS_size m sb B hsbB (qr top (kk + 1))
    have hS2 := qS_size m sb B hsbB (qr top (kk + 2))
    have hmb : m * B ≤ (B + 1) ^ 2 := by
      calc m * B ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (B + 1) ^ 2 := (sq _).symm
    have hv1 := ratSize_div_le (uQ m bN sb (qr top (kk + 1))) (qS m sb (qr top (kk + 1)))
    have hv2 := ratSize_div_le (uQ m bN sb (qr top (kk + 2))) (qS m sb (qr top (kk + 2)))
    have hd := ratSize_sub_le (uQ m bN sb (qr top (kk + 2)) / qS m sb (qr top (kk + 2)))
      (uQ m bN sb (qr top (kk + 1)) / qS m sb (qr top (kk + 1)))
    have hql := ratSize_mul_le (qr top (kk + 2)) lam
    have hpq := ratSize_sub_le (P j) (qr top (kk + 2) * lam)
    have hBk := sBp kk (by omega)
    have weE : pbE.wf TB := by simp (maxDischargeDepth := 8) [pbE, addrE, Ex.wf, hTB]
    have weF : pbF.wf TB := by simp (maxDischargeDepth := 8) [pbF, Ex.wf, hTB]
    have evE : pbE.ev t5 = P j - qr top (kk + 2) * lam := by
      rw [pbE, ev_sub, levP, ev_mul, ev_r, ev_r, w75, w15]
    obtain ⟨t6, x6, v6, f6, m6, p6, o6, co6, hh6, c6⟩ := ifSetGt_spec inp ω pbE pbF 80 weE weF
      (by norm_num) t5 hh5 W
      (by rw [pbE, SzLe_sub, SzLe_mul]
          exact ⟨lszP, ⟨by rw [SzLe_r, w75]; omega, by rw [SzLe_r, w15]; omega,
            by rw [ev_r, w75]; omega, by rw [ev_r, w15]; omega⟩, by rw [levP]; omega,
            by rw [ev_mul, ev_r, ev_r, w75, w15]; omega⟩)
      (by rw [evE]; omega)
      (by rw [pbF, SzLe_add, SzLe_mul, SzLe_sub, SzLe_div, SzLe_div, SzLe_mul]
          simp only [SzLe_r, ev_r, ev_div, ev_sub, ev_mul, w75, w76, w77, w78, w79, w15, w80]
          refine ⟨by omega, ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
          have := ratSize_mul_le (uQ m bN sb (qr top (kk + 2)) / qS m sb (qr top (kk + 2)) -
            uQ m bN sb (qr top (kk + 1)) / qS m sb (qr top (kk + 1))) (qr top (kk + 2) * lam)
          omega)
    have weS : (Ex.r 75).wf TB := by simp [Ex.wf, hTB]
    set t7 := setS inp ω 74 (.r 75) t6 with ht7
    have c7 : t7.cost ≤ t6.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 74 (.r 75) t6 weS
      (hTB 74 (by norm_num)) W (by
        simp only [SzLe_r]; rw [f6 75 (by norm_num) (by norm_num), w75]; omega)
    have f7 : ∀ x < 1000, x ≠ 74 → t7.regs x = t6.regs x := fun x hx a => by
      rw [ht7, setS_regs_ne _ _ _ _ _ weS (hTB 74 (by norm_num)) x (hTB x hx) a]
    have m7 : t7.mem = t6.mem ∧ t7.inPos = t6.inPos ∧ t7.out = t6.out ∧ t7.coins = t6.coins := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [ht7, hTB]
    have frall : ∀ x < 1000, x ≠ 20 → (x < 74 ∨ 80 < x) → t7.regs x = t.regs x := by
      intro x hx a b
      rw [f7 x hx (by omega), f6 x hx (by omega),
        fr25 x hx a (by omega) (by omega) (by omega) (by omega), f1 x hx (by omega)]
    refine ⟨t7, .seq (exec_set 75 _ t we1 (hTB 75 (by norm_num))) (.seq x2 (.seq x3 (.seq x4
      (.seq x5 (.seq x6 (exec_set 74 _ t6 weS (hTB 74 (by norm_num)))))))),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [ht7, setS_regs_self _ _ _ _ _ weS (hTB 74 (by norm_num)), ev_r,
        f6 75 (by norm_num) (by norm_num), w75]
    · rw [f7 80 (by norm_num) (by norm_num), v6, evE]
      rw [show Bpart m j bN sb P top lam (kk + 1) = Bpart m j bN sb P top lam kk +
          gB m j bN sb P top lam (kk + 2) from Finset.sum_range_succ _ _]
      unfold gB
      rw [show kk + 2 - 1 = kk + 1 by omega]
      split_ifs with h1 h2 h2
      · rw [pbF, ev_add, ev_mul, ev_sub, ev_div, ev_div, ev_mul, ev_r, ev_r, ev_r, ev_r, ev_r,
          ev_r, ev_r, w80, w76, w77, w78, w79, w75, w15]
        rfl
      · exact absurd (by linarith : qr top (kk + 2) * lam < P j) h2
      · exact absurd (by linarith : 0 < P j - qr top (kk + 2) * lam) h1
      · rw [w80, add_zero]
    · intro x hx a b c
      by_cases h74 : x = 74
      · subst h74; omega
      rw [frall x hx b (by omega), j3 x hx a b c]
    · rw [m7.1, m6, t5mem]
    · rw [m7.2.1, p6, p5, p4, p3, p2, m1.2.1, j5]
    · rw [m7.2.2.1, o6, o5, o4, o3, o2, m1.2.2.1, j6]
    · rw [m7.2.2.2, co6, co5, co4, co3, co2, m1.2.2.2.1, j7]
    · rw [frall 82 (by norm_num) (by norm_num) (by norm_num), h82]
    · rw [frall 73 (by norm_num) (by norm_num) (by norm_num), h73]
    · have n : pbE.nodes + pbF.nodes = 33 := by simp [pbE, pbF, addrE, Ex.nodes]
      rw [n] at c6
      omega
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 82 73 (by norm_num) (by norm_num) (by norm_num) (K - 1) bodyB J
      Bd hst hbody s3 hJ0 (by rw [m3.2.2.2.2, hh]) v73
  have hh' : s'.halted = false := by rw [ex.halted, m3.2.2.2.2, hh]
  refine ⟨s', .seq (exec_set 80 _ s w0 (hTB 80 (by norm_num))) (.seq (exec_set 74 _ s1 w13
    (hTB 74 (by norm_num))) (.seq (exec_set 73 _ s2 w14 (hTB 73 (by norm_num))) ex)), j2,
    fun x hx a b c => j3 x hx b a c, j4, j5, j6, j7, hh', ?_⟩
  have := partB_cost_aux B (K - 1) (by omega)
  rw [← hW, ← hB', ← hBd] at this
  omega

theorem Asum_size (m j B : ℕ) (bN sb P past : ℕ → ℚ) (thr S : ℚ) (hmB : m ≤ B) (hjB : j ≤ B)
    (hSB : ratSize S ≤ B) (hbB : ∀ i < m, ratSize (bN i) ≤ B)
    (hsbB : ∀ i < m, ratSize (sb i) ≤ B) (hPB : ∀ l < j, ratSize (P l) ≤ B) :
    ratSize (Asum j bN sb P past thr S m) ≤ 10 * (B + 1) ^ 3 + 3 := by
  have hX1 : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have sT : ∀ i < m, ratSize ((loadQ P past j i / bN i) * (if thr ≤ sb i then sb i / S else 0))
      ≤ 5 * (B + 1) ^ 2 := by
    intro i hi
    have h1 := ratSize_mul_le (loadQ P past j i / bN i) (if thr ≤ sb i then sb i / S else 0)
    have h2 := ratSize_div_le (loadQ P past j i) (bN i)
    have h3 := (ratSize_ite_le (thr ≤ sb i) (sb i / S)).trans (ratSize_div_le (sb i) S)
    have := loadQ_size P past j B i hjB hPB
    have := hbB i hi; have := hsbB i hi
    omega
  have := psum_size _ m (5 * (B + 1) ^ 2) sT
  have : m * (5 * (B + 1) ^ 2) ≤ 5 * (B + 1) ^ 3 := by
    calc m * (5 * (B + 1) ^ 2) ≤ (B + 1) * (5 * (B + 1) ^ 2) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 5 * (B + 1) ^ 3 := by ring
  unfold Asum; omega

theorem Bpart_size (m j K B : ℕ) (bN sb P : ℕ → ℚ) (top lam : ℚ) (hKB : K ≤ B) (hmB : m ≤ B)
    (hbB : ∀ i < m, ratSize (bN i) ≤ B) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (htB : ratSize top ≤ B) (hlB : ratSize lam ≤ B) :
    ratSize (Bpart m j bN sb P top lam (K - 1)) ≤ 120 * (B + 1) ^ 3 + 3 := by
  have := psum_size (fun x => gB m j bN sb P top lam (x + 2)) (K - 1) (60 * (B + 1) ^ 2)
    (fun x hx => gB_size m j B bN sb P top lam (x + 2) (by omega) (by omega) hmB hbB hsbB
      htB hlB)
  have : (K - 1) * (60 * (B + 1) ^ 2) ≤ 60 * (B + 1) ^ 3 := by
    calc (K - 1) * (60 * (B + 1) ^ 2) ≤ (B + 1) * (60 * (B + 1) ^ 2) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 60 * (B + 1) ^ 3 := by ring
  unfold Bpart; omega

theorem feeQ_eq (m j K : ℕ) (bN sb P past : ℕ → ℚ) (top lam thr S : ℚ) :
    feeQ m j K bN sb P past top lam thr S =
      (0 - Asum j bN sb P past thr S m) + Bpart m j bN sb P top lam (K - 1) := by
  rw [feeQ, sum_Icc_two, zero_sub]; rfl

theorem feeQ_size (m j K B : ℕ) (bN sb P past : ℕ → ℚ) (top lam thr S : ℚ) (hmB : m ≤ B)
    (hjB : j ≤ B) (hKB : K ≤ B) (htB : ratSize top ≤ B) (hlB : ratSize lam ≤ B)
    (hSB : ratSize S ≤ B) (hbB : ∀ i < m, ratSize (bN i) ≤ B)
    (hsbB : ∀ i < m, ratSize (sb i) ≤ B) (hPB : ∀ l < j, ratSize (P l) ≤ B) :
    ratSize (feeQ m j K bN sb P past top lam thr S) ≤ 300 * (B + 1) ^ 3 := by
  rw [feeQ_eq, zero_sub]
  have h1 := Asum_size m j B bN sb P past thr S hmB hjB hSB hbB hsbB hPB
  have h2 := Bpart_size m j K B bN sb P top lam hKB hmB hbB hsbB htB hlB
  have h3 := ratSize_add_le (-Asum j bN sb P past thr S m) (Bpart m j bN sb P top lam (K - 1))
  rw [ratSize_neg] at h3
  have : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

/-- The fee routine: `r81 := Asum` (part A), `r80 := Bpart` (part B), `r70 := (0 - r81) + r80`. -/
def feeCore : St := .seq partA (.seq partB (sSet 70 (.add (.sub (.c 0) (.r 81)) (.r 80))))

theorem feeCore_spec (inp : List Bool) (ω : ℕ → Bool) (m j K B : ℕ) (bN sb P past : ℕ → ℚ)
    (top lam thr S : ℚ) (s : State) (hm : s.regs 10 = m) (hmB : m ≤ B) (hj : s.regs 11 = j)
    (hjB : j ≤ B) (h13 : s.regs 13 = top) (htB : ratSize top ≤ B) (h14 : s.regs 14 = K)
    (hK1 : 1 ≤ K) (hKB : K ≤ B) (h15 : s.regs 15 = lam) (hlB : ratSize lam ≤ B)
    (h17 : s.regs 17 = thr) (hthB : ratSize thr ≤ B) (h18 : s.regs 18 = S)
    (hSB : ratSize S ≤ B)
    (hb : ∀ i < m, s.mem ((8 * i : ℕ) : ℤ) = bN i) (hbB : ∀ i < m, ratSize (bN i) ≤ B)
    (hsb : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) (hsbB : ∀ i < m, ratSize (sb i) ≤ B)
    (hP : ∀ l ≤ j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l ≤ j, ratSize (P l) ≤ B)
    (hpa : ∀ l < j, s.mem ((8 * l + 2 : ℕ) : ℤ) = past l)
    (hpaB : ∀ l < j, ratSize (past l) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω feeCore s s' ∧ s'.regs 70 = feeQ m j K bN sb P past top lam thr S ∧
      ratSize (feeQ m j K bN sb P past top lam thr S) ≤ 300 * (B + 1) ^ 3 ∧
      (∀ r < 1000, r ≠ 20 → (r < 70 ∨ 82 < r) → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.halted = false ∧ s'.cost ≤ s.cost + 110000 * (B + 2) ^ 4 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hPB' : ∀ l < j, ratSize (P l) ≤ B := fun l hl => hPB l hl.le
  obtain ⟨sA, xA, vA, fA, mA, pA, oA, cA, hhA, cstA⟩ := partA_spec inp ω m j B bN sb P past thr
    S s hm hmB hj hjB h17 hthB h18 hSB hb hbB hsb hsbB (fun l hl => hP l hl.le) hPB' hpa hpaB hh
  have kA : ∀ x < 70, x ≠ 20 → sA.regs x = s.regs x := fun x hx a =>
    fA x (by omega) a (by omega) (by omega) (by omega)
  obtain ⟨sB, xB, vB, fB, mB, pB, oB, cB, hhB, cstB⟩ := partB_spec inp ω m j K B bN sb P top lam
    sA (by rw [kA 10 (by norm_num) (by norm_num), hm]) hmB
    (by rw [kA 11 (by norm_num) (by norm_num), hj]) hjB
    (by rw [kA 13 (by norm_num) (by norm_num), h13]) htB
    (by rw [kA 14 (by norm_num) (by norm_num), h14]) hK1 hKB
    (by rw [kA 15 (by norm_num) (by norm_num), h15]) hlB
    (fun i hi => by rw [mA]; exact hb i hi) hbB (fun i hi => by rw [mA]; exact hsb i hi) hsbB
    (by rw [mA]; exact hP j le_rfl) (hPB j le_rfl) hhA
  have v81 : sB.regs 81 = Asum j bN sb P past thr S m := by
    rw [fB 81 (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)), vA]
  have hAs := Asum_size m j B bN sb P past thr S hmB hjB hSB hbB hsbB hPB'
  have hBs := Bpart_size m j K B bN sb P top lam hKB hmB hbB hsbB htB hlB
  have hneg := ratSize_sub_le 0 (Asum j bN sb P past thr S m)
  rw [ratSize_zero'] at hneg
  have hsum := ratSize_add_le (0 - Asum j bN sb P past thr S m) (Bpart m j bN sb P top lam (K - 1))
  have hO3 : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  set W := 310 * (B + 1) ^ 3 with hW
  have we : (Ex.add (.sub (.c 0) (.r 81)) (.r 80)).wf TB := by
    simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  set s' := setS inp ω 70 (.add (.sub (.c 0) (.r 81)) (.r 80)) sB with hs'
  have c' : s'.cost ≤ sB.cost + 7 * (2 * W + 6) := by
    have := setS_cost_le inp ω 70 _ sB we (hTB 70 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_sub, SzLe_r, SzLe_c, ev_sub, ev_r, ev_c, v81, vB,
            ratSize_zero']
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega)
    have hn : (Ex.add (.sub (.c 0) (.r 81)) (.r 80)).nodes = 7 := by simp [Ex.nodes]
    rw [hn] at this; exact this
  have f' : ∀ x < 1000, x ≠ 70 → s'.regs x = sB.regs x := fun x hx a => by
    rw [hs', setS_regs_ne _ _ _ _ _ we (hTB 70 (by norm_num)) x (hTB x hx) a]
  have m' : s'.mem = sB.mem ∧ s'.inPos = sB.inPos ∧ s'.out = sB.out ∧ s'.coins = sB.coins ∧
      s'.halted = sB.halted := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs', hTB]
  refine ⟨s', .seq xA (.seq xB (exec_set 70 _ sB we (hTB 70 (by norm_num)))), ?_,
    feeQ_size m j K B bN sb P past top lam thr S hmB hjB hKB htB hlB hSB hbB hsbB hPB', ?_,
    by rw [m'.1, mB, mA], by rw [m'.2.1, pB, pA], by rw [m'.2.2.1, oB, oA],
    by rw [m'.2.2.2.1, cB, cA], by rw [m'.2.2.2.2, hhB], ?_⟩
  · rw [hs', setS_regs_self _ _ _ _ _ we (hTB 70 (by norm_num)), ev_add, ev_sub, ev_c, ev_r,
      ev_r, v81, vB, feeQ_eq]
  · intro x hx a b
    rw [f' x hx (by omega), fB x hx a (by omega) (by omega),
      fA x hx a (by omega) (by omega) (by omega)]
  · have Y1 : (B + 1) ^ 3 ≤ (B + 2) ^ 4 := by
      calc (B + 1) ^ 3 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ ≤ (B + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have Y2 : (B + 1) ^ 4 ≤ (B + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have Y3 : 1 ≤ (B + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega

end RamKit

end

-- ===== Solutions.Work.RamDiverge =====
section
/-!
# Divergence of a while loop

If every reachable iteration of a while loop takes the body branch, the compiled program never
halts.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- One iteration of a while loop, at machine level: from the loop head back to the loop head,
in at least one step. -/
theorem wh_iter {inp : List Bool} {ω : ℕ → Bool} {c : List Instr} {r : ℕ} {s : St}
    (P : Program) (base : ℕ) (hP : At P base ((St.wh c r s).comp base))
    (hc : ∀ i ∈ c, Plain i) (a b : State) (ha : a.halted = false)
    (hr : 0 < (runP inp ω c a).regs r) (hs : Exec inp ω s (jc r (runP inp ω c a)) b) :
    ∃ n, 1 ≤ n ∧ (step P inp ω)^[n] { a with pc := base } = { jmp b with pc := base } := by
  simp only [St.comp] at hP
  have hPc : At P base c := hP.left.left.left
  have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + s.len + 2)] :=
    hP.left.left.right
  have hPs : At P (base + c.length + 1) (s.comp (base + c.length + 1)) :=
    hP.left.right.base_eq (by simp; omega)
  have hPk : At P (base + c.length + 1 + s.len) [.const JR 0, .jle JR base] :=
    hP.right.base_eq (by simp [St.comp_length]; omega)
  have e1 := runP_iter P inp ω c base hPc hc a ha
  set a1 := runP inp ω c a with ha1
  have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
  have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + s.len + 2)) := by
    simpa using hPj 0 (by simp)
  have e2 : step P inp ω { a1 with pc := base + c.length } =
      { jc r a1 with pc := base + c.length + 1 } := by
    rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
    simp [jc, not_le.mpr hr]
  obtain ⟨n3, h3⟩ := sim hs P (base + c.length + 1) hPs (by simp [jc]; exact ha1h)
  have hbh : b.halted = false := by rw [hs.halted]; simp [jc]; exact ha1h
  have e4 := jump_iter P inp ω (base + c.length + 1 + s.len) base hPk b hbh
  refine ⟨2 + n3 + 1 + c.length, by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, e1,
    Function.iterate_one, e2, h3]
  exact e4

/-- A loop whose every iteration (indexed by `t`, invariant `Q t`) takes the body branch runs
forever: for every `t` the loop head is revisited after at least `t` steps. -/
theorem wh_forever {inp : List Bool} {ω : ℕ → Bool} {c : List Instr} {r : ℕ} {s : St}
    (P : Program) (base : ℕ) (hP : At P base ((St.wh c r s).comp base))
    (hc : ∀ i ∈ c, Plain i) (Q : ℕ → State → Prop)
    (hstep : ∀ t a, Q t a → a.halted = false ∧ 0 < (runP inp ω c a).regs r ∧
      ∃ b, Exec inp ω s (jc r (runP inp ω c a)) b ∧ Q (t + 1) (jmp b))
    (a0 : State) (h0 : Q 0 a0) :
    ∀ t, ∃ a n, Q t a ∧ t ≤ n ∧ (step P inp ω)^[n] { a0 with pc := base } = { a with pc := base } := by
  intro t
  induction t with
  | zero => exact ⟨a0, 0, h0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨a, n, hQ, hn, he⟩ := ih
    obtain ⟨hah, hr, b, hb, hQ'⟩ := hstep t a hQ
    obtain ⟨m, hm, hm'⟩ := wh_iter P base hP hc a b hah hr hb
    refine ⟨jmp b, m + n, hQ', by omega, ?_⟩
    rw [Function.iterate_add_apply, he, hm']

/-- A run that revisits non-halted states at arbitrarily late times never halts. -/
theorem not_halts_of {P : Program} {inp : List Bool} {ω : ℕ → Bool}
    (h : ∀ k, ∃ n, k ≤ n ∧ (run P inp ω n).halted = false) : ¬ Halts P inp ω := by
  rintro ⟨k, hk⟩
  have hfix : ∀ t, run P inp ω (k + t) = run P inp ω k := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc]
      unfold run at ih hk ⊢
      rw [Function.iterate_succ_apply', ih]
      simp [step, hk]
  obtain ⟨n, hn, hn'⟩ := h k
  have := hfix (n - k)
  rw [show k + (n - k) = n by omega] at this
  rw [this, hk] at hn'
  exact Bool.noConfusion hn'

/-- Divergence of `prog (pre; while; post)` when the loop never exits. -/
theorem prog_diverge {inp : List Bool} {ω : ℕ → Bool} {c : List Instr} {r : ℕ}
    {s pre post : St} (hc : ∀ i ∈ c, Plain i) (a0 : State)
    (hpre : Exec inp ω pre initState a0) (Q : ℕ → State → Prop)
    (hstep : ∀ t a, Q t a → a.halted = false ∧ 0 < (runP inp ω c a).regs r ∧
      ∃ b, Exec inp ω s (jc r (runP inp ω c a)) b ∧ Q (t + 1) (jmp b))
    (h0 : Q 0 a0) :
    ¬ Halts (prog (.seq pre (.seq (.wh c r s) post))) inp ω := by
  set P := prog (.seq pre (.seq (.wh c r s) post))
  have hAt : At P 0 ((St.seq pre (.seq (.wh c r s) post)).comp 0) := by
    intro k hk
    simp only [P, prog, zero_add]
    rw [List.getElem?_append_left hk]
  simp only [St.comp] at hAt
  have hApre : At P 0 (pre.comp 0) := hAt.left
  have hAw : At P pre.len ((St.wh c r s).comp pre.len) := by
    have := hAt.right
    rw [St.comp_length, zero_add] at this
    exact this.left
  obtain ⟨n0, hn0⟩ := sim hpre P 0 hApre rfl
  have hfor := wh_forever P pre.len hAw hc Q hstep a0 h0
  apply not_halts_of
  intro k
  obtain ⟨a, n, hQ, hn, he⟩ := hfor k
  refine ⟨n + n0, by omega, ?_⟩
  unfold run
  rw [Function.iterate_add_apply, show initState = { initState with pc := 0 } from rfl, hn0,
    zero_add, he]
  exact (hstep k a hQ).1

end RamKit

end

-- ===== Solutions.Work.RamSamp =====
section
/-!
# The rejection sampler on the RAM

Registers: `31 = N` (accept below `N`), `32 = D` (bits per try), `33` accept flag, `34` value,
`35` power of two, `36` counter, `37` coin bit.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Value of `k` coins read from position `c` (least significant first). -/
def bsum (ω : ℕ → Bool) (c k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (if ω (c + j) then 2 ^ j else 0)

theorem bsum_succ (ω : ℕ → Bool) (c k : ℕ) :
    bsum ω c (k + 1) = bsum ω c k + (if ω (c + k) then 2 ^ k else 0) := by
  simp [bsum, Finset.sum_range_succ]

theorem bsum_lt (ω : ℕ → Bool) (c k : ℕ) : bsum ω c k < 2 ^ k := by
  induction k with
  | zero => simp [bsum]
  | succ k ih =>
    rw [bsum_succ, pow_succ]
    split_ifs <;> omega

theorem ratSize_le_pow (n D : ℕ) (h : n ≤ 2 ^ D) : ratSize (n : ℚ) ≤ D + 3 := by
  rw [ratSize_nat]
  have := Nat.size_le_size h
  rw [Nat.size_pow] at this
  omega

def bitBody : St :=
  .seq (sCoin 37) (.seq (sSet 34 (.add (.r 34) (.mul (.r 37) (.r 35))))
    (.seq (sSet 35 (.add (.r 35) (.r 35))) (sSet 36 (.sub (.r 36) (.c 1)))))

def bitLoop : St := sWhile (.r 36) bitBody

/-- Frame: registers below `1000` other than `34..37` unchanged, and the non-register parts. -/
def SFr (s t : State) : Prop :=
  (∀ x < 1000, x ≠ 34 → x ≠ 35 → x ≠ 36 → x ≠ 37 → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.inPos = s.inPos ∧ t.out = s.out ∧ t.halted = false

theorem bitLoop_spec (inp : List Bool) (ω : ℕ → Bool) (D : ℕ) (s : State)
    (h36 : s.regs 36 = (D : ℚ)) (h34 : s.regs 34 = 0) (h35 : s.regs 35 = 1)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω bitLoop s s' ∧ s'.regs 34 = (bsum ω s.coins D : ℚ) ∧
      s'.coins = s.coins + D ∧ SFr s s' ∧ s'.cost ≤ s.cost + (D + 1) * (40 * (D + 6)) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set c := s.coins with hc
  set W := D + 3 with hW
  set Bd := 40 * (D + 6) with hBd
  let I : ℕ → State → Prop := fun k t => k ≤ D ∧ t.regs 36 = ((D - k : ℕ) : ℚ) ∧
    t.regs 34 = (bsum ω c k : ℚ) ∧ t.regs 35 = ((2 ^ k : ℕ) : ℚ) ∧ t.coins = c + k ∧ SFr s t
  have hI0 : I 0 s := ⟨Nat.zero_le _, by simp [h36], by simp [h34, bsum], by simp [h35], rfl,
    fun _ _ _ _ _ _ => rfl, rfl, rfl, rfl, hh⟩
  have w36 : (Ex.r 36).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have hcond : ∀ k t, I k t → (condS inp ω (.r 36) t).cost ≤ t.cost + Bd := by
    intro k t ⟨hk, h36, _⟩
    have hs : ratSize (t.regs 36) ≤ W := by
      rw [h36]; exact ratSize_le_pow _ _ (by have := Nat.lt_two_pow_self (n := D); omega)
    have := condS_cost_le inp ω (.r 36) t w36 W (by simpa using hs) (by simpa using hs)
    simp only [Ex.nodes] at this
    omega
  have hstep : ∀ k t, I k t → t.halted = false → 0 < (Ex.r 36).ev t → k < D ∧
      ∃ t', Exec inp ω bitBody (condS inp ω (.r 36) t) t' ∧ I (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hk, v36, v34, v35, hco, hfr⟩ hth hgt
    have hkD : k < D := by
      simp only [ev_r, v36] at hgt
      by_contra hc'; push Not at hc'
      rw [show D - k = 0 by omega] at hgt; simp at hgt
    refine ⟨hkD, ?_⟩
    set t0 := condS inp ω (.r 36) t with ht0
    set t1 := eff inp ω (.coin 37) t0 with ht1
    set t2 := setS inp ω 34 (.add (.r 34) (.mul (.r 37) (.r 35))) t1 with ht2
    set t3 := setS inp ω 35 (.add (.r 35) (.r 35)) t2 with ht3
    set t4 := setS inp ω 36 (.sub (.r 36) (.c 1)) t3 with ht4
    have wa : (Ex.add (.r 34) (.mul (.r 37) (.r 35))).wf TB := by
      simp (maxDischargeDepth := 8) [hTB]
    have wb : (Ex.add (.r 35) (.r 35)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
    have wc : (Ex.sub (.r 36) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
    have hex : Exec inp ω bitBody t0 t4 :=
      Exec.seq (exec_coin 37 t0) (Exec.seq (exec_set 34 _ t1 wa (hTB 34 (by norm_num)))
        (Exec.seq (exec_set 35 _ t2 wb (hTB 35 (by norm_num)))
          (exec_set 36 _ t3 wc (hTB 36 (by norm_num)))))
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => by
      rw [ht0, condS_regs _ _ _ _ w36 x hx]
    have co0 : t0.coins = t.coins := by rw [ht0, condS_coins _ _ _ _ w36]
    have e1 : ∀ x < TB, x ≠ 37 → t1.regs x = t.regs x := fun x hx hx37 => by
      rw [ht1, coin_regs, if_neg hx37, e0 x hx]
    have v37 : t1.regs 37 = bitVal (ω (c + k)) := by
      rw [ht1, coin_regs, if_pos rfl, co0, hco]
    have hbv : bitVal (ω (c + k)) * ((2 ^ k : ℕ) : ℚ) = ((if ω (c + k) then 2 ^ k else 0 : ℕ) : ℚ) := by
      cases ω (c + k) <;> simp [bitVal]
    have v34' : t2.regs 34 = (bsum ω c (k + 1) : ℚ) := by
      rw [ht2, setS_regs_self _ _ _ _ _ wa (hTB 34 (by norm_num))]
      simp only [ev_add, ev_mul, ev_r]
      rw [e1 34 (hTB 34 (by norm_num)) (by norm_num), e1 35 (hTB 35 (by norm_num)) (by norm_num),
        v37, v34, v35, hbv, bsum_succ]
      push_cast; ring
    have e2 : ∀ x < TB, x ≠ 34 → t2.regs x = t1.regs x := fun x hx hx34 => by
      rw [ht2, setS_regs_ne _ _ _ _ _ wa (hTB 34 (by norm_num)) x hx hx34]
    have v35' : t3.regs 35 = ((2 ^ (k + 1) : ℕ) : ℚ) := by
      rw [ht3, setS_regs_self _ _ _ _ _ wb (hTB 35 (by norm_num))]
      simp only [ev_add, ev_r]
      rw [e2 35 (hTB 35 (by norm_num)) (by norm_num), e1 35 (hTB 35 (by norm_num)) (by norm_num),
        v35]
      push_cast; ring
    have e3 : ∀ x < TB, x ≠ 35 → t3.regs x = t2.regs x := fun x hx hx35 => by
      rw [ht3, setS_regs_ne _ _ _ _ _ wb (hTB 35 (by norm_num)) x hx hx35]
    have v36' : t4.regs 36 = ((D - (k + 1) : ℕ) : ℚ) := by
      rw [ht4, setS_regs_self _ _ _ _ _ wc (hTB 36 (by norm_num))]
      simp only [ev_sub, ev_r, ev_c]
      rw [e3 36 (hTB 36 (by norm_num)) (by norm_num), e2 36 (hTB 36 (by norm_num)) (by norm_num),
        e1 36 (hTB 36 (by norm_num)) (by norm_num), v36]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have e4 : ∀ x < TB, x ≠ 36 → t4.regs x = t3.regs x := fun x hx hx36 => by
      rw [ht4, setS_regs_ne _ _ _ _ _ wc (hTB 36 (by norm_num)) x hx hx36]
    have misc : t4.mem = t.mem ∧ t4.inPos = t.inPos ∧ t4.out = t.out ∧ t4.coins = t.coins + 1 ∧
        t4.halted = t.halted := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hTB, wa, wb, wc, w36]
    -- costs
    have hk1 : 2 ^ (k + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hkD
    have sz36 : ratSize (t.regs 36) ≤ W := by
      rw [v36]; exact ratSize_le_pow _ _ (by have := Nat.lt_two_pow_self (n := D); omega)
    have c0 : t0.cost ≤ t.cost + 1 * (2 * W + 6) + W + 1 :=
      condS_cost_le inp ω (.r 36) t w36 W (by simpa using sz36) (by simpa using sz36)
    have c1 : t1.cost = t0.cost + 1 := by rw [ht1, coin_cost]
    have r34 : ratSize (t1.regs 34) ≤ W := by
      rw [e1 34 (hTB 34 (by norm_num)) (by norm_num), v34]
      have hb := bsum_lt ω c k
      have hkk : 2 ^ k ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hkD.le
      exact ratSize_le_pow _ _ (by omega)
    have r35 : ratSize (t1.regs 35) ≤ W := by
      rw [e1 35 (hTB 35 (by norm_num)) (by norm_num), v35]
      exact ratSize_le_pow _ _ (Nat.pow_le_pow_right (by norm_num) hkD.le)
    have r37 : ratSize (t1.regs 37) ≤ W := by
      rw [v37]; cases ω (c + k) <;> simp [bitVal, ratSize_zero', ratSize_one'] <;> omega
    have rprod : ratSize (t1.regs 37 * t1.regs 35) ≤ W := by
      rw [v37, e1 35 (hTB 35 (by norm_num)) (by norm_num), v35, hbv]
      have hkk : 2 ^ k ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hkD.le
      apply ratSize_le_pow
      split_ifs
      · exact hkk
      · exact Nat.zero_le _
    have c2 : t2.cost ≤ t1.cost + 7 * (2 * W + 6) := by
      have := setS_cost_le inp ω 34 _ t1 wa (hTB 34 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_mul, SzLe_r, ev_r, ev_mul]; exact ⟨r34, ⟨r37, r35, r37, r35⟩, r34, rprod⟩)
      simpa [Ex.nodes] using this
    have r35b : ratSize (t2.regs 35) ≤ W := by
      rw [e2 35 (hTB 35 (by norm_num)) (by norm_num)]; exact r35
    have rsum : ratSize (t2.regs 35 + t2.regs 35) ≤ W := by
      rw [e2 35 (hTB 35 (by norm_num)) (by norm_num), e1 35 (hTB 35 (by norm_num)) (by norm_num), v35]
      have : ((2 ^ k : ℕ) : ℚ) + ((2 ^ k : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) := by push_cast; ring
      rw [this]; exact ratSize_le_pow _ _ hk1
    have c3 : t3.cost ≤ t2.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 35 _ t2 wb (hTB 35 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_r, ev_r]; exact ⟨r35b, r35b, r35b, r35b⟩)
      simpa [Ex.nodes] using this
    have r36c : ratSize (t3.regs 36) ≤ W := by
      rw [e3 36 (hTB 36 (by norm_num)) (by norm_num), e2 36 (hTB 36 (by norm_num)) (by norm_num),
        e1 36 (hTB 36 (by norm_num)) (by norm_num)]; exact sz36
    have rdiff : ratSize (t3.regs 36 - 1) ≤ W := by
      rw [e3 36 (hTB 36 (by norm_num)) (by norm_num), e2 36 (hTB 36 (by norm_num)) (by norm_num),
        e1 36 (hTB 36 (by norm_num)) (by norm_num), v36]
      have : ((D - k : ℕ) : ℚ) - 1 = ((D - (k + 1) : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact ratSize_le_pow _ _ (by have := Nat.lt_two_pow_self (n := D); omega)
    have c4 : t4.cost ≤ t3.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 36 _ t3 wc (hTB 36 (by norm_num)) W
        (by simp only [SzLe_sub, SzLe_r, SzLe_c, ev_r, ev_c]
            exact ⟨r36c, by rw [ratSize_one']; omega, r36c, by rw [ratSize_one']; omega⟩)
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2 t3 t4
    refine ⟨t4, hex, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), v36']
    · rw [jmp_regs _ _ (by norm_num), e4 34 (hTB 34 (by norm_num)) (by norm_num),
        e3 34 (hTB 34 (by norm_num)) (by norm_num), v34']
    · rw [jmp_regs _ _ (by norm_num), e4 35 (hTB 35 (by norm_num)) (by norm_num), v35']
    · rw [jmp_coins, misc.2.2.2.1, hco]; ring
    · obtain ⟨f1, f2, f3, f4, f5⟩ := hfr
      refine ⟨fun x hx h34 h35 h36 h37 => ?_, ?_, ?_, ?_, ?_⟩
      · rw [jmp_regs _ _ hx, e4 x (hTB x hx) h36, e3 x (hTB x hx) h35, e2 x (hTB x hx) h34,
          e1 x (hTB x hx) h37, f1 x hx h34 h35 h36 h37]
      · rw [jmp_mem, misc.1, f2]
      · rw [jmp_inPos, misc.2.1, f3]
      · rw [jmp_out, misc.2.2.1, f4]
      · rw [jmp_halted, misc.2.2.2.2, hth]
    · rw [jmp_cost']; omega
  obtain ⟨k, s0, hkn, hex, ⟨hk, v36, v34, v35, hco, hfr⟩, hle, hcost⟩ :=
    while_cnt I (.r 36) w36 bitBody Bd D hstep hcond s hI0 hh
  have hkD : k = D := by
    simp only [ev_r, v36] at hle
    by_contra hne
    have : 0 < D - k := by omega
    have : (0 : ℚ) < ((D - k : ℕ) : ℚ) := by exact_mod_cast this
    linarith
  subst hkD
  refine ⟨condS inp ω (.r 36) s0, hex, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ w36 34 (hTB 34 (by norm_num)), v34]
  · rw [condS_coins _ _ _ _ w36, hco]
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hfr
    refine ⟨fun x hx h34 h35 h36 h37 => ?_, ?_, ?_, ?_, ?_⟩
    · rw [condS_regs _ _ _ _ w36 x (hTB x hx), f1 x hx h34 h35 h36 h37]
    · rw [condS_mem _ _ _ _ w36, f2]
    · rw [condS_inPos _ _ _ _ w36, f3]
    · rw [condS_out _ _ _ _ w36, f4]
    · rw [condS_halted _ _ _ _ w36, f5]
  · exact hcost

theorem ratSize_natsub_le_pow (a b D : ℕ) (ha : a ≤ 2 ^ D) (hb : b ≤ 2 ^ D) :
    ratSize ((a : ℚ) - (b : ℚ)) ≤ D + 3 := by
  have : (a : ℚ) - (b : ℚ) = (((a : ℤ) - b : ℤ) : ℚ) := by push_cast; ring
  rw [this, ratSize_int]
  have h1 : ((a : ℤ) - b).natAbs ≤ 2 ^ D := by omega
  have := Nat.size_le_size h1
  rw [Nat.size_pow] at this
  omega

theorem aux_try (D W : ℕ) (hW : W = D + 3) : 3 * (2 * W + 6) + (D + 1) * (40 * (D + 6)) +
    (4 * (2 * W + 6) + W + 1) + (2 * W + 6) + 6 ≤ 50 * (D + 6) ^ 2 := by
  subst hW; nlinarith

/-- One try: read `D` coins into `r34`; set the flag `r33` iff the value is below `N`. -/
def tryBody : St :=
  .seq (sSet 34 (.c 0)) (.seq (sSet 35 (.c 1)) (.seq (sSet 36 (.r 32))
    (.seq bitLoop (sIf (.sub (.r 31) (.r 34)) (.code []) (sSet 33 (.c 1))))))

/-- Frame of a try: registers `33..37` clobbered. -/
def TFr (s t : State) : Prop :=
  (∀ x < 1000, x ≠ 33 → x ≠ 34 → x ≠ 35 → x ≠ 36 → x ≠ 37 → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.inPos = s.inPos ∧ t.out = s.out ∧ t.halted = false

theorem tryBody_spec (inp : List Bool) (ω : ℕ → Bool) (N D : ℕ) (hN : N ≤ 2 ^ D) (s : State)
    (h31 : s.regs 31 = (N : ℚ)) (h32 : s.regs 32 = (D : ℚ)) (h33 : s.regs 33 = 0)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω tryBody s s' ∧ s'.regs 34 = (bsum ω s.coins D : ℚ) ∧
      s'.regs 33 = (if bsum ω s.coins D < N then 1 else 0) ∧
      s'.coins = s.coins + D ∧ TFr s s' ∧ s'.cost ≤ s.cost + 50 * (D + 6) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := D + 3 with hW
  have hD2 : D ≤ 2 ^ D := (Nat.lt_two_pow_self).le
  have w0 : (Ex.c 0).wf TB := trivial
  have w1 : (Ex.c 1).wf TB := trivial
  have w32 : (Ex.r 32).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wd : (Ex.sub (.r 31) (.r 34)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set t1 := setS inp ω 34 (.c 0) s with ht1
  set t2 := setS inp ω 35 (.c 1) t1 with ht2
  set t3 := setS inp ω 36 (.r 32) t2 with ht3
  have r34 : ∀ x < TB, x ≠ 34 → x ≠ 35 → x ≠ 36 → t3.regs x = s.regs x := by
    intro x hx a b c
    simp (maxDischargeDepth := 8) [ht3, ht2, ht1, hTB, hx, a, b, c]
  have v36 : t3.regs 36 = (D : ℚ) := by
    simp (maxDischargeDepth := 8) [ht3, ht2, ht1, hTB, h32]
  have v34 : t3.regs 34 = 0 := by simp (maxDischargeDepth := 8) [ht3, ht2, ht1, hTB]
  have v35 : t3.regs 35 = 1 := by simp (maxDischargeDepth := 8) [ht3, ht2, ht1, hTB]
  have m3 : t3.mem = s.mem ∧ t3.inPos = s.inPos ∧ t3.out = s.out ∧ t3.coins = s.coins ∧
      t3.halted = s.halted := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [ht3, ht2, ht1, hTB]
  have c1 : t1.cost ≤ s.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 34 _ s w0
    (hTB 34 (by norm_num)) W (by simp [ratSize_zero']; omega)
  have c2 : t2.cost ≤ t1.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 35 _ t1 w1
    (hTB 35 (by norm_num)) W (by simp [ratSize_one']; omega)
  have c3 : t3.cost ≤ t2.cost + 1 * (2 * W + 6) := by
    apply setS_cost_le inp ω 36 _ t2 w32 (hTB 36 (by norm_num)) W
    have : t2.regs 32 = D := by simp (maxDischargeDepth := 8) [ht2, ht1, hTB, h32]
    simp only [SzLe_r, this]; exact ratSize_le_pow _ _ hD2
  obtain ⟨t4, hx4, v4, co4, ⟨f1, f2, f3, f4, f5⟩, c4⟩ :=
    bitLoop_spec inp ω D t3 v36 v34 v35 (by rw [m3.2.2.2.2, hh])
  rw [m3.2.2.2.1] at v4 co4
  set b := bsum ω s.coins D with hb
  have hbl : b < 2 ^ D := bsum_lt _ _ _
  have v31 : t4.regs 31 = N := by
    rw [f1 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      r34 31 (hTB 31 (by norm_num)) (by norm_num) (by norm_num) (by norm_num), h31]
  have v33 : t4.regs 33 = 0 := by
    rw [f1 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      r34 33 (hTB 33 (by norm_num)) (by norm_num) (by norm_num) (by norm_num), h33]
  set u := condS inp ω (.sub (.r 31) (.r 34)) t4 with hu
  have cu : u.cost ≤ t4.cost + 4 * (2 * W + 6) + W + 1 := by
    have hs1 : ratSize (t4.regs 31) ≤ W := by rw [v31]; exact ratSize_le_pow _ _ hN
    have hs2 : ratSize (t4.regs 34) ≤ W := by rw [v4]; exact ratSize_le_pow _ _ hbl.le
    have hs3 : ratSize (t4.regs 31 - t4.regs 34) ≤ W := by
      rw [v31, v4]; exact ratSize_natsub_le_pow _ _ _ hN hbl.le
    have := condS_cost_le inp ω _ t4 wd W
      (by simp only [SzLe_sub, SzLe_r, ev_r]; exact ⟨hs1, hs2, hs1, hs2⟩)
      (by simpa using hs3)
    simpa [Ex.nodes] using this
  have ur : ∀ x < TB, u.regs x = t4.regs x := fun x hx => condS_regs _ _ _ _ wd x hx
  have um : u.mem = t4.mem ∧ u.inPos = t4.inPos ∧ u.out = t4.out ∧ u.coins = t4.coins ∧
      u.halted = t4.halted := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hu, wd]
  have hcostpre : t4.cost ≤ s.cost + 3 * (2 * W + 6) + (D + 1) * (40 * (D + 6)) := by omega
  have hfinal : ∀ z : State, z.cost ≤ u.cost + (2 * W + 6) + 6 →
      z.cost ≤ s.cost + 50 * (D + 6) ^ 2 := by
    intro z hz
    have := aux_try D W hW
    omega
  have frame_t4 : ∀ x < 1000, x ≠ 33 → x ≠ 34 → x ≠ 35 → x ≠ 36 → x ≠ 37 →
      t4.regs x = s.regs x := by
    intro x hx a b' c d e
    rw [f1 x hx b' c d e, r34 x (hTB x hx) b' c d]
  by_cases hacc : b < N
  · -- accept: set the flag
    have hgt : 0 < (Ex.sub (.r 31) (.r 34)).ev t4 := by
      simp only [ev_sub, ev_r, v31, v4]
      have : (b : ℚ) < N := by exact_mod_cast hacc
      linarith
    set z := setS inp ω 33 (.c 1) u with hz
    have hex : Exec inp ω tryBody s (jmp z) :=
      Exec.seq (exec_set 34 _ s w0 (hTB 34 (by norm_num))) (Exec.seq (exec_set 35 _ t1 w1
        (hTB 35 (by norm_num))) (Exec.seq (exec_set 36 _ t2 w32 (hTB 36 (by norm_num)))
          (Exec.seq hx4 (exec_if_gt _ wd _ _ t4 z hgt (exec_set 33 _ u w1 (hTB 33 (by norm_num)))))))
    have cz : z.cost ≤ u.cost + 1 * (2 * W + 6) := setS_cost_le inp ω 33 _ u w1
      (hTB 33 (by norm_num)) W (by simp [ratSize_one']; omega)
    refine ⟨jmp z, hex, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), hz, setS_regs_ne _ _ _ _ _ w1 (hTB 33 (by norm_num)) 34
        (hTB 34 (by norm_num)) (by norm_num), ur 34 (hTB 34 (by norm_num)), v4]
    · rw [jmp_regs _ _ (by norm_num), hz, setS_regs_self _ _ _ _ _ w1 (hTB 33 (by norm_num)),
        if_pos hacc, ev_c]
    · rw [jmp_coins, hz, setS_coins _ _ _ _ _ w1 (hTB 33 (by norm_num)), um.2.2.2.1, co4]
    · intro x hx a b' c d e
      rw [jmp_regs _ _ hx, hz, setS_regs_ne _ _ _ _ _ w1 (hTB 33 (by norm_num)) x (hTB x hx) a,
        ur x (hTB x hx), frame_t4 x hx a b' c d e]
    · rw [jmp_mem, hz, setS_mem _ _ _ _ _ w1 (hTB 33 (by norm_num)), um.1, f2, m3.1]
    · rw [jmp_inPos, hz, setS_inPos _ _ _ _ _ w1 (hTB 33 (by norm_num)), um.2.1, f3, m3.2.1]
    · rw [jmp_out, hz, setS_out _ _ _ _ _ w1 (hTB 33 (by norm_num)), um.2.2.1, f4, m3.2.2.1]
    · rw [jmp_halted, hz, setS_halted _ _ _ _ _ w1 (hTB 33 (by norm_num)), um.2.2.2.2, f5]
    · apply hfinal; rw [jmp_cost']; omega
  · have hle : (Ex.sub (.r 31) (.r 34)).ev t4 ≤ 0 := by
      simp only [ev_sub, ev_r, v31, v4]
      have : (N : ℚ) ≤ b := by exact_mod_cast not_lt.mp hacc
      linarith
    have hex : Exec inp ω tryBody s (runP inp ω [] u) :=
      Exec.seq (exec_set 34 _ s w0 (hTB 34 (by norm_num))) (Exec.seq (exec_set 35 _ t1 w1
        (hTB 35 (by norm_num))) (Exec.seq (exec_set 36 _ t2 w32 (hTB 36 (by norm_num)))
          (Exec.seq hx4 (exec_if_le _ wd _ _ t4 _ hle (.code [] u (by simp))))))
    simp only [runP] at hex
    refine ⟨u, hex, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [ur 34 (hTB 34 (by norm_num)), v4]
    · rw [ur 33 (hTB 33 (by norm_num)), v33, if_neg hacc]
    · rw [um.2.2.2.1, co4]
    · intro x hx a b' c d e
      rw [ur x (hTB x hx), frame_t4 x hx a b' c d e]
    · rw [um.1, f2, m3.1]
    · rw [um.2.1, f3, m3.2.1]
    · rw [um.2.2.1, f4, m3.2.2.1]
    · rw [um.2.2.2.2, f5]
    · apply hfinal; omega

/-- The rejection loop: repeat tries until the flag is set. -/
def sampLoop : St := sWhile (.sub (.c 1) (.r 33)) tryBody

theorem flag_cond_cost (inp : List Bool) (ω : ℕ → Bool) (D : ℕ) (t : State)
    (h : t.regs 33 = 0 ∨ t.regs 33 = 1) :
    (condS inp ω (.sub (.c 1) (.r 33)) t).cost ≤ t.cost + 4 * (2 * (D + 3) + 6) + (D + 3) + 1 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have we : (Ex.sub (.c 1) (.r 33)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have h3 : ratSize (t.regs 33) ≤ D + 3 := by
    rcases h with h | h <;> rw [h] <;> simp [ratSize_zero', ratSize_one']
  have h4 : ratSize (1 - t.regs 33) ≤ D + 3 := by
    rcases h with h | h <;> rw [h] <;> norm_num [ratSize_zero', ratSize_one']
  have := condS_cost_le inp ω (.sub (.c 1) (.r 33)) t we (D + 3)
    (by simp only [SzLe_sub, SzLe_r, SzLe_c, ev_c, ev_r]
        exact ⟨by rw [ratSize_one']; omega, h3, by rw [ratSize_one']; omega, h3⟩)
    (by simpa using h4)
  simpa [Ex.nodes] using this

theorem aux_samp (D : ℕ) : 4 * (2 * (D + 3) + 6) + (D + 3) + 1 + 50 * (D + 6) ^ 2 + 6 ≤
    60 * (D + 6) ^ 2 := by nlinarith

/-- The rejection loop when block `τ` (after `τ` rejected blocks) is the first accepted one. -/
theorem sampLoop_acc (inp : List Bool) (ω : ℕ → Bool) (N D : ℕ) (hN : N ≤ 2 ^ D) (s : State)
    (h31 : s.regs 31 = (N : ℚ)) (h32 : s.regs 32 = (D : ℚ)) (h33 : s.regs 33 = 0)
    (hh : s.halted = false) (τ : ℕ) (hrej : ∀ i < τ, N ≤ bsum ω (s.coins + i * D) D)
    (hacc : bsum ω (s.coins + τ * D) D < N) :
    ∃ s', Exec inp ω sampLoop s s' ∧ s'.regs 34 = (bsum ω (s.coins + τ * D) D : ℚ) ∧
      s'.coins = s.coins + (τ + 1) * D ∧ TFr s s' ∧
      s'.cost ≤ s.cost + (τ + 2) * (60 * (D + 6) ^ 2) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have we : (Ex.sub (.c 1) (.r 33)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set c := s.coins with hc
  set Bd := 60 * (D + 6) ^ 2 with hBd
  let I : ℕ → State → Prop := fun k t => k ≤ τ + 1 ∧ t.regs 31 = N ∧ t.regs 32 = D ∧
    t.coins = c + k * D ∧ TFr s t ∧
    ((k ≤ τ ∧ t.regs 33 = 0) ∨ (k = τ + 1 ∧ t.regs 33 = 1 ∧
      t.regs 34 = (bsum ω (c + τ * D) D : ℚ)))
  have hI0 : I 0 s := ⟨by omega, h31, h32, by simp [hc], ⟨fun _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl, hh⟩,
    Or.inl ⟨by omega, h33⟩⟩
  have hfin : ∀ k t, I k t → (condS inp ω (.sub (.c 1) (.r 33)) t).cost ≤ t.cost + Bd := by
    intro k t ⟨_, _, _, _, _, hf⟩
    have := flag_cond_cost inp ω D t (by rcases hf with h | h; exact Or.inl h.2; exact Or.inr h.2.1)
    have := aux_samp D
    omega
  have hstep : ∀ k t, I k t → t.halted = false → 0 < (Ex.sub (.c 1) (.r 33)).ev t → k < τ + 1 ∧
      ∃ t', Exec inp ω tryBody (condS inp ω (.sub (.c 1) (.r 33)) t) t' ∧ I (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hk, v31, v32, hco, ⟨g1, g2, g3, g4, g5⟩, hf⟩ hth hgt
    have hk0 : k ≤ τ ∧ t.regs 33 = 0 := by
      rcases hf with h | ⟨_, h, _⟩
      · exact h
      · simp only [ev_sub, ev_c, ev_r, h] at hgt; norm_num at hgt
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω (.sub (.c 1) (.r 33)) t with ht0
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ we x hx
    have co0 : t0.coins = t.coins := condS_coins _ _ _ _ we
    obtain ⟨t', hx, v34, v33, co', ⟨f1, f2, f3, f4, f5⟩, cst⟩ := tryBody_spec inp ω N D hN t0
      (by rw [e0 31 (hTB 31 (by norm_num)), v31]) (by rw [e0 32 (hTB 32 (by norm_num)), v32])
      (by rw [e0 33 (hTB 33 (by norm_num)), hk0.2]) (by rw [ht0, condS_halted _ _ _ _ we, hth])
    rw [co0, hco] at v34 v33 co'
    have cc := flag_cond_cost inp ω D t (Or.inl hk0.2)
    have := aux_samp D
    refine ⟨t', hx, ⟨by omega, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), f1 31 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), e0 31 (hTB 31 (by norm_num)), v31]
    · rw [jmp_regs _ _ (by norm_num), f1 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), e0 32 (hTB 32 (by norm_num)), v32]
    · rw [jmp_coins, co']; ring
    · intro x hx a b d e f
      rw [jmp_regs _ _ hx, f1 x hx a b d e f, e0 x (hTB x hx), g1 x hx a b d e f]
    · rw [jmp_mem, f2, ht0, condS_mem _ _ _ _ we, g2]
    · rw [jmp_inPos, f3, ht0, condS_inPos _ _ _ _ we, g3]
    · rw [jmp_out, f4, ht0, condS_out _ _ _ _ we, g4]
    · rw [jmp_halted, f5]
    · rw [jmp_regs _ _ (by norm_num), v33]
      rcases lt_or_eq_of_le hk0.1 with hlt | heq
      · left; refine ⟨by omega, ?_⟩
        rw [if_neg (not_lt.mpr (hrej k hlt))]
      · right; subst heq
        refine ⟨rfl, by rw [if_pos hacc], ?_⟩
        rw [jmp_regs _ _ (by norm_num), v34]
    · rw [jmp_cost']
      have : t0.cost ≤ t.cost + 4 * (2 * (D + 3) + 6) + (D + 3) + 1 := cc
      omega
  obtain ⟨k, s0, hkn, hex, ⟨hk, v31, v32, hco, hfr, hf⟩, hle, hcost⟩ :=
    while_cnt I (.sub (.c 1) (.r 33)) we tryBody Bd (τ + 1) hstep hfin s hI0 hh
  have hcase : k = τ + 1 ∧ s0.regs 33 = 1 ∧ s0.regs 34 = (bsum ω (c + τ * D) D : ℚ) := by
    rcases hf with ⟨_, h⟩ | h
    · simp only [ev_sub, ev_c, ev_r, h] at hle; norm_num at hle
    · exact h
  obtain ⟨rfl, _, v34⟩ := hcase
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfr
  refine ⟨_, hex, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [condS_regs _ _ _ _ we 34 (hTB 34 (by norm_num)), v34]
  · rw [condS_coins _ _ _ _ we, hco]
  · intro x hx a b d e f
    rw [condS_regs _ _ _ _ we x (hTB x hx), f1 x hx a b d e f]
  · rw [condS_mem _ _ _ _ we, f2]
  · rw [condS_inPos _ _ _ _ we, f3]
  · rw [condS_out _ _ _ _ we, f4]
  · rw [condS_halted _ _ _ _ we, f5]
  · have : (τ + 1 + 1) * Bd = (τ + 2) * Bd := by ring
    omega

/-- The step condition for divergence: if every block from position `c` is rejected, each
iteration of the rejection loop takes the body branch. -/
theorem sampLoop_rej (inp : List Bool) (ω : ℕ → Bool) (N D c : ℕ) (hN : N ≤ 2 ^ D)
    (hrej : ∀ t, N ≤ bsum ω (c + t * D) D) (t : ℕ) (a : State)
    (hQ : a.regs 31 = N ∧ a.regs 32 = D ∧ a.regs 33 = 0 ∧ a.coins = c + t * D ∧ a.halted = false) :
    a.halted = false ∧
      0 < (runP inp ω ((Ex.sub (.c 1) (.r 33)).op TB) a).regs ((Ex.sub (.c 1) (.r 33)).reg TB) ∧
      ∃ b, Exec inp ω tryBody (jc ((Ex.sub (.c 1) (.r 33)).reg TB)
          (runP inp ω ((Ex.sub (.c 1) (.r 33)).op TB) a)) b ∧
        ((jmp b).regs 31 = N ∧ (jmp b).regs 32 = D ∧ (jmp b).regs 33 = 0 ∧
          (jmp b).coins = c + (t + 1) * D ∧ (jmp b).halted = false) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have we : (Ex.sub (.c 1) (.r 33)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  obtain ⟨v31, v32, v33, hco, hh⟩ := hQ
  obtain ⟨_, va, _, _⟩ := condS_spec inp ω (.sub (.c 1) (.r 33)) a we
  refine ⟨hh, by rw [va]; simp [v33], ?_⟩
  have hc : jc ((Ex.sub (.c 1) (.r 33)).reg TB) (runP inp ω ((Ex.sub (.c 1) (.r 33)).op TB) a) =
      condS inp ω (.sub (.c 1) (.r 33)) a := rfl
  rw [hc]
  set t0 := condS inp ω (.sub (.c 1) (.r 33)) a with ht0
  have e0 : ∀ x < TB, t0.regs x = a.regs x := fun x hx => condS_regs _ _ _ _ we x hx
  have co0 : t0.coins = a.coins := condS_coins _ _ _ _ we
  obtain ⟨t', hx, _, v33', co', ⟨f1, _, _, _, f5⟩, _⟩ := tryBody_spec inp ω N D hN t0
    (by rw [e0 31 (hTB 31 (by norm_num)), v31]) (by rw [e0 32 (hTB 32 (by norm_num)), v32])
    (by rw [e0 33 (hTB 33 (by norm_num)), v33]) (by rw [ht0, condS_halted _ _ _ _ we, hh])
  rw [co0, hco] at v33' co'
  refine ⟨t', hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [jmp_regs _ _ (by norm_num), f1 31 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), e0 31 (hTB 31 (by norm_num)), v31]
  · rw [jmp_regs _ _ (by norm_num), f1 32 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), e0 32 (hTB 32 (by norm_num)), v32]
  · rw [jmp_regs _ _ (by norm_num), v33', if_neg (not_lt.mpr (hrej t))]
  · rw [jmp_coins, co']; ring
  · rw [jmp_halted, f5]

end RamKit

end

-- ===== Solutions.Work.SamplerProb =====
section
/-!
# Probability of a block rejection sampler on the fair-coin tape

The coin tape is cut into consecutive blocks of `D` bits; block `t` encodes the number
`bv D ω t = ∑_{j<D} ω(tD+j) 2^j`. A rejection sampler accepts the first block whose value is
below `N`. Under `coinTape` the blocks are i.i.d. uniform, so the accepted value is uniform on
`[0,N)`, acceptance happens a.s., and the expected number of tries is `2^D / N`.
-/

open MeasureTheory ProbabilityTheory BlottoFPTAS.Main.BitRAM

namespace SamplerProb

/-- The uniform bit measure. -/
noncomputable abbrev ub : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- Blocks of `D` consecutive coins. -/
def blocks (D : ℕ) (ω : ℕ → Bool) : ℕ → Fin D → Bool := fun t j => ω (t * D + j)

theorem measurable_blocks (D : ℕ) : Measurable (blocks D) := by
  unfold blocks; fun_prop

theorem map_blocks (D : ℕ) [NeZero D] :
    coinTape.map (blocks D) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin D => ub)) := by
  have h1 := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ × Fin D => Bool)
    (fun _ : ℕ × Fin D => ub) (Nat.divModEquiv D)
  have h2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := Fin D) (X := Bool) (fun _ _ => ub)
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  · unfold coinTape
    congr 1
    funext ω t j
    simp [blocks, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- The block measure. -/
noncomputable abbrev μB (D : ℕ) : Measure (Fin D → Bool) := Measure.infinitePi (fun _ : Fin D => ub)

theorem ub_single (b : Bool) : ub {b} = 2⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  simp

theorem μB_single (D : ℕ) (x : Fin D → Bool) : μB D {x} = (2 ^ D)⁻¹ := by
  rw [Measure.infinitePi_singleton_of_fintype]
  simp [ENNReal.inv_pow]

theorem μB_apply (D : ℕ) (A : Set (Fin D → Bool)) [DecidablePred (· ∈ A)] :
    μB D A = (Finset.univ.filter (· ∈ A)).card / 2 ^ D := by
  have : A = ((Finset.univ.filter (· ∈ A) : Finset _) : Set (Fin D → Bool)) := by ext; simp
  conv_lhs => rw [this, ← sum_measure_singleton]
  simp [div_eq_mul_inv, ENNReal.inv_pow]

/-- Value of a block, least significant bit first. -/
def val {D : ℕ} (x : Fin D → Bool) : ℕ := ∑ j : Fin D, (if x j then 2 ^ (j : ℕ) else 0)

theorem val_eq {D : ℕ} (x : Fin D → Bool) :
    val x = (finFunctionFinEquiv (fun j => finTwoEquiv.symm (x j)) : ℕ) := by
  rw [finFunctionFinEquiv_apply, val]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases x j <;> simp [finTwoEquiv]

theorem val_injective (D : ℕ) : Function.Injective (val (D := D)) := by
  intro x y h
  rw [val_eq, val_eq] at h
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext j
  have := congrFun this j
  simpa using this

theorem val_lt {D : ℕ} (x : Fin D → Bool) : val x < 2 ^ D := by
  rw [val_eq]; exact Fin.isLt _

theorem card_val (D : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (fun x : Fin D → Bool => val x ∈ S)).card =
      ((Finset.range (2 ^ D)).filter (· ∈ S)).card := by
  apply Finset.card_bij (fun x _ => val x)
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx, val_lt]
  · intro x _ y _ h; exact val_injective D h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨fun j => finTwoEquiv (finFunctionFinEquiv.symm ⟨k, hk.1⟩ j), ?_, ?_⟩
    · have : val (fun j => finTwoEquiv (finFunctionFinEquiv.symm ⟨k, hk.1⟩ j)) = k := by
        rw [val_eq]; simp
      simp [this, hk.2]
    · rw [val_eq]; simp

theorem μB_val (D : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    μB D {x | val x ∈ S} = ((Finset.range (2 ^ D)).filter (· ∈ S)).card / 2 ^ D := by
  rw [μB_apply, ← card_val]; rfl

/-- The law of the block sequence. -/
noncomputable abbrev ν (D : ℕ) : Measure (ℕ → Fin D → Bool) :=
  Measure.infinitePi (fun _ : ℕ => μB D)

theorem mset {D : ℕ} (A : Set (Fin D → Bool)) : MeasurableSet A := (Set.toFinite A).measurableSet

theorem mset_coord {D : ℕ} (i : ℕ) (A : Set (Fin D → Bool)) :
    MeasurableSet {x : ℕ → Fin D → Bool | x i ∈ A} :=
  (measurable_pi_apply i) (mset A)

theorem mset_rej (D N t : ℕ) : MeasurableSet {x : ℕ → Fin D → Bool | ∀ i < t, N ≤ val (x i)} := by
  have : {x : ℕ → Fin D → Bool | ∀ i < t, N ≤ val (x i)} =
      ⋂ i ∈ Finset.range t, {x | x i ∈ {y : Fin D → Bool | N ≤ val y}} := by ext; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => mset_coord i _

/-- Probability that the first `t` blocks are rejected and block `t` has value in `S`. -/
theorem nu_first (D N t : ℕ) (S : Set ℕ) :
    ν D {x | (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} =
      μB D {y | N ≤ val y} ^ t * μB D {y | val y ∈ S} := by
  classical
  have : {x : ℕ → Fin D → Bool | (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} =
      Set.pi (Finset.range (t + 1) : Set ℕ)
        (fun i => if i < t then {y | N ≤ val y} else {y | val y ∈ S}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      split_ifs with h
      · exact h1 i h
      · have : i = t := by omega
        subst this; exact h2
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega); rw [if_pos hi] at this; exact this
      · have := h t (by omega); rw [if_neg (lt_irrefl t)] at this; exact this
  rw [this, Measure.infinitePi_pi _ (fun i _ => mset _), Finset.prod_range_succ, if_neg (lt_irrefl t)]
  congr 1
  rw [Finset.prod_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.1 hi)])]
  simp

/-- Probability that the first `t` blocks are rejected. -/
theorem nu_rej (D N t : ℕ) :
    ν D {x | ∀ i < t, N ≤ val (x i)} = μB D {y | N ≤ val y} ^ t := by
  classical
  have : {x : ℕ → Fin D → Bool | ∀ i < t, N ≤ val (x i)} =
      Set.pi (Finset.range t : Set ℕ) (fun _ => {y | N ≤ val y}) := by
    ext x; simp
  rw [this, Measure.infinitePi_pi _ (fun i _ => mset _)]
  simp

/-- The rejection probability of one block. -/
theorem q_eq (D N : ℕ) (hN : N ≤ 2 ^ D) :
    μB D {y | N ≤ val y} = ((2 ^ D - N : ℕ) : ENNReal) / 2 ^ D := by
  classical
  rw [show {y : Fin D → Bool | N ≤ val y} = {y | val y ∈ {k : ℕ | N ≤ k}} from rfl, μB_val]
  congr 2
  have : (Finset.range (2 ^ D)).filter (fun k => k ∈ {k : ℕ | N ≤ k}) = Finset.Ico N (2 ^ D) := by
    ext k; simp [and_comm]
  rw [this, Nat.card_Ico]

theorem one_sub_q (D N : ℕ) (hN : N ≤ 2 ^ D) :
    1 - μB D {y | N ≤ val y} = (N : ENNReal) / 2 ^ D := by
  rw [q_eq D N hN]
  have h2 : (2 : ENNReal) ^ D ≠ 0 := by simp
  have h2' : (2 : ENNReal) ^ D ≠ ⊤ := by simp
  have hsum : ((2 ^ D - N : ℕ) : ENNReal) / 2 ^ D + (N : ENNReal) / 2 ^ D = 1 := by
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.sub_add_cancel hN]
    push_cast
    exact ENNReal.div_self h2 h2'
  rw [← hsum, ENNReal.add_sub_cancel_left]
  exact ENNReal.div_ne_top (by simp) h2

theorem q_lt_one (D N : ℕ) (hN0 : 0 < N) (hN : N ≤ 2 ^ D) : μB D {y | N ≤ val y} < 1 := by
  have h := one_sub_q D N hN
  have hpos : (0 : ENNReal) < (N : ENNReal) / 2 ^ D :=
    ENNReal.div_pos (by exact_mod_cast hN0.ne') (by simp)
  rw [← h] at hpos
  exact tsub_pos_iff_lt.mp hpos

/-- Almost surely some block is accepted. -/
theorem nu_never (D N : ℕ) (hN0 : 0 < N) (hN : N ≤ 2 ^ D) :
    ν D {x | ∀ t, N ≤ val (x t)} = 0 := by
  have hq := q_lt_one D N hN0 hN
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  filter_upwards with t
  rw [← nu_rej D N t]
  exact measure_mono fun x hx i _ => hx i

/-- The accepted value lands in `S ⊆ [0,N)` with probability `|S|/N`. -/
theorem nu_accept (D N : ℕ) (hN0 : 0 < N) (hN : N ≤ 2 ^ D) (S : Set ℕ) [DecidablePred (· ∈ S)]
    (hS : ∀ k ∈ S, k < N) :
    ν D {x | ∃ t, (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} =
      ((Finset.range N).filter (· ∈ S)).card / N := by
  classical
  have hU : {x : ℕ → Fin D → Bool | ∃ t, (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} =
      ⋃ t, {x | (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} := by ext; simp
  have hdisj : Pairwise (Function.onFun Disjoint
      fun t => {x : ℕ → Fin D → Bool | (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun x ha hb => ?_
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd (hb.1 a h) (not_le.2 (hS _ ha.2))
    · exact absurd (ha.1 b h) (not_le.2 (hS _ hb.2))
  have hmeas : ∀ t, MeasurableSet {x : ℕ → Fin D → Bool | (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} := by
    intro t
    exact (mset_rej D N t).inter (mset_coord t {y | val y ∈ S})
  rw [hU, measure_iUnion hdisj hmeas]
  simp_rw [nu_first]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_sub_q D N hN, μB_val]
  have hcard : (Finset.range (2 ^ D)).filter (· ∈ S) = (Finset.range N).filter (· ∈ S) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩; exact ⟨hS k h, h⟩
    · rintro ⟨h1, h⟩; exact ⟨lt_of_lt_of_le h1 hN, h⟩
  rw [hcard]
  have h2 : (2 : ENNReal) ^ D ≠ 0 := by simp
  have h2' : (2 : ENNReal) ^ D ≠ ⊤ := by simp
  have hN' : (N : ENNReal) ≠ 0 := by exact_mod_cast hN0.ne'
  rw [ENNReal.inv_div (Or.inl h2') (Or.inl h2), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  set c : ENNReal := (((Finset.range N).filter (· ∈ S)).card : ENNReal)
  have : (2 : ENNReal) ^ D * (N : ENNReal)⁻¹ * (c * ((2 : ENNReal) ^ D)⁻¹) =
      c * (N : ENNReal)⁻¹ * ((2 : ENNReal) ^ D * ((2 : ENNReal) ^ D)⁻¹) := by ring
  rw [this, ENNReal.mul_inv_cancel h2 h2', mul_one]

/-- The number of tries, as a tail sum: `τ + 1` if block `τ` is the first accepted one, `⊤` if no
block is ever accepted. -/
noncomputable def tries {D : ℕ} (N : ℕ) (x : ℕ → Fin D → Bool) : ENNReal :=
  ∑' t, Set.indicator {x : ℕ → Fin D → Bool | ∀ i < t, N ≤ val (x i)} 1 x

theorem measurable_tries (D N : ℕ) : Measurable (tries (D := D) N) := by
  classical
  unfold tries
  exact Measurable.ennreal_tsum fun t => (measurable_one).indicator (mset_rej D N t)

theorem lintegral_tries (D N : ℕ) (hN0 : 0 < N) (hN : N ≤ 2 ^ D) :
    ∫⁻ x, tries N x ∂(ν D) = 2 ^ D / N := by
  classical
  unfold tries
  rw [lintegral_tsum fun t => ((measurable_one).indicator (mset_rej D N t)).aemeasurable]
  simp_rw [lintegral_indicator_one (mset_rej D N _), nu_rej]
  rw [ENNReal.tsum_geometric, one_sub_q D N hN, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp))]

/-! ## Transfer to the coin tape -/

theorem coinTape_blocks (D : ℕ) [NeZero D] {E : Set (ℕ → Fin D → Bool)} (hE : MeasurableSet E) :
    coinTape (blocks D ⁻¹' E) = ν D E := by
  rw [← Measure.map_apply (measurable_blocks D) hE, map_blocks]

theorem lintegral_blocks (D : ℕ) [NeZero D] {f : (ℕ → Fin D → Bool) → ENNReal} (hf : Measurable f) :
    ∫⁻ ω, f (blocks D ω) ∂coinTape = ∫⁻ x, f x ∂(ν D) := by
  rw [← lintegral_map hf (measurable_blocks D), map_blocks]

theorem tries_eq (D N : ℕ) (x : ℕ → Fin D → Bool) (τ : ℕ) (hrej : ∀ i < τ, N ≤ val (x i))
    (hacc : val (x τ) < N) : tries N x = (τ + 1 : ℕ) := by
  unfold tries
  rw [tsum_eq_sum (s := Finset.range (τ + 1))]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ENNReal))]
    · simp
    · intro t ht
      rw [Set.indicator_of_mem]; · rfl
      intro i hi; exact hrej i (by simp at ht; omega)
  · intro t ht
    rw [Set.indicator_of_notMem]
    intro h
    simp at ht
    exact absurd (h τ (by omega)) (not_le.2 hacc)

/-- The rejection sampler theorem at program level. -/
theorem sampler_law (P : Program) (inp : List Bool) (N D : ℕ) [NeZero D]
    (hN0 : 0 < N) (hN : N ≤ 2 ^ D) (g : ℕ → List Bool) (A Bc : ℕ)
    (H1 : ∀ ω t, (∀ i < t, N ≤ val (blocks D ω i)) → val (blocks D ω t) < N →
      Halts P inp ω ∧ output P inp ω = g (val (blocks D ω t)) ∧ bitCost P inp ω ≤ A + (t + 1) * Bc) :
    (∀ᵐ ω ∂coinTape, Halts P inp ω) ∧
      (∀ R : List Bool → Prop, ∀ [DecidablePred R], coinTape {ω | R (output P inp ω)} =
        ((Finset.range N).filter (fun k => R (g k))).card / N) ∧
      ∫⁻ ω, bitCostE P inp ω ∂coinTape ≤ A + Bc * (2 ^ D / N) := by
  classical
  have hnull : coinTape {ω | ∀ t, N ≤ val (blocks D ω t)} = 0 := by
    have : {ω | ∀ t, N ≤ val (blocks D ω t)} = blocks D ⁻¹' {x | ∀ t, N ≤ val (x t)} := rfl
    rw [this, coinTape_blocks D]
    · exact nu_never D N hN0 hN
    · have : {x : ℕ → Fin D → Bool | ∀ t, N ≤ val (x t)} = ⋂ t, {x | x t ∈ {y | N ≤ val y}} := by
        ext; simp
      rw [this]; exact MeasurableSet.iInter fun t => mset_coord t _
  have hae : ∀ᵐ ω ∂coinTape, ∃ t, val (blocks D ω t) < N := by
    rw [ae_iff]
    convert hnull using 2
    ext ω; simp
  -- first acceptance
  have first : ∀ ω, (∃ t, val (blocks D ω t) < N) →
      ∃ τ, (∀ i < τ, N ≤ val (blocks D ω i)) ∧ val (blocks D ω τ) < N := by
    intro ω h
    refine ⟨Nat.find h, fun i hi => not_lt.1 (Nat.find_min h hi), Nat.find_spec h⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with ω h
    obtain ⟨τ, h1, h2⟩ := first ω h
    exact (H1 ω τ h1 h2).1
  · intro R _
    set S : Set ℕ := {k | k < N ∧ R (g k)}
    have hS : ∀ k ∈ S, k < N := fun k hk => hk.1
    have hE : MeasurableSet {x : ℕ → Fin D → Bool | ∃ t, (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} := by
      have : {x : ℕ → Fin D → Bool | ∃ t, (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} =
          ⋃ t, ({x | ∀ i < t, N ≤ val (x i)} ∩ {x | x t ∈ {y | val y ∈ S}}) := by ext; simp
      rw [this]; exact MeasurableSet.iUnion fun t => (mset_rej D N t).inter (mset_coord t _)
    have heq : {ω | R (output P inp ω)} =ᵐ[coinTape]
        blocks D ⁻¹' {x | ∃ t, (∀ i < t, N ≤ val (x i)) ∧ val (x t) ∈ S} := by
      filter_upwards [hae] with ω h
      obtain ⟨τ, h1, h2⟩ := first ω h
      have ho := (H1 ω τ h1 h2).2.1
      apply propext
      show R (output P inp ω) ↔ ∃ t, (∀ i < t, N ≤ val (blocks D ω i)) ∧ val (blocks D ω t) ∈ S
      simp only [S, Set.mem_setOf_eq]
      constructor
      · intro hR; exact ⟨τ, h1, h2, by rwa [ho] at hR⟩
      · rintro ⟨t, ht1, ht2, ht3⟩
        have : t = τ := by
          rcases lt_trichotomy t τ with hlt | heq | hgt
          · exact absurd (h1 t hlt) (not_le.2 ht2)
          · exact heq
          · exact absurd (ht1 τ hgt) (not_le.2 h2)
        subst this; rw [ho]; exact ht3
    rw [measure_congr heq, coinTape_blocks D hE, nu_accept D N hN0 hN S hS]
    congr 3
    ext k; simp [S]
  · calc ∫⁻ ω, bitCostE P inp ω ∂coinTape
        ≤ ∫⁻ ω, (A + Bc * tries N (blocks D ω)) ∂coinTape := by
          apply lintegral_mono_ae
          filter_upwards [hae] with ω h
          obtain ⟨τ, h1, h2⟩ := first ω h
          obtain ⟨hh, -, hc⟩ := H1 ω τ h1 h2
          rw [bitCostE, if_pos hh, tries_eq D N _ τ h1 h2]
          have : ((bitCost P inp ω : ℕ) : ENNReal) ≤ ((A + (τ + 1) * Bc : ℕ) : ENNReal) := by
            exact_mod_cast hc
          refine this.trans (le_of_eq ?_)
          push_cast; ring
      _ = A + Bc * (2 ^ D / N) := by
          rw [lintegral_add_left measurable_const,
            lintegral_const_mul _ (show Measurable fun ω => tries N (blocks D ω) from
              (measurable_tries D N).comp (measurable_blocks D))]
          rw [lintegral_blocks D (measurable_tries D N), lintegral_tries D N hN0 hN]
          have : IsProbabilityMeasure coinTape := by unfold coinTape; infer_instance
          simp

end SamplerProb

end

-- ===== Solutions.Work.ArrFull =====
section
/-!
# The arrival program of the certified mechanism
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof MeasureTheory

namespace ArrProg

def preA : St := .seq pre1 (.seq feeCore (sSet 33 (.c 0)))
def postA : St := .seq selLoop (.seq (wrNat 62 63) (wrRat 70 90 91 92 93 94))
def mainA : St := .seq preA (.seq sampLoop postA)

noncomputable def feeA {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m) : ℚ :=
  feeQ m j (numGroups m) (extN b) (rsbN b) (seqN pre) (fun l => (pastN past l : ℚ)) (topA b)
    (lamA b pre) (thrA b pre) (SA b pre)

theorem feeA_eq {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m) :
    feeA b pre past = qFee m j b pre past := by
  unfold feeA feeQ qFee loadQ
  simp only [Nat.cast_inj]
  rfl

theorem nat_size_le_self (k : ℕ) : Nat.size k ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self

def postCost (L : ℕ) : ℕ :=
  3000 * (Wof L + 2) ^ 3 + 400 * (L + 1) ^ 2 + 1000 * (300 * (Wof L + 1) ^ 3 + 1) ^ 2

def preACost (L : ℕ) : ℕ := preCost L + 110000 * (Wof L + 2) ^ 4 + (2 * Wof L + 6)

theorem W_ge (L : ℕ) : 4 * Bof L + 5 ≤ Wof L ∧ L + 2 ≤ Bof L ∧ Bof L + 1 ≤ Wof L := by
  unfold Wof Bof; constructor
  · nlinarith
  · constructor
    · omega
    · nlinarith

open Classical in
theorem preA_spec (ω : ℕ → Bool) {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ)
    (past : Fin j → Fin m) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k) :
    ∃ (a : State),
      Exec (arrivalCode m j b pre past) ω preA initState a ∧
      a.regs 10 = m ∧ a.regs 17 = thrA b pre ∧ a.regs 31 = (NA b pre : ℚ) ∧
      a.regs 32 = (Nat.size (NA b pre) : ℚ) ∧ a.regs 33 = 0 ∧ a.regs 70 = qFee m j b pre past ∧
      (∀ i < m, a.mem ((8 * i + 3 : ℕ) : ℤ) = rsbN b i) ∧
      a.out = [] ∧ a.coins = 0 ∧ a.halted = false ∧
      a.cost ≤ preACost (arrivalCode m j b pre past).length := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨a, D, ea, r10, r11, r13, r14, r15, r16, r17, r18, r31, r32, mb, msb, mP, mpa, pa, oa, ca,
    ha, hlev1, hlevK, hN1, hD1, hND, hDN, hDW, hlamB, hthrB, htopB, hSB, costa⟩ :=
    pre1_spec ω b pre past hm hb hpre
  have hmL := m_le_len b pre past
  have hjL := j_lt_len b pre past
  have hbL := b_size_le b pre past
  have hpL := pre_size_le b pre past
  set inp := arrivalCode m j b pre past with hinp
  set L := inp.length with hL
  obtain ⟨hWB, hBL, hBW⟩ := W_ge L
  set B := Bof L with hB
  set W := Wof L with hW
  have hBsq : 2 * (B * B) + 3 ≤ W := by rw [hW]; unfold Wof; rw [← hB]; omega
  have hKm : numGroups m ≤ m := by
    unfold numGroups
    have := Nat.log_lt_self 2 (show m ≠ 0 by omega)
    omega
  obtain ⟨f, ef, r70, hfsz, fk, mf, pf, of, cf, hf, costf⟩ :=
    feeCore_spec inp ω m j (numGroups m) W (extN b) (rsbN b) (seqN pre) (fun l => (pastN past l : ℚ))
      (topA b) (lamA b pre) (thrA b pre) (SA b pre) a r10 (by omega) r11 (by omega) r13 (by omega)
      r14 (by unfold numGroups; omega) (by omega) r15 (by omega) r17 (by omega) r18 (by omega)
      mb (fun i hi => by simp only [extN, dif_pos hi]; have := hbL ⟨i, hi⟩; omega)
      msb (fun i hi => by have := rsb_size b hb L (fun i => hbL i) i hi; omega)
      mP (fun l hl => by simp only [seqN, dif_pos (show l < j + 1 by omega)]
                         have := hpL ⟨l, by omega⟩; omega)
      mpa (fun l hl => by
        rw [ratSize_nat]
        have h1 : pastN past l < m := by simp only [pastN, dif_pos hl]; exact (past _).isLt
        have := nat_size_le_self (pastN past l); omega) ha
  have wc : (Ex.c 0).wf TB := by simp [Ex.wf]
  set a2 := setS inp ω 33 (.c 0) f with ha2
  obtain ⟨_, v33, rk2, m2, p2, o2, c2, h2, cost2⟩ := setS_spec inp ω 33 (.c 0) f wc (hTB 33 (by norm_num))
  have hDsz : D = Nat.size (NA b pre) := by
    apply le_antisymm
    · by_contra hlt
      push_neg at hlt
      have : 2 ^ Nat.size (NA b pre) ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 := Nat.lt_size_self (NA b pre)
      have h4 : 2 ^ D = 2 * 2 ^ (D - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    · exact Nat.size_le.mpr hND
  have k2 : ∀ x < 1000, x ≠ 20 → x < 70 → x ≠ 33 → a2.regs x = a.regs x := by
    intro x hx h1 h2' h3
    rw [ha2, rk2 x (hTB x hx) h3, fk x hx h1 (Or.inl h2')]
  refine ⟨a2, Exec.seq ea (Exec.seq ef (exec_set 33 _ f wc (hTB 33 (by norm_num)))), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r10]
  · rw [k2 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r17]
  · rw [k2 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r31]
  · rw [k2 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r32, hDsz]
  · rw [ha2, v33]; rfl
  · rw [ha2, rk2 70 (hTB 70 (by norm_num)) (by norm_num), r70, ← feeA_eq]; rfl
  · intro i hi; rw [ha2, m2, mf]; exact msb i hi
  · rw [ha2, o2, of, oa]
  · rw [ha2, c2, cf, ca]
  · rw [ha2, h2, hf]
  · have c0 : (Ex.c 0).nodes * (2 * W + 6) ≤ 2 * W + 6 := by simp [Ex.nodes]
    have c1 : (Ex.c 0).cost f ≤ (Ex.c 0).nodes * (2 * W + 6) := by
      have := Ex.cost_le (Ex.c 0) f W (by simp [ratSize_zero']; omega); omega
    rw [ha2, cost2]
    unfold preACost
    rw [← hW]
    omega

theorem feeA_size {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m)
    (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k) :
    ratSize (qFee m j b pre past) ≤ 300 * (Wof (arrivalCode m j b pre past).length + 1) ^ 3 := by
  obtain ⟨a, D, ea, r10, r11, r13, r14, r15, r16, r17, r18, r31, r32, mb, msb, mP, mpa, pa, oa, ca,
    ha, hlev1, hlevK, hN1, hD1, hND, hDN, hDW, hlamB, hthrB, htopB, hSB, costa⟩ :=
    pre1_spec (fun _ => false) b pre past hm hb hpre
  have hmL := m_le_len b pre past
  have hjL := j_lt_len b pre past
  have hbL := b_size_le b pre past
  have hpL := pre_size_le b pre past
  set inp := arrivalCode m j b pre past with hinp
  set L := inp.length with hL
  obtain ⟨hWB, hBL, hBW⟩ := W_ge L
  set B := Bof L with hB
  set W := Wof L with hW
  have hBsq : 2 * (B * B) + 3 ≤ W := by rw [hW]; unfold Wof; rw [← hB]; omega
  have hKm : numGroups m ≤ m := by
    unfold numGroups
    have := Nat.log_lt_self 2 (show m ≠ 0 by omega)
    omega
  rw [← feeA_eq]
  exact feeQ_size m j (numGroups m) W (extN b) (rsbN b) (seqN pre) _ _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by simp only [extN, dif_pos hi]; have := hbL ⟨i, hi⟩; omega)
    (fun i hi => by have := rsb_size b hb L (fun i => hbL i) i hi; omega)
    (fun l hl => by simp only [seqN, dif_pos (show l < j + 1 by omega)]
                    have := hpL ⟨l, by omega⟩; omega)

/-- Facts about `N`, `D` that do not depend on the coins. -/
theorem ND_facts {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m)
    (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k) :
    1 ≤ NA b pre ∧ NA b pre ≤ 2 ^ Nat.size (NA b pre) ∧ 2 ^ Nat.size (NA b pre) ≤ 2 * NA b pre ∧
      Nat.size (NA b pre) + 1 ≤ Wof (arrivalCode m j b pre past).length ∧
      ratSize (thrA b pre) ≤ Wof (arrivalCode m j b pre past).length ∧
      (∀ i < m, ratSize (rsbN b i) ≤ Wof (arrivalCode m j b pre past).length) ∧
      m ≤ (arrivalCode m j b pre past).length := by
  obtain ⟨a, D, ea, r10, r11, r13, r14, r15, r16, r17, r18, r31, r32, mb, msb, mP, mpa, pa, oa, ca,
    ha, hlev1, hlevK, hN1, hD1, hND, hDN, hDW, hlamB, hthrB, htopB, hSB, costa⟩ :=
    pre1_spec (fun _ => false) b pre past hm hb hpre
  have hmL := m_le_len b pre past
  have hbL := b_size_le b pre past
  have hDsz : D = Nat.size (NA b pre) := by
    apply le_antisymm
    · by_contra hlt
      push_neg at hlt
      have : 2 ^ Nat.size (NA b pre) ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 := Nat.lt_size_self (NA b pre)
      have h4 : 2 ^ D = 2 * 2 ^ (D - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    · exact Nat.size_le.mpr hND
  subst hDsz
  set L := (arrivalCode m j b pre past).length
  obtain ⟨hWB, hBL, hBW⟩ := W_ge L
  refine ⟨hN1, hND.le, hDN, ?_, by omega, fun i hi => ?_, hmL⟩
  · have := Nat.size_le.mpr hND
    -- D ≤ W and N < 2^D
    have h1 : Nat.size (NA b pre) ≤ Wof L := hDW
    by_contra hc
    push_neg at hc
    have : Nat.size (NA b pre) = Wof L := by omega
    -- use the size bound of N from S / thr
    exfalso
    have hS := ratSize_div_le (SA b pre) (thrA b pre)
    have hSN : SA b pre / thrA b pre = (NA b pre : ℚ) := by
      have hpow : ∀ i < m, ∃ a : ℤ, rsbN b i = 2 ^ a := fun i _ => rsb_pow b i
      have e := qS_eq m (rsbN b) hpow (levA b pre) hm
      have hthr0 : 0 < thrA b pre := thr_pos m (rsbN b) hpow (levA b pre) hm
      show qS m (rsbN b) (thrA b pre) / thrA b pre = _
      rw [show thrA b pre = qr (pmax (rsbN b) m) (levA b pre) from rfl, e]
      exact mul_div_cancel_left₀ _ hthr0.ne'
    rw [hSN, ratSize_nat] at hS
    unfold Wof at this
    omega
  · have := rsb_size b hb L (fun i => hbL i) i hi; omega

def postStateOK (m : ℕ) (thr fee : ℚ) (sb : ℕ → ℚ) (V : ℕ) (t : State) : Prop :=
  t.regs 10 = m ∧ t.regs 17 = thr ∧ t.regs 34 = (V : ℚ) ∧ t.regs 70 = fee ∧
    (∀ i < m, t.mem ((8 * i + 3 : ℕ) : ℤ) = sb i) ∧ t.halted = false

open Classical in
theorem postA_spec (inp : List Bool) (ω : ℕ → Bool) {m j : ℕ} (b : Fin m → ℚ)
    (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m) (hm : 0 < m) (hb : ∀ i, 0 < b i)
    (hpre : ∀ k, 0 < pre k) (V : ℕ) (hV : V < NA b pre) (t : State)
    (ht : postStateOK m (thrA b pre) (qFee m j b pre past) (rsbN b) V t) :
    ∃ t', Exec inp ω postA t t' ∧
      t'.out = t.out ++ (encNat (SelMath.sel (wN (thrA b pre) (rsbN b)) m V) ++
        encRat (qFee m j b pre past)) ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + postCost (arrivalCode m j b pre past).length := by
  obtain ⟨r10, r17, r34, r70, msb, hh⟩ := ht
  obtain ⟨hN1, -, -, hsz, hthrB, hsbB, hmL⟩ := ND_facts b pre past hm hb hpre
  have hfB := feeA_size b pre past hm hb hpre
  set L := (arrivalCode m j b pre past).length
  obtain ⟨hWB, hBL, hBW⟩ := W_ge L
  set W := Wof L with hW
  have hpow : ∀ i < m, ∃ a : ℤ, rsbN b i = 2 ^ a := fun i _ => rsb_pow b i
  have hthr0 : 0 < thrA b pre := thr_pos m (rsbN b) hpow (levA b pre) hm
  have hVsz : ratSize (V : ℚ) ≤ W + 1 := by
    rw [ratSize_nat]; have := Nat.size_le_size hV.le; omega
  obtain ⟨t1, e1, v62, rk1, m1, p1, o1, c1, h1, cost1⟩ :=
    selLoop_spec inp ω m (W + 1) (rsbN b) (thrA b pre) (V : ℚ) t r10 (by omega) r17 hthr0
      (by omega) msb (fun i hi => by have := hsbB i hi; omega) r34 hVsz hh
  set k := SelMath.sel (wN (thrA b pre) (rsbN b)) m V with hk
  have v62' : t1.regs 62 = (k : ℚ) := by
    rw [v62]; exact selQ_eq m (rsbN b) hpow (levA b pre) hm V
  have hkm : k < m := SelMath.sel_lt _ m V hV
  obtain ⟨t2, e2, o2, rk2, m2, p2, c2, h2, cost2⟩ :=
    wrNat_spec inp ω 62 63 (by norm_num) (by norm_num) (by norm_num) k t1 v62' h1
  have v70 : t2.regs 70 = qFee m j b pre past := by
    rw [rk2 70 (by norm_num) (by norm_num) (by norm_num), rk1 70 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), r70]
  obtain ⟨t3, e3, o3, rk3, m3, p3, c3, h3, cost3⟩ :=
    wrRat_spec inp ω 70 90 91 92 93 94 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ t2 v70 h2
  refine ⟨t3, Exec.seq e1 (Exec.seq e2 e3), by rw [o3, o2, o1, List.append_assoc], h3, ?_⟩
  have hks : Nat.size k ≤ L := by have := nat_size_le_self k; omega
  have a1 : (Nat.size k + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have a2 : (ratSize (qFee m j b pre past) + 1) ^ 2 ≤ (300 * (W + 1) ^ 3 + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have a3 : (W + 1 + 1) ^ 3 = (W + 2) ^ 3 := by ring
  unfold postCost
  rw [← hW]
  rw [a3] at cost1
  omega

def Pa : Program := prog mainA

theorem bsum_val (ω : ℕ → Bool) (D t : ℕ) :
    bsum ω (t * D) D = SamplerProb.val (SamplerProb.blocks D ω t) := by
  unfold bsum SamplerProb.val SamplerProb.blocks
  exact (Fin.sum_univ_eq_sum_range (fun j => if ω (t * D + j) then 2 ^ j else 0) D).symm

def arrA (L D : ℕ) : ℕ := preACost L + 60 * (D + 6) ^ 2 + postCost L + 1

noncomputable def gA {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m)
    (V : ℕ) : List Bool :=
  encNat (SelMath.sel (wN (thrA b pre) (rsbN b)) m V) ++ encRat (qFee m j b pre past)

open Classical in
theorem run_accept (ω : ℕ → Bool) {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ)
    (past : Fin j → Fin m) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k) (τ : ℕ)
    (hrej : ∀ i < τ, NA b pre ≤ SamplerProb.val (SamplerProb.blocks (Nat.size (NA b pre)) ω i))
    (hacc : SamplerProb.val (SamplerProb.blocks (Nat.size (NA b pre)) ω τ) < NA b pre) :
    Halts Pa (arrivalCode m j b pre past) ω ∧
      output Pa (arrivalCode m j b pre past) ω =
        gA b pre past (SamplerProb.val (SamplerProb.blocks (Nat.size (NA b pre)) ω τ)) ∧
      bitCost Pa (arrivalCode m j b pre past) ω ≤
        arrA (arrivalCode m j b pre past).length (Nat.size (NA b pre)) +
          (τ + 1) * (60 * (Nat.size (NA b pre) + 6) ^ 2) := by
  obtain ⟨hN1, hND, -, -, -, -, -⟩ := ND_facts b pre past hm hb hpre
  obtain ⟨a, ea, r10, r17, r31, r32, r33, r70, msb, oa, ca, ha, costa⟩ :=
    preA_spec ω b pre past hm hb hpre
  obtain ⟨s', es, v34, cs, fr, cost'⟩ := sampLoop_acc (arrivalCode m j b pre past) ω (NA b pre) (Nat.size (NA b pre)) hND a r31 r32 r33 ha τ
    (fun i hi => by rw [ca, zero_add, bsum_val]; exact hrej i hi)
    (by rw [ca, zero_add, bsum_val]; exact hacc)
  rw [ca, zero_add, bsum_val] at v34
  obtain ⟨fk, fm, fp, fo, fh⟩ := fr
  obtain ⟨t', et, ot, ht, costt⟩ := postA_spec (arrivalCode m j b pre past) ω b pre past hm hb hpre _ hacc s'
    ⟨by rw [fk 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), r10],
     by rw [fk 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), r17],
     v34,
     by rw [fk 70 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), r70],
     fun i hi => by rw [fm]; exact msb i hi, fh⟩
  obtain ⟨hH, hO, hC⟩ := prog_spec (s := mainA) (Exec.seq ea (Exec.seq es et))
  rw [show Pa = prog mainA from rfl]
  refine ⟨hH, by rw [hO, ot, fo, oa]; rfl, ?_⟩
  rw [hC]
  unfold arrA
  have : (τ + 2) * (60 * (Nat.size (NA b pre) + 6) ^ 2) =
      (τ + 1) * (60 * (Nat.size (NA b pre) + 6) ^ 2) + 60 * (Nat.size (NA b pre) + 6) ^ 2 := by ring
  omega

open Classical in
theorem run_diverge (ω : ℕ → Bool) {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ)
    (past : Fin j → Fin m) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k)
    (hrej : ∀ t, NA b pre ≤ SamplerProb.val (SamplerProb.blocks (Nat.size (NA b pre)) ω t)) :
    ¬ Halts Pa (arrivalCode m j b pre past) ω := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set inp := arrivalCode m j b pre past
  set N := NA b pre
  set D := Nat.size N
  obtain ⟨hN1, hND, -, -, -, -, -⟩ := ND_facts b pre past hm hb hpre
  obtain ⟨a, ea, r10, r17, r31, r32, r33, r70, msb, oa, ca, ha, costa⟩ :=
    preA_spec ω b pre past hm hb hpre
  have we : (Ex.sub (.c 1) (.r 33)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have hc := (condS_spec inp ω (.sub (.c 1) (.r 33)) a we).1
  exact prog_diverge (post := postA) hc a ea
    (fun t x => x.regs 31 = N ∧ x.regs 32 = D ∧ x.regs 33 = 0 ∧ x.coins = 0 + t * D ∧
      x.halted = false)
    (fun t x hx => sampLoop_rej inp ω N D 0 hND
      (fun t => by rw [zero_add, bsum_val]; exact hrej t) t x hx)
    ⟨r31, r32, r33, by rw [ca]; simp, ha⟩

def arrBound (L D : ℕ) : ℕ := arrA L D + 2 * (60 * (D + 6) ^ 2)

open Classical in
theorem arrival_main {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m)
    (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k) :
    (∀ᵐ ω ∂coinTape, Halts Pa (arrivalCode m j b pre past) ω) ∧
    (∀ ω, Halts Pa (arrivalCode m j b pre past) ω →
      (decodeArrival m (output Pa (arrivalCode m j b pre past) ω)).isSome) ∧
    (∀ i : Fin m,
      coinTape {ω | (decodeArrival m (output Pa (arrivalCode m j b pre past) ω)).map
          Prod.fst = some i} =
        ENNReal.ofReal ((certMech m).alg.alloc (fun i => (b i : ℝ)) j (fun k => (pre k : ℝ)) past i)) ∧
    Integrable (fun ω => realizedFee m (output Pa (arrivalCode m j b pre past) ω)) coinTape ∧
    ∫ ω, realizedFee m (output Pa (arrivalCode m j b pre past) ω) ∂coinTape =
      (certMech m).fee (fun i => (b i : ℝ)) j (fun k => (pre k : ℝ)) past ∧
    ∫⁻ ω, bitCostE Pa (arrivalCode m j b pre past) ω ∂coinTape ≤
      (arrBound (arrivalCode m j b pre past).length (Nat.size (NA b pre)) : ENNReal) := by
  have hPM : IsProbabilityMeasure coinTape := by unfold coinTape; infer_instance
  obtain ⟨hN1, hND, hDN, hsz, -, -, -⟩ := ND_facts b pre past hm hb hpre
  have hD1 : 1 ≤ Nat.size (NA b pre) := Nat.size_pos.mpr (by omega)
  haveI : NeZero (Nat.size (NA b pre)) := ⟨by omega⟩
  obtain ⟨hae, hlaw, hcost⟩ := SamplerProb.sampler_law Pa (arrivalCode m j b pre past) (NA b pre)
    (Nat.size (NA b pre)) (by omega) hND (gA b pre past)
    (arrA (arrivalCode m j b pre past).length (Nat.size (NA b pre)))
    (60 * (Nat.size (NA b pre) + 6) ^ 2)
    (fun ω t h1 h2 => run_accept ω b pre past hm hb hpre t h1 h2)
  have hout : ∀ ω, Halts Pa (arrivalCode m j b pre past) ω →
      ∃ V < NA b pre, output Pa (arrivalCode m j b pre past) ω = gA b pre past V := by
    intro ω hH
    by_cases hex : ∃ t, SamplerProb.val (SamplerProb.blocks (Nat.size (NA b pre)) ω t) < NA b pre
    · have hacc := Nat.find_spec hex
      have hrej : ∀ i < Nat.find hex,
          NA b pre ≤ SamplerProb.val (SamplerProb.blocks (Nat.size (NA b pre)) ω i) :=
        fun i hi => not_lt.mp (Nat.find_min hex hi)
      exact ⟨_, hacc, (run_accept ω b pre past hm hb hpre _ hrej hacc).2.1⟩
    · push_neg at hex
      exact absurd hH (run_diverge ω b pre past hm hb hpre hex)
  have hdec : ∀ V (hV : V < NA b pre), decodeArrival m (gA b pre past V) =
      some (⟨SelMath.sel (wN (thrA b pre) (rsbN b)) m V, SelMath.sel_lt _ m V hV⟩,
        qFee m j b pre past) :=
    fun V hV => decodeArrival_enc m ⟨_, SelMath.sel_lt _ m V hV⟩ _
  have hfee_ae : ∀ᵐ ω ∂coinTape, realizedFee m (output Pa (arrivalCode m j b pre past) ω) =
      ((qFee m j b pre past : ℚ) : ℝ) := by
    filter_upwards [hae] with ω hH
    obtain ⟨V, hV, ho⟩ := hout ω hH
    rw [ho]; unfold realizedFee; rw [hdec V hV]; rfl
  refine ⟨hae, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hH
    obtain ⟨V, hV, ho⟩ := hout ω hH
    rw [ho, hdec V hV]; rfl
  · intro i
    have h1 := hlaw (fun bits => (decodeArrival m bits).map Prod.fst = some i)
    rw [h1]
    have hfilt : (Finset.range (NA b pre)).filter
        (fun k => (decodeArrival m (gA b pre past k)).map Prod.fst = some i) =
        (Finset.range (NA b pre)).filter
          (fun k => SelMath.sel (wN (thrA b pre) (rsbN b)) m k = i.val) := by
      apply Finset.filter_congr
      intro k hk
      rw [hdec k (Finset.mem_range.mp hk)]
      simp [Fin.ext_iff]
    have hc : ((Finset.range (NA b pre)).filter
        (fun k => SelMath.sel (wN (thrA b pre) (rsbN b)) m k = i.val)).card =
        wN (thrA b pre) (rsbN b) i := SelMath.card_sel _ m i i.isLt
    rw [hfilt, hc, alloc_ref hm j b hb pre past i]
    have hpow : ∀ i < m, ∃ a : ℤ, rsbN b i = 2 ^ a := fun i _ => rsb_pow b i
    have hf : qFrac m (rsbN b) (seqN pre) j i =
        (wN (thrA b pre) (rsbN b) i : ℚ) / (NA b pre : ℚ) :=
      frac_eq m (rsbN b) hpow (levA b pre) hm i i.isLt
    rw [hf]
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < NA b pre by omega)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  · exact (integrable_const _).congr (hfee_ae.mono fun ω h => h.symm)
  · rw [integral_congr_ae hfee_ae, integral_const, fee_ref hm j b hb pre hpre past]; simp
  · refine hcost.trans ?_
    have h2 : (2 : ENNReal) ^ Nat.size (NA b pre) / (NA b pre : ENNReal) ≤ 2 := by
      apply ENNReal.div_le_of_le_mul
      exact_mod_cast hDN
    unfold arrBound
    calc _ ≤ ((arrA (arrivalCode m j b pre past).length (Nat.size (NA b pre)) : ℕ) : ENNReal) +
          ((60 * (Nat.size (NA b pre) + 6) ^ 2 : ℕ) : ENNReal) * 2 := by gcongr
      _ = _ := by push_cast; ring

theorem pow_le_X {a X k : ℕ} (ha : a ≤ X) (hX : 1 ≤ X) (hk : k ≤ 6) : a ^ k ≤ X ^ 6 :=
  (Nat.pow_le_pow_left ha k).trans (Nat.pow_le_pow_right hX hk)

theorem arrBound_le (L D : ℕ) (hD : D + 1 ≤ Wof L) : arrBound L D ≤ 10 ^ 19 * (L + 1) ^ 12 := by
  unfold arrBound arrA preACost preCost postCost
  set B := Bof L with hB
  set W := Wof L with hW
  have hBL : B = L + 4 := rfl
  have hWB : W = 2 * (B * B) + 2 * B + 8 := rfl
  obtain ⟨X, hX⟩ : ∃ X, X = W + 6 := ⟨_, rfl⟩
  have hBX : B + 3 ≤ X := by rw [hX, hWB]; omega
  have hX1 : 1 ≤ X := by omega
  have e1 := pow_le_X (a := L + 1) (k := 3) (by omega) hX1 (by norm_num)
  have e2 := pow_le_X (a := B + 1) (k := 3) (by omega) hX1 (by norm_num)
  have e3 := pow_le_X (a := B + 1) (k := 2) (by omega) hX1 (by norm_num)
  have e4 : (B + 3) ^ 2 * (5000 * (10 * B + 22) ^ 3) ≤ 5000000 * X ^ 6 := by
    have h1 : (B + 3) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hBX 2
    have h2 : (10 * B + 22) ^ 3 ≤ (10 * X) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h4 : X ^ 5 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    calc (B + 3) ^ 2 * (5000 * (10 * B + 22) ^ 3) ≤ X ^ 2 * (5000 * (10 * X) ^ 3) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = 5000000 * X ^ 5 := by ring
      _ ≤ 5000000 * X ^ 6 := Nat.mul_le_mul_left _ h4
  have e5 : X ≤ X ^ 6 := Nat.le_self_pow (by norm_num) X
  have e6 := pow_le_X (a := W + 2) (k := 2) (by omega) hX1 (by norm_num)
  have e7 := pow_le_X (a := W + 2) (k := 4) (by omega) hX1 (by norm_num)
  have e8 := pow_le_X (a := D + 6) (k := 2) (by omega) hX1 (by norm_num)
  have e9 := pow_le_X (a := W + 2) (k := 3) (by omega) hX1 (by norm_num)
  have e10 := pow_le_X (a := L + 1) (k := 2) (by omega) hX1 (by norm_num)
  have e11 : (300 * (W + 1) ^ 3 + 1) ^ 2 ≤ 90601 * X ^ 6 := by
    have h0 : (W + 1) ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h0' : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h1 : 300 * (W + 1) ^ 3 + 1 ≤ 301 * X ^ 3 := by omega
    calc (300 * (W + 1) ^ 3 + 1) ^ 2 ≤ (301 * X ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 90601 * X ^ 6 := by ring
  have e12 : X ^ 6 ≤ 54 ^ 6 * (L + 1) ^ 12 := by
    have hexp : X = 2 * (L * L) + 18 * L + 54 := by rw [hX, hWB, hBL]; ring
    have hsq : (L + 1) ^ 2 = L * L + 2 * L + 1 := by ring
    have : X ≤ 54 * (L + 1) ^ 2 := by rw [hsq]; omega
    calc X ^ 6 ≤ (54 * (L + 1) ^ 2) ^ 6 := Nat.pow_le_pow_left this 6
      _ = 54 ^ 6 * (L + 1) ^ 12 := by ring
  have hX6 : 1 ≤ X ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hC : (10 : ℕ) ^ 19 = 10000000000000000000 := by norm_num
  have h54 : (54 : ℕ) ^ 6 = 24794911296 := by norm_num
  rw [hC]; rw [h54] at e12
  omega

end ArrProg

end

-- ===== Solutions.Work.CertPay =====
section
/-!
# The machine payments in rational form
-/

open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-- Expected load of machine `i` under rounded speeds `sb`: `∑_{j<n} P_j x_ij`. -/
noncomputable def qL (m : ℕ) (sb P : ℕ → ℚ) (n i : ℕ) : ℚ :=
  ∑ j ∈ range n, P j * qFrac m sb P j i

/-- Replace the rounded speed of machine `i` by `x`. -/
def sbUpd (sb : ℕ → ℚ) (i : ℕ) (x : ℚ) : ℕ → ℚ := fun k => if k = i then x else sb k

theorem int_clog_cast (q : ℚ) (hq : 0 < q) : Int.clog 2 ((q : ℚ) : ℝ) = Int.clog 2 q := by
  have e1 : Int.clog 2 ((q : ℚ) : ℝ) = -Int.log 2 (((q : ℚ) : ℝ)⁻¹) := by rw [Int.log_inv, neg_neg]
  have e2 : Int.clog 2 q = -Int.log 2 q⁻¹ := by rw [Int.log_inv, neg_neg]
  rw [e1, e2, ← Rat.cast_inv, int_log_cast _ (inv_pos.mpr hq)]

/-- Expected load of machine `i` reporting speed `1/u`, `u = 2^a`. -/
theorem atLoad_ref (hm : 0 < m) {n : ℕ} (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (p : Fin n → ℚ)
    (hp : ∀ j, 0 < p j) (i : Fin m) (a : ℤ) :
    atLoad (certAlg (m := m)) (fun i => (b i : ℝ)) (fun j => (p j : ℝ)) i ((2 : ℝ) ^ a) =
      ((qL m (sbUpd (rsbN b) i.val ((2 : ℚ) ^ (-a))) (seqN p) n i.val : ℚ) : ℝ) := by
  unfold atLoad
  set β := Function.update (fun i => (b i : ℝ)) i (1 / (2 : ℝ) ^ a) with hβ
  have hβpos : ∀ k, 0 < β k := by
    intro k; by_cases hk : k = i
    · subst hk; simp [β]; positivity
    · simp [β, hk]; exact_mod_cast hb k
  have hR : RoundOf m β (sbUpd (rsbN b) i.val ((2 : ℚ) ^ (-a))) := by
    refine ⟨hβpos, fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      simp only [sbUpd, if_true, β, Function.update_self, roundSpeed]
      have hl : Int.log 2 ((2 : ℝ) ^ (-a)) = -a := by
        have := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) (-a); simpa using this
      rw [one_div, ← zpow_neg, hl]
      push_cast; rfl
    · have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
      simp only [sbUpd, if_neg hk', β, Function.update_of_ne hk]
      exact (roundOf_rat b hb).2 k
  rw [expLoad_cert hm β _ (fun j => by exact_mod_cast hp j) i]
  unfold qL certX
  push_cast
  rw [Finset.sum_range (fun j => ((seqN p j : ℚ) : ℝ) * ((qFrac m (sbUpd (rsbN b) i.val
    ((2 : ℚ) ^ (-a))) (seqN p) j i.val : ℚ) : ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [extendSeq_cast p, certFrac_ref hm β _ _ hR j i]
  congr 1
  simp [seqN, j.isLt]

end CMProof

namespace CMProof

variable {m : ℕ}

/-- The machine payment in rational form. -/
noncomputable def qPay (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) (i : ℕ) : ℚ :=
  (1 / extN b i) * qL m (rsbN b) (seqN p) n i -
    (if 1 ≤ 1 / extN b i then
      ∑ k ∈ range (Int.clog 2 (1 / extN b i)).toNat,
        qL m (sbUpd (rsbN b) i ((2 : ℚ) ^ (-((k : ℤ) + 1)))) (seqN p) n i *
          (min (1 / extN b i) ((2 : ℚ) ^ ((k : ℤ) + 1)) - (2 : ℚ) ^ (k : ℤ))
    else
      -∑ k ∈ range (1 - Int.clog 2 (1 / extN b i)).toNat,
        qL m (sbUpd (rsbN b) i ((2 : ℚ) ^ (k : ℤ))) (seqN p) n i *
          ((2 : ℚ) ^ (-(k : ℤ)) - max (1 / extN b i) ((2 : ℚ) ^ (-(k : ℤ) - 1))))

theorem expLoad_ref (hm : 0 < m) {n : ℕ} (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (p : Fin n → ℚ)
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (certAlg (m := m)) (fun i => (b i : ℝ)) (fun j => (p j : ℝ)) i =
      ((qL m (rsbN b) (seqN p) n i.val : ℚ) : ℝ) := by
  rw [expLoad_cert hm _ _ (fun j => by exact_mod_cast hp j) i]
  unfold qL certX
  push_cast
  rw [Finset.sum_range (fun j => ((seqN p j : ℚ) : ℝ) * ((qFrac m (rsbN b) (seqN p) j i.val : ℚ) : ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [extendSeq_cast p, certFrac_ref hm _ _ _ (roundOf_rat b hb) j i]
  congr 1
  simp [seqN, j.isLt]

theorem pay_ref (hm : 0 < m) (n : ℕ) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (p : Fin n → ℚ)
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    (certMech m).pay (fun i => (b i : ℝ)) n (fun j => (p j : ℝ)) i =
      ((qPay m n b p i.val : ℚ) : ℝ) := by
  have hb' : ∀ i, 0 < (fun i => (b i : ℝ)) i := fun i => by simp only; exact_mod_cast hb i
  have hp' : ∀ j, 0 < (fun j => (p j : ℝ)) j := fun j => by simp only; exact_mod_cast hp j
  have H := pay_closed_pub hm _ hb' n _ hp' i
  simp only at H
  rw [H]
  have hbi : extN b i.val = b i := by simp [extN, i.isLt]
  have hc : (1 : ℝ) / (b i : ℝ) = ((1 / extN b i.val : ℚ) : ℝ) := by rw [hbi]; push_cast; rfl
  have hcpos : (0 : ℚ) < 1 / extN b i.val := by rw [hbi]; exact one_div_pos.mpr (hb i)
  have hLc : atLoad (certAlg (m := m)) (fun i => (b i : ℝ)) (fun j => (p j : ℝ)) i
      (1 / (b i : ℝ)) = ((qL m (rsbN b) (seqN p) n i.val : ℚ) : ℝ) := by
    unfold atLoad
    have : Function.update (fun i => (b i : ℝ)) i (1 / (1 / (b i : ℝ))) = fun i => (b i : ℝ) := by
      rw [one_div_one_div]; exact Function.update_eq_self i _
    rw [this, expLoad_ref hm b hb p hp i]
  rw [hLc, hc, int_clog_cast _ hcpos]
  unfold qPay
  push_cast
  congr 1
  split_ifs with h1 h2 h2
  · push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [atLoad_ref hm b hb p hp i]
  · exfalso; apply h2
    have : ((1 : ℚ) : ℝ) ≤ ((1 / extN b i.val : ℚ) : ℝ) := by push_cast; exact h1
    exact_mod_cast this
  · exfalso; apply h1
    have : ((1 : ℚ) : ℝ) ≤ ((1 / extN b i.val : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at this; exact this
  · push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [atLoad_ref hm b hb p hp i, neg_neg]

end CMProof

end

-- ===== Solutions.Work.RamQL =====
section
/-!
# `qLLoop`: the expected load `qL m sb P n i` of machine `i` (register 110)

Inputs: `r10 = m`, `r100 = n`, `r101 = i`, `r14 = K = numGroups m`; sizes `P l` at `8l+1`,
rounded speeds `sb k` at `8k+3`. Recomputes `top = pmax sb m` into `r13`, then for each job
`j < n` runs `jobCore` (with `r11 = j`) and adds `P j · [thr ≤ sb i] sb i / S` to `r110`.
Clobbers `11, 13, 15..18, 20, 41..52, 110, 111`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof OnlineSelfishLB

namespace RamKit

def qfE : Ex := .sub (.r 17) (.ld (addrE 8 3 101))
def qfF : Ex := .add (.r 110) (.mul (.ld (addrE 8 1 111)) (.div (.ld (addrE 8 3 101)) (.r 18)))

def qlBody : St := .seq (sSet 11 (.r 111)) (.seq jobCore (sIf qfE (sSet 110 qfF) (.code [])))

def qLLoop : St := .seq (sSet 110 (.c 0)) (.seq topLoop (sFor 111 100 qlBody))

/-- Registers kept by `qLLoop`. -/
def qlKeep (x : ℕ) : Prop := x ≠ 11 ∧ x ≠ 13 ∧ jcKeep x ∧ (x < 110 ∨ 115 < x)

theorem qL_cost_aux (B n : ℕ) (hn : n ≤ B) (W Bd : ℕ) (hW : W = 12 * (B + 1) ^ 3 + 20)
    (hBd : Bd = (2 * W + 6) + (B + 3) ^ 2 * (5000 * (10 * B + 22) ^ 3) + 35 * (2 * W + 6) + W + 7) :
    (2 * W + 6) + 1000 * (B + 1) ^ 3 + (n * (Bd + 4 * Nat.size n + 26) + 3 * Nat.size n + 11) ≤
      10000000 * (B + 3) ^ 6 := by
  have hs : Nat.size n ≤ n := size_le_self n
  obtain ⟨X, hX⟩ : ∃ X, X = B + 3 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by omega
  obtain ⟨Jc, hJc⟩ : ∃ Jc, Jc = (B + 3) ^ 2 * (5000 * (10 * B + 22) ^ 3) := ⟨_, rfl⟩
  rw [← hJc] at hBd
  obtain ⟨Y3, hY3⟩ : ∃ Y, Y = X ^ 3 := ⟨_, rfl⟩
  obtain ⟨Y5, hY5⟩ : ∃ Y, Y = X ^ 5 := ⟨_, rfl⟩
  obtain ⟨Y6, hY6⟩ : ∃ Y, Y = X ^ 6 := ⟨_, rfl⟩
  have hB1 : (B + 1) ^ 3 ≤ Y3 := by rw [hY3]; exact Nat.pow_le_pow_left (by omega) 3
  have h22 : (10 * B + 22) ^ 3 ≤ 1000 * X ^ 3 := by
    have : (10 * B + 22) ^ 3 ≤ (10 * X) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have e : (10 * X) ^ 3 = 1000 * X ^ 3 := by ring
    omega
  have hjc : Jc ≤ 5000000 * Y5 := by
    rw [hJc, hY5, ← hX]
    calc X ^ 2 * (5000 * (10 * B + 22) ^ 3) ≤ X ^ 2 * (5000 * (1000 * X ^ 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h22)
      _ = 5000000 * X ^ 5 := by ring
  have h35 : Y3 ≤ Y5 := by rw [hY3, hY5]; exact Nat.pow_le_pow_right hX1 (by norm_num)
  have h56 : Y5 ≤ Y6 := by rw [hY5, hY6]; exact Nat.pow_le_pow_right hX1 (by norm_num)
  have hXX : X ≤ Y3 := by rw [hY3]; exact Nat.le_self_pow (by norm_num) X
  have hnX : n ≤ X := by omega
  have hBd' : Bd + 4 * Nat.size n + 26 ≤ 6000000 * Y5 := by omega
  have e1 : n * (Bd + 4 * Nat.size n + 26) ≤ X * (6000000 * Y5) := Nat.mul_le_mul hnX hBd'
  have e2 : X * (6000000 * Y5) = 6000000 * Y6 := by rw [hY5, hY6]; ring
  have hgoal : 10000000 * (B + 3) ^ 6 = 10000000 * Y6 := by rw [hY6, hX]
  rw [hgoal]
  omega

theorem qL_size (m n B : ℕ) (sb P : ℕ → ℚ) (i : ℕ) (hmB : m ≤ B) (hnB : n ≤ B)
    (hPB : ∀ l < n, ratSize (P l) ≤ B) (hsbB : ∀ k < m, ratSize (sb k) ≤ B) (hi : i < m) (k : ℕ)
    (hk : k ≤ n) :
    ratSize (∑ j ∈ Finset.range k, P j * qFrac m sb P j i) ≤ 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 := by
  have hT : ∀ j < k, ratSize (P j * qFrac m sb P j i) ≤ 2 * (B * B) + 2 * B + 3 := by
    intro j hj
    refine (ratSize_mul_le _ _).trans ?_
    have h1 := hPB j (by omega)
    have h2 : ratSize (qFrac m sb P j i) ≤ B + (2 * (m * B) + 3) := by
      unfold qFrac
      exact (ratSize_ite_le _ _).trans ((ratSize_div_le _ _).trans
        (Nat.add_le_add (hsbB i hi) (qS_size m sb B hsbB _)))
    have : m * B ≤ B * B := Nat.mul_le_mul_right _ hmB
    omega
  have := psum_size _ k _ hT
  have : k * (2 * (B * B) + 2 * B + 3) ≤ B * (2 * (B * B) + 2 * B + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem qLLoop_spec (inp : List Bool) (ω : ℕ → Bool) (m n i K B : ℕ) (sb P : ℕ → ℚ) (s : State)
    (h10 : s.regs 10 = m) (hm1 : 1 ≤ m) (hmB : m ≤ B) (h100 : s.regs 100 = n) (hnB : n ≤ B)
    (h101 : s.regs 101 = i) (hi : i < m) (h14 : s.regs 14 = K) (hK : K = numGroups m)
    (hK1 : 1 ≤ K) (hKB : K ≤ B)
    (hP : ∀ l < n, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPpos : ∀ l < n, 0 < P l)
    (hPB : ∀ l < n, ratSize (P l) ≤ B)
    (hsb : ∀ k < m, s.mem ((8 * k + 3 : ℕ) : ℤ) = sb k) (hsbpow : ∀ k < m, ∃ a : ℤ, sb k = 2 ^ a)
    (hsbB : ∀ k < m, ratSize (sb k) ≤ B)
    (hZ : ∀ j < n, 0 < j → qz0 m sb P j ≤ qZ m sb P j ∧
      qZ m sb P j ≤ qz0 m sb P j + (K - 1 : ℕ) ∧
      ∀ z, qz0 m sb P j ≤ z → (qOK2 m sb P j ((2 : ℚ) ^ z) ↔ qZ m sb P j ≤ z))
    (hh : s.halted = false) :
    ∃ s', Exec inp ω qLLoop s s' ∧ s'.regs 110 = qL m sb P n i ∧
      ratSize (qL m sb P n i) ≤ 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 ∧
      (∀ x < 1000, qlKeep x → s'.regs x = s.regs x) ∧ s'.mem = s.mem ∧ s'.inPos = s.inPos ∧
      s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 10000000 * (B + 3) ^ 6 := by
  subst hK
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W, hW⟩ : ∃ W, W = 12 * (B + 1) ^ 3 + 20 := ⟨_, rfl⟩
  have hB3 : B + 1 ≤ (B + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hBB : B * B ≤ (B + 1) ^ 3 := by
    have : B * B ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e : (B + 1) ^ 3 = (B + 1) * (B + 1) * (B + 1) := by ring
    have : (B + 1) * (B + 1) ≤ (B + 1) * (B + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hBBB : B * (2 * (B * B) + 2 * B + 3) ≤ 5 * (B + 1) ^ 3 := by
    have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
    have e2 : B * (2 * (B * B) + 2 * B + 3) = 2 * (B * B * B) + 2 * (B * B) + 3 * B := by ring
    omega
  have hqS : ∀ th, ratSize (qS m sb th) ≤ 2 * (B * B) + 3 := by
    intro th
    have := qS_size m sb B hsbB th
    have : m * B ≤ B * B := Nat.mul_le_mul_right _ hmB
    omega
  -- top
  have htop0 : 0 < pmax sb m := by
    have h0 := le_pmax sb m 0 (by omega)
    obtain ⟨a, ha⟩ := hsbpow 0 (by omega)
    have : (0 : ℚ) < sb 0 := by rw [ha]; positivity
    linarith
  have htopB : ratSize (pmax sb m) ≤ B := by
    rcases pmax_mem sb m with h | ⟨k, hk, he⟩
    · rw [h] at htop0; exact absurd htop0 (lt_irrefl 0)
    · rw [he]; exact hsbB k hk
  -- initial set
  have w0 : (Ex.c 0).wf TB := trivial
  obtain ⟨_, v0, rk0, m0, p0, o0, c0, h0, cost0⟩ := setS_spec inp ω 110 (.c 0) s w0 (hTB 110 (by norm_num))
  have cost0' : (setS inp ω 110 (.c 0) s).cost ≤ s.cost + 1 * (2 * W + 6) :=
    setS_cost_le inp ω 110 (.c 0) s w0 (hTB 110 (by norm_num)) W (by simp [ratSize_zero']; omega)
  obtain ⟨s1, e1, r13, rk1, m1, p1, o1, co1, hh1, cost1⟩ :=
    mxLoop_spec inp ω 3 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) m B sb (setS inp ω 110 (.c 0) s)
      (by rw [rk0 10 (hTB 10 (by norm_num)) (by norm_num), h10]) hmB
      (fun k hk => by rw [m0]; exact hsb k hk) hsbB (by rw [h0, hh])
  -- the loop
  let J : ℕ → State → Prop := fun k t =>
    t.regs 110 = ∑ j ∈ Finset.range k, P j * qFrac m sb P j i ∧ t.regs 13 = pmax sb m ∧
    (∀ x < 1000, qlKeep x → t.regs x = s.regs x) ∧ t.mem = s.mem ∧ t.inPos = s.inPos ∧
    t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 111 (J k) := by
    intro k a b ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp ho hc
    refine ⟨by rw [hr 110 (by norm_num) (by norm_num), j1], by rw [hr 13 (by norm_num) (by norm_num), j2],
      fun x hx hk => ?_, by rw [hm', j4], by rw [hp, j5], by rw [ho, j6], by rw [hc, j7]⟩
    have : x ≠ 111 := by
      intro h; subst h; exact absurd hk.2.2.2 (by norm_num)
    rw [hr x hx this, j3 x hx hk]
  have hJ0 : J 0 s1 := by
    refine ⟨?_, r13, fun x hx hk => ?_, by rw [m1, m0], by rw [p1, p0], by rw [o1, o0], by rw [co1, c0]⟩
    · rw [rk1 110 (by norm_num) (by norm_num) (by norm_num), v0]; simp
    · have h20 : x ≠ 20 := hk.2.2.1.2.2.2.2.1
      have h110 : x ≠ 110 := by intro h; subst h; exact absurd hk.2.2.2 (by norm_num)
      rw [rk1 x hx h20 hk.2.1, rk0 x (hTB x hx) h110]
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = (2 * W + 6) + (B + 3) ^ 2 * (5000 * (10 * B + 22) ^ 3) +
      35 * (2 * W + 6) + W + 7 := ⟨_, rfl⟩
  have hbody : ∀ k < n, ∀ t, J k t → t.halted = false → t.regs 111 = k → t.regs 100 = n →
      ∃ t', Exec inp ω qlBody t t' ∧ J (k + 1) t' ∧ t'.regs 111 = k ∧ t'.regs 100 = n ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h111 h100'
    have keep : ∀ x < 1000, qlKeep x → t.regs x = s.regs x := j3
    have t10 : t.regs 10 = m := by
      rw [keep 10 (by norm_num) (by simp [qlKeep, jcKeep]), h10]
    have t14 : t.regs 14 = (numGroups m : ℚ) := by
      rw [keep 14 (by norm_num) (by simp [qlKeep, jcKeep]), h14]
    have t101 : t.regs 101 = i := by
      rw [keep 101 (by norm_num) (by simp [qlKeep, jcKeep]), h101]
    have wr : (Ex.r 111).wf TB := by simp [Ex.wf, hTB]
    obtain ⟨_, v11, rk11, mm11, pp11, oo11, cc11, hh11, _⟩ :=
      setS_spec inp ω 11 (.r 111) t wr (hTB 11 (by norm_num))
    set t1 := setS inp ω 11 (.r 111) t with ht1
    have cost11 : t1.cost ≤ t.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 11 (.r 111) t wr (hTB 11 (by norm_num)) W
        (by simp only [SzLe_r, h111]; have := ratSize_nat_small k; omega)
    have t1r : ∀ x < 1000, x ≠ 11 → t1.regs x = t.regs x := fun x hx a => rk11 x (hTB x hx) a
    obtain ⟨t2, e2, r15, r16, r17, r18, -, -, -, hthrB, hSB, fk2, cost2⟩ :=
      jobCore_spec inp ω m k (numGroups m) B (pmax sb m) P sb (qZ m sb P k) t1
        (by rw [t1r 10 (by norm_num) (by norm_num), t10])
        (by rw [v11, ev_r, h111])
        (by rw [t1r 13 (by norm_num) (by norm_num), j2])
        (by rw [t1r 14 (by norm_num) (by norm_num), t14]) rfl rfl hK1 hKB hmB (by omega)
        (fun l hl => by rw [mm11, j4]; exact hP l (by omega)) (fun l hl => hPB l (by omega))
        (fun l hl => hPpos l (by omega))
        (fun k' hk' => by rw [mm11, j4]; exact hsb k' hk') hsbB htopB htop0
        (fun hj => hZ k hk hj) (by rw [hh11, hth])
    have hlam : lamOf k (qZ m sb P k) = qLam m sb P k := by unfold qLam lamOf; rfl
    rw [hlam] at r17 r18 hthrB hSB
    obtain ⟨fk, fm, fp, fo, fc, fh⟩ := fk2
    have t2r : ∀ x < 1000, x ≠ 11 → jcKeep x → t2.regs x = t.regs x := fun x hx a b => by
      rw [fk x hx b, t1r x hx a]
    have t2_101 : t2.regs 101 = i := by
      rw [t2r 101 (by norm_num) (by norm_num) (by simp [jcKeep]), t101]
    have t2_111 : t2.regs 111 = k := by
      rw [t2r 111 (by norm_num) (by norm_num) (by simp [jcKeep]), h111]
    have t2_110 : t2.regs 110 = ∑ j ∈ Finset.range k, P j * qFrac m sb P j i := by
      rw [t2r 110 (by norm_num) (by norm_num) (by simp [jcKeep]), j1]
    have t2mem : t2.mem = s.mem := by rw [fm, mm11, j4]
    set thr := qr (pmax sb m) (qLevAux (pmax sb m) (qLam m sb P k) (P k) (numGroups m)) with hthr
    -- reads
    obtain ⟨lsb, lsbz⟩ := ld_addr t2 8 3 101 i (sb i) W t2_101 (by norm_num) (by omega)
      (by rw [t2mem]; exact hsb i hi) (by have := hsbB i hi; omega)
    obtain ⟨lP, lPz⟩ := ld_addr t2 8 1 111 k (P k) W t2_111 (by norm_num) (by omega)
      (by rw [t2mem]; exact hP k hk) (by have := hPB k hk; omega)
    have hsum := qL_size m n B sb P i hmB hnB hPB hsbB hi k hk.le
    have hsbi := hsbB i hi
    have hPk := hPB k hk
    have hS := hqS thr
    have hdiv : ratSize (sb i / qS m sb thr) ≤ B + (2 * (B * B) + 3) :=
      (ratSize_div_le _ _).trans (by omega)
    have hmul : ratSize (P k * (sb i / qS m sb thr)) ≤ B + (B + (2 * (B * B) + 3)) :=
      (ratSize_mul_le _ _).trans (by omega)
    have wE : qfE.wf TB := by simp (maxDischargeDepth := 8) [qfE, addrE, Ex.wf, hTB]
    have wF : qfF.wf TB := by simp (maxDischargeDepth := 8) [qfF, addrE, Ex.wf, hTB]
    have evE : qfE.ev t2 = thr - sb i := by rw [qfE, ev_sub, ev_r, r17, lsb]
    have evF : qfF.ev t2 = (∑ j ∈ Finset.range k, P j * qFrac m sb P j i) +
        P k * (sb i / qS m sb thr) := by
      rw [qfF, ev_add, ev_mul, ev_div, ev_r, ev_r, t2_110, lP, lsb, r18]
    obtain ⟨t3, e3, v3, f3, m3, p3, o3, co3, hh3, cost3⟩ := ifSet_spec inp ω qfE qfF 110 wE wF
      (by norm_num) t2 (by rw [fh, hh11, hth]) W
      (by rw [qfE, SzLe_sub]
          exact ⟨by rw [SzLe_r, r17]; omega, lsbz, by rw [ev_r, r17]; omega, by rw [lsb]; omega⟩)
      (by rw [evE]; have := ratSize_sub_le thr (sb i); omega)
      (by rw [qfF, SzLe_add, SzLe_mul, SzLe_div]
          refine ⟨by rw [SzLe_r, t2_110]; omega,
            ⟨lPz, ⟨lsbz, by rw [SzLe_r, r18]; omega, by rw [lsb]; omega, by rw [ev_r, r18]; omega⟩,
              by rw [lP]; omega, by rw [ev_div, lsb, ev_r, r18]; omega⟩,
            by rw [ev_r, t2_110]; omega, ?_⟩
          rw [ev_mul, ev_div, lP, lsb, ev_r, r18]; omega)
    refine ⟨t3, Exec.seq (exec_set 11 _ t wr (hTB 11 (by norm_num))) (Exec.seq e2 e3),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [v3, evE, evF, Finset.sum_range_succ]
      have hq : qFrac m sb P k i = if thr ≤ sb i then sb i / qS m sb thr else 0 := rfl
      rw [hq]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (by linarith : thr ≤ sb i) h2
      · exact absurd (by linarith : thr - sb i ≤ 0) h1
      · rw [t2_110, mul_zero, add_zero]
    · rw [f3 13 (by norm_num) (by norm_num), t2r 13 (by norm_num) (by norm_num) (by simp [jcKeep]), j2]
    · intro x hx hk'
      have h110 : x ≠ 110 := by intro h; subst h; exact absurd hk'.2.2.2 (by norm_num)
      rw [f3 x hx h110, t2r x hx hk'.1 hk'.2.2.1, keep x hx hk']
    · rw [m3, t2mem]
    · rw [p3, fp, pp11, j5]
    · rw [o3, fo, oo11, j6]
    · rw [co3, fc, cc11, j7]
    · rw [f3 111 (by norm_num) (by norm_num), t2_111]
    · rw [f3 100 (by norm_num) (by norm_num), t2r 100 (by norm_num) (by norm_num) (by simp [jcKeep]),
        h100']
    · have n3 : qfE.nodes + qfF.nodes = 35 := by decide
      rw [n3] at cost3
      rw [hBd]; omega
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 111 100 (by norm_num) (by norm_num) (by norm_num) n qlBody J Bd hst
      hbody s1 hJ0 hh1
      (by rw [rk1 100 (by norm_num) (by norm_num) (by norm_num),
            rk0 100 (hTB 100 (by norm_num)) (by norm_num), h100])
  have hh' : s'.halted = false := by rw [ex.halted, hh1]
  refine ⟨s', .seq (exec_set 110 _ s w0 (hTB 110 (by norm_num))) (.seq e1 ex), by rw [j1]; rfl,
    qL_size m n B sb P i hmB hnB hPB hsbB hi n le_rfl, j3, j4, j5, j6, j7, hh', ?_⟩
  have := qL_cost_aux B n hnB W Bd hW hBd
  omega

end RamKit

end

-- ===== Solutions.Work.PayMath =====
section
/-!
# Arithmetic facts for the payment program
-/

open OnlineSelfishLB CMProof

namespace PayMath

theorem roundOf_upd {m : ℕ} (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (i : Fin m) (z : ℤ) :
    RoundOf m (Function.update (fun k => (b k : ℝ)) i ((2 : ℝ) ^ z))
      (sbUpd (rsbN b) i.val ((2 : ℚ) ^ z)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; positivity
    · simp only [Function.update_of_ne hk]; exact_mod_cast hb k
  · by_cases hk : k = i
    · subst hk
      simp only [sbUpd, if_true, Function.update_self, roundSpeed]
      have hl : Int.log 2 ((2 : ℝ) ^ z) = z := by
        have := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) z; simpa using this
      rw [hl]; push_cast; rfl
    · have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
      simp only [sbUpd, if_neg hk', Function.update_of_ne hk]
      exact (roundOf_rat b hb).2 k

theorem hZ_of_round {m : ℕ} (hm : 0 < m) (β : Fin m → ℝ) (sb P : ℕ → ℚ) (h : RoundOf m β sb)
    (hsbpos : ∀ i < m, 0 < sb i) (j : ℕ) (hP : ∀ l < j, 0 < P l) :
    0 < j → qz0 m sb P j ≤ qZ m sb P j ∧ qZ m sb P j ≤ qz0 m sb P j + (numGroups m - 1 : ℕ) ∧
      ∀ z, qz0 m sb P j ≤ z → (qOK2 m sb P j ((2 : ℚ) ^ z) ↔ qZ m sb P j ≤ z) := by
  intro hj
  have htop0 : 0 < pmax sb m := by
    have := le_pmax sb m 0 hm; linarith [hsbpos 0 hm]
  have hb' := qZ_bounds hm β sb P h j hj hP htop0 (fun i hi => (hsbpos i hi).le)
  refine ⟨hb'.1, hb'.2, fun z hz => ?_⟩
  exact (qOK_iff_qOK2 m sb P j hj (hP 0 hj) htop0 z hz).symm.trans (qOK_iff hm β sb P h j hj hP z)

theorem count_clog (v : ℚ) (hv : 0 < v) (k : ℕ) (h1 : v ≤ 2 ^ k)
    (h2 : ∀ k' < k, (2 : ℚ) ^ k' < v) : k = (Int.clog 2 v).toNat := by
  have hc : Int.clog 2 v ≤ k := by
    have := (Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) (by norm_num) hv (x := (k : ℤ))).mp
      (by push_cast; exact_mod_cast h1)
    exact this
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; omega
  · have h3 := h2 (k - 1) (by omega)
    have h4 : ¬ Int.clog 2 v ≤ ((k - 1 : ℕ) : ℤ) := by
      intro hle
      have := (Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) (by norm_num) hv
        (x := ((k - 1 : ℕ) : ℤ))).mpr hle
      push_cast at this
      rw [zpow_natCast] at this
      linarith
    omega

theorem count_log (b : ℚ) (hb : 0 < b) (k : ℕ) (h1 : b < 2 ^ k)
    (h2 : ∀ k' < k, (2 : ℚ) ^ k' ≤ b) : k = (1 - Int.clog 2 (1 / b)).toNat := by
  rw [one_div, Int.clog_inv, sub_neg_eq_add]
  have hc : Int.log 2 b < k := by
    have := (Int.lt_zpow_iff_log_lt (R := ℚ) (b := 2) (by norm_num) hb (x := (k : ℤ))).mp
      (by rw [zpow_natCast]; exact h1)
    exact this
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; omega
  · have h3 := h2 (k - 1) (by omega)
    have h4 : ((k - 1 : ℕ) : ℤ) ≤ Int.log 2 b :=
      (Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by norm_num) hb).mp (by rw [zpow_natCast]; exact h3)
    omega

/-- The floor test of the second counting loop. -/
theorem floor_test (b : ℚ) (k : ℕ) :
    (0 < ((⌊b⌋ : ℚ) + 1) - (2 : ℚ) ^ k) ↔ (2 : ℚ) ^ k ≤ b := by
  constructor
  · intro h
    have h1 : ((2 ^ k : ℕ) : ℤ) < ⌊b⌋ + 1 := by
      have : ((2 ^ k : ℕ) : ℚ) < (⌊b⌋ : ℚ) + 1 := by push_cast; linarith
      exact_mod_cast this
    have h2 : ((2 ^ k : ℕ) : ℤ) ≤ ⌊b⌋ := by omega
    have h3 := (Int.le_floor.mp h2)
    push_cast at h3; exact h3
  · intro h
    have h2 : ((2 ^ k : ℕ) : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by push_cast; exact h)
    have : ((2 ^ k : ℕ) : ℚ) ≤ (⌊b⌋ : ℚ) := by exact_mod_cast h2
    push_cast at this; linarith

theorem zpow_neg_succ (k : ℕ) : (2 : ℚ) ^ (-((k : ℤ) + 1)) = 1 / (2 * 2 ^ k) := by
  rw [zpow_neg, one_div, zpow_add_one₀ (by norm_num), zpow_natCast, mul_comm]

theorem zpow_succ' (k : ℕ) : (2 : ℚ) ^ ((k : ℤ) + 1) = 2 * 2 ^ k := by
  rw [zpow_add_one₀ (by norm_num), zpow_natCast]; ring

theorem zpow_neg' (k : ℕ) : (2 : ℚ) ^ (-(k : ℤ)) = 1 / 2 ^ k := by
  rw [zpow_neg, zpow_natCast, one_div]

theorem zpow_neg_sub (k : ℕ) : (2 : ℚ) ^ (-(k : ℤ) - 1) = 1 / (2 * 2 ^ k) := by
  rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, zpow_neg_succ]

theorem qPay_A {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ) (i : ℕ) (hx : 1 ≤ 1 / extN b i) :
    qPay m n b p i = (1 / extN b i) * qL m (rsbN b) (seqN p) n i -
      ∑ k ∈ Finset.range (Int.clog 2 (1 / extN b i)).toNat,
        qL m (sbUpd (rsbN b) i (1 / (2 * 2 ^ k))) (seqN p) n i *
          ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k) := by
  unfold qPay
  rw [if_pos hx]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [zpow_neg_succ, zpow_succ', zpow_natCast, min_def]

theorem qPay_B {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ) (i : ℕ) (hx : ¬ 1 ≤ 1 / extN b i) :
    qPay m n b p i = (1 / extN b i) * qL m (rsbN b) (seqN p) n i +
      ∑ k ∈ Finset.range (1 - Int.clog 2 (1 / extN b i)).toNat,
        qL m (sbUpd (rsbN b) i (2 ^ k)) (seqN p) n i *
          (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i)) := by
  unfold qPay
  rw [if_neg hx, sub_neg_eq_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [zpow_natCast, zpow_neg', zpow_neg_sub, max_def]

theorem lt_two_pow_ratSize (q : ℚ) (hq : 0 < q) : q < 2 ^ BlottoFPTAS.Main.ratSize q := by
  have h1 := RamKit.lt_log_succ q hq
  have h2 := RamKit.log_natAbs_le q hq
  have h3 : (2 : ℚ) ^ (Int.log 2 q + 1) ≤ (2 : ℚ) ^ ((BlottoFPTAS.Main.ratSize q : ℕ) : ℤ) :=
    (RamKit.zpow_two_le_iff _ _).mpr (by omega)
  rw [zpow_natCast] at h3
  linarith

theorem floor_succ_le (q : ℚ) (hq : 0 < q) :
    (⌊q⌋ : ℚ) + 1 ≤ 2 ^ (BlottoFPTAS.Main.ratSize q + 1) := by
  have h1 := lt_two_pow_ratSize q hq
  have h2 : (⌊q⌋ : ℚ) ≤ q := Int.floor_le q
  have h3 : (1 : ℚ) ≤ 2 ^ BlottoFPTAS.Main.ratSize q := one_le_pow₀ (by norm_num)
  rw [pow_succ]; linarith

end PayMath

end

-- ===== Solutions.Work.RamCnt =====
section
/-!
# A counting loop: `r122 := k`, `r123 := 2^k` for the least `k` with `v ≤ 2^k`
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem Ex.SzLe_mono (e : Ex) (s : State) {W W' : ℕ} (h : e.SzLe s W) (hW : W ≤ W') :
    e.SzLe s W' := by
  induction e with
  | r k => simp only [Ex.SzLe] at h ⊢; omega
  | c q => simp only [Ex.SzLe] at h ⊢; omega
  | add a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | sub a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | mul a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | div a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | fl a iha => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, by omega⟩
  | gcd a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | ld a iha => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, by omega, by omega⟩

def cBody : St := .seq (sSet 123 (.add (.r 123) (.r 123))) (sSet 122 (.add (.r 122) (.c 1)))
def cntLoop (v : Ex) : St :=
  .seq (sSet 122 (.c 0)) (.seq (sSet 123 (.c 1)) (sWhile (.sub v (.r 123)) cBody))

theorem cnt_nat_le (k : ℕ) : ratSize (k : ℚ) ≤ k + 2 := by
  rw [ratSize_nat]; have : Nat.size k ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self; omega

theorem cntLoop_spec (inp : List Bool) (ω : ℕ → Bool) (v : Ex) (hv : v.wf TB) (V : ℚ) (n0 W : ℕ)
    (s : State)
    (hV : ∀ t : State, (∀ x < 1000, x ≠ 122 → x ≠ 123 → t.regs x = s.regs x) → t.mem = s.mem →
      v.ev t = V ∧ v.SzLe t W)
    (hVW : ratSize V ≤ W) (hVn : V ≤ 2 ^ n0) (hnW : n0 + 4 ≤ W) (hh : s.halted = false) :
    ∃ (s' : State) (k : ℕ), Exec inp ω (cntLoop v) s s' ∧ s'.regs 122 = k ∧
      s'.regs 123 = (2 : ℚ) ^ k ∧ V ≤ 2 ^ k ∧ (∀ k' < k, (2 : ℚ) ^ k' < V) ∧ k ≤ n0 ∧
      (∀ x < 1000, x ≠ 122 → x ≠ 123 → s'.regs x = s.regs x) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + (n0 + 3) * ((v.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W4, hW4⟩ : ∃ W4, W4 = 4 * W := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = (v.nodes + 12) * (2 * W4 + 6) + W4 + 20 := ⟨_, rfl⟩
  have wc : (Ex.sub v (.r 123)).wf TB := by
    simp only [Ex.wf] at hv ⊢; exact ⟨hv, hTB 123 (by norm_num)⟩
  have wa : (Ex.add (.r 123) (.r 123)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  have wb : (Ex.add (.r 122) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  have hpw : ∀ k ≤ n0 + 1, ratSize ((2 : ℚ) ^ k) ≤ W := fun k hk => by rw [ratSize_two_pow]; omega
  have hkW : ∀ k ≤ n0 + 1, ratSize (k : ℚ) ≤ W := fun k hk => by have := cnt_nat_le k; omega
  set s1 := setS inp ω 122 (.c 0) s with hs1
  set s2 := setS inp ω 123 (.c 1) s1 with hs2
  obtain ⟨_, v1, r1, m1, p1, o1, c1, h1, cost1⟩ := setS_spec inp ω 122 (.c 0) s (by simp [Ex.wf])
    (hTB 122 (by norm_num))
  obtain ⟨_, v2, r2, m2, p2, o2, c2, h2, cost2⟩ := setS_spec inp ω 123 (.c 1) s1 (by simp [Ex.wf])
    (hTB 123 (by norm_num))
  let I : ℕ → State → Prop := fun k t => k ≤ n0 ∧ t.regs 122 = (k : ℚ) ∧
    t.regs 123 = (2 : ℚ) ^ k ∧ (∀ k' < k, (2 : ℚ) ^ k' < V) ∧
    (∀ x < 1000, x ≠ 122 → x ≠ 123 → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false
  have hI0 : I 0 s2 := by
    refine ⟨by omega, ?_, ?_, fun k' hk' => absurd hk' (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs2, r2 122 (hTB 122 (by norm_num)) (by norm_num), v1]; simp
    · rw [hs2, v2]; simp
    · intro x hx a b
      rw [hs2, r2 x (hTB x hx) b, hs1, r1 x (hTB x hx) a]
    · rw [hs2, m2, m1]
    · rw [hs2, p2, p1]
    · rw [hs2, o2, o1]
    · rw [hs2, c2, c1]
    · rw [hs2, h2, h1, hh]
  have hcondP : ∀ k t, I k t → (condS inp ω (.sub v (.r 123)) t).cost ≤
      t.cost + (v.nodes + 3) * (2 * W4 + 6) + W4 + 1 := by
    intro k t ⟨hk, _, h123, _, hfr, hm, _⟩
    obtain ⟨hev, hsz⟩ := hV t hfr hm
    have hs : ratSize (V - 2 ^ k) ≤ W4 := by
      have := ratSize_sub_le V (2 ^ k); have := hpw k (by omega); omega
    have := condS_cost_le inp ω (.sub v (.r 123)) t wc W4
      (by simp only [SzLe_sub, SzLe_r, ev_r, h123, hev]
          exact ⟨Ex.SzLe_mono v t hsz (by omega), by have := hpw k (by omega); omega,
            by omega, by have := hpw k (by omega); omega⟩)
      (by simp only [ev_sub, ev_r, h123, hev]; exact hs)
    have hn : (Ex.sub v (.r 123)).nodes = v.nodes + 3 := by simp only [Ex.nodes]
    rw [hn] at this
    exact this
  have hcond : ∀ k t, I k t → (condS inp ω (.sub v (.r 123)) t).cost ≤ t.cost + Bd := by
    intro k t hI
    have := hcondP k t hI
    have : (v.nodes + 3) * (2 * W4 + 6) ≤ (v.nodes + 12) * (2 * W4 + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hstep : ∀ k t, I k t → t.halted = false → 0 < (Ex.sub v (.r 123)).ev t → k < n0 ∧
      ∃ t', Exec inp ω cBody (condS inp ω (.sub v (.r 123)) t) t' ∧ I (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hk, h122, h123, hlt, hfr, hm, hp, ho, hc, hth⟩ _ hgt
    obtain ⟨hev, hsz⟩ := hV t hfr hm
    simp only [ev_sub, ev_r, h123, hev] at hgt
    have hVk : (2 : ℚ) ^ k < V := by linarith
    have hkn : k < n0 := by
      by_contra hc'
      have : (2 : ℚ) ^ n0 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    refine ⟨hkn, ?_⟩
    set t0 := condS inp ω (.sub v (.r 123)) t with ht0
    set t1 := setS inp ω 123 (.add (.r 123) (.r 123)) t0 with ht1
    set t2 := setS inp ω 122 (.add (.r 122) (.c 1)) t1 with ht2
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ wc x hx
    have hex : Exec inp ω cBody t0 t2 :=
      Exec.seq (exec_set 123 _ t0 wa (hTB 123 (by norm_num)))
        (exec_set 122 _ t1 wb (hTB 122 (by norm_num)))
    have t0_123 : t0.regs 123 = (2 : ℚ) ^ k := by rw [e0 123 (hTB 123 (by norm_num)), h123]
    have t1_122 : t1.regs 122 = (k : ℚ) := by
      rw [ht1, setS_regs_ne _ _ _ _ _ wa (hTB 123 (by norm_num)) 122 (hTB 122 (by norm_num))
        (by norm_num), e0 122 (hTB 122 (by norm_num)), h122]
    have v123 : t2.regs 123 = (2 : ℚ) ^ (k + 1) := by
      rw [ht2, setS_regs_ne _ _ _ _ _ wb (hTB 122 (by norm_num)) 123 (hTB 123 (by norm_num))
        (by norm_num), ht1, setS_regs_self _ _ _ _ _ wa (hTB 123 (by norm_num))]
      simp only [ev_add, ev_r]; rw [t0_123]; ring
    have v122 : t2.regs 122 = ((k + 1 : ℕ) : ℚ) := by
      rw [ht2, setS_regs_self _ _ _ _ _ wb (hTB 122 (by norm_num))]
      simp only [ev_add, ev_r, ev_c]; rw [t1_122]; push_cast; ring
    have f2 : ∀ x < 1000, x ≠ 122 → x ≠ 123 → t2.regs x = t.regs x := by
      intro x hx a b
      rw [ht2, setS_regs_ne _ _ _ _ _ wb (hTB 122 (by norm_num)) x (hTB x hx) a,
        ht1, setS_regs_ne _ _ _ _ _ wa (hTB 123 (by norm_num)) x (hTB x hx) b, e0 x (hTB x hx)]
    have misc : t2.mem = t.mem ∧ t2.inPos = t.inPos ∧ t2.out = t.out ∧ t2.coins = t.coins ∧
        t2.halted = t.halted := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht2, ht1, ht0, hTB, wa, wb, wc]
    have c0 : t0.cost ≤ t.cost + (v.nodes + 3) * (2 * W4 + 6) + W4 + 1 :=
      hcondP k t ⟨hk, h122, h123, hlt, hfr, hm, hp, ho, hc, hth⟩
    have c1 : t1.cost ≤ t0.cost + 4 * (2 * W4 + 6) := by
      have := setS_cost_le inp ω 123 _ t0 wa (hTB 123 (by norm_num)) W4
        (by simp only [SzLe_add, SzLe_r, ev_r, t0_123]
            have h1 := hpw k (by omega)
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    have c2 : t2.cost ≤ t1.cost + 4 * (2 * W4 + 6) := by
      have := setS_cost_le inp ω 122 _ t1 wb (hTB 122 (by norm_num)) W4
        (by simp only [SzLe_add, SzLe_r, SzLe_c, ev_r, ev_c, t1_122, ratSize_one']
            have h1 := hkW k (by omega)
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2
    refine ⟨t2, hex, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), v122]
    · rw [jmp_regs _ _ (by norm_num), v123]
    · intro k' hk'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
      · exact hlt k' h
      · rw [h]; exact hVk
    · intro x hx a b; rw [jmp_regs _ _ hx, f2 x hx a b, hfr x hx a b]
    · rw [jmp_mem, misc.1, hm]
    · rw [jmp_inPos, misc.2.1, hp]
    · rw [jmp_out, misc.2.2.1, ho]
    · rw [jmp_coins, misc.2.2.2.1, hc]
    · rw [jmp_halted, misc.2.2.2.2, hth]
    · rw [jmp_cost']
      have : (v.nodes + 12) * (2 * W4 + 6) = (v.nodes + 3) * (2 * W4 + 6) + 9 * (2 * W4 + 6) := by
        ring
      omega
  obtain ⟨k, s0, hkn, hex, ⟨hk, h122, h123, hlt, hfr, hm, hp, ho, hc, hth⟩, hle, hcost⟩ :=
    while_cnt I (.sub v (.r 123)) wc cBody Bd n0 hstep hcond s2 hI0 (by rw [hs2, h2, h1, hh])
  obtain ⟨hev, -⟩ := hV s0 hfr hm
  simp only [ev_sub, ev_r, h123, hev] at hle
  refine ⟨condS inp ω (.sub v (.r 123)) s0, k,
    .seq (exec_set 122 _ s (by simp [Ex.wf]) (hTB 122 (by norm_num)))
      (.seq (exec_set 123 _ s1 (by simp [Ex.wf]) (hTB 123 (by norm_num))) hex),
    ?_, ?_, by linarith, hlt, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ wc 122 (hTB 122 (by norm_num)), h122]
  · rw [condS_regs _ _ _ _ wc 123 (hTB 123 (by norm_num)), h123]
  · intro x hx a b; rw [condS_regs _ _ _ _ wc x (hTB x hx), hfr x hx a b]
  · rw [condS_mem _ _ _ _ wc, hm]
  · rw [condS_inPos _ _ _ _ wc, hp]
  · rw [condS_out _ _ _ _ wc, ho]
  · rw [condS_coins _ _ _ _ wc, hc]
  · rw [condS_halted _ _ _ _ wc, hth]
  · have e1 : s2.cost ≤ s.cost + 2 * (2 * W4 + 6) := by
      have cost1' : s1.cost = s.cost + (Ex.c 0).cost s := by rw [hs1, cost1]
      rw [hs2, cost2]
      have a1 : (Ex.c 0).cost s ≤ 1 * (2 * W4 + 6) :=
        Ex.cost_le (Ex.c 0) s W4 (by simp [ratSize_zero']; omega)
      have a2 : (Ex.c 1).cost s1 ≤ 1 * (2 * W4 + 6) :=
        Ex.cost_le (Ex.c 1) s1 W4 (by simp [ratSize_one']; omega)
      omega
    have hk' : (k + 1) * Bd ≤ (n0 + 1) * Bd := Nat.mul_le_mul_right _ (by omega)
    have : (n0 + 3) * Bd = (n0 + 1) * Bd + 2 * Bd := by ring
    rw [← hW4, ← hBd]
    have : 2 * W4 + 6 ≤ (v.nodes + 12) * (2 * W4 + 6) := Nat.le_mul_of_pos_left _ (by omega)
    omega

end RamKit

end

-- ===== Solutions.Work.RamPaySum =====
section
/-!
# The threshold sums of the payment formula

`sumA` / `sumB` accumulate in `r125` the sums `accA` / `accB` over `k < c` (`c = r122`), where
the `k`-th term runs `qLLoop` with the rounded speed of machine `i = r101` replaced by
`2^{-(k+1)}` (resp. `2^k`). `r124` holds `2^k`, `r126` is scratch, `r127` the loop index.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof OnlineSelfishLB

namespace RamKit

def xE : Ex := .div (.c 1) (.ld (addrE 8 0 101))
def psBodyA : St :=
  .seq (sStore (addrE 8 3 101) (.div (.c 1) (.add (.r 124) (.r 124))))
  (.seq qLLoop
  (.seq (sSet 126 (.add (.r 124) (.r 124)))
  (.seq (sIf (.sub xE (.add (.r 124) (.r 124))) (sSet 126 xE) (.code []))
  (.seq (sSet 125 (.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))))
  (sSet 124 (.add (.r 124) (.r 124)))))))
def sumA : St := .seq (sSet 125 (.c 0)) (.seq (sSet 124 (.c 1)) (sFor 127 122 psBodyA))
def psBodyB : St :=
  .seq (sStore (addrE 8 3 101) (.r 124))
  (.seq qLLoop
  (.seq (sSet 126 xE)
  (.seq (sIf (.sub xE (.div (.c 1) (.add (.r 124) (.r 124))))
      (sSet 126 (.div (.c 1) (.add (.r 124) (.r 124)))) (.code []))
  (.seq (sSet 125 (.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))))
  (sSet 124 (.add (.r 124) (.r 124)))))))
def sumB : St := .seq (sSet 125 (.c 0)) (.seq (sSet 124 (.c 1)) (sFor 127 122 psBodyB))
def psKeep (x : ℕ) : Prop := qlKeep x ∧ (x < 124 ∨ 127 < x)

noncomputable def accA (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) (i c : ℕ) : ℚ :=
  ∑ k ∈ Finset.range c, qL m (sbUpd (rsbN b) i (1 / (2 * 2 ^ k))) (seqN p) n i *
    ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k)
noncomputable def accB (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) (i c : ℕ) : ℚ :=
  ∑ k ∈ Finset.range c, qL m (sbUpd (rsbN b) i (2 ^ k)) (seqN p) n i *
    (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i))

theorem addr_SzLe (t : State) (stride off ir i W : ℕ) (hi : t.regs ir = i) (hs : 1 ≤ stride)
    (hW : stride * i + off + stride + 2 ≤ W) :
    (addrE stride off ir).SzLe t W ∧ ratSize ((addrE stride off ir).ev t) ≤ W := by
  have hav := addrE_ev stride off ir t i hi
  have h1 := ratSize_nat_small stride
  have h2 := ratSize_nat_small i
  have h3 := ratSize_nat_small off
  have h4 := ratSize_nat_small (stride * i)
  have h5 := ratSize_nat_small (stride * i + off)
  refine ⟨?_, by rw [hav]; omega⟩
  simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, hi]
  rw [← Nat.cast_mul]
  have : i ≤ stride * i := Nat.le_mul_of_pos_left i hs
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

theorem opCost_le (e : Ex) (s : State) (c : ℕ) : e.opCost s c ≤ c := by
  unfold Ex.opCost; split_ifs <;> omega

theorem store_cost_le (inp : List Bool) (ω : ℕ → Bool) (a v : Ex) (s : State) (ha : a.wf TB)
    (hv : v.wf TB) (W : ℕ) (haW : a.SzLe s W) (hvW : v.SzLe s W) (haW' : ratSize (a.ev s) ≤ W)
    (hvW' : ratSize (v.ev s) ≤ W) :
    (storeS inp ω a v s).cost ≤ s.cost + (a.nodes + v.nodes) * (2 * W + 6) + 2 * W + 1 := by
  rw [(storeS_spec inp ω a v s ha hv).2.2.2.2.2.2.2]
  have := opCost_le a s (a.cost s)
  have := opCost_le v s (v.cost s)
  have := Ex.cost_le a s W haW
  have := Ex.cost_le v s W hvW
  have : (a.nodes + v.nodes) * (2 * W + 6) = a.nodes * (2 * W + 6) + v.nodes * (2 * W + 6) := by ring
  omega

theorem numGroups_le (m : ℕ) (hm : 1 ≤ m) : 1 ≤ numGroups m ∧ numGroups m ≤ m := by
  unfold numGroups
  have := Nat.log_lt_self 2 (show m ≠ 0 by omega)
  omega

/-- `qLLoop` with the rounded speed of machine `i` replaced by `2^z`. -/
theorem qLupd_spec (inp : List Bool) (ω : ℕ → Bool) (m n i B : ℕ) (b : Fin m → ℚ)
    (hb : ∀ k, 0 < b k) (p : Fin n → ℚ) (hp : ∀ l, 0 < p l) (z : ℤ) (t : State)
    (h10 : t.regs 10 = m) (hm1 : 1 ≤ m) (hmB : m ≤ B) (h100 : t.regs 100 = n) (hnB : n ≤ B)
    (h101 : t.regs 101 = i) (hi : i < m) (h14 : t.regs 14 = (numGroups m : ℚ))
    (hP : ∀ l < n, t.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hsb : ∀ k < m, t.mem ((8 * k + 3 : ℕ) : ℤ) = sbUpd (rsbN b) i ((2 : ℚ) ^ z) k)
    (hsbB : ∀ k < m, ratSize (rsbN b k) ≤ B) (hzB : z.natAbs + 3 ≤ B)
    (hpB : ∀ l, ratSize (p l) ≤ B) (hh : t.halted = false) :
    ∃ t', Exec inp ω qLLoop t t' ∧
      t'.regs 110 = qL m (sbUpd (rsbN b) i ((2 : ℚ) ^ z)) (seqN p) n i ∧
      ratSize (qL m (sbUpd (rsbN b) i ((2 : ℚ) ^ z)) (seqN p) n i) ≤
        2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 ∧
      (∀ x < 1000, qlKeep x → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧ t'.inPos = t.inPos ∧
      t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + 10000000 * (B + 3) ^ 6 := by
  obtain ⟨hK1, hKm⟩ := numGroups_le m hm1
  have hsbpos : ∀ k < m, 0 < sbUpd (rsbN b) i ((2 : ℚ) ^ z) k := by
    intro k _; unfold sbUpd; split_ifs
    · positivity
    · exact rsbN_pos b k
  have hPpos : ∀ l < n, 0 < seqN p l := by
    intro l hl; simp only [seqN, dif_pos hl]; exact hp _
  exact qLLoop_spec inp ω m n i (numGroups m) B (sbUpd (rsbN b) i ((2 : ℚ) ^ z)) (seqN p) t h10 hm1
    hmB h100 hnB h101 hi h14 rfl hK1 (by omega) hP hPpos
    (fun l hl => by simp only [seqN, dif_pos hl]; exact hpB _)
    hsb
    (fun k _ => by
      unfold sbUpd; split_ifs
      · exact ⟨z, rfl⟩
      · exact ⟨Int.log 2 (extN b k), rfl⟩)
    (fun k hk => by
      unfold sbUpd; split_ifs
      · rw [ratSize_two_zpow]; exact hzB
      · exact hsbB k hk)
    (fun j hj hj0 => PayMath.hZ_of_round (by omega) _ _ _ (PayMath.roundOf_upd b hb ⟨i, hi⟩ z)
      hsbpos j (fun l hl => hPpos l (by omega)) hj0)
    hh

/-- Polynomial size bound of the accumulated sums. -/
def psAcc (B : ℕ) : ℕ := 2 * (B * (2 * (B * (2 * (B * B) + 2 * B + 3)) + 4 * B + 15)) + 3

theorem ps_cost_aux (B c W Bd : ℕ) (hcB : c + 6 ≤ B)
    (hW : W = 2 * (psAcc B + (2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 + 4 * B + 12)) + 10 * B + 20)
    (hBd : Bd = 10000000 * (B + 3) ^ 6 + 66 * (2 * W + 6)) :
    2 * (2 * W + 6) + (c * (Bd + 4 * Nat.size c + 26) + 3 * Nat.size c + 11) ≤
      20000000 * (B + 3) ^ 7 := by
  have hs : Nat.size c ≤ c := size_le_self c
  obtain ⟨X, hX⟩ : ∃ X, X = B + 3 := ⟨_, rfl⟩
  have hW16 : W ≤ 16 * X ^ 4 := by
    have e : W = 16 * (B * B * B * B) + 24 * (B * B * B) + 48 * (B * B) + 90 * B + 56 := by
      rw [hW]; unfold psAcc; ring
    have e4 : X ^ 4 = B * B * B * B + 12 * (B * B * B) + 54 * (B * B) + 108 * B + 81 := by
      rw [hX]; ring
    omega
  obtain ⟨Y4, hY4⟩ : ∃ Y, Y = X ^ 4 := ⟨_, rfl⟩
  obtain ⟨Y6, hY6⟩ : ∃ Y, Y = X ^ 6 := ⟨_, rfl⟩
  obtain ⟨Y7, hY7⟩ : ∃ Y, Y = X ^ 7 := ⟨_, rfl⟩
  have hX1 : 3 ≤ X := by omega
  have h81 : 81 ≤ Y4 := by
    rw [hY4]; have := Nat.pow_le_pow_left hX1 4; norm_num at this; exact this
  have h46 : Y4 ≤ Y6 := by rw [hY4, hY6]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hXY6 : X ≤ Y6 := by rw [hY6]; exact Nat.le_self_pow (by norm_num) X
  have hXY7 : X ≤ Y7 := by rw [hY7]; exact Nat.le_self_pow (by norm_num) X
  have h67 : Y6 ≤ Y7 := by rw [hY6, hY7]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hBd' : Bd + 4 * Nat.size c + 26 ≤ 10002300 * Y6 := by
    rw [hBd, ← hX, ← hY6]; omega
  have e1 : c * (Bd + 4 * Nat.size c + 26) ≤ X * (10002300 * Y6) := Nat.mul_le_mul (by omega) hBd'
  have e2 : X * (10002300 * Y6) = 10002300 * Y7 := by rw [hY6, hY7]; ring
  have hgoal : 20000000 * (B + 3) ^ 7 = 20000000 * Y7 := by rw [hY7, hX]
  rw [hgoal]
  omega

theorem sumA_spec (inp : List Bool) (ω : ℕ → Bool) (m n i c B : ℕ) (b : Fin m → ℚ)
    (hb : ∀ k, 0 < b k) (p : Fin n → ℚ) (hp : ∀ l, 0 < p l) (s : State)
    (h10 : s.regs 10 = m) (hm1 : 1 ≤ m) (h100 : s.regs 100 = n) (h101 : s.regs 101 = i)
    (hi : i < m) (h14 : s.regs 14 = (numGroups m : ℚ)) (h122 : s.regs 122 = c)
    (hP : ∀ l < n, s.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hsb : ∀ k < m, k ≠ i → s.mem ((8 * k + 3 : ℕ) : ℤ) = rsbN b k)
    (hbm : s.mem ((8 * i : ℕ) : ℤ) = extN b i)
    (hmB : m ≤ B) (hnB : n ≤ B) (hcB : c + 6 ≤ B) (hsbB : ∀ k < m, ratSize (rsbN b k) ≤ B)
    (hpB : ∀ l, ratSize (p l) ≤ B) (hbB : ratSize (extN b i) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω sumA s s' ∧ s'.regs 125 = accA m n b p i c ∧
      ratSize (accA m n b p i c) ≤ psAcc B ∧
      (∀ x < 1000, psKeep x → s'.regs x = s.regs x) ∧
      (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → s'.mem z = s.mem z) ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 20000000 * (B + 3) ^ 7 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨QL, hQL⟩ : ∃ Q, Q = 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = QL + 4 * B + 12 := ⟨_, rfl⟩
  have hAC : psAcc B = 2 * (B * T) + 3 := by
    unfold psAcc; rw [hT, hQL]; ring
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (psAcc B + T) + 10 * B + 20 := ⟨_, rfl⟩
  have hx : ratSize (1 / extN b i) ≤ B + 3 := by
    have := ratSize_div_le 1 (extN b i); rw [ratSize_one'] at this; omega
  have hpw : ∀ k, k < c → ratSize ((2 : ℚ) ^ k) ≤ B ∧ ratSize ((2 : ℚ) ^ k + 2 ^ k) ≤ B ∧
      ratSize ((2 : ℚ) * 2 ^ k) ≤ B := by
    intro k hk
    have e : (2 : ℚ) ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [e, e2, ratSize_two_pow, ratSize_two_pow]; omega
  have hqL : ∀ v : ℚ, ratSize v ≤ B → ratSize (qL m (sbUpd (rsbN b) i v) (seqN p) n i) ≤ QL := by
    intro v hv
    rw [hQL]
    exact qL_size m n B _ _ i hmB hnB (fun l hl => by simp only [seqN, dif_pos hl]; exact hpB _)
      (fun k hk => by unfold sbUpd; split_ifs; exacts [hv, hsbB k hk]) hi n le_rfl
  have hterm : ∀ k < c, ratSize (qL m (sbUpd (rsbN b) i (1 / (2 * 2 ^ k))) (seqN p) n i *
      ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k)) ≤ T := by
    intro k hk
    obtain ⟨h1, -, h3⟩ := hpw k hk
    have hv : ratSize ((1 : ℚ) / (2 * 2 ^ k)) ≤ B := by
      have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
      have := ratSize_div_le 1 ((2 : ℚ) ^ (k + 1))
      rw [ratSize_one', ratSize_two_pow] at this; rw [e2]; omega
    have hq := hqL _ hv
    have hM : ratSize (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k) ≤ B + 3 := by
      split_ifs <;> omega
    have := ratSize_sub_le (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k) (2 ^ k)
    have := ratSize_mul_le (qL m (sbUpd (rsbN b) i (1 / (2 * 2 ^ k))) (seqN p) n i)
      ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k)
    omega
  have hacc : ∀ k ≤ c, ratSize (accA m n b p i k) ≤ psAcc B := by
    intro k hk
    have := psum_size _ k T (fun j hj => hterm j (by omega))
    have : k * T ≤ B * T := Nat.mul_le_mul_right _ (by omega)
    unfold accA; omega
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 10000000 * (B + 3) ^ 6 + 66 * (2 * W + 6) := ⟨_, rfl⟩
  let J : ℕ → State → Prop := fun k t =>
    t.regs 124 = (2 : ℚ) ^ k ∧ t.regs 125 = accA m n b p i k ∧
    (∀ x < 1000, psKeep x → t.regs x = s.regs x) ∧
    (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → t.mem z = s.mem z) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 127 (J k) := by
    intro k a a' ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp' ho hc
    refine ⟨by rw [hr 124 (by norm_num) (by norm_num), j1],
      by rw [hr 125 (by norm_num) (by norm_num), j2], fun x hx hk => ?_,
      fun z hz => by rw [hm', j4 z hz], by rw [hp', j5], by rw [ho, j6], by rw [hc, j7]⟩
    have : x ≠ 127 := by rintro rfl; exact absurd hk.2 (by norm_num)
    rw [hr x hx this, j3 x hx hk]
  have hbody : ∀ k < c, ∀ t, J k t → t.halted = false → t.regs 127 = k → t.regs 122 = c →
      ∃ t', Exec inp ω psBodyA t t' ∧ J (k + 1) t' ∧ t'.regs 127 = k ∧ t'.regs 122 = c ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h127 h122'
    have t10 : t.regs 10 = m := by
      rw [j3 10 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h10]
    have t14 : t.regs 14 = (numGroups m : ℚ) := by
      rw [j3 14 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h14]
    have t100 : t.regs 100 = n := by
      rw [j3 100 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h100]
    have t101 : t.regs 101 = i := by
      rw [j3 101 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h101]
    obtain ⟨hpk, hpp, h2p⟩ := hpw k hk
    have hiW : 8 * i + 3 + 8 + 2 ≤ W := by
      have : 0 ≤ psAcc B := Nat.zero_le _
      omega
    -- step 1: store
    have wa : (addrE 8 3 101).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
    have wv : (Ex.div (.c 1) (.add (.r 124) (.r 124))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    obtain ⟨aSz, aev⟩ := addr_SzLe t 8 3 101 i W t101 (by norm_num) hiW
    have hav := addrE_ev 8 3 101 t i t101
    have hvv : (Ex.div (.c 1) (.add (.r 124) (.r 124))).ev t = (2 : ℚ) ^ (-((k : ℤ) + 1)) := by
      simp only [ev_div, ev_c, ev_add, ev_r, j1]
      rw [PayMath.zpow_neg_succ, ← two_mul]
    have hvsz : ratSize ((2 : ℚ) ^ (-((k : ℤ) + 1))) ≤ B := by
      rw [ratSize_two_zpow]; omega
    have c1 := store_cost_le inp ω (addrE 8 3 101) (.div (.c 1) (.add (.r 124) (.r 124))) t wa wv W
      aSz (by simp only [SzLe_div, SzLe_add, SzLe_c, SzLe_r, ev_c, ev_add, ev_r, j1, ratSize_one']
              exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩)
      aev (by rw [hvv]; omega)
    obtain ⟨_, sr1, sm1, sp1, so1, sc1, sh1, _⟩ :=
      storeS_spec inp ω (addrE 8 3 101) (.div (.c 1) (.add (.r 124) (.r 124))) t wa wv
    rw [hav, floor_natCast_q, hvv] at sm1
    set t1 := storeS inp ω (addrE 8 3 101) (.div (.c 1) (.add (.r 124) (.r 124))) t with ht1
    have nA : (addrE 8 3 101).nodes + (Ex.div (.c 1) (.add (.r 124) (.r 124))).nodes = 14 := rfl
    rw [nA] at c1
    have mem1 : ∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → t1.mem z = s.mem z := by
      intro z hz; rw [sm1, Finsupp.update_apply, if_neg hz, j4 z hz]
    -- step 2: qLLoop
    obtain ⟨t2, e2, v110, hqsz, k2, m2, p2, o2, co2, hh2, c2⟩ :=
      qLupd_spec inp ω m n i B b hb p hp (-((k : ℤ) + 1)) t1
        (by rw [sr1 10 (hTB 10 (by norm_num)), t10]) hm1 hmB
        (by rw [sr1 100 (hTB 100 (by norm_num)), t100]) hnB
        (by rw [sr1 101 (hTB 101 (by norm_num)), t101]) hi
        (by rw [sr1 14 (hTB 14 (by norm_num)), t14])
        (fun l hl => by
          rw [mem1 _ (by omega)]; exact hP l hl)
        (fun k' hk' => by
          by_cases hki : k' = i
          · subst hki; rw [sm1, Finsupp.update_apply, if_pos rfl]; simp [sbUpd]
          · rw [mem1 _ (by omega), hsb k' hk' hki]; simp [sbUpd, hki])
        hsbB (by omega) hpB (by rw [sh1, hth])
    rw [← hQL] at hqsz
    rw [PayMath.zpow_neg_succ] at v110 hqsz
    have k2' : ∀ x < 1000, qlKeep x → t2.regs x = t.regs x := fun x hx hk =>
      by rw [k2 x hx hk, sr1 x (hTB x hx)]
    have t2_124 : t2.regs 124 = (2 : ℚ) ^ k := by
      rw [k2' 124 (by norm_num) (by simp [qlKeep, jcKeep]), j1]
    have t2_125 : t2.regs 125 = accA m n b p i k := by
      rw [k2' 125 (by norm_num) (by simp [qlKeep, jcKeep]), j2]
    have t2_101 : t2.regs 101 = i := by
      rw [k2' 101 (by norm_num) (by simp [qlKeep, jcKeep]), t101]
    -- step 3
    have w3 : (Ex.add (.r 124) (.r 124)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    obtain ⟨_, v3, r3, m3, p3, o3, co3, hh3, _⟩ := setS_spec inp ω 126 _ t2 w3 (hTB 126 (by norm_num))
    have c3 := setS_cost_le inp ω 126 _ t2 w3 (hTB 126 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_r, ev_r, t2_124]; exact ⟨by omega, by omega, by omega, by omega⟩)
    set t3 := setS inp ω 126 (.add (.r 124) (.r 124)) t2 with ht3
    have nB : (Ex.add (.r 124) (.r 124)).nodes = 4 := rfl
    rw [nB] at c3
    have t3r : ∀ x < 1000, x ≠ 126 → t3.regs x = t2.regs x := fun x hx a => r3 x (hTB x hx) a
    -- step 4: r126 := min
    have wx : xE.wf TB := by simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    have we : (Ex.sub xE (.add (.r 124) (.r 124))).wf TB := by
      simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    obtain ⟨lb, lbz⟩ := ld_addr t3 8 0 101 i (extN b i) W
      (by rw [t3r 101 (by norm_num) (by norm_num), t2_101]) (by norm_num) (by omega)
      (by rw [m3, m2, mem1 _ (by omega)]; simpa using hbm) (by omega)
    have xev : xE.ev t3 = 1 / extN b i := by rw [xE, ev_div, ev_c, lb]
    have xsz : xE.SzLe t3 W := by
      rw [xE, SzLe_div]; exact ⟨by rw [SzLe_c, ratSize_one']; omega, lbz, by rw [ev_c, ratSize_one']; omega, by rw [lb]; omega⟩
    have t3_124 : t3.regs 124 = (2 : ℚ) ^ k := by rw [t3r 124 (by norm_num) (by norm_num), t2_124]
    have eev : (Ex.sub xE (.add (.r 124) (.r 124))).ev t3 = 1 / extN b i - (2 ^ k + 2 ^ k) := by
      rw [ev_sub, xev, ev_add, ev_r, t3_124]
    obtain ⟨t4, e4, v4, f4, m4, p4, o4, co4, hh4, c4⟩ := ifSet_spec inp ω
      (.sub xE (.add (.r 124) (.r 124))) xE 126 we wx (by norm_num) t3 (by rw [hh3, hh2]) W
      (by rw [SzLe_sub]
          exact ⟨xsz, by rw [SzLe_add, SzLe_r, ev_r, t3_124]; exact ⟨by omega, by omega, by omega, by omega⟩,
            by rw [xev]; omega, by rw [ev_add, ev_r, t3_124]; omega⟩)
      (by rw [eev]; have := ratSize_sub_le (1 / extN b i) (2 ^ k + 2 ^ k); omega) xsz
    have nC : (Ex.sub xE (.add (.r 124) (.r 124))).nodes + xE.nodes = 28 := rfl
    rw [nC] at c4
    have hM : t4.regs 126 = if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k := by
      rw [v4, eev, xev, ht3, v3, ev_add, ev_r, t2_124]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; linarith
      · exfalso; apply h1; linarith
      · ring
    have t4_124 : t4.regs 124 = (2 : ℚ) ^ k := by rw [f4 124 (by norm_num) (by norm_num), t3_124]
    have t4_125 : t4.regs 125 = accA m n b p i k := by
      rw [f4 125 (by norm_num) (by norm_num), t3r 125 (by norm_num) (by norm_num), t2_125]
    have t4_110 : t4.regs 110 = qL m (sbUpd (rsbN b) i (1 / (2 * 2 ^ k))) (seqN p) n i := by
      rw [f4 110 (by norm_num) (by norm_num), t3r 110 (by norm_num) (by norm_num), v110]
    -- step 5
    have w5 : (Ex.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have hMsz : ratSize (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k) ≤ B + 3 := by
      split_ifs <;> omega
    have htk := hterm k hk
    have hak := hacc k hk.le
    have hsub := ratSize_sub_le (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k)
      (2 ^ k)
    obtain ⟨_, v5, r5, m5, p5, o5, co5, hh5, _⟩ := setS_spec inp ω 125 _ t4 w5 (hTB 125 (by norm_num))
    have c5 := setS_cost_le inp ω 125 _ t4 w5 (hTB 125 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_mul, SzLe_sub, SzLe_r, ev_r, ev_mul, ev_sub, t4_124, t4_125,
            t4_110, hM]
          refine ⟨by omega, ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩,
            by omega, by omega⟩)
    set t5 := setS inp ω 125 (.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))) t4 with ht5
    have nD : (Ex.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))).nodes = 10 := rfl
    rw [nD] at c5
    have t5r : ∀ x < 1000, x ≠ 125 → t5.regs x = t4.regs x := fun x hx a => r5 x (hTB x hx) a
    have t5_124 : t5.regs 124 = (2 : ℚ) ^ k := by rw [t5r 124 (by norm_num) (by norm_num), t4_124]
    -- step 6
    obtain ⟨_, v6, r6, m6, p6, o6, co6, hh6, _⟩ := setS_spec inp ω 124 _ t5 w3 (hTB 124 (by norm_num))
    have c6 := setS_cost_le inp ω 124 _ t5 w3 (hTB 124 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_r, ev_r, t5_124]; exact ⟨by omega, by omega, by omega, by omega⟩)
    set t6 := setS inp ω 124 (.add (.r 124) (.r 124)) t5 with ht6
    rw [nB] at c6
    have t6r : ∀ x < 1000, x ≠ 124 → t6.regs x = t5.regs x := fun x hx a => r6 x (hTB x hx) a
    have kept : ∀ x < 1000, qlKeep x → x ≠ 124 → x ≠ 125 → x ≠ 126 → t6.regs x = t.regs x := by
      intro x hx hk a1 a2 a3
      rw [t6r x hx a1, t5r x hx a2, f4 x hx a3, t3r x hx a3, k2' x hx hk]
    refine ⟨t6, Exec.seq (exec_store _ _ t wa wv) (Exec.seq e2 (Exec.seq (exec_set 126 _ t2 w3
      (hTB 126 (by norm_num))) (Exec.seq e4 (Exec.seq (exec_set 125 _ t4 w5 (hTB 125 (by norm_num)))
      (exec_set 124 _ t5 w3 (hTB 124 (by norm_num))))))), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [ht6, v6, ev_add, ev_r, t5_124]; ring
    · rw [t6r 125 (by norm_num) (by norm_num), ht5, v5, ev_add, ev_mul, ev_sub, ev_r, ev_r, ev_r,
        ev_r, t4_125, t4_110, hM, t4_124]
      unfold accA; rw [Finset.sum_range_succ]
    · intro x hx hk
      rw [kept x hx hk.1 (by rintro rfl; exact absurd hk.2 (by norm_num))
        (by rintro rfl; exact absurd hk.2 (by norm_num)) (by rintro rfl; exact absurd hk.2 (by norm_num)),
        j3 x hx hk]
    · intro z hz; rw [ht6, m6, ht5, m5, m4, m3, m2, mem1 z hz]
    · rw [ht6, p6, ht5, p5, p4, p3, p2, sp1, j5]
    · rw [ht6, o6, ht5, o5, o4, o3, o2, so1, j6]
    · rw [ht6, co6, ht5, co5, co4, co3, co2, sc1, j7]
    · rw [kept 127 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num),
        h127]
    · rw [kept 122 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num),
        h122']
    · rw [hBd]; omega
  -- initial sets and the loop
  obtain ⟨_, u1, ur1, um1, up1, uo1, uc1, uh1, ucost1⟩ :=
    setS_spec inp ω 125 (.c 0) s (by simp [Ex.wf]) (hTB 125 (by norm_num))
  set s1 := setS inp ω 125 (.c 0) s with hs1
  obtain ⟨_, u2, ur2, um2, up2, uo2, uc2, uh2, ucost2⟩ :=
    setS_spec inp ω 124 (.c 1) s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))
  set s2 := setS inp ω 124 (.c 1) s1 with hs2
  have a1 : (Ex.c 0).cost s ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 0) s W (by simp [ratSize_zero']; omega)
  have a2 : (Ex.c 1).cost s1 ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 1) s1 W (by simp [ratSize_one']; omega)
  have hJ0 : J 0 s2 := by
    refine ⟨by rw [u2]; simp, ?_, fun x hx hk => ?_, fun z _ => by rw [um2, um1], by rw [up2, up1],
      by rw [uo2, uo1], by rw [uc2, uc1]⟩
    · rw [ur2 125 (hTB 125 (by norm_num)) (by norm_num), u1]; simp [accA]
    · have a : x ≠ 124 := by rintro rfl; exact absurd hk.2 (by norm_num)
      have b' : x ≠ 125 := by rintro rfl; exact absurd hk.2 (by norm_num)
      rw [ur2 x (hTB x hx) a, ur1 x (hTB x hx) b']
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 127 122 (by norm_num) (by norm_num) (by norm_num) c psBodyA J Bd
      hst hbody s2 hJ0 (by rw [uh2, uh1, hh])
      (by rw [ur2 122 (hTB 122 (by norm_num)) (by norm_num),
            ur1 122 (hTB 122 (by norm_num)) (by norm_num), h122])
  have hh' : s'.halted = false := by rw [ex.halted, uh2, uh1, hh]
  refine ⟨s', .seq (exec_set 125 _ s (by simp [Ex.wf]) (hTB 125 (by norm_num)))
    (.seq (exec_set 124 _ s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))) ex), j2, hacc c le_rfl, j3,
    j4, j5, j6, j7, hh', ?_⟩
  have := ps_cost_aux B c W Bd hcB (by rw [hW, hT, hQL]) hBd
  omega

theorem sumB_spec (inp : List Bool) (ω : ℕ → Bool) (m n i c B : ℕ) (b : Fin m → ℚ)
    (hb : ∀ k, 0 < b k) (p : Fin n → ℚ) (hp : ∀ l, 0 < p l) (s : State)
    (h10 : s.regs 10 = m) (hm1 : 1 ≤ m) (h100 : s.regs 100 = n) (h101 : s.regs 101 = i)
    (hi : i < m) (h14 : s.regs 14 = (numGroups m : ℚ)) (h122 : s.regs 122 = c)
    (hP : ∀ l < n, s.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hsb : ∀ k < m, k ≠ i → s.mem ((8 * k + 3 : ℕ) : ℤ) = rsbN b k)
    (hbm : s.mem ((8 * i : ℕ) : ℤ) = extN b i)
    (hmB : m ≤ B) (hnB : n ≤ B) (hcB : c + 6 ≤ B) (hsbB : ∀ k < m, ratSize (rsbN b k) ≤ B)
    (hpB : ∀ l, ratSize (p l) ≤ B) (hbB : ratSize (extN b i) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω sumB s s' ∧ s'.regs 125 = accB m n b p i c ∧
      ratSize (accB m n b p i c) ≤ psAcc B ∧
      (∀ x < 1000, psKeep x → s'.regs x = s.regs x) ∧
      (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → s'.mem z = s.mem z) ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 20000000 * (B + 3) ^ 7 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨QL, hQL⟩ : ∃ Q, Q = 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = QL + 4 * B + 12 := ⟨_, rfl⟩
  have hAC : psAcc B = 2 * (B * T) + 3 := by
    unfold psAcc; rw [hT, hQL]; ring
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (psAcc B + T) + 10 * B + 20 := ⟨_, rfl⟩
  have hx : ratSize (1 / extN b i) ≤ B + 3 := by
    have := ratSize_div_le 1 (extN b i); rw [ratSize_one'] at this; omega
  have hpw : ∀ k, k < c → ratSize ((2 : ℚ) ^ k) ≤ B ∧ ratSize ((2 : ℚ) ^ k + 2 ^ k) ≤ B ∧
      ratSize ((2 : ℚ) * 2 ^ k) ≤ B := by
    intro k hk
    have e : (2 : ℚ) ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [e, e2, ratSize_two_pow, ratSize_two_pow]; omega
  have hqL : ∀ v : ℚ, ratSize v ≤ B → ratSize (qL m (sbUpd (rsbN b) i v) (seqN p) n i) ≤ QL := by
    intro v hv
    rw [hQL]
    exact qL_size m n B _ _ i hmB hnB (fun l hl => by simp only [seqN, dif_pos hl]; exact hpB _)
      (fun k hk => by unfold sbUpd; split_ifs; exacts [hv, hsbB k hk]) hi n le_rfl
  have hinv : ∀ k, k < c → ratSize ((1 : ℚ) / (2 * 2 ^ k)) ≤ B ∧ ratSize ((1 : ℚ) / 2 ^ k) ≤ B := by
    intro k hk
    have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
    have h1 := ratSize_div_le 1 ((2 : ℚ) ^ (k + 1))
    have h2 := ratSize_div_le 1 ((2 : ℚ) ^ k)
    rw [ratSize_one', ratSize_two_pow] at h1 h2
    rw [e2]; omega
  have hterm : ∀ k < c, ratSize (qL m (sbUpd (rsbN b) i (2 ^ k)) (seqN p) n i *
      (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i))) ≤ T := by
    intro k hk
    obtain ⟨h1, -, h3⟩ := hpw k hk
    obtain ⟨i1, i2⟩ := hinv k hk
    have hq := hqL _ h1
    have hM : ratSize (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
        ≤ B + 3 := by
      split_ifs <;> omega
    have := ratSize_sub_le ((1 : ℚ) / 2 ^ k)
      (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
    have := ratSize_mul_le (qL m (sbUpd (rsbN b) i (2 ^ k)) (seqN p) n i)
      (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i))
    omega
  have hacc : ∀ k ≤ c, ratSize (accB m n b p i k) ≤ psAcc B := by
    intro k hk
    have := psum_size _ k T (fun j hj => hterm j (by omega))
    have : k * T ≤ B * T := Nat.mul_le_mul_right _ (by omega)
    unfold accB; omega
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 10000000 * (B + 3) ^ 6 + 66 * (2 * W + 6) := ⟨_, rfl⟩
  let J : ℕ → State → Prop := fun k t =>
    t.regs 124 = (2 : ℚ) ^ k ∧ t.regs 125 = accB m n b p i k ∧
    (∀ x < 1000, psKeep x → t.regs x = s.regs x) ∧
    (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → t.mem z = s.mem z) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 127 (J k) := by
    intro k a a' ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp' ho hc
    refine ⟨by rw [hr 124 (by norm_num) (by norm_num), j1],
      by rw [hr 125 (by norm_num) (by norm_num), j2], fun x hx hk => ?_,
      fun z hz => by rw [hm', j4 z hz], by rw [hp', j5], by rw [ho, j6], by rw [hc, j7]⟩
    have : x ≠ 127 := by rintro rfl; exact absurd hk.2 (by norm_num)
    rw [hr x hx this, j3 x hx hk]
  have hbody : ∀ k < c, ∀ t, J k t → t.halted = false → t.regs 127 = k → t.regs 122 = c →
      ∃ t', Exec inp ω psBodyB t t' ∧ J (k + 1) t' ∧ t'.regs 127 = k ∧ t'.regs 122 = c ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h127 h122'
    have t10 : t.regs 10 = m := by
      rw [j3 10 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h10]
    have t14 : t.regs 14 = (numGroups m : ℚ) := by
      rw [j3 14 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h14]
    have t100 : t.regs 100 = n := by
      rw [j3 100 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h100]
    have t101 : t.regs 101 = i := by
      rw [j3 101 (by norm_num) (by simp [psKeep, qlKeep, jcKeep]), h101]
    obtain ⟨hpk, hpp, h2p⟩ := hpw k hk
    have hiW : 8 * i + 3 + 8 + 2 ≤ W := by
      have : 0 ≤ psAcc B := Nat.zero_le _
      omega
    -- step 1: store
    have wa : (addrE 8 3 101).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
    have wv : (Ex.r 124).wf TB := by simp [Ex.wf, hTB]
    obtain ⟨i1, i2⟩ := hinv k hk
    obtain ⟨aSz, aev⟩ := addr_SzLe t 8 3 101 i W t101 (by norm_num) hiW
    have hav := addrE_ev 8 3 101 t i t101
    have hvv : (Ex.r 124).ev t = (2 : ℚ) ^ (k : ℤ) := by rw [ev_r, j1, zpow_natCast]
    have c1 := store_cost_le inp ω (addrE 8 3 101) (.r 124) t wa wv W
      aSz (by rw [SzLe_r, j1]; omega) aev (by rw [ev_r, j1]; omega)
    obtain ⟨_, sr1, sm1, sp1, so1, sc1, sh1, _⟩ :=
      storeS_spec inp ω (addrE 8 3 101) (.r 124) t wa wv
    rw [hav, floor_natCast_q, hvv] at sm1
    set t1 := storeS inp ω (addrE 8 3 101) (.r 124) t with ht1
    have nA : (addrE 8 3 101).nodes + (Ex.r 124).nodes = 8 := rfl
    rw [nA] at c1
    have mem1 : ∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → t1.mem z = s.mem z := by
      intro z hz; rw [sm1, Finsupp.update_apply, if_neg hz, j4 z hz]
    -- step 2: qLLoop
    obtain ⟨t2, e2, v110, hqsz, k2, m2, p2, o2, co2, hh2, c2⟩ :=
      qLupd_spec inp ω m n i B b hb p hp (k : ℤ) t1
        (by rw [sr1 10 (hTB 10 (by norm_num)), t10]) hm1 hmB
        (by rw [sr1 100 (hTB 100 (by norm_num)), t100]) hnB
        (by rw [sr1 101 (hTB 101 (by norm_num)), t101]) hi
        (by rw [sr1 14 (hTB 14 (by norm_num)), t14])
        (fun l hl => by
          rw [mem1 _ (by omega)]; exact hP l hl)
        (fun k' hk' => by
          by_cases hki : k' = i
          · subst hki; rw [sm1, Finsupp.update_apply, if_pos rfl]; simp [sbUpd]
          · rw [mem1 _ (by omega), hsb k' hk' hki]; simp [sbUpd, hki])
        hsbB (by simp; omega) hpB (by rw [sh1, hth])
    rw [← hQL] at hqsz
    rw [zpow_natCast] at v110 hqsz
    have k2' : ∀ x < 1000, qlKeep x → t2.regs x = t.regs x := fun x hx hk =>
      by rw [k2 x hx hk, sr1 x (hTB x hx)]
    have t2_124 : t2.regs 124 = (2 : ℚ) ^ k := by
      rw [k2' 124 (by norm_num) (by simp [qlKeep, jcKeep]), j1]
    have t2_125 : t2.regs 125 = accB m n b p i k := by
      rw [k2' 125 (by norm_num) (by simp [qlKeep, jcKeep]), j2]
    have t2_101 : t2.regs 101 = i := by
      rw [k2' 101 (by norm_num) (by simp [qlKeep, jcKeep]), t101]
    -- step 3: r126 := x
    have wx : xE.wf TB := by simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    have w3 : (Ex.add (.r 124) (.r 124)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have nB : (Ex.add (.r 124) (.r 124)).nodes = 4 := rfl
    have hmem2 : t2.mem ((8 * i + 0 : ℕ) : ℤ) = extN b i := by
      rw [m2, mem1 _ (by omega)]; simpa using hbm
    obtain ⟨lb2, lbz2⟩ := ld_addr t2 8 0 101 i (extN b i) W t2_101 (by norm_num) (by omega) hmem2
      (by omega)
    have xev2 : xE.ev t2 = 1 / extN b i := by rw [xE, ev_div, ev_c, lb2]
    have xsz2 : xE.SzLe t2 W := by
      rw [xE, SzLe_div]
      exact ⟨by rw [SzLe_c, ratSize_one']; omega, lbz2, by rw [ev_c, ratSize_one']; omega,
        by rw [lb2]; omega⟩
    obtain ⟨_, v3, r3, m3, p3, o3, co3, hh3, _⟩ := setS_spec inp ω 126 _ t2 wx (hTB 126 (by norm_num))
    have c3 := setS_cost_le inp ω 126 _ t2 wx (hTB 126 (by norm_num)) W xsz2
    set t3 := setS inp ω 126 xE t2 with ht3
    have nX : xE.nodes = 11 := rfl
    rw [nX] at c3
    have t3r : ∀ x < 1000, x ≠ 126 → t3.regs x = t2.regs x := fun x hx a => r3 x (hTB x hx) a
    -- step 4: r126 := max
    have wf4 : (Ex.div (.c 1) (.add (.r 124) (.r 124))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have we : (Ex.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))).wf TB := by
      simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    obtain ⟨lb, lbz⟩ := ld_addr t3 8 0 101 i (extN b i) W
      (by rw [t3r 101 (by norm_num) (by norm_num), t2_101]) (by norm_num) (by omega)
      (by rw [m3]; exact hmem2) (by omega)
    have xev : xE.ev t3 = 1 / extN b i := by rw [xE, ev_div, ev_c, lb]
    have xsz : xE.SzLe t3 W := by
      rw [xE, SzLe_div]; exact ⟨by rw [SzLe_c, ratSize_one']; omega, lbz, by rw [ev_c, ratSize_one']; omega, by rw [lb]; omega⟩
    have t3_124 : t3.regs 124 = (2 : ℚ) ^ k := by rw [t3r 124 (by norm_num) (by norm_num), t2_124]
    have fev : (Ex.div (.c 1) (.add (.r 124) (.r 124))).ev t3 = 1 / (2 * 2 ^ k) := by
      rw [ev_div, ev_c, ev_add, ev_r, t3_124, ← two_mul]
    have fsz : (Ex.div (.c 1) (.add (.r 124) (.r 124))).SzLe t3 W := by
      simp only [SzLe_div, SzLe_add, SzLe_c, SzLe_r, ev_c, ev_add, ev_r, t3_124, ratSize_one']
      exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
    have eev : (Ex.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))).ev t3 =
        1 / extN b i - 1 / (2 * 2 ^ k) := by
      rw [ev_sub, xev, fev]
    obtain ⟨t4, e4, v4, f4, m4, p4, o4, co4, hh4, c4⟩ := ifSet_spec inp ω
      (.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))) (.div (.c 1) (.add (.r 124) (.r 124))) 126
      we wf4 (by norm_num) t3 (by rw [hh3, hh2]) W
      (by rw [SzLe_sub]; exact ⟨xsz, fsz, by rw [xev]; omega, by rw [fev]; omega⟩)
      (by rw [eev]; have := ratSize_sub_le (1 / extN b i) (1 / (2 * 2 ^ k)); omega) fsz
    have nC : (Ex.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))).nodes +
        (Ex.div (.c 1) (.add (.r 124) (.r 124))).nodes = 27 := rfl
    rw [nC] at c4
    have hM : t4.regs 126 =
        if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i := by
      rw [v4, eev, fev, ht3, v3, xev2]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; linarith
      · exfalso; apply h1; linarith
      · rfl
    have t4_124 : t4.regs 124 = (2 : ℚ) ^ k := by rw [f4 124 (by norm_num) (by norm_num), t3_124]
    have t4_125 : t4.regs 125 = accB m n b p i k := by
      rw [f4 125 (by norm_num) (by norm_num), t3r 125 (by norm_num) (by norm_num), t2_125]
    have t4_110 : t4.regs 110 = qL m (sbUpd (rsbN b) i (2 ^ k)) (seqN p) n i := by
      rw [f4 110 (by norm_num) (by norm_num), t3r 110 (by norm_num) (by norm_num), v110]
    -- step 5
    have w5 : (Ex.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have hMsz : ratSize (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
        ≤ B + 3 := by
      split_ifs <;> omega
    have htk := hterm k hk
    have hak := hacc k hk.le
    have hsub := ratSize_sub_le ((1 : ℚ) / 2 ^ k)
      (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
    obtain ⟨_, v5, r5, m5, p5, o5, co5, hh5, _⟩ := setS_spec inp ω 125 _ t4 w5 (hTB 125 (by norm_num))
    have c5 := setS_cost_le inp ω 125 _ t4 w5 (hTB 125 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_mul, SzLe_sub, SzLe_div, SzLe_c, SzLe_r, ev_r, ev_c, ev_div,
            ev_mul, ev_sub, t4_124, t4_125, t4_110, hM, ratSize_one']
          refine ⟨by omega, ⟨by omega, ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega,
            by omega⟩, by omega, by omega⟩, by omega, by omega⟩)
    set t5 := setS inp ω 125 (.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))) t4
      with ht5
    have nD : (Ex.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))).nodes = 13 :=
      rfl
    rw [nD] at c5
    have t5r : ∀ x < 1000, x ≠ 125 → t5.regs x = t4.regs x := fun x hx a => r5 x (hTB x hx) a
    have t5_124 : t5.regs 124 = (2 : ℚ) ^ k := by rw [t5r 124 (by norm_num) (by norm_num), t4_124]
    -- step 6
    obtain ⟨_, v6, r6, m6, p6, o6, co6, hh6, _⟩ := setS_spec inp ω 124 _ t5 w3 (hTB 124 (by norm_num))
    have c6 := setS_cost_le inp ω 124 _ t5 w3 (hTB 124 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_r, ev_r, t5_124]; exact ⟨by omega, by omega, by omega, by omega⟩)
    set t6 := setS inp ω 124 (.add (.r 124) (.r 124)) t5 with ht6
    rw [nB] at c6
    have t6r : ∀ x < 1000, x ≠ 124 → t6.regs x = t5.regs x := fun x hx a => r6 x (hTB x hx) a
    have kept : ∀ x < 1000, qlKeep x → x ≠ 124 → x ≠ 125 → x ≠ 126 → t6.regs x = t.regs x := by
      intro x hx hk a1 a2 a3
      rw [t6r x hx a1, t5r x hx a2, f4 x hx a3, t3r x hx a3, k2' x hx hk]
    refine ⟨t6, Exec.seq (exec_store _ _ t wa wv) (Exec.seq e2 (Exec.seq (exec_set 126 _ t2 wx
      (hTB 126 (by norm_num))) (Exec.seq e4 (Exec.seq (exec_set 125 _ t4 w5 (hTB 125 (by norm_num)))
      (exec_set 124 _ t5 w3 (hTB 124 (by norm_num))))))), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [ht6, v6, ev_add, ev_r, t5_124]; ring
    · rw [t6r 125 (by norm_num) (by norm_num), ht5, v5, ev_add, ev_mul, ev_sub, ev_div, ev_c, ev_r,
        ev_r, ev_r, ev_r, t4_125, t4_110, hM, t4_124]
      unfold accB; rw [Finset.sum_range_succ]
    · intro x hx hk
      rw [kept x hx hk.1 (by rintro rfl; exact absurd hk.2 (by norm_num))
        (by rintro rfl; exact absurd hk.2 (by norm_num)) (by rintro rfl; exact absurd hk.2 (by norm_num)),
        j3 x hx hk]
    · intro z hz; rw [ht6, m6, ht5, m5, m4, m3, m2, mem1 z hz]
    · rw [ht6, p6, ht5, p5, p4, p3, p2, sp1, j5]
    · rw [ht6, o6, ht5, o5, o4, o3, o2, so1, j6]
    · rw [ht6, co6, ht5, co5, co4, co3, co2, sc1, j7]
    · rw [kept 127 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num),
        h127]
    · rw [kept 122 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num),
        h122']
    · rw [hBd]; omega
  -- initial sets and the loop
  obtain ⟨_, u1, ur1, um1, up1, uo1, uc1, uh1, ucost1⟩ :=
    setS_spec inp ω 125 (.c 0) s (by simp [Ex.wf]) (hTB 125 (by norm_num))
  set s1 := setS inp ω 125 (.c 0) s with hs1
  obtain ⟨_, u2, ur2, um2, up2, uo2, uc2, uh2, ucost2⟩ :=
    setS_spec inp ω 124 (.c 1) s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))
  set s2 := setS inp ω 124 (.c 1) s1 with hs2
  have a1 : (Ex.c 0).cost s ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 0) s W (by simp [ratSize_zero']; omega)
  have a2 : (Ex.c 1).cost s1 ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 1) s1 W (by simp [ratSize_one']; omega)
  have hJ0 : J 0 s2 := by
    refine ⟨by rw [u2]; simp, ?_, fun x hx hk => ?_, fun z _ => by rw [um2, um1], by rw [up2, up1],
      by rw [uo2, uo1], by rw [uc2, uc1]⟩
    · rw [ur2 125 (hTB 125 (by norm_num)) (by norm_num), u1]; simp [accB]
    · have a : x ≠ 124 := by rintro rfl; exact absurd hk.2 (by norm_num)
      have b' : x ≠ 125 := by rintro rfl; exact absurd hk.2 (by norm_num)
      rw [ur2 x (hTB x hx) a, ur1 x (hTB x hx) b']
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 127 122 (by norm_num) (by norm_num) (by norm_num) c psBodyB J Bd
      hst hbody s2 hJ0 (by rw [uh2, uh1, hh])
      (by rw [ur2 122 (hTB 122 (by norm_num)) (by norm_num),
            ur1 122 (hTB 122 (by norm_num)) (by norm_num), h122])
  have hh' : s'.halted = false := by rw [ex.halted, uh2, uh1, hh]
  refine ⟨s', .seq (exec_set 125 _ s (by simp [Ex.wf]) (hTB 125 (by norm_num)))
    (.seq (exec_set 124 _ s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))) ex), j2, hacc c le_rfl, j3,
    j4, j5, j6, j7, hh', ?_⟩
  have := ps_cost_aux B c W Bd hcB (by rw [hW, hT, hQL]) hBd
  omega

end RamKit

end

-- ===== Solutions.Work.PayCnt =====
section
/-!
# The two counting loops of the payment program
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM RamKit

namespace PayProg

def xV : Ex := .div (.c 1) (.ld (addrE 8 0 101))
def vB : Ex := .add (.fl (.ld (addrE 8 0 101))) (.c 1)

def cntCost (R W : ℕ) (e : Ex) : ℕ := (R + 4) * ((e.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20)

theorem countA_spec (inp : List Bool) (ω : ℕ → Bool) (i : ℕ) (bi : ℚ) (hbi : 0 < bi)
    (W : ℕ) (t : State) (h101 : t.regs 101 = i) (hmem : t.mem ((8 * i + 0 : ℕ) : ℤ) = bi)
    (hW : 8 * i + 20 + ratSize bi ≤ W) (hh : t.halted = false) :
    ∃ t', Exec inp ω (cntLoop xV) t t' ∧ t'.regs 122 = ((Int.clog 2 (1 / bi)).toNat : ℚ) ∧
      (Int.clog 2 (1 / bi)).toNat ≤ ratSize bi ∧
      (∀ x < 1000, x ≠ 122 → x ≠ 123 → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧
      t'.inPos = t.inPos ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + cntCost (ratSize bi) W xV := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hwf : xV.wf TB := by simp (maxDischargeDepth := 8) [xV, addrE, Ex.wf, hTB]
  have hinv : ratSize (1 / bi) ≤ ratSize bi := by rw [one_div]; exact ratSize_inv_le bi
  have hV1 : 0 < 1 / bi := by positivity
  have hVn : 1 / bi ≤ 2 ^ ratSize bi := by
    have := PayMath.lt_two_pow_ratSize (1 / bi) hV1
    have h2 : (2 : ℚ) ^ ratSize (1 / bi) ≤ 2 ^ ratSize bi := pow_le_pow_right₀ (by norm_num) hinv
    linarith
  obtain ⟨t', k, ex, v122, -, hle, hlt, hk, fr, hm, hp, ho, hc, hth, hcost⟩ :=
    cntLoop_spec inp ω xV hwf (1 / bi) (ratSize bi) W t
      (fun u hu hmu => by
        have hu101 : u.regs 101 = i := by rw [hu 101 (by norm_num) (by norm_num) (by norm_num), h101]
        obtain ⟨hev, hsz⟩ := ld_addr u 8 0 101 i bi W hu101 (by norm_num) (by omega)
          (by rw [hmu]; exact hmem) (by omega)
        refine ⟨by simp only [xV, ev_div, ev_c, hev], ?_⟩
        simp only [xV, SzLe_div, SzLe_c, ev_c, hev, ratSize_one']
        exact ⟨by omega, hsz, by omega, by omega⟩)
      (by omega) hVn (by omega) hh
  have hkc := PayMath.count_clog (1 / bi) hV1 k hle hlt
  refine ⟨t', ex, by rw [v122, hkc], by omega, fr, hm, hp, ho, hc, hth, ?_⟩
  unfold cntCost
  have : (ratSize bi + 3) * ((xV.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) ≤
      (ratSize bi + 4) * ((xV.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem countB_spec (inp : List Bool) (ω : ℕ → Bool) (i : ℕ) (bi : ℚ) (hbi : 0 < bi)
    (W : ℕ) (t : State) (h101 : t.regs 101 = i) (hmem : t.mem ((8 * i + 0 : ℕ) : ℤ) = bi)
    (hW : 8 * i + 20 + 4 * ratSize bi ≤ W) (hh : t.halted = false) :
    ∃ t', Exec inp ω (cntLoop vB) t t' ∧
      t'.regs 122 = ((1 - Int.clog 2 (1 / bi)).toNat : ℚ) ∧
      (1 - Int.clog 2 (1 / bi)).toNat ≤ ratSize bi + 1 ∧
      (∀ x < 1000, x ≠ 122 → x ≠ 123 → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧
      t'.inPos = t.inPos ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + cntCost (ratSize bi) W vB := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hwf : vB.wf TB := by simp (maxDischargeDepth := 8) [vB, addrE, Ex.wf, hTB]
  have hfl := ratSize_floor_le bi
  have hVsz : ratSize ((⌊bi⌋ : ℚ) + 1) ≤ W := by
    have := ratSize_add_le (⌊bi⌋ : ℚ) 1; rw [ratSize_one'] at this; omega
  have hVn := PayMath.floor_succ_le bi hbi
  obtain ⟨t', k, ex, v122, -, hle, hlt, hk, fr, hm, hp, ho, hc, hth, hcost⟩ :=
    cntLoop_spec inp ω vB hwf ((⌊bi⌋ : ℚ) + 1) (ratSize bi + 1) W t
      (fun u hu hmu => by
        have hu101 : u.regs 101 = i := by rw [hu 101 (by norm_num) (by norm_num) (by norm_num), h101]
        obtain ⟨hev, hsz⟩ := ld_addr u 8 0 101 i bi W hu101 (by norm_num) (by omega)
          (by rw [hmu]; exact hmem) (by omega)
        refine ⟨by simp only [vB, ev_add, ev_fl, ev_c, hev], ?_⟩
        simp only [vB, SzLe_add, SzLe_fl, SzLe_c, ev_fl, ev_c, hev, ratSize_one']
        exact ⟨⟨hsz, by omega⟩, by omega, by omega, by omega⟩)
      hVsz hVn (by omega) hh
  have hb1 : bi < 2 ^ k := by
    by_contra hc'
    push_neg at hc'
    have := (PayMath.floor_test bi k).mpr hc'
    linarith
  have hb2 : ∀ k' < k, (2 : ℚ) ^ k' ≤ bi := fun k' hk' =>
    (PayMath.floor_test bi k').mp (by have := hlt k' hk'; linarith)
  have hkc := PayMath.count_log bi hbi k hb1 hb2
  refine ⟨t', ex, by rw [v122, hkc], by omega, fr, hm, hp, ho, hc, hth, ?_⟩
  unfold cntCost
  have : (ratSize bi + 1 + 3) * ((vB.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) =
      (ratSize bi + 4) * ((vB.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) := by ring
  omega

end PayProg

end

-- ===== Solutions.Work.PayPre =====
section
/-!
# The deterministic prefix of the payment program
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof

namespace PayProg

def preP : St := .seq readPay (.seq (sSet 100 (.r 11)) (.seq roundAll kLoop))

section sizes
variable {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ)

theorem len_encRats (L : List ℚ) : L.length ≤ (encRats L).length := by
  induction L with
  | nil => simp [encRats]
  | cons q L ih =>
    simp only [encRats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : 1 ≤ (encRat q).length := by simp [encRat, encInt]
    omega

theorem pm_le_len : m ≤ (paymentCode m n b p).length := by
  have := len_encRats (List.ofFn b)
  simp only [List.length_ofFn] at this
  simp only [paymentCode, List.length_append]; omega

theorem pn_le_len : n ≤ (paymentCode m n b p).length := by
  have := len_encRats (List.ofFn p)
  simp only [List.length_ofFn] at this
  simp only [paymentCode, List.length_append]; omega

theorem pb_size_le (i : Fin m) : ratSize (b i) ≤ (paymentCode m n b p).length := by
  have h := ratSize_le_encRats (List.ofFn b) i.val (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at h
  simp only [paymentCode, List.length_append]; omega

theorem pp_size_le (l : Fin n) : ratSize (p l) ≤ (paymentCode m n b p).length := by
  have h := ratSize_le_encRats (List.ofFn p) l.val (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at h
  simp only [paymentCode, List.length_append]; omega

end sizes

theorem preP_spec (ω : ℕ → Bool) {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ) (hm : 0 < m)
    (hb : ∀ i, 0 < b i) :
    ∃ a : State, Exec (paymentCode m n b p) ω preP initState a ∧
      a.regs 10 = m ∧ a.regs 100 = n ∧ a.regs 14 = ((numGroups m : ℕ) : ℚ) ∧
      (∀ i < m, a.mem ((8 * i : ℕ) : ℤ) = extN b i) ∧
      (∀ i < m, a.mem ((8 * i + 3 : ℕ) : ℤ) = rsbN b i) ∧
      (∀ l < n, a.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l) ∧
      a.out = [] ∧ a.coins = 0 ∧ a.halted = false ∧
      a.cost ≤ 200000 * ((paymentCode m n b p).length + 1) ^ 3 +
        3 * (2 * ((paymentCode m n b p).length + 4) + 6) +
        3000 * ((paymentCode m n b p).length + 3) ^ 3 + 1000 * ((paymentCode m n b p).length + 3) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hmL := pm_le_len b p
  have hnL := pn_le_len b p
  have hbL := pb_size_le b p
  obtain ⟨s1, e1, r10, r11, mb, mp, p1, rk1, o1, c1, h1, cost1⟩ :=
    readPay_spec (paymentCode m n b p) ω m n b p [] initState (by simp [initState]) rfl
  set L := (paymentCode m n b p).length with hL
  have w11 : (Ex.r 11).wf TB := by simp [Ex.wf, hTB]
  set s2 := setS (paymentCode m n b p) ω 100 (.r 11) s1 with hs2
  obtain ⟨_, v2, rk2, m2, p2, o2, c2, h2, cost2⟩ :=
    setS_spec (paymentCode m n b p) ω 100 (.r 11) s1 w11 (hTB 100 (by norm_num))
  have hb1 : ∀ i < m, s2.mem ((8 * i : ℕ) : ℤ) = extN b i := by
    intro i hi; rw [hs2, m2, mb ⟨i, hi⟩]; simp [extN, hi]
  have hbpos : ∀ i < m, 0 < extN b i := by intro i hi; simp [extN, hi, hb]
  have hbB : ∀ i < m, ratSize (extN b i) ≤ L + 2 := by
    intro i hi; have := hbL ⟨i, hi⟩; simp only [extN, dif_pos hi]; omega
  have r10_2 : s2.regs 10 = m := by rw [hs2, rk2 10 (hTB 10 (by norm_num)) (by norm_num), r10]
  obtain ⟨s3, e3, msb, mkeep, rk3, p3, o3, c3, h3, cost3⟩ :=
    roundAll_spec (paymentCode m n b p) ω m (L + 2) (extN b) s2 r10_2 (by omega) hb1 hbpos hbB
      (by rw [hs2, h2, h1])
  have r10_3 : s3.regs 10 = m := by
    rw [rk3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), r10_2]
  obtain ⟨s4, e4, r14, rk4, m4, p4, o4, c4, h4, cost4⟩ :=
    kLoop_spec (paymentCode m n b p) ω m (L + 2) s3 r10_3 hm (by omega) h3
  refine ⟨s4, Exec.seq e1 (Exec.seq (exec_set 100 _ s1 w11 (hTB 100 (by norm_num)))
    (Exec.seq e3 e4)), ?_, ?_, r14, ?_, ?_, ?_, ?_, ?_, h4, ?_⟩
  · rw [rk4 10 (by norm_num) (by norm_num) (by norm_num), r10_3]
  · rw [rk4 100 (by norm_num) (by norm_num) (by norm_num),
      rk3 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hs2, v2]
    simp only [ev_r]; exact r11
  · intro i hi
    rw [m4, mkeep _ (fun i' _ => ArrProg.mem_ne0 i i' 3 (by norm_num) (by norm_num)), hb1 i hi]
  · intro i hi; rw [m4, msb i hi]; rfl
  · intro l hl
    rw [m4, mkeep _ (fun i _ => ArrProg.mem_ne l i 1 3 (by norm_num) (by norm_num) (by norm_num)), hs2, m2,
      mp ⟨l, hl⟩]
    simp [seqN, hl]
  · rw [o4, o3, hs2, o2, o1]; rfl
  · rw [c4, c3, hs2, c2, c1]; rfl
  · have c0 : initState.cost = 0 := rfl
    have ce : (Ex.r 11).cost s1 ≤ 1 * (2 * (L + 4) + 6) := by
      have := Ex.cost_le (Ex.r 11) s1 (L + 4)
        (by simp only [SzLe_r, r11, ratSize_nat]; have := Nat.size_le.mpr (show n < 2 ^ L from
              lt_of_le_of_lt hnL Nat.lt_two_pow_self); omega)
      exact this
    have hc2 : s2.cost = s1.cost + (Ex.r 11).cost s1 := by rw [hs2, cost2]
    rw [c0] at cost1
    have e3' : (L + 2 + 1) = L + 3 := by ring
    rw [e3'] at cost3 cost4
    omega

end PayProg

end

-- ===== Solutions.Work.PayLoop =====
section
/-!
# The loop over machines of the payment program (generic in the body)
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM RamKit

namespace PayProg

theorem flat_range (m : ℕ) (f : ℕ → ℚ) :
    (List.range m).flatMap (fun k => encRat (f k)) = encRats (List.ofFn (fun i : Fin m => f i.val)) := by
  induction m with
  | zero => simp [encRats]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.ofFn_succ_last]
    simp [encRats, List.flatMap_append]

theorem machLoop_gen (inp : List Bool) (ω : ℕ → Bool) (body : St) (m n : ℕ) (K : ℚ)
    (M0 : ℤ →₀ ℚ) (f : ℕ → ℚ) (Bd : ℕ)
    (hbody : ∀ i < m, ∀ t : State, t.regs 10 = m → t.regs 14 = K → t.regs 100 = n →
      t.regs 101 = i → t.mem = M0 → t.halted = false →
      ∃ t', Exec inp ω body t t' ∧ t'.out = t.out ++ encRat (f i) ∧ t'.mem = M0 ∧
        t'.regs 10 = m ∧ t'.regs 14 = K ∧ t'.regs 100 = n ∧ t'.regs 101 = i ∧
        t'.inPos = t.inPos ∧ t'.coins = t.coins ∧ t'.cost ≤ t.cost + Bd)
    (s : State) (h10 : s.regs 10 = m) (h14 : s.regs 14 = K) (h100 : s.regs 100 = n)
    (hmem : s.mem = M0) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sFor 101 10 body) s s' ∧
      s'.out = s.out ++ encRats (List.ofFn (fun i : Fin m => f i.val)) ∧
      s'.cost ≤ s.cost + m * (Bd + 4 * Nat.size m + 26) + 3 * Nat.size m + 11 := by
  let J : ℕ → State → Prop := fun k t =>
    t.out = s.out ++ (List.range k).flatMap (fun k => encRat (f k)) ∧ t.mem = M0 ∧
      t.regs 14 = K ∧ t.regs 100 = n ∧ t.inPos = s.inPos ∧ t.coins = s.coins
  have hst : ∀ k, Stable 101 (J k) := by
    intro k a c ⟨o, mm, r14, r100, p, co⟩ hr hm' hp' ho' hc'
    exact ⟨by rw [ho', o], by rw [hm', mm], by rw [hr 14 (by norm_num) (by norm_num), r14],
      by rw [hr 100 (by norm_num) (by norm_num), r100], by rw [hp', p], by rw [hc', co]⟩
  obtain ⟨s', ex, ⟨o, -, -, -, -, -⟩, -, -, hcost⟩ :=
    for_spec (inp := inp) (ω := ω) 101 10 (by norm_num) (by norm_num) (by norm_num) m body J Bd hst
      (fun k hk t ⟨o, mm, r14, r100, p, co⟩ hth h101 h10' => by
        obtain ⟨t', et, ot, mt, a10, a14, a100, a101, pt, ct, cost⟩ :=
          hbody k hk t h10' r14 r100 h101 mm hth
        refine ⟨t', et, ⟨?_, mt, a14, a100, by rw [pt, p], by rw [ct, co]⟩, a101, a10, cost⟩
        rw [ot, o, List.range_succ, List.flatMap_append]
        simp)
      s ⟨by simp, hmem, h14, h100, rfl, rfl⟩ hh h10
  refine ⟨s', ex, by rw [o, flat_range], hcost⟩

end PayProg

end

-- ===== Solutions.Work.PayFinal =====
section
/-!
# The payment clause, generic in the machine body
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof MeasureTheory

namespace PayProg

def MachOK (body : St) (MC : ℕ → ℕ) : Prop :=
  ∀ (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ), 0 < m → (∀ i, 0 < b i) → (∀ j, 0 < p j) →
    ∀ (ω : ℕ → Bool), ∀ i < m, ∀ t : State, t.regs 10 = m →
      t.regs 14 = ((numGroups m : ℕ) : ℚ) → t.regs 100 = n → t.regs 101 = i →
      (∀ k < m, t.mem ((8 * k : ℕ) : ℤ) = extN b k) →
      (∀ k < m, t.mem ((8 * k + 3 : ℕ) : ℤ) = rsbN b k) →
      (∀ l < n, t.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l) → t.halted = false →
      ∃ t', Exec (paymentCode m n b p) ω body t t' ∧ t'.out = t.out ++ encRat (qPay m n b p i) ∧
        t'.mem = t.mem ∧ t'.regs 10 = m ∧ t'.regs 14 = ((numGroups m : ℕ) : ℚ) ∧
        t'.regs 100 = n ∧ t'.regs 101 = i ∧ t'.inPos = t.inPos ∧ t'.coins = t.coins ∧
        t'.cost ≤ t.cost + MC (paymentCode m n b p).length

def preCostP (L : ℕ) : ℕ :=
  200000 * (L + 1) ^ 3 + 3 * (2 * (L + 4) + 6) + 3000 * (L + 3) ^ 3 + 1000 * (L + 3) ^ 2

def payBound (MC : ℕ → ℕ) (L : ℕ) : ℕ :=
  preCostP L + L * (MC L + 4 * L + 26) + 3 * L + 11 + 1

def mainP (body : St) : St := .seq preP (sFor 101 10 body)

theorem pay_run (body : St) (MC : ℕ → ℕ) (hok : MachOK body MC) {m n : ℕ} (b : Fin m → ℚ)
    (p : Fin n → ℚ) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hp : ∀ j, 0 < p j) (ω : ℕ → Bool) :
    Halts (prog (mainP body)) (paymentCode m n b p) ω ∧
      output (prog (mainP body)) (paymentCode m n b p) ω =
        encRats (List.ofFn (fun i : Fin m => qPay m n b p i.val)) ∧
      bitCost (prog (mainP body)) (paymentCode m n b p) ω ≤
        payBound MC (paymentCode m n b p).length := by
  obtain ⟨a, ea, r10, r100, r14, mb, msb, mp, oa, ca, ha, costa⟩ := preP_spec ω b p hm hb
  have hmL := pm_le_len b p
  obtain ⟨s', ex, os, cs⟩ := machLoop_gen (paymentCode m n b p) ω body m n
    ((numGroups m : ℕ) : ℚ) a.mem (fun i => qPay m n b p i) (MC (paymentCode m n b p).length)
    (fun i hi t h10 h14 h100 h101 hmem hth => by
      obtain ⟨t', et, ot, mt, a10, a14, a100, a101, pt, ct, cost⟩ :=
        hok m n b p hm hb hp ω i hi t h10 h14 h100 h101 (by rw [hmem]; exact mb)
          (by rw [hmem]; exact msb) (by rw [hmem]; exact mp) hth
      exact ⟨t', et, ot, by rw [mt, hmem], a10, a14, a100, a101, pt, ct, cost⟩)
    a r10 r14 r100 rfl ha
  obtain ⟨hH, hO, hC⟩ := prog_spec (s := mainP body) (Exec.seq ea ex)
  refine ⟨hH, by rw [hO, os, oa]; rfl, ?_⟩
  rw [hC]
  unfold payBound preCostP
  have h1 : m * (MC (paymentCode m n b p).length + 4 * Nat.size m + 26) ≤
      (paymentCode m n b p).length * (MC (paymentCode m n b p).length +
        4 * (paymentCode m n b p).length + 26) := by
    have : Nat.size m ≤ (paymentCode m n b p).length :=
      (Nat.size_le_size hmL).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
    exact Nat.mul_le_mul hmL (by omega)
  have h2 : Nat.size m ≤ (paymentCode m n b p).length :=
    (Nat.size_le_size hmL).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  omega

theorem pay_main (body : St) (MC : ℕ → ℕ) (hok : MachOK body MC) {m n : ℕ} (b : Fin m → ℚ)
    (p : Fin n → ℚ) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hp : ∀ j, 0 < p j) :
    (∀ᵐ ω ∂coinTape, Halts (prog (mainP body)) (paymentCode m n b p) ω) ∧
    (∀ ω, Halts (prog (mainP body)) (paymentCode m n b p) ω →
      (decodeAlloc m (output (prog (mainP body)) (paymentCode m n b p) ω)).isSome) ∧
    (∀ i : Fin m,
      Integrable (fun ω => realizedPay m (output (prog (mainP body)) (paymentCode m n b p) ω) i)
        coinTape ∧
      ∫ ω, realizedPay m (output (prog (mainP body)) (paymentCode m n b p) ω) i ∂coinTape =
        (certMech m).pay (fun i => (b i : ℝ)) n (fun j => (p j : ℝ)) i) ∧
    ∫⁻ ω, bitCostE (prog (mainP body)) (paymentCode m n b p) ω ∂coinTape ≤
      (payBound MC (paymentCode m n b p).length : ENNReal) := by
  have hPM : IsProbabilityMeasure coinTape := by unfold coinTape; infer_instance
  have hrun := pay_run body MC hok b p hm hb hp
  have hpay : ∀ ω (i : Fin m), realizedPay m (output (prog (mainP body)) (paymentCode m n b p) ω) i =
      ((qPay m n b p i.val : ℚ) : ℝ) := by
    intro ω i
    unfold realizedPay
    rw [(hrun ω).2.1, decodeAlloc_enc]
    rfl
  refine ⟨ae_of_all _ (fun ω => (hrun ω).1), fun ω _ => by rw [(hrun ω).2.1, decodeAlloc_enc]; rfl,
    fun i => ⟨?_, ?_⟩, ?_⟩
  · simp only [hpay]; exact integrable_const _
  · simp only [hpay]; rw [integral_const, pay_ref hm n b hb p hp i]; simp
  · calc ∫⁻ ω, bitCostE (prog (mainP body)) (paymentCode m n b p) ω ∂coinTape
        ≤ ∫⁻ _ω, (payBound MC (paymentCode m n b p).length : ENNReal) ∂coinTape := by
          apply lintegral_mono
          intro ω
          unfold bitCostE
          rw [if_pos (hrun ω).1]
          show ((bitCost _ _ ω : ℕ) : ENNReal) ≤ ((payBound MC (paymentCode m n b p).length : ℕ) : ENNReal)
          exact_mod_cast (hrun ω).2.2
      _ = _ := by simp

end PayProg

end

-- ===== Solutions.Work.PayMach =====
section
/-!
# The body of the machine loop of the payment program
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof

namespace PayProg

def caseA : St := .seq (cntLoop xV) (.seq sumA (sSet 128 (.sub (.r 121) (.r 125))))
def caseB : St := .seq (cntLoop vB) (.seq sumB (sSet 128 (.add (.r 121) (.r 125))))
def condM : Ex := .sub (.c 1) xV
def machBody : St :=
  .seq (sSet 120 (.ld (addrE 8 3 101)))
  (.seq qLLoop
  (.seq (sSet 121 (.mul xV (.r 110)))
  (.seq (sIf condM caseA caseB)
  (.seq (sStore (addrE 8 3 101) (.r 120))
  (wrRat 128 130 131 132 133 134)))))

def QLB (B : ℕ) : ℕ := 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3
def WM (B : ℕ) : ℕ := 2 * (B + QLB B + psAcc B) + 8 * B + 40
def brCost (B : ℕ) : ℕ :=
  14 * (2 * WM B + 6) + WM B + 1 + cntCost B (WM B) vB + 20000000 * (B + 3) ^ 7 +
    4 * (2 * WM B + 6) + 6

theorem xV_eq : xV = xE := rfl

theorem cntCost_mono (R R' W : ℕ) (e e' : Ex) (hR : R ≤ R') (he : e.nodes ≤ e'.nodes) :
    cntCost R W e ≤ cntCost R' W e' := by
  unfold cntCost
  apply Nat.mul_le_mul (by omega)
  have : (e.nodes + 12) * (2 * (4 * W) + 6) ≤ (e'.nodes + 12) * (2 * (4 * W) + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem xV_ev (t : State) (i : ℕ) (bi : ℚ) (W : ℕ) (h101 : t.regs 101 = i)
    (hbm : t.mem ((8 * i : ℕ) : ℤ) = bi) (hW : 8 * i + 10 + ratSize bi ≤ W) :
    xV.ev t = 1 / bi ∧ xV.SzLe t W := by
  obtain ⟨hev, hsz⟩ := ld_addr t 8 0 101 i bi W h101 (by norm_num) (by omega)
    (by simpa using hbm) (by omega)
  refine ⟨by simp only [xV, ev_div, ev_c, hev], ?_⟩
  simp only [xV, SzLe_div, SzLe_c, ev_c, hev, ratSize_one']
  exact ⟨by omega, hsz, by omega, by omega⟩

theorem psKeep_of (x : ℕ) (h1 : x < 11 ∨ x = 12 ∨ x = 14 ∨ (20 < x ∧ x < 41) ∨ (52 < x ∧ x < 110) ∨
    (115 < x ∧ x < 124) ∨ 127 < x) : psKeep x := by
  unfold psKeep qlKeep jcKeep; omega

theorem branch_spec (inp : List Bool) (ω : ℕ → Bool) {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ)
    (hb : ∀ k, 0 < b k) (hp : ∀ l, 0 < p l) (hm : 0 < m) (i : ℕ) (hi : i < m) (B : ℕ)
    (t : State) (h10 : t.regs 10 = m) (h14 : t.regs 14 = ((numGroups m : ℕ) : ℚ))
    (h100 : t.regs 100 = n) (h101 : t.regs 101 = i)
    (h121 : t.regs 121 = (1 / extN b i) * qL m (rsbN b) (seqN p) n i)
    (hP : ∀ l < n, t.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hsb : ∀ k < m, k ≠ i → t.mem ((8 * k + 3 : ℕ) : ℤ) = rsbN b k)
    (hbm : t.mem ((8 * i : ℕ) : ℤ) = extN b i)
    (hmB : m ≤ B) (hnB : n ≤ B) (hsbB : ∀ k < m, ratSize (rsbN b k) ≤ B)
    (hpB : ∀ l, ratSize (p l) ≤ B) (hbB : ratSize (extN b i) + 8 ≤ B)
    (hWi : 8 * i + 20 + 4 * B ≤ WM B)
    (hq : ratSize (qL m (rsbN b) (seqN p) n i) ≤ QLB B) (hh : t.halted = false) :
    ∃ u, Exec inp ω (sIf condM caseA caseB) t u ∧ u.regs 128 = qPay m n b p i ∧
      ratSize (qPay m n b p i) ≤ WM B ∧
      (∀ x < 1000, psKeep x → x ≠ 122 → x ≠ 123 → x ≠ 128 → u.regs x = t.regs x) ∧
      (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → u.mem z = t.mem z) ∧
      u.inPos = t.inPos ∧ u.out = t.out ∧ u.coins = t.coins ∧ u.halted = false ∧
      u.cost ≤ t.cost + brCost B := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W, hW⟩ : ∃ W, W = WM B := ⟨_, rfl⟩
  rw [← hW] at hWi
  have hbpos : 0 < extN b i := by simp [extN, hi, hb]
  have hinv : ratSize (1 / (extN b i)) ≤ ratSize (extN b i) := by rw [one_div]; exact ratSize_inv_le (extN b i)
  have hcwf : condM.wf TB := by simp (maxDischargeDepth := 8) [condM, xV, addrE, Ex.wf, hTB]
  obtain ⟨xev, xsz⟩ := xV_ev t i (extN b i) W h101 hbm (by omega)
  have hcev : condM.ev t = 1 - 1 / (extN b i) := by simp only [condM, ev_sub, ev_c, xev]
  have hcsz : condM.SzLe t W := by
    simp only [condM, SzLe_sub, SzLe_c, ev_c, xev, ratSize_one']
    exact ⟨by omega, xsz, by omega, by omega⟩
  have hcv : ratSize (condM.ev t) ≤ W := by
    rw [hcev]; have := ratSize_sub_le 1 (1 / (extN b i)); rw [ratSize_one'] at this; omega
  have hcn : condM.nodes = 14 := rfl
  set t0 := condS inp ω condM t with ht0
  have c0 : t0.cost ≤ t.cost + 14 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω condM t hcwf W hcsz hcv; rw [hcn] at this; exact this
  have e0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ hcwf x (hTB x hx)
  have m0 : t0.mem = t.mem := condS_mem _ _ _ _ hcwf
  have p0 : t0.inPos = t.inPos := condS_inPos _ _ _ _ hcwf
  have o0 : t0.out = t.out := condS_out _ _ _ _ hcwf
  have co0 : t0.coins = t.coins := condS_coins _ _ _ _ hcwf
  have hh0 : t0.halted = false := by rw [condS_halted _ _ _ _ hcwf, hh]
  have hq' : ratSize ((1 / (extN b i)) * qL m (rsbN b) (seqN p) n i) ≤ B + QLB B := by
    have := ratSize_mul_le (1 / (extN b i)) (qL m (rsbN b) (seqN p) n i); omega
  have hWge : 2 * (B + QLB B + psAcc B) + 8 * B + 40 = W := by rw [hW]; rfl
  have hBcost : cntCost (ratSize (extN b i)) W xV ≤ cntCost B W vB :=
    cntCost_mono _ _ _ _ _ (by omega) (by decide)
  have hBcost' : cntCost (ratSize (extN b i)) W vB ≤ cntCost B W vB :=
    cntCost_mono _ _ _ _ _ (by omega) le_rfl
  have hbr : brCost B = 14 * (2 * W + 6) + W + 1 + cntCost B W vB + 20000000 * (B + 3) ^ 7 +
      4 * (2 * W + 6) + 6 := by rw [hW]; rfl
  by_cases hx : 1 ≤ 1 / (extN b i)
  · -- case A
    obtain ⟨t4, e4, v122, hcle, f4, m4, p4, o4, co4, hh4, cost4⟩ :=
      countA_spec inp ω i (extN b i) hbpos W t0 (by rw [e0 101 (by norm_num), h101])
        (by rw [m0]; simpa using hbm) (by omega) hh0
    have k4 : ∀ x < 1000, x ≠ 122 → x ≠ 123 → t4.regs x = t.regs x := fun x hx a c =>
      by rw [f4 x hx a c, e0 x hx]
    obtain ⟨t5, e5, v125, hacc, f5, m5, p5, o5, co5, hh5, cost5⟩ :=
      sumA_spec inp ω m n i _ B b hb p hp t4
        (by rw [k4 10 (by norm_num) (by norm_num) (by norm_num), h10]) hm
        (by rw [k4 100 (by norm_num) (by norm_num) (by norm_num), h100])
        (by rw [k4 101 (by norm_num) (by norm_num) (by norm_num), h101]) hi
        (by rw [k4 14 (by norm_num) (by norm_num) (by norm_num), h14]) v122
        (by rw [m4, m0]; exact hP) (by rw [m4, m0]; exact hsb) (by rw [m4, m0]; exact hbm)
        hmB hnB (by omega) hsbB hpB (by omega) hh4
    have w128 : (Ex.sub (.r 121) (.r 125)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have r121_5 : t5.regs 121 = (1 / (extN b i)) * qL m (rsbN b) (seqN p) n i := by
      rw [f5 121 (by norm_num) (psKeep_of 121 (by omega)), k4 121 (by norm_num) (by norm_num)
        (by norm_num), h121]
    set t6 := setS inp ω 128 (.sub (.r 121) (.r 125)) t5 with ht6
    obtain ⟨_, v6, f6, m6, p6, o6, co6, hh6, cost6⟩ :=
      setS_spec inp ω 128 _ t5 w128 (hTB 128 (by norm_num))
    have hval : (1 / (extN b i)) * qL m (rsbN b) (seqN p) n i - accA m n b p i (Int.clog 2 (1 / (extN b i))).toNat
        = qPay m n b p i := by rw [PayMath.qPay_A b p i hx]; rfl
    have hpsz : ratSize (qPay m n b p i) ≤ W := by
      rw [← hval]; have := ratSize_sub_le ((1 / (extN b i)) * qL m (rsbN b) (seqN p) n i)
        (accA m n b p i (Int.clog 2 (1 / (extN b i))).toNat); omega
    have c6 : t6.cost ≤ t5.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 128 _ t5 w128 (hTB 128 (by norm_num)) W
        (by simp only [SzLe_sub, SzLe_r, ev_r, r121_5, v125]; exact ⟨by omega, by omega, by omega, by omega⟩)
      have hn : (Ex.sub (.r 121) (.r 125)).nodes = 4 := rfl
      rw [hn] at this; exact this
    refine ⟨t6, exec_if_le condM hcwf caseA caseB t t6 (by rw [hcev]; linarith)
      (Exec.seq e4 (Exec.seq e5 (exec_set 128 _ t5 w128 (hTB 128 (by norm_num))))), ?_, (by rw [← hW]; exact hpsz),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht6, v6]; simp only [ev_sub, ev_r, r121_5, v125]; exact hval
    · intro x hx hk a c d
      rw [ht6, f6 x (hTB x hx) d, f5 x hx hk, k4 x hx a c]
    · intro z hz; rw [ht6, m6, m5 z hz, m4, m0]
    · rw [ht6, p6, p5, p4, p0]
    · rw [ht6, o6, o5, o4, o0]
    · rw [ht6, co6, co5, co4, co0]
    · rw [ht6, hh6, hh5]
    · rw [hbr]; omega
  · -- case B
    obtain ⟨t4, e4, v122, hcle, f4, m4, p4, o4, co4, hh4, cost4⟩ :=
      countB_spec inp ω i (extN b i) hbpos W t0 (by rw [e0 101 (by norm_num), h101])
        (by rw [m0]; simpa using hbm) (by omega) hh0
    have k4 : ∀ x < 1000, x ≠ 122 → x ≠ 123 → t4.regs x = t.regs x := fun x hx a c =>
      by rw [f4 x hx a c, e0 x hx]
    obtain ⟨t5, e5, v125, hacc, f5, m5, p5, o5, co5, hh5, cost5⟩ :=
      sumB_spec inp ω m n i _ B b hb p hp t4
        (by rw [k4 10 (by norm_num) (by norm_num) (by norm_num), h10]) hm
        (by rw [k4 100 (by norm_num) (by norm_num) (by norm_num), h100])
        (by rw [k4 101 (by norm_num) (by norm_num) (by norm_num), h101]) hi
        (by rw [k4 14 (by norm_num) (by norm_num) (by norm_num), h14]) v122
        (by rw [m4, m0]; exact hP) (by rw [m4, m0]; exact hsb) (by rw [m4, m0]; exact hbm)
        hmB hnB (by omega) hsbB hpB (by omega) hh4
    have w128 : (Ex.add (.r 121) (.r 125)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have r121_5 : t5.regs 121 = (1 / (extN b i)) * qL m (rsbN b) (seqN p) n i := by
      rw [f5 121 (by norm_num) (psKeep_of 121 (by omega)), k4 121 (by norm_num) (by norm_num)
        (by norm_num), h121]
    set t6 := setS inp ω 128 (.add (.r 121) (.r 125)) t5 with ht6
    obtain ⟨_, v6, f6, m6, p6, o6, co6, hh6, cost6⟩ :=
      setS_spec inp ω 128 _ t5 w128 (hTB 128 (by norm_num))
    have hval : (1 / (extN b i)) * qL m (rsbN b) (seqN p) n i +
        accB m n b p i (1 - Int.clog 2 (1 / (extN b i))).toNat = qPay m n b p i := by
      rw [PayMath.qPay_B b p i hx]; rfl
    have hpsz : ratSize (qPay m n b p i) ≤ W := by
      rw [← hval]; have := ratSize_add_le ((1 / (extN b i)) * qL m (rsbN b) (seqN p) n i)
        (accB m n b p i (1 - Int.clog 2 (1 / (extN b i))).toNat); omega
    have c6 : t6.cost ≤ t5.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 128 _ t5 w128 (hTB 128 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_r, ev_r, r121_5, v125]; exact ⟨by omega, by omega, by omega, by omega⟩)
      have hn : (Ex.add (.r 121) (.r 125)).nodes = 4 := rfl
      rw [hn] at this; exact this
    refine ⟨jmp t6, exec_if_gt condM hcwf caseA caseB t t6 (by rw [hcev]; push_neg at hx; linarith)
      (Exec.seq e4 (Exec.seq e5 (exec_set 128 _ t5 w128 (hTB 128 (by norm_num))))), ?_, (by rw [← hW]; exact hpsz),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), ht6, v6]; simp only [ev_add, ev_r, r121_5, v125]; exact hval
    · intro x hx hk a c d
      rw [jmp_regs _ _ hx, ht6, f6 x (hTB x hx) d, f5 x hx hk, k4 x hx a c]
    · intro z hz; rw [jmp_mem, ht6, m6, m5 z hz, m4, m0]
    · rw [jmp_inPos, ht6, p6, p5, p4, p0]
    · rw [jmp_out, ht6, o6, o5, o4, o0]
    · rw [jmp_coins, ht6, co6, co5, co4, co0]
    · rw [jmp_halted, ht6, hh6, hh5]
    · rw [jmp_cost', hbr]; omega

def MCf (L : ℕ) : ℕ :=
  8 * (2 * WM (L + 10) + 6) + 10000000 * (L + 10 + 3) ^ 6 + 14 * (2 * WM (L + 10) + 6) +
    brCost (L + 10) + (8 * (2 * WM (L + 10) + 6) + 2 * WM (L + 10) + 1) +
    1000 * (WM (L + 10) + 1) ^ 2

theorem mach_ok : MachOK machBody MCf := by
  intro m n b p hm hb hp ω i hi t h10 h14 h100 h101 hb8 hsb8 hp8 hh
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hmL := pm_le_len b p
  have hnL := pn_le_len b p
  have hbL := pb_size_le b p
  have hpL := pp_size_le b p
  set inp := paymentCode m n b p with hinp
  obtain ⟨L, hL⟩ : ∃ L, L = inp.length := ⟨_, rfl⟩
  rw [← hL] at hmL hnL
  have hbL' : ∀ i : Fin m, ratSize (b i) ≤ L := fun i => by rw [hL]; exact hbL i
  have hpL' : ∀ l : Fin n, ratSize (p l) ≤ L := fun l => by rw [hL]; exact hpL l
  clear hbL hpL
  obtain ⟨B, hB⟩ : ∃ B, B = L + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = WM B := ⟨_, rfl⟩
  have hWB : 20 * B + 40 ≤ W := by
    rw [hW]; unfold WM QLB
    have : B * 3 ≤ B * (2 * (B * B) + 2 * B + 3) := Nat.mul_le_mul_left B (by omega)
    omega
  have hQW : B + QLB B ≤ W := by rw [hW]; unfold WM; omega
  have hsbB : ∀ k < m, ratSize (rsbN b k) ≤ B := fun k hk => by
    have := ArrProg.rsb_size b hb L (fun i => hbL' i) k hk; omega
  have hextB : ratSize (extN b i) ≤ L := by
    simp only [extN, dif_pos hi]; exact hbL' ⟨i, hi⟩
  -- step 1: r120 := sb_i
  have wa : (Ex.ld (addrE 8 3 101)).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  obtain ⟨ev1, sz1⟩ := ld_addr t 8 3 101 i (rsbN b i) W h101 (by norm_num) (by omega) (hsb8 i hi)
    (by have := hsbB i hi; omega)
  set t1 := setS inp ω 120 (.ld (addrE 8 3 101)) t with ht1
  obtain ⟨_, v1, f1, m1, p1, o1, c1, hh1, cost1⟩ := setS_spec inp ω 120 _ t wa (hTB 120 (by norm_num))
  have cst1 : t1.cost ≤ t.cost + 8 * (2 * W + 6) := by
    have := setS_cost_le inp ω 120 _ t wa (hTB 120 (by norm_num)) W sz1
    have hn : (Ex.ld (addrE 8 3 101)).nodes = 8 := rfl
    rw [hn] at this; exact this
  have k1 : ∀ x < 1000, x ≠ 120 → t1.regs x = t.regs x := fun x hx a => by
    rw [ht1, f1 x (hTB x hx) a]
  -- step 2: qL with the true rounded speeds
  have hPpos : ∀ l < n, 0 < seqN p l := fun l hl => by simp [seqN, hl, hp]
  have hPB : ∀ l < n, ratSize (seqN p l) ≤ B := fun l hl => by
    simp only [seqN, dif_pos hl]; have := hpL' ⟨l, hl⟩; omega
  obtain ⟨hK1, hKm⟩ := numGroups_le m hm
  obtain ⟨t2, e2, v2, sz2, f2, m2, p2, o2, c2, hh2, cost2⟩ :=
    qLLoop_spec inp ω m n i (numGroups m) B (rsbN b) (seqN p) t1
      (by rw [k1 10 (by norm_num) (by norm_num), h10]) hm (by omega)
      (by rw [k1 100 (by norm_num) (by norm_num), h100]) (by omega)
      (by rw [k1 101 (by norm_num) (by norm_num), h101]) hi
      (by rw [k1 14 (by norm_num) (by norm_num), h14]) rfl hK1 (by omega)
      (by rw [ht1, m1]; exact hp8) hPpos hPB (by rw [ht1, m1]; exact hsb8)
      (fun k _ => ArrProg.rsb_pow b k) hsbB
      (fun j _ hj => PayMath.hZ_of_round hm (fun k => (b k : ℝ)) (rsbN b) (seqN p)
        (roundOf_rat b hb) (fun k _ => rsbN_pos b k) j
        (fun l hl => hPpos l (by omega)) hj)
      (by rw [ht1, hh1, hh])
  have k2 : ∀ x < 1000, qlKeep x → x ≠ 120 → t2.regs x = t.regs x := fun x hx hk a => by
    rw [f2 x hx hk, k1 x hx a]
  have hq : ratSize (qL m (rsbN b) (seqN p) n i) ≤ QLB B := sz2
  -- step 3: r121 := x * qL
  have wm : (Ex.mul xV (.r 110)).wf TB := by
    simp (maxDischargeDepth := 8) [xV, addrE, Ex.wf, hTB]
  have hm2 : t2.mem = t.mem := by rw [m2, ht1, m1]
  obtain ⟨xev, xsz⟩ := xV_ev t2 i (extN b i) W
    (by rw [k2 101 (by norm_num) (by unfold qlKeep jcKeep; omega) (by norm_num), h101])
    (by rw [hm2]; exact hb8 i hi) (by omega)
  have hinv : ratSize (1 / extN b i) ≤ L := by
    have : ratSize (1 / extN b i) ≤ ratSize (extN b i) := by rw [one_div]; exact ratSize_inv_le _
    omega
  set t3 := setS inp ω 121 (.mul xV (.r 110)) t2 with ht3
  obtain ⟨_, v3, f3, m3, p3, o3, c3, hh3, cost3⟩ := setS_spec inp ω 121 _ t2 wm (hTB 121 (by norm_num))
  have cst3 : t3.cost ≤ t2.cost + 14 * (2 * W + 6) := by
    have := setS_cost_le inp ω 121 _ t2 wm (hTB 121 (by norm_num)) W
      (by simp only [SzLe_mul, SzLe_r, ev_r, xev, v2]
          exact ⟨xsz, by omega, by omega, by omega⟩)
    have hn : (Ex.mul xV (.r 110)).nodes = 14 := rfl
    rw [hn] at this; exact this
  have k3 : ∀ x < 1000, qlKeep x → x ≠ 120 → x ≠ 121 → t3.regs x = t.regs x := fun x hx hk a c =>
    by rw [ht3, f3 x (hTB x hx) c, k2 x hx hk a]
  have hm3 : t3.mem = t.mem := by rw [ht3, m3, hm2]
  have r121 : t3.regs 121 = (1 / extN b i) * qL m (rsbN b) (seqN p) n i := by
    rw [ht3, v3]; simp only [ev_mul, ev_r, xev, v2]
  have r120 : t3.regs 120 = rsbN b i := by
    rw [ht3, f3 120 (hTB 120 (by norm_num)) (by norm_num),
      f2 120 (by norm_num) (by unfold qlKeep jcKeep; omega), ht1, v1, ev1]
  -- step 4: the branch
  have q10 : qlKeep 10 := by unfold qlKeep jcKeep; omega
  have q14 : qlKeep 14 := by unfold qlKeep jcKeep; omega
  have q100 : qlKeep 100 := by unfold qlKeep jcKeep; omega
  have q101 : qlKeep 101 := by unfold qlKeep jcKeep; omega
  obtain ⟨u, eu, vu, szu, fu, mu, pu, ou, cu, hhu, costu⟩ :=
    branch_spec inp ω b p hb hp hm i hi B t3
      (by rw [k3 10 (by norm_num) q10 (by norm_num) (by norm_num), h10])
      (by rw [k3 14 (by norm_num) q14 (by norm_num) (by norm_num), h14])
      (by rw [k3 100 (by norm_num) q100 (by norm_num) (by norm_num), h100])
      (by rw [k3 101 (by norm_num) q101 (by norm_num) (by norm_num), h101]) r121
      (by rw [hm3]; exact hp8) (fun k hk _ => by rw [hm3]; exact hsb8 k hk)
      (by rw [hm3]; exact hb8 i hi) (by omega) (by omega) hsbB
      (fun l => by have := hpL' l; omega) (by omega) (by rw [← hW]; omega) hq
      (by rw [ht3, hh3, hh2])
  have ku : ∀ x < 1000, psKeep x → x ≠ 122 → x ≠ 123 → x ≠ 128 → x ≠ 120 → x ≠ 121 →
      u.regs x = t.regs x := fun x hx hk a c d e f => by
    rw [fu x hx hk a c d, k3 x hx hk.1 e f]
  have u101 : u.regs 101 = i := by
    rw [fu 101 (by norm_num) (psKeep_of 101 (by omega)) (by norm_num) (by norm_num) (by norm_num),
      k3 101 (by norm_num) q101 (by norm_num) (by norm_num), h101]
  have u120 : u.regs 120 = rsbN b i := by
    rw [fu 120 (by norm_num) (psKeep_of 120 (by omega)) (by norm_num) (by norm_num) (by norm_num),
      r120]
  -- step 5: restore the rounded speed of machine i
  have wsa : (addrE 8 3 101).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have wsv : (Ex.r 120).wf TB := by simp [Ex.wf, hTB]
  obtain ⟨asz, aev⟩ := addr_SzLe u 8 3 101 i W u101 (by norm_num) (by omega)
  have hav := addrE_ev 8 3 101 u i u101
  set t7 := storeS inp ω (addrE 8 3 101) (.r 120) u with ht7
  obtain ⟨_, f7, m7, p7, o7, c7, hh7, -⟩ := storeS_spec inp ω (addrE 8 3 101) (.r 120) u wsa wsv
  have cst7 : t7.cost ≤ u.cost + (8 * (2 * W + 6) + 2 * W + 1) := by
    have := store_cost_le inp ω (addrE 8 3 101) (.r 120) u wsa wsv W asz
      (by simp only [SzLe_r, u120]; have := hsbB i hi; omega) aev
      (by simp only [ev_r, u120]; have := hsbB i hi; omega)
    have hn : (addrE 8 3 101).nodes + (Ex.r 120).nodes = 8 := rfl
    rw [hn] at this; rw [ht7]; omega
  have hm7 : t7.mem = t.mem := by
    rw [ht7, m7, hav, floor_natCast_q]
    ext z
    by_cases hz : z = ((8 * i + 3 : ℕ) : ℤ)
    · subst hz; rw [Finsupp.update_apply, if_pos rfl, ev_r, u120, hsb8 i hi]
    · rw [Finsupp.update_apply, if_neg hz, mu z hz, hm3]
  have r128 : t7.regs 128 = qPay m n b p i := by rw [ht7, f7 128 (hTB 128 (by norm_num)), vu]
  -- step 6: output
  obtain ⟨t8, e8, o8, f8, m8, p8, c8, hh8, cost8⟩ :=
    wrRat_spec inp ω 128 130 131 132 133 134 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ t7 r128
      (by rw [ht7, hh7, hhu])
  have k8 : ∀ x < 1000, x ≠ 130 → x ≠ 131 → x ≠ 132 → x ≠ 133 → x ≠ 134 → t8.regs x = t7.regs x :=
    f8
  have keep : ∀ x, (x = 10 ∨ x = 14 ∨ x = 100 ∨ x = 101) → t8.regs x = t.regs x := by
    intro x hx
    have hx' : x < 1000 := by omega
    rw [k8 x hx' (by omega) (by omega) (by omega) (by omega) (by omega), ht7,
      f7 x (hTB x hx'), ku x hx' (psKeep_of x (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
  refine ⟨t8, Exec.seq (exec_set 120 _ t wa (hTB 120 (by norm_num))) (Exec.seq e2
    (Exec.seq (exec_set 121 _ t2 wm (hTB 121 (by norm_num))) (Exec.seq eu
    (Exec.seq (exec_store _ _ u wsa wsv) e8)))), ?_, by rw [m8, hm7], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o8, ht7, o7, ou, ht3, o3, o2, ht1, o1]
  · rw [keep 10 (by omega), h10]
  · rw [keep 14 (by omega), h14]
  · rw [keep 100 (by omega), h100]
  · rw [keep 101 (by omega), h101]
  · rw [p8, ht7, p7, pu, ht3, p3, p2, ht1, p1]
  · rw [c8, ht7, c7, cu, ht3, c3, c2, ht1, c1]
  · have hsz8 : (ratSize (qPay m n b p i) + 1) ^ 2 ≤ (W + 1) ^ 2 :=
      Nat.pow_le_pow_left (by rw [hW]; omega) 2
    unfold MCf
    rw [← hL, ← hB, ← hW]
    omega

end PayProg

end

-- ===== Solutions.Work.PolyFinal =====
section
/-!
# `certMech` is implemented in polynomial expected bit time
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof MeasureTheory

namespace PolyFinal

theorem pow_le_Y {a Y k : ℕ} (ha : a ≤ Y) (hY : 1 ≤ Y) (hk : k ≤ 8) : a ^ k ≤ Y ^ 8 :=
  (Nat.pow_le_pow_left ha k).trans (Nat.pow_le_pow_right hY hk)

theorem WM_le (B : ℕ) : PayProg.WM B ≤ 16 * (B + 3) ^ 4 := by
  have e1 : PayProg.WM B = 16 * B ^ 4 + 24 * B ^ 3 + 48 * B ^ 2 + 82 * B + 52 := by
    unfold PayProg.WM PayProg.QLB psAcc; ring
  have e2 : (B + 3) ^ 4 = B ^ 4 + 12 * B ^ 3 + 54 * B ^ 2 + 108 * B + 81 := by ring
  rw [e1, e2]; omega

theorem MCf_le (L : ℕ) : PayProg.MCf L ≤ 100000000 * (L + 13) ^ 8 := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = L + 13 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by omega
  have hB3 : L + 10 + 3 = Y := by omega
  obtain ⟨W, hW⟩ : ∃ W, W = PayProg.WM (L + 10) := ⟨_, rfl⟩
  have hWY : W ≤ 16 * Y ^ 4 := by rw [hW, ← hB3]; exact WM_le _
  have hY4 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ (by omega)
  have y48 : Y ^ 4 ≤ Y ^ 8 := Nat.pow_le_pow_right hY1 (by norm_num)
  have y58 : Y ^ 5 ≤ Y ^ 8 := Nat.pow_le_pow_right hY1 (by norm_num)
  have y68 : Y ^ 6 ≤ Y ^ 8 := Nat.pow_le_pow_right hY1 (by norm_num)
  have y78 : Y ^ 7 ≤ Y ^ 8 := Nat.pow_le_pow_right hY1 (by norm_num)
  have hsq : (W + 1) ^ 2 ≤ 289 * Y ^ 8 := by
    calc (W + 1) ^ 2 ≤ (17 * Y ^ 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 289 * Y ^ 8 := by ring
  have hcnt : PayProg.cntCost (L + 10) W PayProg.vB ≤ 6600 * Y ^ 5 := by
    unfold PayProg.cntCost
    have hn : PayProg.vB.nodes = 12 := rfl
    rw [hn]
    calc (L + 10 + 4) * ((12 + 12) * (2 * (4 * W) + 6) + 4 * W + 20)
        ≤ (2 * Y) * (3300 * Y ^ 4) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6600 * Y ^ 5 := by ring
  unfold PayProg.MCf PayProg.brCost
  rw [← hW, hB3]
  omega

theorem payBound_le (L : ℕ) : PayProg.payBound PayProg.MCf L ≤ 10 ^ 19 * (L + 1) ^ 12 := by
  obtain ⟨U, hU⟩ : ∃ U, U = L + 1 := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by omega
  have h1 : PayProg.MCf L ≤ 81573072100000000 * U ^ 8 := by
    have a := MCf_le L
    have b : (L + 13) ^ 8 ≤ (13 * U) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have c : (13 * U) ^ 8 = 815730721 * U ^ 8 := by ring
    omega
  have u2 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
  have u3 : (L + 3) ^ 3 ≤ 27 * U ^ 3 := by
    calc (L + 3) ^ 3 ≤ (3 * U) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 27 * U ^ 3 := by ring
  have u2' : (L + 3) ^ 2 ≤ 9 * U ^ 2 := by
    calc (L + 3) ^ 2 ≤ (3 * U) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * U ^ 2 := by ring
  have hm : L * (PayProg.MCf L + 4 * L + 26) ≤ U * (81573072100000000 * U ^ 8 + 30 * U) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e9 : U * (81573072100000000 * U ^ 8 + 30 * U) = 81573072100000000 * U ^ 9 + 30 * U ^ 2 := by
    ring
  have p2 : U ^ 2 ≤ U ^ 12 := Nat.pow_le_pow_right hU1 (by norm_num)
  have p3 : U ^ 3 ≤ U ^ 12 := Nat.pow_le_pow_right hU1 (by norm_num)
  have p9 : U ^ 9 ≤ U ^ 12 := Nat.pow_le_pow_right hU1 (by norm_num)
  have p1 : U ≤ U ^ 12 := Nat.le_self_pow (by norm_num) U
  unfold PayProg.payBound PayProg.preCostP
  rw [← hU]
  have hC : (10 : ℕ) ^ 19 = 10000000000000000000 := by norm_num
  rw [hC]
  omega

theorem arr_le {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m)
    (hm : 0 < m) (hb : ∀ i, 0 < b i) (hpre : ∀ k, 0 < pre k) :
    ArrProg.arrBound (arrivalCode m j b pre past).length (Nat.size (ArrProg.NA b pre)) ≤
      10 ^ 19 * ((arrivalCode m j b pre past).length + 1) ^ 12 := by
  obtain ⟨-, -, -, hsz, -, -, -⟩ := ArrProg.ND_facts b pre past hm hb hpre
  exact ArrProg.arrBound_le _ _ hsz

theorem polytime : ∃ (Pa Pp : Program) (Ct K : ℕ), IsPolyTimeImpl certMech Pa Pp Ct K := by
  refine ⟨ArrProg.Pa, prog (PayProg.mainP PayProg.machBody), 10 ^ 19, 12, fun m hm => ⟨?_, ?_⟩⟩
  · intro j b pre past hb hpre
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ArrProg.arrival_main b pre past hm hb hpre
    refine ⟨h1, h2, h3, h4, h5, h6.trans ?_⟩
    have := arr_le b pre past hm hb hpre
    have : ((ArrProg.arrBound (arrivalCode m j b pre past).length
        (Nat.size (ArrProg.NA b pre)) : ℕ) : ENNReal) ≤
        ((10 ^ 19 * ((arrivalCode m j b pre past).length + 1) ^ 12 : ℕ) : ENNReal) := by
      exact_mod_cast this
    refine this.trans (le_of_eq ?_)
    push_cast; rfl
  · intro n b p hb hp
    obtain ⟨h1, h2, h3, h4⟩ := PayProg.pay_main PayProg.machBody PayProg.MCf PayProg.mach_ok b p hm hb hp
    refine ⟨h1, h2, h3, h4.trans ?_⟩
    have := payBound_le (paymentCode m n b p).length
    have : ((PayProg.payBound PayProg.MCf (paymentCode m n b p).length : ℕ) : ENNReal) ≤
        ((10 ^ 19 * ((paymentCode m n b p).length + 1) ^ 12 : ℕ) : ENNReal) := by
      exact_mod_cast this
    refine this.trans (le_of_eq ?_)
    push_cast; rfl

end PolyFinal

end

open BlottoFPTAS.Main.BitRAM OnlineSelfishLB in
theorem solution :
    ∃ (Pa Pp : Program) (Ct K : ℕ), IsPolyTimeImpl certMech Pa Pp Ct K :=
  PolyFinal.polytime
