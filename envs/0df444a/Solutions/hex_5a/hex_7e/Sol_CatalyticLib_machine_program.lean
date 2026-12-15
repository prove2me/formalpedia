-- Prove2me | solution 1 for CatalyticLib.machine_program
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:43:58.931314+00:00
-- url     : https://prove2.me/submissions/3c236f76-f852-45b4-b6ef-b95acbff289e

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MachProg
open CatalyticMatching.Impl CatalyticMatching.General

/-! ### Generic facts about the register language -/
section generic
variable {R : ℕ} {x : List Bool} {w : ℕ}

theorem sr_self (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).reg r = v := by simp [setReg]
theorem sr_reg (s : St R) (r q : Fin R) (v : ℕ) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  by_cases h : q = r
  · subst h; simp [setReg]
  · simp [setReg, Function.update_of_ne h, h]
@[simp] theorem sr_ih (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).ih = s.ih := rfl
@[simp] theorem sr_ch (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).ch = s.ch := rfl
@[simp] theorem sr_cat (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).cat = s.cat := rfl
@[simp] theorem sr_out (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).out = s.out := rfl
theorem sr_sr (s : St R) (r : Fin R) (a b : ℕ) : setReg (setReg s r a) r b = setReg s r b := by
  simp [setReg]
theorem sr_id (s : St R) (r : Fin R) : setReg s r (s.reg r) = s := by
  cases s; simp [setReg]

/-- Evaluator for loop-free programs. -/
def ev (x : List Bool) (w : ℕ) : Prog R → St R → St R
  | .skip, s => s
  | .op o, s => o.sem x w s
  | .seq p q, s => ev x w q (ev x w p s)
  | .ite c p q, s => if c.eval x s then ev x w p s else ev x w q s
  | .loop _ _, s => s

def cost : Prog R → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq p q => cost p + cost q
  | .ite _ p q => max (cost p) (cost q) + 1
  | .loop _ _ => 0

def LF : Prog R → Prop
  | .skip => True
  | .op _ => True
  | .seq p q => LF p ∧ LF q
  | .ite _ p q => LF p ∧ LF q
  | .loop _ _ => False

theorem exec_ev : ∀ (P : Prog R), LF P → ∀ s, ∃ t, Exec x w P s (ev x w P s) t ∧ t ≤ cost P := by
  intro P
  induction P with
  | skip => intro _ s; exact ⟨0, .skip s, le_rfl⟩
  | op o => intro _ s; exact ⟨1, .op o s, le_rfl⟩
  | seq p q ihp ihq =>
    intro h s
    obtain ⟨t₁, e₁, h₁⟩ := ihp h.1 s
    obtain ⟨t₂, e₂, h₂⟩ := ihq h.2 (ev x w p s)
    exact ⟨t₁ + t₂, .seq e₁ e₂, by simp only [cost]; omega⟩
  | ite c p q ihp ihq =>
    intro h s
    cases hc : c.eval x s
    · obtain ⟨t, e, ht⟩ := ihq h.2 s
      refine ⟨t + 1, ?_, ?_⟩
      · simp only [ev, hc]; exact .iteF hc e
      · simp only [cost]; omega
    · obtain ⟨t, e, ht⟩ := ihp h.1 s
      refine ⟨t + 1, ?_, ?_⟩
      · simp only [ev, hc]; exact .iteT hc e
      · simp only [cost]; omega
  | loop c p _ => intro h; exact h.elim

theorem op_bdd (o : Op R) (s : St R) (h : ∀ r, s.reg r < 2 ^ w) :
    ∀ r, (o.sem x w s).reg r < 2 ^ w := by
  have hp : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  have key : ∀ (r : Fin R) (v : ℕ), v < 2 ^ w → ∀ q, (setReg s r v).reg q < 2 ^ w := by
    intro r v hv q
    rw [sr_reg]; split_ifs
    · exact hv
    · exact h q
  cases o with
  | inc r => exact key r _ (Nat.mod_lt _ hp)
  | dec r => exact key r _ (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | clr r => exact key r _ hp
  | mov r t => exact key r _ (h t)
  | add r t => exact key r _ (Nat.mod_lt _ hp)
  | sub r t => exact key r _ (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | shl r => exact key r _ (Nat.mod_lt _ hp)
  | shr r => exact key r _ (lt_of_le_of_lt (Nat.div_le_self _ _) (h r))
  | inL => exact h
  | inR => exact h
  | catL => exact h
  | catR => exact h
  | catW b => exact h
  | emit b => exact h

theorem exec_bdd {P : Prog R} {s s' : St R} {t : ℕ} (he : Exec x w P s s' t)
    (h : ∀ r, s.reg r < 2 ^ w) : ∀ r, s'.reg r < 2 ^ w := by
  induction he with
  | skip => exact h
  | op o s => exact op_bdd o s h
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | iteT _ _ ih => exact ih h
  | iteF _ _ ih => exact ih h
  | loopF _ => exact h
  | loopT _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

end generic

/-! ### Renaming registers along an injection -/
section lift
variable {N R : ℕ} {x : List Bool} {w : ℕ}

def liftC (ρ : Fin N → Fin R) : Cond N → Cond R
  | .zero r => .zero (ρ r)
  | .lt r s => .lt (ρ r) (ρ s)
  | .odd r => .odd (ρ r)
  | .inSym v => .inSym v
  | .catSym v => .catSym v
  | .inOrigin => .inOrigin
  | .catOrigin => .catOrigin
  | .neg c => .neg (liftC ρ c)

def liftO (ρ : Fin N → Fin R) : Op N → Op R
  | .inc r => .inc (ρ r)
  | .dec r => .dec (ρ r)
  | .clr r => .clr (ρ r)
  | .mov r s => .mov (ρ r) (ρ s)
  | .add r s => .add (ρ r) (ρ s)
  | .sub r s => .sub (ρ r) (ρ s)
  | .shl r => .shl (ρ r)
  | .shr r => .shr (ρ r)
  | .inL => .inL
  | .inR => .inR
  | .catL => .catL
  | .catR => .catR
  | .catW b => .catW b
  | .emit b => .emit b

def liftP (ρ : Fin N → Fin R) : Prog N → Prog R
  | .skip => .skip
  | .op o => .op (liftO ρ o)
  | .seq p q => .seq (liftP ρ p) (liftP ρ q)
  | .ite c p q => .ite (liftC ρ c) (liftP ρ p) (liftP ρ q)
  | .loop c p => .loop (liftC ρ c) (liftP ρ p)

noncomputable def comb (ρ : Fin N → Fin R) (f : Fin R → ℕ) (s : St N) : St R :=
  ⟨Function.extend ρ s.reg f, s.ih, s.ch, s.cat, s.out⟩

theorem comb_nat (ρ : Fin N → Fin R) (hρ : Function.Injective ρ) (f : Fin R → ℕ) (s : St N)
    (j : Fin N) : (comb ρ f s).reg (ρ j) = s.reg j := hρ.extend_apply _ _ _

theorem comb_setReg (ρ : Fin N → Fin R) (hρ : Function.Injective ρ) (f : Fin R → ℕ) (s : St N)
    (r : Fin N) (v : ℕ) : setReg (comb ρ f s) (ρ r) v = comb ρ f (setReg s r v) := by
  have : Function.update (Function.extend ρ s.reg f) (ρ r) v
      = Function.extend ρ (Function.update s.reg r v) f := by
    funext i
    by_cases hi : ∃ a, ρ a = i
    · obtain ⟨a, rfl⟩ := hi
      by_cases har : a = r
      · subst har
        rw [Function.update_self, hρ.extend_apply, Function.update_self]
      · rw [Function.update_of_ne (fun h => har (hρ h)), hρ.extend_apply, hρ.extend_apply,
          Function.update_of_ne har]
    · rw [Function.update_of_ne (fun h => hi ⟨r, h.symm⟩), Function.extend_apply' _ _ _ hi,
        Function.extend_apply' _ _ _ hi]
  simp only [setReg, comb, this]

theorem liftC_eval (ρ : Fin N → Fin R) (hρ : Function.Injective ρ) (f : Fin R → ℕ) (c : Cond N)
    (s : St N) : (liftC ρ c).eval x (comb ρ f s) = c.eval x s := by
  induction c with
  | zero r => simp only [liftC, Cond.eval, comb_nat ρ hρ]
  | lt r t => simp only [liftC, Cond.eval, comb_nat ρ hρ]
  | odd r => simp only [liftC, Cond.eval, comb_nat ρ hρ]
  | inSym v => rfl
  | catSym v => rfl
  | inOrigin => rfl
  | catOrigin => rfl
  | neg c ih => simp only [liftC, Cond.eval, ih]

theorem liftO_sem (ρ : Fin N → Fin R) (hρ : Function.Injective ρ) (f : Fin R → ℕ) (o : Op N)
    (s : St N) : (liftO ρ o).sem x w (comb ρ f s) = comb ρ f (o.sem x w s) := by
  cases o <;> first
    | rfl
    | simp only [liftO, Op.sem, comb_nat ρ hρ, comb_setReg ρ hρ]

theorem lift_exec (ρ : Fin N → Fin R) (hρ : Function.Injective ρ) (f : Fin R → ℕ) {P : Prog N}
    {s s' : St N} {t : ℕ} (h : Exec x w P s s' t) :
    Exec x w (liftP ρ P) (comb ρ f s) (comb ρ f s') t := by
  induction h with
  | skip s => exact .skip _
  | op o s => rw [← liftO_sem ρ hρ]; exact .op _ _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteT hc _ ih => exact .iteT (by rw [liftC_eval ρ hρ]; exact hc) ih
  | iteF hc _ ih => exact .iteF (by rw [liftC_eval ρ hρ]; exact hc) ih
  | loopF hc => exact .loopF (by rw [liftC_eval ρ hρ]; exact hc)
  | loopT hc _ _ ih₁ ih₂ => exact .loopT (by rw [liftC_eval ρ hρ]; exact hc) ih₁ ih₂

theorem comb_proj (ρ : Fin N → Fin R) (hρ : Function.Injective ρ) (ŝ : St R) :
    comb ρ ŝ.reg ⟨fun j => ŝ.reg (ρ j), ŝ.ih, ŝ.ch, ŝ.cat, ŝ.out⟩ = ŝ := by
  obtain ⟨reg, ih, ch, cat, out⟩ := ŝ
  have : Function.extend ρ (fun j => reg (ρ j)) reg = reg := by
    funext i
    by_cases hi : ∃ a, ρ a = i
    · obtain ⟨a, rfl⟩ := hi
      exact hρ.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ hi
  simp only [comb, this]

end lift

/-! ### Two-stack encoding of the work tape -/
section tape

def TapeRep (work : ℕ → Bool) (h L Rt : ℕ) : Prop :=
  (∀ j, Rt.testBit j = work (h + j)) ∧
    (∀ j, L.testBit j = (decide (j < h) && work (h - 1 - j)))

theorem tb0 (m : ℕ) (b : Bool) : (2 * m + b.toNat).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b
  · simp only [Bool.toNat_false, decide_eq_false_iff_not]; omega
  · simp only [Bool.toNat_true, decide_eq_true_eq]; omega

theorem tbS (m : ℕ) (b : Bool) (j : ℕ) : (2 * m + b.toNat).testBit (j + 1) = m.testBit j := by
  rw [Nat.testBit_add_one]
  congr 1
  cases b
  · simp only [Bool.toNat_false]; omega
  · simp only [Bool.toNat_true]; omega

theorem tape_odd {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) :
    (Rt % 2 == 1) = work h := by
  have h0 := ht.1 0
  rw [Nat.testBit_zero, Nat.add_zero] at h0
  rw [← h0]
  by_cases hm : Rt % 2 = 1 <;> simp [hm]

theorem tape_oddL {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) (hh : 0 < h) :
    (L % 2 == 1) = work (h - 1) := by
  have h0 := ht.2 0
  rw [Nat.testBit_zero] at h0
  simp only [hh, decide_true, Bool.true_and, Nat.sub_zero] at h0
  rw [← h0]
  by_cases hm : L % 2 = 1 <;> simp [hm]

theorem tape_write {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) (b : Bool) :
    TapeRep (Function.update work h b) h L (2 * (Rt / 2) + b.toNat) := by
  constructor
  · intro j
    cases j with
    | zero => rw [tb0, Nat.add_zero, Function.update_self]
    | succ j =>
      rw [tbS, ← Nat.testBit_add_one, ht.1, Function.update_of_ne (by omega)]
  · intro j
    rw [ht.2]
    by_cases hj : j < h
    · rw [Function.update_of_ne (by omega)]
    · simp [hj]

theorem tape_right {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) :
    TapeRep work (h + 1) (2 * L + (work h).toNat) (Rt / 2) := by
  constructor
  · intro j
    rw [← Nat.testBit_add_one, ht.1]
    congr 1; omega
  · intro j
    cases j with
    | zero => rw [tb0]; simp
    | succ j =>
      rw [tbS, ht.2]
      by_cases hj : j < h
      · simp only [hj, Nat.add_lt_add_iff_right, decide_true, Bool.true_and]
        congr 1; omega
      · simp [hj]

theorem tape_left {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) (hh : 0 < h) :
    TapeRep work (h - 1) (L / 2) (2 * Rt + (work (h - 1)).toNat) := by
  constructor
  · intro j
    cases j with
    | zero => rw [tb0, Nat.add_zero]
    | succ j =>
      rw [tbS, ht.1]
      congr 1; omega
  · intro j
    rw [← Nat.testBit_add_one, ht.2]
    by_cases hj : j + 1 < h
    · have e : h - 1 - (j + 1) = h - 1 - 1 - j := by omega
      have hj' : j < h - 1 := by omega
      simp [hj, hj', e]
    · have hj' : ¬ j < h - 1 := by omega
      simp [hj, hj']

theorem tape_bounds {work : ℕ → Bool} {h L Rt S : ℕ} (ht : TapeRep work h L Rt)
    (hbl : ∀ j, S ≤ j → work j = false) : Rt < 2 ^ (S - h) ∧ L < 2 ^ h := by
  constructor
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [ht.1]
    exact hbl _ (by omega)
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [ht.2]
    have : ¬ i < h := by omega
    simp [this]

theorem tape_init : TapeRep (fun _ => false) 0 0 0 := by
  constructor <;> intro j <;> simp

end tape

/-! ### The simulating program (8 registers)

Registers: `0` the length `ℓ` of the simulated catalytic tape (read only),
`1` catalytic head counter, `2` state code (`0` = halted), `3` left stack, `4` right stack,
`5` work head; `6` and `7` are unused. -/
section prog
variable {x : List Bool} {w : ℕ}

def incs (r : Fin 8) : ℕ → Prog 8
  | 0 => .skip
  | n + 1 => .seq (.op (.inc r)) (incs r n)

def setK (r : Fin 8) (n : ℕ) : Prog 8 := .seq (.op (.clr r)) (incs r n)

def wr (b : Bool) : Prog 8 :=
  .seq (.op (.shr 4)) (.seq (.op (.shl 4)) (if b then .op (.inc 4) else .skip))

def cwr : Option Bool → Prog 8
  | none => .skip
  | some b => .op (.catW b)

def mvW : Move → Prog 8
  | .stay => .skip
  | .right => .seq (.op (.shl 3)) (.seq (.ite (.odd 4) (.op (.inc 3)) .skip)
      (.seq (.op (.shr 4)) (.op (.inc 5))))
  | .left => .ite (.zero 5) .skip (.seq (.op (.shl 4)) (.seq (.ite (.odd 3) (.op (.inc 4)) .skip)
      (.seq (.op (.shr 3)) (.op (.dec 5)))))

def mvI : Move → Prog 8
  | .stay => .skip
  | .left => .op .inL
  | .right => .op .inR

def mvC : Move → Prog 8
  | .stay => .skip
  | .left => .seq (.op .catL) (.op (.dec 1))
  | .right => .seq (.op .catR) (.op (.inc 1))

def em : Option Bool → Prog 8
  | none => .skip
  | some b => .op (.emit b)

/-- The catalytic tape after an optional write at cell `i`. -/
def catUpd (cw : Option Bool) (cat : List Bool) (i : ℕ) : List Bool :=
  match cw with
  | none => cat
  | some b => cat.set i b

def code {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

def act {n : ℕ} (a : Instruction n) : Prog 8 :=
  .seq (wr a.workWrite) (.seq (cwr a.catalystWrite) (.seq (mvW a.workMove)
    (.seq (mvI a.inputMove) (.seq (mvC a.catalystMove)
      (.seq (em a.emit) (setK 2 (code a.next)))))))

def br3 (P : Option Bool → Prog 8) : Prog 8 :=
  .ite (.inSym none) (P none) (.ite (.inSym (some false)) (P (some false)) (P (some true)))

/-- Branch on the simulated catalytic symbol: the endmarker when the counter reached `ℓ`. -/
def brC (P : Option Bool → Prog 8) : Prog 8 :=
  .ite (.neg (.lt 1 0)) (P none)
    (.ite (.catSym (some false)) (P (some false)) (P (some true)))

def brB (c : Cond 8) (P : Bool → Prog 8) : Prog 8 := .ite c (P true) (P false)

def body (M : Machine) (i : Fin M.states) : Prog 8 :=
  br3 fun a => brB (.odd 4) fun b => brC fun cs => brB .inOrigin fun io =>
    brB (.zero 5) fun wo => brB (.zero 1) fun co => act (M.table i a b cs io wo co)

def bodyN (M : Machine) (j : ℕ) : Prog 8 :=
  if h : j < M.states then body M ⟨j, h⟩ else .skip

def disp (bd : ℕ → Prog 8) : ℕ → ℕ → Prog 8
  | _, 0 => .skip
  | j, n + 1 => .seq (.op (.dec 2)) (.ite (.zero 2) (bd j) (disp bd (j + 1) n))

def stepP (M : Machine) : Prog 8 := disp (bodyN M) 0 M.states

def initQ (M : Machine) : Prog 8 :=
  .seq (setK 2 (M.start.val + 1)) (.seq (.op (.clr 3)) (.seq (.op (.clr 4))
    (.seq (.op (.clr 5)) (.op (.clr 1)))))

def mainP (M : Machine) : Prog 8 :=
  .seq (initQ M) (.loop (.neg (.zero 2)) (stepP M))

/-! Structural facts: loop-freeness and cost. -/

def Ok (K : ℕ) (P : Prog 8) : Prop := LF P ∧ cost P ≤ K

theorem Ok.mono {K K' : ℕ} {P : Prog 8} (h : Ok K P) (hK : K ≤ K') : Ok K' P :=
  ⟨h.1, h.2.trans hK⟩
theorem ok_skip : Ok 0 (.skip : Prog 8) := ⟨trivial, le_rfl⟩
theorem ok_op (o : Op 8) : Ok 1 (.op o) := ⟨trivial, le_rfl⟩
theorem ok_seq {a b : ℕ} {P Q : Prog 8} (hP : Ok a P) (hQ : Ok b Q) : Ok (a + b) (.seq P Q) :=
  ⟨⟨hP.1, hQ.1⟩, Nat.add_le_add hP.2 hQ.2⟩
theorem ok_ite {a : ℕ} {c : Cond 8} {P Q : Prog 8} (hP : Ok a P) (hQ : Ok a Q) :
    Ok (a + 1) (.ite c P Q) :=
  ⟨⟨hP.1, hQ.1⟩, Nat.add_le_add_right (max_le hP.2 hQ.2) 1⟩

theorem ok_incs (r : Fin 8) : ∀ n, Ok n (incs r n)
  | 0 => ok_skip
  | n + 1 => (ok_seq (ok_op (.inc r)) (ok_incs r n)).mono (by omega)

theorem ok_setK (r : Fin 8) (n : ℕ) : Ok (n + 1) (setK r n) :=
  (ok_seq (ok_op (.clr r)) (ok_incs r n)).mono (by omega)

theorem ok_wr (b : Bool) : Ok 3 (wr b) := by
  refine ok_seq (a := 1) (b := 2) (ok_op (.shr 4))
    (ok_seq (a := 1) (b := 1) (ok_op (.shl 4)) ?_)
  cases b
  · exact ok_skip.mono (by omega)
  · exact ok_op (.inc 4)

theorem ok_cwr (c : Option Bool) : Ok 1 (cwr c) := by
  cases c
  · exact ok_skip.mono (by omega)
  · exact ok_op _

theorem ok_mvW (m : Move) : Ok 6 (mvW m) := by
  cases m
  · exact ok_ite (a := 5) (ok_skip.mono (by omega))
      (ok_seq (a := 1) (b := 4) (ok_op (.shl 4))
        (ok_seq (a := 2) (b := 2)
          (ok_ite (a := 1) (ok_op (.inc 4)) (ok_skip.mono (by omega)))
          (ok_seq (a := 1) (b := 1) (ok_op (.shr 3)) (ok_op (.dec 5)))))
  · exact ok_skip.mono (by omega)
  · exact (ok_seq (a := 1) (b := 4) (ok_op (.shl 3))
        (ok_seq (a := 2) (b := 2)
          (ok_ite (a := 1) (ok_op (.inc 3)) (ok_skip.mono (by omega)))
          (ok_seq (a := 1) (b := 1) (ok_op (.shr 4)) (ok_op (.inc 5))))).mono
      (by omega)

theorem ok_mvI (m : Move) : Ok 1 (mvI m) := by
  cases m
  · exact ok_op .inL
  · exact ok_skip.mono (by omega)
  · exact ok_op .inR

theorem ok_mvC (m : Move) : Ok 2 (mvC m) := by
  cases m
  · exact ok_seq (a := 1) (b := 1) (ok_op .catL) (ok_op (.dec 1))
  · exact ok_skip.mono (by omega)
  · exact ok_seq (a := 1) (b := 1) (ok_op .catR) (ok_op (.inc 1))

theorem ok_em (e : Option Bool) : Ok 1 (em e) := by
  cases e
  · exact ok_skip.mono (by omega)
  · exact ok_op _

theorem code_le {n : ℕ} (v : Option (Fin n)) : code v ≤ n := by
  cases v with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem ok_act {n : ℕ} (a : Instruction n) : Ok (n + 15) (act a) :=
  (ok_seq (ok_wr a.workWrite) (ok_seq (ok_cwr a.catalystWrite) (ok_seq (ok_mvW a.workMove)
    (ok_seq (ok_mvI a.inputMove) (ok_seq (ok_mvC a.catalystMove)
      (ok_seq (ok_em a.emit) (ok_setK 2 (code a.next)))))))).mono
    (by have := code_le a.next; omega)

theorem ok_br3 {K : ℕ} {P : Option Bool → Prog 8} (h : ∀ a, Ok K (P a)) : Ok (K + 2) (br3 P) :=
  (ok_ite (a := K + 1) ((h none).mono (by omega)) (ok_ite (h _) (h _)))

theorem ok_brC {K : ℕ} {P : Option Bool → Prog 8} (h : ∀ a, Ok K (P a)) : Ok (K + 2) (brC P) :=
  (ok_ite (a := K + 1) ((h none).mono (by omega)) (ok_ite (h _) (h _)))

theorem ok_brB {K : ℕ} {c : Cond 8} {P : Bool → Prog 8} (h : ∀ a, Ok K (P a)) :
    Ok (K + 1) (brB c P) := ok_ite (h _) (h _)

theorem ok_body (M : Machine) (i : Fin M.states) : Ok (M.states + 23) (body M i) :=
  ok_br3 fun _ => ok_brB fun _ => ok_brC fun _ => ok_brB fun _ => ok_brB fun _ =>
    ok_brB fun _ => ok_act _

theorem ok_bodyN (M : Machine) (j : ℕ) : Ok (M.states + 23) (bodyN M j) := by
  unfold bodyN
  split_ifs with h
  · exact ok_body M _
  · exact ok_skip.mono (by omega)

theorem ok_disp {K : ℕ} {bd : ℕ → Prog 8} (h : ∀ j, Ok K (bd j)) :
    ∀ n j, Ok (2 * n + K) (disp bd j n)
  | 0, _ => ok_skip.mono (by omega)
  | n + 1, j =>
    (ok_seq (a := 1) (ok_op (.dec 2))
      (ok_ite (a := 2 * n + K) ((h j).mono (by omega)) (ok_disp h n (j + 1)))).mono (by omega)

theorem ok_stepP (M : Machine) : Ok (3 * M.states + 23) (stepP M) :=
  (ok_disp (ok_bodyN M) M.states 0).mono (by omega)

theorem ok_initQ (M : Machine) : Ok (M.states + 6) (initQ M) :=
  (ok_seq (ok_setK 2 _) (ok_seq (ok_op (.clr 3))
    (ok_seq (ok_op (.clr 4)) (ok_seq (ok_op (.clr 5)) (ok_op (.clr 1)))))).mono
    (by have := M.start.isLt; omega)

/-! Evaluation lemmas. -/

theorem ev_incs (r : Fin 8) : ∀ (n : ℕ) (s : St 8), s.reg r + n < 2 ^ w →
    ev x w (incs r n) s = setReg s r (s.reg r + n)
  | 0, s, _ => by simp only [incs, ev, Nat.add_zero, sr_id]
  | n + 1, s, h => by
    have h1 : (s.reg r + 1) % 2 ^ w = s.reg r + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [incs, ev, Op.sem, h1]
    rw [ev_incs r n _ (by rw [sr_self]; omega), sr_self, sr_sr]
    congr 1; omega

theorem ev_setK (r : Fin 8) (n : ℕ) (s : St 8) (h : n < 2 ^ w) :
    ev x w (setK r n) s = setReg s r n := by
  simp only [setK, ev, Op.sem]
  rw [ev_incs r n _ (by rw [sr_self]; omega), sr_self, sr_sr, Nat.zero_add]

theorem ev_br3 (P : Option Bool → Prog 8) (s : St 8) :
    ev x w (br3 P) s = ev x w (P (inSymAt x s)) s := by
  rcases h : inSymAt x s with _ | _ | _ <;> simp [br3, ev, Cond.eval, h]

theorem ev_brC (P : Option Bool → Prog 8) (s : St 8) (v : Option Bool)
    (hv : v = if s.reg 1 < s.reg 0 then s.cat[s.ch]? else none)
    (hs : s.reg 1 < s.reg 0 → ∃ b, s.cat[s.ch]? = some b) :
    ev x w (brC P) s = ev x w (P v) s := by
  by_cases h : s.reg 1 < s.reg 0
  · obtain ⟨b, hb⟩ := hs h
    subst hv
    cases b <;> simp [brC, ev, Cond.eval, h, hb]
  · subst hv
    simp [brC, ev, Cond.eval, h]

theorem ev_brB (c : Cond 8) (P : Bool → Prog 8) (s : St 8) :
    ev x w (brB c P) s = ev x w (P (c.eval x s)) s := by
  cases h : c.eval x s <;> simp [brB, ev, h]

theorem ev_disp (bd : ℕ → Prog 8) (i0 : ℕ) : ∀ (n j : ℕ) (s : St 8), j ≤ i0 → i0 < j + n →
    s.reg 2 = i0 - j + 1 → ev x w (disp bd j n) s = ev x w (bd i0) (setReg s 2 0)
  | 0, j, s, h1, h2, _ => by omega
  | n + 1, j, s, h1, h2, h3 => by
    simp only [disp, ev, Op.sem, Cond.eval, sr_self, h3, Nat.add_sub_cancel]
    by_cases hj : i0 = j
    · subst hj; simp
    · have hne : i0 - j ≠ 0 := by omega
      simp only [beq_iff_eq, hne, if_false]
      rw [ev_disp bd i0 n (j + 1) _ (by omega) (by omega) (by rw [sr_self]; omega), sr_sr]

end prog

/-! ### Invariants of the simulation -/
section inv
variable {x : List Bool}

structure Inv0 (ℓ : ℕ) (rest out0 : List Bool) (ih h chd : ℕ) (work : ℕ → Bool)
    (cat out : List Bool) (s : St 8) : Prop where
  l0 : s.reg 0 = ℓ
  fih : s.ih = ih
  hd : s.reg 5 = h
  tape : TapeRep work h (s.reg 3) (s.reg 4)
  fchd : s.reg 1 = chd
  fch : s.ch = chd
  fcat : s.cat = cat ++ rest
  fout : s.out = out0 ++ out

variable {ℓ ih h chd : ℕ} {rest out0 : List Bool} {work : ℕ → Bool} {cat out : List Bool}
  {s : St 8}

theorem Inv0.set2 (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (v : ℕ) :
    Inv0 ℓ rest out0 ih h chd work cat out (setReg s 2 v) := by
  refine ⟨?_, hI.fih, ?_, ?_, ?_, hI.fch, hI.fcat, hI.fout⟩
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.l0
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.tape
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.fchd

theorem Inv0.set4 (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (v : ℕ) {work' : ℕ → Bool}
    (ht : TapeRep work' h (s.reg 3) v) :
    Inv0 ℓ rest out0 ih h chd work' cat out (setReg s 4 v) := by
  refine ⟨?_, hI.fih, ?_, ?_, ?_, hI.fch, hI.fcat, hI.fout⟩
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.l0
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact ht
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.fchd

theorem Inv0.set345 (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (a b c : ℕ)
    (ht : TapeRep work c a b) :
    Inv0 ℓ rest out0 ih c chd work cat out (setReg (setReg (setReg s 3 a) 4 b) 5 c) := by
  refine ⟨?_, hI.fih, ?_, ?_, ?_, hI.fch, hI.fcat, hI.fout⟩
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.l0
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact ht
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.fchd

theorem Inv0.set435 (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (a b c : ℕ)
    (ht : TapeRep work c b a) :
    Inv0 ℓ rest out0 ih c chd work cat out (setReg (setReg (setReg s 4 a) 3 b) 5 c) := by
  refine ⟨?_, hI.fih, ?_, ?_, ?_, hI.fch, hI.fcat, hI.fout⟩
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.l0
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact ht
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.fchd

theorem pow4 {S W : ℕ} (hW : S + 2 ≤ W) : 4 * 2 ^ S ≤ 2 ^ W :=
  calc 4 * 2 ^ S = 2 ^ (S + 2) := by ring
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW

theorem inv_wr {S W : ℕ} (b : Bool)
    (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (hbl : ∀ j, S ≤ j → work j = false)
    (hW : S + 2 ≤ W) :
    Inv0 ℓ rest out0 ih h chd (Function.update work h b) cat out (ev x W (wr b) s) := by
  obtain ⟨hR, hL⟩ := tape_bounds hI.tape hbl
  have h1 : 2 ^ (S - h) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h2 := pow4 hW
  have m1 : 2 * (s.reg 4 / 2) % 2 ^ W = 2 * (s.reg 4 / 2) := Nat.mod_eq_of_lt (by omega)
  have m2 : (2 * (s.reg 4 / 2) + 1) % 2 ^ W = 2 * (s.reg 4 / 2) + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have e : ev x W (wr b) s = setReg s 4 (2 * (s.reg 4 / 2) + b.toNat) := by
    cases b
    · simp only [wr, ev, Op.sem, sr_self, sr_sr, m1, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Nat.add_zero]
    · simp only [wr, ev, Op.sem, sr_self, sr_sr, m1, m2, ↓reduceIte, Bool.toNat_true]
  rw [e]
  exact hI.set4 _ (tape_write hI.tape b)

theorem inv_cwr {W : ℕ} (cw : Option Bool)
    (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (hleg : cw.isSome → chd < cat.length) :
    Inv0 ℓ rest out0 ih h chd work (catUpd cw cat chd) out (ev x W (cwr cw) s) := by
  cases cw with
  | none => exact hI
  | some b =>
    have hl : chd < cat.length := hleg rfl
    refine ⟨hI.l0, hI.fih, hI.hd, hI.tape, hI.fchd, hI.fch, ?_, hI.fout⟩
    show s.cat.set s.ch b = cat.set chd b ++ rest
    rw [hI.fcat, hI.fch, List.set_append_left _ _ hl]

theorem inv_mvW {S W : ℕ} (m : Move)
    (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (hbl : ∀ j, S ≤ j → work j = false)
    (hh : h < S) (hW : S + 2 ≤ W) :
    Inv0 ℓ rest out0 ih (m.apply h) chd work cat out (ev x W (mvW m) s) := by
  obtain ⟨hR, hL⟩ := tape_bounds hI.tape hbl
  have h1 : 2 ^ (S - h) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h2 := pow4 hW
  have h3 : 2 * 2 ^ h ≤ 2 ^ S := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hh
  have h4 : S < 2 ^ S := Nat.lt_two_pow_self
  cases m with
  | stay => exact hI
  | right =>
    have hodd := tape_odd hI.tape
    have tr := tape_right hI.tape
    have m1 : 2 * s.reg 3 % 2 ^ W = 2 * s.reg 3 := Nat.mod_eq_of_lt (by omega)
    have m2 : (2 * s.reg 3 + 1) % 2 ^ W = 2 * s.reg 3 + 1 := Nat.mod_eq_of_lt (by omega)
    have m3 : (h + 1) % 2 ^ W = h + 1 := Nat.mod_eq_of_lt (by omega)
    have e : ev x W (mvW .right) s =
        setReg (setReg (setReg s 3 (2 * s.reg 3 + (work h).toNat)) 4 (s.reg 4 / 2)) 5 (h + 1) := by
      cases hw : work h <;> rw [hw] at hodd
      · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hodd, m1, m2, m3, sr_sr, hI.hd, Bool.false_eq_true, Bool.toNat_false, Nat.add_zero]
      · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hodd, m1, m2, m3, sr_sr, hI.hd, Bool.toNat_true]
    rw [e]
    exact hI.set345 _ _ _ tr
  | left =>
    by_cases h0 : h = 0
    · have e : ev x W (mvW .left) s = s := by
        simp only [mvW, ev, Cond.eval, hI.hd, h0, beq_self_eq_true, ↓reduceIte]
      rw [e]
      subst h0
      exact hI
    · have hpos : 0 < h := Nat.pos_of_ne_zero h0
      have hodd := tape_oddL hI.tape hpos
      have tl := tape_left hI.tape hpos
      have hz : (h == 0) = false := by simpa using h0
      have m1 : 2 * s.reg 4 % 2 ^ W = 2 * s.reg 4 := Nat.mod_eq_of_lt (by omega)
      have m2 : (2 * s.reg 4 + 1) % 2 ^ W = 2 * s.reg 4 + 1 := Nat.mod_eq_of_lt (by omega)
      have e : ev x W (mvW .left) s =
          setReg (setReg (setReg s 4 (2 * s.reg 4 + (work (h - 1)).toNat)) 3 (s.reg 3 / 2)) 5
            (h - 1) := by
        cases hw : work (h - 1) <;> rw [hw] at hodd
        · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            hz, hodd, m1, m2, sr_sr, hI.hd, Bool.false_eq_true, Bool.toNat_false, Nat.add_zero]
        · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            hz, hodd, m1, m2, sr_sr, hI.hd, Bool.false_eq_true, Bool.toNat_true]
      rw [e]
      exact hI.set435 _ _ _ tl

theorem inv_mvI {W : ℕ} (m : Move)
    (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (hleg : m.apply ih ≤ x.length + 1) :
    Inv0 ℓ rest out0 (m.apply ih) h chd work cat out (ev x W (mvI m) s) := by
  cases m with
  | stay => exact hI
  | left =>
    refine ⟨hI.l0, ?_, hI.hd, hI.tape, hI.fchd, hI.fch, hI.fcat, hI.fout⟩
    show s.ih - 1 = ih - 1
    rw [hI.fih]
  | right =>
    have hl : ih + 1 ≤ x.length + 1 := hleg
    refine ⟨hI.l0, ?_, hI.hd, hI.tape, hI.fchd, hI.fch, hI.fcat, hI.fout⟩
    show (if s.ih ≤ x.length then s.ih + 1 else s.ih) = ih + 1
    rw [hI.fih, if_pos (by omega)]

theorem inv_mvC {W : ℕ} (m : Move)
    (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (hlen : cat.length = ℓ) (hℓW : ℓ < 2 ^ W)
    (hleg : m.apply chd ≤ cat.length) :
    Inv0 ℓ rest out0 ih h (m.apply chd) work cat out (ev x W (mvC m) s) := by
  cases m with
  | stay => exact hI
  | left =>
    have e : ev x W (mvC .left) s = setReg { s with ch := s.ch - 1 } 1 (s.reg 1 - 1) := by
      simp only [mvC, ev, Op.sem]
    rw [e]
    refine ⟨?_, hI.fih, ?_, ?_, ?_, ?_, hI.fcat, hI.fout⟩
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.l0
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.tape
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      show s.reg 1 - 1 = chd - 1
      rw [hI.fchd]
    · show s.ch - 1 = chd - 1
      rw [hI.fch]
  | right =>
    have hl : chd + 1 ≤ cat.length := hleg
    have hlt : s.ch < s.cat.length := by
      rw [hI.fch, hI.fcat, List.length_append]; omega
    have hm : (s.reg 1 + 1) % 2 ^ W = s.reg 1 + 1 := by
      rw [hI.fchd]; exact Nat.mod_eq_of_lt (by omega)
    have e : ev x W (mvC .right) s = setReg { s with ch := s.ch + 1 } 1 (s.reg 1 + 1) := by
      simp only [mvC, ev, Op.sem, hlt, ↓reduceIte, hm]
    rw [e]
    refine ⟨?_, hI.fih, ?_, ?_, ?_, ?_, hI.fcat, hI.fout⟩
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.l0
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.tape
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      show s.reg 1 + 1 = chd + 1
      rw [hI.fchd]
    · show s.ch + 1 = chd + 1
      rw [hI.fch]

theorem inv_em {W : ℕ} (e : Option Bool)
    (hI : Inv0 ℓ rest out0 ih h chd work cat out s) :
    Inv0 ℓ rest out0 ih h chd work cat (out ++ e.toList) (ev x W (em e) s) := by
  cases e with
  | none =>
    have : out ++ (none : Option Bool).toList = out := by simp
    rw [this]; exact hI
  | some b =>
    refine ⟨hI.l0, hI.fih, hI.hd, hI.tape, hI.fchd, hI.fch, hI.fcat, ?_⟩
    show s.out ++ [b] = out0 ++ (out ++ [b])
    rw [hI.fout, List.append_assoc]

theorem inv_act {n S W : ℕ} (a : Instruction n)
    (hI : Inv0 ℓ rest out0 ih h chd work cat out s) (hbl : ∀ j, S ≤ j → work j = false)
    (hh : h < S) (hW : S + 2 ≤ W) (hn : n + 1 < 2 ^ W) (hlen : cat.length = ℓ)
    (hℓW : ℓ < 2 ^ W)
    (hleg : a.inputMove.apply ih ≤ x.length + 1 ∧
      a.catalystMove.apply chd ≤ cat.length ∧
      (a.catalystWrite.isSome → chd < cat.length)) :
    Inv0 ℓ rest out0 (a.inputMove.apply ih) (a.workMove.apply h) (a.catalystMove.apply chd)
        (Function.update work h a.workWrite)
        (catUpd a.catalystWrite cat chd)
        (out ++ a.emit.toList) (ev x W (act a) s) ∧
      (ev x W (act a) s).reg 2 = code a.next := by
  have hbl' : ∀ j, S ≤ j → Function.update work h a.workWrite j = false := fun j hj => by
    rw [Function.update_of_ne (by omega)]; exact hbl j hj
  have hlen' : (catUpd a.catalystWrite cat chd).length = ℓ := by
    cases a.catalystWrite <;> simp [catUpd, hlen]
  have h1 := inv_wr (x := x) a.workWrite hI hbl hW
  have h2 := inv_cwr (x := x) (W := W) a.catalystWrite h1 hleg.2.2
  have h3 := inv_mvW (x := x) a.workMove h2 hbl' hh hW
  have h4 := inv_mvI (W := W) a.inputMove h3 hleg.1
  have h5 := inv_mvC (x := x) a.catalystMove h4 hlen' hℓW (by rw [hlen']; rw [hlen] at hleg; exact hleg.2.1)
  have h6 := inv_em (x := x) (W := W) a.emit h5
  have hk : code a.next < 2 ^ W := by have := code_le a.next; omega
  simp only [act, ev]
  rw [ev_setK _ _ _ hk]
  exact ⟨h6.set2 _, sr_self _ _ _⟩

end inv

/-! ### The machine side -/
section machine

def MInv (S ℓ : ℕ) {M : Machine} (c : Configuration M) : Prop :=
  c.catalyst.length = ℓ ∧ c.catalystHead ≤ ℓ ∧ ∀ j, S ≤ j → c.work j = false

theorem ite_some {α : Type} {p : Prop} [Decidable p] {v c : α}
    (h : (if p then some v else none) = some c) : p ∧ c = v := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact ⟨hp, (Option.some.inj h).symm⟩
  · rw [if_neg hp] at h; exact absurd h (by simp)

theorem step_char {M : Machine} {x : List Bool} {c c' : Configuration M} {q : Fin M.states}
    (hq : c.state = some q) (hs : M.step x c = some c') :
    ∃ a : Instruction M.states,
      a = M.table q (if c.inputHead = 0 then none else x[c.inputHead - 1]?)
        (c.work c.workHead) c.catalyst[c.catalystHead]? (c.inputHead == 0) (c.workHead == 0)
        (c.catalystHead == 0) ∧
      (a.inputMove.apply c.inputHead ≤ x.length + 1 ∧
        a.catalystMove.apply c.catalystHead ≤ c.catalyst.length ∧
        (a.catalystWrite.isSome → c.catalystHead < c.catalyst.length)) ∧
      c' = ⟨a.next, a.inputMove.apply c.inputHead, a.workMove.apply c.workHead,
        a.catalystMove.apply c.catalystHead,
        Function.update c.work c.workHead a.workWrite,
        catUpd a.catalystWrite c.catalyst c.catalystHead,
        c.output ++ a.emit.toList⟩ := by
  obtain ⟨st, ih, wh, chd, wk, cat, out⟩ := c
  simp only at hq
  subst hq
  simp only [Machine.step] at hs
  obtain ⟨hl, hc⟩ := ite_some hs
  exact ⟨_, rfl, hl, hc⟩

theorem step_halted {M : Machine} {x : List Bool} {c : Configuration M} (h : c.state = none) :
    M.step x c = some c := by
  simp [Machine.step, h]

theorem run_succ' (M : Machine) (x τ : List Bool) (t : ℕ) :
    M.run x τ (t + 1) = (M.run x τ t).bind (M.step x) := rfl

theorem run_prefix {M : Machine} {x τ : List Bool} : ∀ {t : ℕ} {c : Configuration M},
    M.run x τ t = some c → ∀ s, s ≤ t → ∃ c', M.run x τ s = some c'
  | 0, c, h, s, hs => by
    have : s = 0 := by omega
    subst this; exact ⟨c, h⟩
  | t + 1, c, h, s, hs => by
    rcases Nat.lt_or_ge s (t + 1) with h1 | h1
    · rw [run_succ'] at h
      cases hr : M.run x τ t with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some c0 => exact run_prefix hr s (by omega)
    · have : s = t + 1 := by omega
      subst this; exact ⟨c, h⟩

theorem run_halted {M : Machine} {x τ : List Bool} {i : ℕ} {c : Configuration M}
    (hr : M.run x τ i = some c) (hn : c.state = none) : ∀ m, M.run x τ (i + m) = some c
  | 0 => hr
  | m + 1 => by
    show (M.run x τ (i + m)).bind (M.step x) = some c
    rw [run_halted hr hn m]
    exact step_halted hn

theorem run_minv {M : Machine} {x τ : List Bool} {t S ℓ : ℕ} (hτ : τ.length = ℓ)
    (hwb : M.workBound x τ t S) :
    ∀ i, i ≤ t → ∀ c, M.run x τ i = some c → MInv S ℓ c
  | 0, _, c, h => by
    have : c = M.initial τ := (Option.some.inj h).symm
    subst this; exact ⟨hτ, Nat.zero_le _, fun _ _ => rfl⟩
  | i + 1, hi, c, h => by
    rw [run_succ'] at h
    cases hr : M.run x τ i with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some c0 =>
      rw [hr] at h
      have hs : M.step x c0 = some c := h
      have hm := run_minv hτ hwb i (by omega) c0 hr
      have hh := hwb i (by omega) c0 hr
      cases hst : c0.state with
      | none =>
        rw [step_halted hst] at hs
        rw [← Option.some.inj hs]; exact hm
      | some q =>
        obtain ⟨a, _, hleg, rfl⟩ := step_char hst hs
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · show (catUpd a.catalystWrite c0.catalyst c0.catalystHead).length = ℓ
          cases a.catalystWrite <;> simp [catUpd, hm.1]
        · show a.catalystMove.apply c0.catalystHead ≤ ℓ
          rw [← hm.1]; exact hleg.2.1
        · show Function.update c0.work c0.workHead a.workWrite j = false
          rw [Function.update_of_ne (by omega)]; exact hm.2.2 j hj

end machine

/-! ### The simulation -/
section sim

def Sim (ℓ : ℕ) (rest out0 : List Bool) {M : Machine} (c : Configuration M) (s : St 8) : Prop :=
  Inv0 ℓ rest out0 c.inputHead c.workHead c.catalystHead c.work c.catalyst c.output s ∧
    s.reg 2 = code c.state

theorem sim_step {M : Machine} {x : List Bool} {W S ℓ : ℕ} {rest out0 : List Bool}
    {c c' : Configuration M} {s : St 8} {q : Fin M.states} (hq : c.state = some q)
    (hm : MInv S ℓ c) (hh : c.workHead < S) (hs : M.step x c = some c') (hW : S + 2 ≤ W)
    (hW2 : M.states + 1 < 2 ^ W) (hℓW : ℓ < 2 ^ W) (hsim : Sim ℓ rest out0 c s) :
    Sim ℓ rest out0 c' (ev x W (stepP M) s) := by
  obtain ⟨a, ha, hleg, rfl⟩ := step_char hq hs
  obtain ⟨hI, hq2⟩ := hsim
  rw [hq] at hq2
  have hI0 : Inv0 ℓ rest out0 c.inputHead c.workHead c.catalystHead c.work c.catalyst c.output
    (setReg s 2 0) := hI.set2 0
  have hm1 : c.catalyst.length = ℓ := hm.1
  have hm2 : c.catalystHead ≤ ℓ := hm.2.1
  have hv : c.catalyst[c.catalystHead]? =
      if (setReg s 2 0).reg 1 < (setReg s 2 0).reg 0 then
        (setReg s 2 0).cat[(setReg s 2 0).ch]? else none := by
    rw [hI0.fchd, hI0.l0]
    simp only [sr_cat, sr_ch, hI.fch, hI.fcat]
    by_cases hlt : c.catalystHead < ℓ
    · rw [if_pos hlt, List.getElem?_append_left (by omega)]
    · rw [if_neg hlt, List.getElem?_eq_none_iff.mpr (by omega)]
  have hsome : (setReg s 2 0).reg 1 < (setReg s 2 0).reg 0 →
      ∃ b, (setReg s 2 0).cat[(setReg s 2 0).ch]? = some b := by
    intro hlt
    rw [hI0.fchd, hI0.l0] at hlt
    simp only [sr_cat, sr_ch, hI.fch, hI.fcat]
    exact ⟨_, List.getElem?_eq_getElem (by rw [List.length_append]; omega)⟩
  have e0 : ev x W (stepP M) s = ev x W (act a) (setReg s 2 0) := by
    unfold stepP
    rw [ev_disp (bodyN M) q.val M.states 0 s (Nat.zero_le _) (by omega) (by rw [hq2]; rfl)]
    have hb : bodyN M q.val = body M q := by unfold bodyN; rw [dif_pos q.isLt]
    rw [hb]
    unfold body
    simp only [ev_br3, ev_brB]
    rw [ev_brC _ _ _ hv hsome]
    simp only [ev_brB]
    have e1 : inSymAt x (setReg s 2 0)
        = (if c.inputHead = 0 then none else x[c.inputHead - 1]?) := by
      unfold inSymAt; rw [hI0.fih]
    have e2 : (Cond.odd 4).eval x (setReg s 2 0) = c.work c.workHead := tape_odd hI0.tape
    have e3 : (Cond.inOrigin : Cond 8).eval x (setReg s 2 0) = (c.inputHead == 0) := by
      simp only [Cond.eval]; rw [hI0.fih]
    have e4 : (Cond.zero 5).eval x (setReg s 2 0) = (c.workHead == 0) := by
      simp only [Cond.eval]; rw [hI0.hd]
    have e5 : (Cond.zero 1).eval x (setReg s 2 0) = (c.catalystHead == 0) := by
      simp only [Cond.eval]; rw [hI0.fchd]
    rw [e1, e2, e3, e4, e5, ← ha]
  rw [e0]
  exact inv_act a hI0 hm.2.2 hh hW hW2 hm.1 hℓW hleg

theorem loop_sim {M : Machine} {x τ : List Bool} {W S ℓ t : ℕ} {rest out0 : List Bool}
    {cT : Configuration M} (hτ : τ.length = ℓ) (hT : M.run x τ t = some cT)
    (hTn : cT.state = none) (hwb : M.workBound x τ t S) (hW : S + 2 ≤ W)
    (hW2 : M.states + 1 < 2 ^ W) (hℓW : ℓ < 2 ^ W) :
    ∀ (n i : ℕ) (c : Configuration M) (s : St 8), i + n = t → M.run x τ i = some c →
      Sim ℓ rest out0 c s →
      ∃ s' T, Exec x W (.loop (.neg (.zero 2)) (stepP M)) s s' T ∧ Sim ℓ rest out0 cT s' ∧
        T ≤ (n + 1) * (3 * M.states + 24) := by
  intro n
  induction n with
  | zero =>
    intro i c s hi hr hsim
    have : i = t := by omega
    subst this
    have hc : c = cT := Option.some.inj (hr.symm.trans hT)
    subst hc
    refine ⟨s, 1, .loopF ?_, hsim, by omega⟩
    have h2 : s.reg 2 = 0 := by rw [hsim.2, hTn]; rfl
    simp [Cond.eval, h2]
  | succ n ih =>
    intro i c s hi hr hsim
    cases hst : c.state with
    | none =>
      have hc : c = cT := by
        have := run_halted hr hst (n + 1)
        rw [hi, hT] at this
        exact (Option.some.inj this).symm
      subst hc
      refine ⟨s, 1, .loopF ?_, hsim, ?_⟩
      · have h2 : s.reg 2 = 0 := by rw [hsim.2, hst]; rfl
        simp [Cond.eval, h2]
      · have : 1 * 1 ≤ (n + 1 + 1) * (3 * M.states + 24) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    | some q =>
      obtain ⟨c', hr'⟩ := run_prefix hT (i + 1) (by omega)
      have hs : M.step x c = some c' := by
        have := hr'
        rw [run_succ', hr] at this
        exact this
      have hsim' := sim_step hst (run_minv hτ hwb i (by omega) c hr) (hwb i (by omega) c hr) hs
        hW hW2 hℓW hsim
      obtain ⟨t1, e1, ht1⟩ := exec_ev (x := x) (w := W) (stepP M) (ok_stepP M).1 s
      obtain ⟨s', T, e2, hs', hT'⟩ := ih (i + 1) c' _ (by omega) hr' hsim'
      refine ⟨s', t1 + T + 1, .loopT ?_ e1 e2, hs', ?_⟩
      · have h2 : s.reg 2 = q.val + 1 := by rw [hsim.2, hst]; rfl
        simp [Cond.eval, h2]
      · have := (ok_stepP M).2
        have e : (n + 1 + 1) * (3 * M.states + 24)
            = (n + 1) * (3 * M.states + 24) + (3 * M.states + 24) := by ring
        omega

theorem init_sim {x τ : List Bool} (M : Machine) {W ℓ : ℕ} (hW2 : M.states + 1 < 2 ^ W)
    (s : St 8) (h0 : s.reg 0 = ℓ) (hih : s.ih = 0) (hch : s.ch = 0) (hcat : s.cat = τ) :
    Sim ℓ (τ.drop ℓ) s.out (M.initial (τ.take ℓ)) (ev x W (initQ M) s) := by
  have hk : M.start.val + 1 < 2 ^ W := by have := M.start.isLt; omega
  have e : ev x W (initQ M) s = setReg (setReg (setReg (setReg (setReg s 2
      (M.start.val + 1)) 3 0) 4 0) 5 0) 1 0 := by
    simp only [initQ, ev, Op.sem, ev_setK _ _ _ hk]
  rw [e]
  refine ⟨⟨?_, hih, ?_, ?_, ?_, hch, ?_, ?_⟩, ?_⟩
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact h0
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact tape_init
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
  · show s.cat = τ.take ℓ ++ τ.drop ℓ
    rw [hcat, List.take_append_drop]
  · show s.out = s.out ++ []
    rw [List.append_nil]
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl

theorem core (M : Machine) {x τ : List Bool} {ℓ t S W : ℕ} {cfg : Configuration M}
    (hℓ : ℓ ≤ τ.length) (hrun : M.run x (τ.take ℓ) t = some cfg) (hn : cfg.state = none)
    (hwb : M.workBound x (τ.take ℓ) t S) (hW : S + 2 ≤ W) (hW2 : M.states + 1 < 2 ^ W)
    (hℓW : ℓ < 2 ^ W) (s : St 8) (h0 : s.reg 0 = ℓ) (hih : s.ih = 0) (hch : s.ch = 0)
    (hcat : s.cat = τ) :
    ∃ s' t', Exec x W (mainP M) s s' t' ∧ s'.cat = cfg.catalyst ++ τ.drop ℓ ∧
      s'.out = s.out ++ cfg.output ∧ s'.ih = cfg.inputHead ∧ s'.ch = cfg.catalystHead ∧
      t' ≤ (4 * M.states + 30) * (t + 1) := by
  have hτ : (τ.take ℓ).length = ℓ := by rw [List.length_take]; omega
  obtain ⟨t2, e2, ht2⟩ := exec_ev (x := x) (w := W) (initQ M) (ok_initQ M).1 s
  have hsim := init_sim (x := x) (τ := τ) M hW2 s h0 hih hch hcat
  obtain ⟨s', T', e3, hs', hT'⟩ := loop_sim hτ hrun hn hwb hW hW2 hℓW t 0
    (M.initial (τ.take ℓ)) _ (by omega) rfl hsim
  refine ⟨s', _, .seq e2 e3, hs'.1.fcat, hs'.1.fout, hs'.1.fih, hs'.1.fch, ?_⟩
  have h1 := (ok_initQ M).2
  have e : (4 * M.states + 30) * (t + 1)
      = (t + 1) * (3 * M.states + 24) + (t + 1) * (M.states + 6) := by ring
  have h2 : M.states + 6 ≤ (t + 1) * (M.states + 6) := Nat.le_mul_of_pos_left _ (by omega)
  omega

def ρ {R base : ℕ} (hR : base + 8 ≤ R) (i : Fin 8) : Fin R := ⟨base + i.val, by omega⟩

theorem ρ_inj {R base : ℕ} (hR : base + 8 ≤ R) : Function.Injective (ρ hR) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [ρ] at this
  exact Fin.ext (by omega)

theorem final (M : Machine) {R base : ℕ} (hR : base + 8 ≤ R) (x τ : List Bool) (ℓ t S W : ℕ)
    (cfg : Configuration M) (hℓ : ℓ ≤ τ.length) (hrun : M.run x (τ.take ℓ) t = some cfg)
    (hn : cfg.state = none) (hwb : M.workBound x (τ.take ℓ) t S) (hW : S + 2 ≤ W)
    (hM : M.states + 2 ≤ 2 ^ W) (hℓW : ℓ + 2 ≤ 2 ^ W) (s : St R) (hs : ∀ r, s.reg r < 2 ^ W)
    (h0 : s.reg ⟨base, by omega⟩ = ℓ) (hih : s.ih = 0) (hch : s.ch = 0) (hcat : s.cat = τ) :
    Terminates x W (liftP (ρ hR) (mainP M)) s
      (fun s' => s'.cat = cfg.catalyst ++ τ.drop ℓ ∧ s'.out = s.out ++ cfg.output ∧
        s'.ih = cfg.inputHead ∧ s'.ch = cfg.catalystHead ∧
        (∀ r : Fin R, (r.val < base ∨ base + 8 ≤ r.val) → s'.reg r = s.reg r) ∧
        (∀ r, s'.reg r < 2 ^ W))
      ((4 * M.states + 30) * (t + 1)) := by
  obtain ⟨f, s0, rfl⟩ : ∃ (f : Fin R → ℕ) (s0 : St 8), comb (ρ hR) f s0 = s :=
    ⟨_, _, comb_proj _ (ρ_inj hR) s⟩
  have h0' : s0.reg 0 = ℓ := by
    rw [← comb_nat _ (ρ_inj hR) f s0 0]; exact h0
  obtain ⟨s', t', he, hc, ho, hih', hch', ht⟩ :=
    core M hℓ hrun hn hwb hW (by omega) (by omega) s0 h0' hih hch hcat
  have hlift := lift_exec (ρ hR) (ρ_inj hR) f he
  refine ⟨comb (ρ hR) f s', t', hlift, ⟨hc, ho, hih', hch', ?_, exec_bdd hlift hs⟩, ht⟩
  intro r hr
  have hnot : ¬ ∃ a, ρ hR a = r := by
    rintro ⟨a, rfl⟩
    simp only [ρ, Fin.val_mk] at hr
    have := a.isLt
    omega
  show Function.extend (ρ hR) s'.reg f r = Function.extend (ρ hR) s0.reg f r
  rw [Function.extend_apply' _ _ _ hnot, Function.extend_apply' _ _ _ hnot]

end sim

end MachProg

theorem solution (M : CatalyticMatching.General.Machine) (R base : ℕ) (hR : base + 8 ≤ R) :
    ∃ (P : CatalyticMatching.Impl.Prog R) (K : ℕ),
      ∀ (x τ : List Bool) (ℓ t S W : ℕ) (cfg : CatalyticMatching.General.Configuration M),
        ℓ ≤ τ.length →
        M.run x (τ.take ℓ) t = some cfg → cfg.state = none →
        M.workBound x (τ.take ℓ) t S →
        S + 2 ≤ W → M.states + 2 ≤ 2 ^ W → ℓ + 2 ≤ 2 ^ W →
        ∀ s : CatalyticMatching.Impl.St R,
          (∀ r, s.reg r < 2 ^ W) → s.reg ⟨base, by omega⟩ = ℓ →
          s.ih = 0 → s.ch = 0 → s.cat = τ →
          CatalyticMatching.Impl.Terminates x W P s (fun s' =>
            s'.cat = cfg.catalyst ++ τ.drop ℓ ∧ s'.out = s.out ++ cfg.output ∧
            s'.ih = cfg.inputHead ∧ s'.ch = cfg.catalystHead ∧
            (∀ r : Fin R, (r.val < base ∨ base + 8 ≤ r.val) → s'.reg r = s.reg r) ∧
            (∀ r, s'.reg r < 2 ^ W))
            (K * (t + 1)) :=
  ⟨MachProg.liftP (MachProg.ρ hR) (MachProg.mainP M), 4 * M.states + 30,
    fun x τ ℓ t S W cfg hℓ hrun hn hwb hW hM hℓW s hs h0 hih hch hcat =>
      MachProg.final M hR x τ ℓ t S W cfg hℓ hrun hn hwb hW hM hℓW s hs h0 hih hch hcat⟩
