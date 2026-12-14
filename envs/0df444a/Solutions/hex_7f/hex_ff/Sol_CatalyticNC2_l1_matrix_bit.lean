-- Prove2me | solution 1 for CatalyticNC2.l1_matrix_bit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:24:07.629878+00:00
-- url     : https://prove2.me/submissions/d034c384-5298-46c3-8927-00596347bead

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec
import Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolMatrixBit

variable {x : List Bool} {w : ℕ}

/-! ### Pure layer -/

/-- One step of a path: at an operation gate go left on digit `0`, right otherwise. -/
def nx (C : Circuit) (a d : ℕ) : ℕ :=
  match C[a]? with
  | some (.op _ l r) => if d = 0 then l else r
  | _ => a

/-- The Boolean function of gate `a` (as used by `slabOp`). -/
def gop (C : Circuit) (x' : List Bool) (a : ℕ) : Bool → Bool → Bool :=
  match C[a]? with
  | some (.op f _ _) => f
  | some (.input i) => fun _ _ => x'.getD i false
  | some (.const c) => fun _ _ => c
  | none => fun _ _ => false

theorem slabGate_succ (C : Circuit) (len v m : ℕ) :
    slabGate C (len + 1) v m = nx C (slabGate C len v (m / 2)) (m % 2) := by
  rw [slabGate, nx]
  rfl

theorem slabOp_eq (C : Circuit) (x' : List Bool) (b v j m : ℕ) :
    slabOp C x' b v j m = gop C x' (slabGate C (b - j) v m) := rfl

theorem walk_step (C : Circuit) (g0 len m k : ℕ) (hk : k + 1 ≤ len) :
    slabGate C (len - k) g0 (m / 2 ^ k) =
      nx C (slabGate C (len - (k + 1)) g0 (m / 2 ^ (k + 1))) (m / 2 ^ k % 2) := by
  have e : len - k = (len - (k + 1)) + 1 := by omega
  rw [e, slabGate_succ, Nat.div_div_eq_div_mul, ← pow_succ]

theorem mod_step (m k : ℕ) :
    (m % 2 ^ (k + 1) < 2 ^ k ↔ m / 2 ^ k % 2 = 0) ∧
    m % 2 ^ k = (if m % 2 ^ (k + 1) < 2 ^ k then m % 2 ^ (k + 1)
      else m % 2 ^ (k + 1) - 2 ^ k) := by
  have h1 : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (m / 2 ^ k % 2) := Nat.mod_pow_succ
  have h2 : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h
  · rw [h] at h1
    have h1' : m % 2 ^ (k + 1) = m % 2 ^ k := by omega
    rw [h1', if_pos h2]
    exact ⟨⟨fun _ => h, fun _ => h2⟩, rfl⟩
  · rw [h] at h1
    have h1' : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k := by omega
    rw [h1', if_neg (by omega)]
    exact ⟨⟨fun hh => by omega, fun hh => by omega⟩, by omega⟩

theorem testBit_of_lt (u k : ℕ) (h : u % 2 ^ (k + 1) < 2 ^ k) : u.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := (mod_step u k).1.1 h
  simp [this]

theorem testBit_of_not_lt (u k : ℕ) (h : ¬ u % 2 ^ (k + 1) < 2 ^ k) : u.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : u / 2 ^ k % 2 ≠ 0 := fun h0 => h ((mod_step u k).1.2 h0)
  have h2 : u / 2 ^ k % 2 = 1 := by omega
  simp [h2]

theorem dsum_step (n : ℕ) (hn : 0 < n) :
    (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
  rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

theorem dsum_le : ∀ (b i : ℕ), i < 2 ^ b → (Nat.digits 2 i).sum ≤ b
  | 0, i, h => by
    have : i = 0 := by simpa using h
    subst this; simp
  | b + 1, i, h => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [dsum_step i hi]
      have h' : i / 2 < 2 ^ b := by rw [pow_succ] at h; omega
      have := dsum_le b (i / 2) h'
      omega

theorem pv_even (n : ℕ) (h : n % 2 = 0) : padicValNat 2 (n + 1) = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem pv_odd (n : ℕ) (h : n % 2 = 1) :
    padicValNat 2 (n + 1) = padicValNat 2 (n / 2 + 1) + 1 := by
  have e : n + 1 = 2 * (n / 2 + 1) := by omega
  rw [e, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  omega

theorem pv_le_dsum (i : ℕ) : padicValNat 2 (i + 1) ≤ (Nat.digits 2 i).sum := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [pv_even i h]; exact Nat.zero_le _
    · have hi : 0 < i := by omega
      rw [pv_odd i h, dsum_step i hi, h]
      have := ih (i / 2) (by omega)
      omega

theorem vecBit_zero (G lam : ℕ) : vecBit (0 : Fin G → ZMod 2) lam = false := by
  unfold vecBit
  split <;> simp

theorem vecBit_buf (G b L sl lam : ℕ) (cat : List Bool) (h1 : 1 ≤ sl) (h2 : sl ≤ L) :
    vecBit ((memOf (Layout.mk G b L) cat).buf sl).1 lam =
      (decide (lam < G) && cat.getD ((sl - 1) * G + lam) false) := by
  unfold vecBit
  have h3 : sl ≤ L + 1 := by omega
  by_cases hl : lam < G
  · rw [dif_pos hl]
    simp only [memOf, Layout.bufAddr, hl, decide_true, Bool.true_and]
    simp [h1, h3]
  · rw [dif_neg hl]; simp [hl]

/-! ### Syntactic frames -/

/-- Every register written by the program lies in `S`, and the program never writes the
catalytic tape or the output. -/
def pInS (S : Reg → Prop) : Prog NR → Prop
  | .skip => True
  | .op o => o.inS S
  | .seq p q => pInS S p ∧ pInS S q
  | .ite _ p q => pInS S p ∧ pInS S q
  | .loop _ p => pInS S p

theorem frame_of_inS {S : Reg → Prop} {P : Prog NR} {s s' : St NR} {t : ℕ}
    (he : Exec x w P s s' t) (hP : pInS S P) : Frame S s s' := by
  induction he with
  | skip s => exact Frame.refl' S s
  | op o s => exact Frame.sem (Frame.refl' S s) o hP
  | seq _ _ ih₁ ih₂ => exact Frame.trans' (ih₁ hP.1) (ih₂ hP.2)
  | iteT _ _ ih => exact ih hP.1
  | iteF _ _ ih => exact ih hP.2
  | loopF _ => exact Frame.refl' S _
  | loopT _ _ _ ih₁ ih₂ => exact Frame.trans' (ih₁ hP) (ih₂ hP)

/-- The program never moves the catalytic head. -/
def opNoCat : Op NR → Prop
  | .catL => False
  | .catR => False
  | _ => True

def pNoCat : Prog NR → Prop
  | .skip => True
  | .op o => opNoCat o
  | .seq p q => pNoCat p ∧ pNoCat q
  | .ite _ p q => pNoCat p ∧ pNoCat q
  | .loop _ p => pNoCat p

theorem ch_of_noCat {P : Prog NR} {s s' : St NR} {t : ℕ}
    (he : Exec x w P s s' t) (hP : pNoCat P) : s'.ch = s.ch := by
  induction he with
  | skip s => rfl
  | op o s =>
    cases o <;> first | rfl | exact (hP : False).elim
  | seq _ _ ih₁ ih₂ => exact (ih₂ hP.2).trans (ih₁ hP.1)
  | iteT _ _ ih => exact ih hP.1
  | iteF _ _ ih => exact ih hP.2
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ => exact (ih₂ hP).trans (ih₁ hP)

theorem ih_le {P : Prog NR} {s s' : St NR} {t : ℕ} (he : Exec x w P s s' t)
    (h : s.ih ≤ x.length + 1) : s'.ih ≤ x.length + 1 := by
  induction he with
  | skip => exact h
  | op o s =>
    cases o <;> simp only [Op.sem, setReg] <;> (try split_ifs) <;> omega
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | iteT _ _ ih => exact ih h
  | iteF _ _ ih => exact ih h
  | loopF _ => exact h
  | loopT _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- Registers outside `S`, the catalytic tape, the output and the catalytic head are unchanged. -/
def Fr (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ s'.ch = s.ch

/-- Enrich a specification with the syntactic register frame. -/
theorem tReg {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hS : pInS S P) :
    Terminates x w P s (fun s' => Q s' ∧ ∀ q, ¬ S q → s'.reg q = s.reg q) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, (frame_of_inS he hS).1⟩, ht⟩

/-- Enrich a specification with the register frame and the bound on the input head. -/
theorem tRI {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hS : pInS S P) (hih : s.ih ≤ x.length + 1) :
    Terminates x w P s
      (fun s' => Q s' ∧ (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.ih ≤ x.length + 1) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, (frame_of_inS he hS).1, ih_le he hih⟩, ht⟩

/-- Enrich a specification with the full frame. -/
theorem tFr {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hS : pInS S P) (hC : pNoCat P) (hih : s.ih ≤ x.length + 1) :
    Terminates x w P s (fun s' => Q s' ∧ Fr S s s' ∧ s'.ih ≤ x.length + 1) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  have hf := frame_of_inS he hS
  exact ⟨s', t, he, ⟨hq, ⟨hf.1, hf.2.1, hf.2.2, ch_of_noCat he hC⟩, ih_le he hih⟩, ht⟩

/-! ### Combinators and register simp lemmas -/

theorem tOp {o : Op NR} {q : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w q (o.sem x w s) Q B) : Terminates x w (.seq (.op o) q) s Q (1 + B) := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', 1 + t, .seq (.op o s) he, hq, by omega⟩

theorem tEx {P q : Prog NR} {s s1 : St NR} {Q : St NR → Prop} {t1 B : ℕ}
    (h1 : Exec x w P s s1 t1) (h : Terminates x w q s1 Q B) :
    Terminates x w (.seq P q) s Q (t1 + B) := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t1 + t, .seq h1 he, hq, by omega⟩

@[simp] theorem sem_inc (s : St NR) (r : Reg) :
    (Op.sem x w (.inc r) s).reg = Function.update s.reg r ((s.reg r + 1) % 2 ^ w) := rfl
@[simp] theorem sem_dec (s : St NR) (r : Reg) :
    (Op.sem x w (.dec r) s).reg = Function.update s.reg r (s.reg r - 1) := rfl
@[simp] theorem sem_clr (s : St NR) (r : Reg) :
    (Op.sem x w (.clr r) s).reg = Function.update s.reg r 0 := rfl
@[simp] theorem sem_mov (s : St NR) (r t : Reg) :
    (Op.sem x w (.mov r t) s).reg = Function.update s.reg r (s.reg t) := rfl
@[simp] theorem sem_add (s : St NR) (r t : Reg) :
    (Op.sem x w (.add r t) s).reg = Function.update s.reg r ((s.reg r + s.reg t) % 2 ^ w) := rfl
@[simp] theorem sem_sub (s : St NR) (r t : Reg) :
    (Op.sem x w (.sub r t) s).reg = Function.update s.reg r (s.reg r - s.reg t) := rfl
@[simp] theorem sem_shl (s : St NR) (r : Reg) :
    (Op.sem x w (.shl r) s).reg = Function.update s.reg r ((2 * s.reg r) % 2 ^ w) := rfl
@[simp] theorem sem_shr (s : St NR) (r : Reg) :
    (Op.sem x w (.shr r) s).reg = Function.update s.reg r (s.reg r / 2) := rfl
@[simp] theorem sem_inL (s : St NR) : (Op.sem x w .inL s).reg = s.reg := rfl
@[simp] theorem sem_inR (s : St NR) : (Op.sem x w .inR s).reg = s.reg := rfl
@[simp] theorem sem_catL (s : St NR) : (Op.sem x w .catL s).reg = s.reg := rfl
@[simp] theorem sem_catR (s : St NR) : (Op.sem x w .catR s).reg = s.reg := rfl
@[simp] theorem setReg_reg' (s : St NR) (r : Reg) (v : ℕ) :
    (setReg s r v).reg = Function.update s.reg r v := rfl

@[simp] theorem rg_inj_iff {a b : ℕ} (ha : a < 512) (hb : b < 512) : rg a = rg b ↔ a = b := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rwa [rg_val ha, rg_val hb] at this
  · rintro rfl; rfl

@[simp] theorem rg_val_lit (k : ℕ) : (rg k).val = k % 512 := rfl

/-- A bit as a number. -/
def B (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem B_true : B true = 1 := rfl
@[simp] theorem B_false : B false = 0 := rfl

/-! ### Registers -/

abbrev rCur : Reg := rg 170
abbrev rRem : Reg := rg 171
abbrev rQ : Reg := rg 172
abbrev rJ : Reg := rg 173
abbrev rG : Reg := rg 200
abbrev rTmp : Reg := rg 201
abbrev rL : Reg := rg 202
abbrev rR : Reg := rg 203
abbrev rF0 : Reg := rg 204
abbrev rF1 : Reg := rg 205
abbrev rF2 : Reg := rg 206
abbrev rF3 : Reg := rg 207
abbrev rC : Reg := rg 208
abbrev rI : Reg := rg 209

/-! ### Cursor layer -/

/-- The input head at position `p` sits on the first symbol of the suffix `rest` of `x`. -/
def Cur (x : List Bool) (p : ℕ) (rest : List Bool) : Prop :=
  ∃ u : List Bool, x = u ++ rest ∧ p = u.length + 1

theorem cur_sym {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    inSymAt x s = some a := by
  obtain ⟨u, rfl, hp⟩ := h
  simp [inSymAt, hp]

theorem cur_eval {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    (Cond.inSym (some true) : Cond NR).eval x s = a := by
  show (inSymAt x s == some true) = a
  rw [cur_sym h]
  cases a <;> rfl

theorem cur_inR {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    Cur x (Op.sem x w .inR s).ih rest := by
  obtain ⟨u, rfl, hp⟩ := h
  refine ⟨u ++ [a], by simp, ?_⟩
  have hle : s.ih ≤ (u ++ a :: rest).length := by rw [hp]; simp
  show (if s.ih ≤ (u ++ a :: rest).length then s.ih + 1 else s.ih) = (u ++ [a]).length + 1
  rw [if_pos hle, hp]; simp

theorem cur_skip {p : ℕ} {l rest : List Bool} (h : Cur x p (l ++ rest)) :
    Cur x (p + l.length) rest := by
  obtain ⟨u, rfl, hp⟩ := h
  refine ⟨u ++ l, by simp, ?_⟩
  rw [hp, List.length_append]; omega

theorem cur_bound {p : ℕ} {l rest : List Bool} (h : Cur x p (l ++ rest)) :
    p + l.length ≤ x.length + 1 := by
  obtain ⟨u, rfl, hp⟩ := h
  rw [hp, List.length_append, List.length_append]; omega

theorem cur_le {p : ℕ} {rest : List Bool} (h : Cur x p rest) : p ≤ x.length + 1 := by
  have := cur_bound (l := []) (rest := rest) h
  simpa using this

/-! ### Primitive fragments -/

/-- Advance over a run of ones, stopping on the terminating zero. -/
def skipOnes : Prog NR := .loop (.inSym (some true)) (.op .inR)

theorem skipOnes_spec {rest : List Bool} : ∀ (k : ℕ) (s : St NR),
    Cur x s.ih (List.replicate k true ++ false :: rest) →
    Terminates x w skipOnes s (fun s' => Cur x s'.ih (false :: rest) ∧ s'.reg = s.reg)
      (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s h
    have h' : Cur x s.ih (false :: rest) := by simpa using h
    exact ⟨s, 1, .loopF (cur_eval h'), ⟨h', rfl⟩, by omega⟩
  | succ k ih =>
    intro s h
    have h' : Cur x s.ih (true :: (List.replicate k true ++ false :: rest)) := by
      simpa [List.replicate_succ] using h
    obtain ⟨s2, t2, he2, ⟨h2, r2⟩, ht2⟩ := ih _ (cur_inR (w := w) h')
    exact ⟨s2, 1 + t2 + 1, .loopT (cur_eval h') (.op _ _) he2, ⟨h2, r2⟩, by omega⟩

/-- Count a run of ones into `r`, stopping on the terminating zero. -/
def countOnes (r : Reg) : Prog NR :=
  .loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR))

theorem countOnes_spec (r : Reg) {rest : List Bool} : ∀ (k : ℕ) (s : St NR),
    Cur x s.ih (List.replicate k true ++ false :: rest) → s.reg r + k < 2 ^ w →
    Terminates x w (countOnes r) s
      (fun s' => Cur x s'.ih (false :: rest) ∧ s'.reg = Function.update s.reg r (s.reg r + k))
      (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s h _
    have h' : Cur x s.ih (false :: rest) := by simpa using h
    exact ⟨s, 1, .loopF (cur_eval h'), ⟨h', by simp⟩, by omega⟩
  | succ k ih =>
    intro s h hv
    have h' : Cur x s.ih (true :: (List.replicate k true ++ false :: rest)) := by
      simpa [List.replicate_succ] using h
    have hmod : (s.reg r + 1) % 2 ^ w = s.reg r + 1 := Nat.mod_eq_of_lt (by omega)
    have hr : (Op.sem x w .inR (Op.sem x w (.inc r) s)).reg =
        Function.update s.reg r (s.reg r + 1) := by
      show Function.update s.reg r ((s.reg r + 1) % 2 ^ w) = _
      rw [hmod]
    have hc1 : Cur x (Op.sem x w .inR (Op.sem x w (.inc r) s)).ih
        (List.replicate k true ++ false :: rest) :=
      cur_inR (s := Op.sem x w (.inc r) s) h'
    obtain ⟨s2, t2, he2, ⟨h2, r2⟩, ht2⟩ := ih _ hc1 (by rw [hr, Function.update_self]; omega)
    refine ⟨s2, (1 + 1) + t2 + 1, .loopT (cur_eval h') (.seq (.op _ _) (.op _ _)) he2,
      ⟨h2, ?_⟩, by omega⟩
    rw [r2, hr, Function.update_idem, Function.update_self, Nat.add_assoc, Nat.add_comm 1 k]

theorem inFwd_spec (r : Reg) {l rest : List Bool} (s : St NR) (hr : s.reg r = l.length)
    (h : Cur x s.ih (l ++ rest)) :
    Terminates x w (inFwd r) s
      (fun s' => Cur x s'.ih rest ∧ s'.reg = Function.update s.reg r 0) (3 * l.length + 1) :=
  ⟨_, _, exec_inFwd r l.length s hr (cur_bound h), ⟨cur_skip h, rfl⟩, le_rfl⟩

/-- `r :=` the bit under the input head. -/
def rdBit (r : Reg) : Prog NR :=
  .ite (.inSym (some true)) (.seq (.op (.clr r)) (.op (.inc r))) (.op (.clr r))

theorem rdBit_spec (r : Reg) (hw : 1 < 2 ^ w) {a : Bool} {rest : List Bool} (s : St NR)
    (h : Cur x s.ih (a :: rest)) :
    Terminates x w (rdBit r) s
      (fun s' => Cur x s'.ih (a :: rest) ∧ s'.reg = Function.update s.reg r (B a)) 3 := by
  cases a with
  | true =>
    refine ⟨_, _, .iteT (cur_eval h) (.seq (.op _ _) (.op _ _)), ⟨h, ?_⟩, by omega⟩
    show Function.update (Function.update s.reg r 0) r
      ((Function.update s.reg r 0 r + 1) % 2 ^ w) = Function.update s.reg r 1
    rw [Function.update_idem, Function.update_self, Nat.zero_add, Nat.mod_eq_of_lt hw]
  | false =>
    exact ⟨_, _, .iteF (cur_eval h) (.op _ _), ⟨h, rfl⟩, by omega⟩

/-! ### Skipping gate records -/

def skipOp : Prog NR :=
  .seq (.op .inR) (.seq (.op .inR) (.seq (.op .inR) (.seq (.op .inR) (.seq (.op .inR)
    (.seq skipOnes (.seq (.op .inR) (.seq skipOnes (.op .inR))))))))

def skipConst : Prog NR := .seq (.op .inR) (.op .inR)

def skipInput : Prog NR := .seq (.op .inR) (.seq skipOnes (.op .inR))

def skipGate : Prog NR :=
  .ite (.inSym (some true)) skipOp
    (.seq (.op .inR) (.ite (.inSym (some true)) skipConst skipInput))

theorem step_spec {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    Terminates x w (.op .inR) s (fun s' => Cur x s'.ih rest) 1 :=
  Terminates.op' (cur_inR h)

theorem skipOnes_spec' {rest : List Bool} (k : ℕ) (s : St NR)
    (h : Cur x s.ih (List.replicate k true ++ false :: rest)) :
    Terminates x w skipOnes s (fun s' => Cur x s'.ih (false :: rest)) (2 * k + 1) :=
  (skipOnes_spec k s h).mono (fun _ h => h.1) le_rfl

theorem skipOp_spec {s : St NR} {a b c d e : Bool} {l r : ℕ} {rest : List Bool}
    (h : Cur x s.ih (a :: b :: c :: d :: e ::
      (List.replicate l true ++ false :: (List.replicate r true ++ false :: rest)))) :
    Terminates x w skipOp s (fun s' => Cur x s'.ih rest)
      (1 + (1 + (1 + (1 + (1 + ((2 * l + 1) + (1 + ((2 * r + 1) + 1)))))))) :=
  Terminates.seq (step_spec h) fun _ h1 =>
  Terminates.seq (step_spec h1) fun _ h2 =>
  Terminates.seq (step_spec h2) fun _ h3 =>
  Terminates.seq (step_spec h3) fun _ h4 =>
  Terminates.seq (step_spec h4) fun _ h5 =>
  Terminates.seq (skipOnes_spec' l _ h5) fun _ h6 =>
  Terminates.seq (step_spec h6) fun _ h7 =>
  Terminates.seq (skipOnes_spec' r _ h7) fun _ h8 => step_spec h8

theorem skipConst_spec {s : St NR} {a b : Bool} {rest : List Bool}
    (h : Cur x s.ih (a :: b :: rest)) :
    Terminates x w skipConst s (fun s' => Cur x s'.ih rest) (1 + 1) :=
  Terminates.seq (step_spec h) fun _ h1 => step_spec h1

theorem skipInput_spec {s : St NR} {a : Bool} {i : ℕ} {rest : List Bool}
    (h : Cur x s.ih (a :: (List.replicate i true ++ false :: rest))) :
    Terminates x w skipInput s (fun s' => Cur x s'.ih rest) (1 + ((2 * i + 1) + 1)) :=
  Terminates.seq (step_spec h) fun _ h1 =>
  Terminates.seq (skipOnes_spec' i _ h1) fun _ h2 => step_spec h2

theorem gate_len (g : Gate) : 3 ≤ g.encode.length := by
  cases g <;> simp [Gate.encode, unary]

theorem skipGate_spec {rest : List Bool} (g : Gate) (s : St NR)
    (h : Cur x s.ih (g.encode ++ rest)) :
    Terminates x w skipGate s (fun s' => Cur x s'.ih rest) (2 * g.encode.length) := by
  cases g with
  | input i =>
    have h0 : Cur x s.ih (false :: false :: (List.replicate i true ++ false :: rest)) := by
      simpa [Gate.encode, unary] using h
    have hlen : (Gate.input i).encode.length = i + 3 := by simp [Gate.encode, unary]
    have key : Terminates x w skipGate s (fun s' => Cur x s'.ih rest) _ :=
      Terminates.ite (fun hc => absurd hc (by rw [cur_eval h0]; decide))
        (fun _ => Terminates.seq (step_spec h0) fun s1 h1 =>
          Terminates.ite (fun hc => absurd hc (by rw [cur_eval h1]; decide))
            (fun _ => skipInput_spec h1))
    exact key.mono (fun _ h => h) (by rw [hlen]; omega)
  | const b =>
    have h0 : Cur x s.ih (false :: true :: b :: rest) := by
      simpa [Gate.encode] using h
    have hlen : (Gate.const b).encode.length = 3 := by simp [Gate.encode]
    have key : Terminates x w skipGate s (fun s' => Cur x s'.ih rest) _ :=
      Terminates.ite (fun hc => absurd hc (by rw [cur_eval h0]; decide))
        (fun _ => Terminates.seq (step_spec h0) fun s1 h1 =>
          Terminates.ite (fun _ => skipConst_spec h1)
            (fun hc => absurd hc (by rw [cur_eval h1]; decide)))
    exact key.mono (fun _ h => h) (by rw [hlen]; omega)
  | op f l r =>
    have h0 : Cur x s.ih (true :: f false false :: f false true :: f true false :: f true true ::
        (List.replicate l true ++ false :: (List.replicate r true ++ false :: rest))) := by
      simpa [Gate.encode, unary] using h
    have hlen : (Gate.op f l r).encode.length = l + r + 7 := by
      simp [Gate.encode, unary]; omega
    have key : Terminates x w skipGate s (fun s' => Cur x s'.ih rest) _ :=
      Terminates.ite (fun _ => skipOp_spec h0)
        (fun hc => absurd hc (by rw [cur_eval h0]; decide))
    exact key.mono (fun _ h => h) (by rw [hlen]; omega)

theorem skipGate_inS : pInS (fun _ => False) skipGate := by
  simp [skipGate, skipOp, skipConst, skipInput, skipOnes, pInS, Op.inS]

/-- Skip as many gate records as the value of `c` (which is cleared). -/
def gateLoop (c : Reg) : Prog NR :=
  .loop (.neg (.zero c)) (.seq skipGate (.op (.dec c)))

theorem gateLoop_spec (c : Reg) {rest : List Bool} : ∀ (gs : List Gate) (s : St NR),
    s.reg c = gs.length → Cur x s.ih (gs.flatMap Gate.encode ++ rest) →
    Terminates x w (gateLoop c) s
      (fun s' => Cur x s'.ih rest ∧ s'.reg = Function.update s.reg c 0)
      (3 * (gs.flatMap Gate.encode).length + 1) := by
  intro gs
  induction gs with
  | nil =>
    intro s hs h
    refine ⟨s, 1, .loopF (by simp [Cond.eval, hs]), ⟨by simpa using h, ?_⟩, by omega⟩
    have h0 : s.reg c = 0 := by simpa using hs
    rw [← h0, Function.update_eq_self]
  | cons g gs ih =>
    intro s hs h
    have h' : Cur x s.ih (g.encode ++ (gs.flatMap Gate.encode ++ rest)) := by
      simpa [List.flatMap_cons, List.append_assoc] using h
    obtain ⟨s1, t1, he1, h1, ht1⟩ := skipGate_spec (w := w) g s h'
    have hf := frame_of_inS he1 skipGate_inS
    have hreg1 : s1.reg = s.reg := funext fun q => hf.1 q (fun hh => hh)
    have hr2 : (Op.sem x w (.dec c) s1).reg c = gs.length := by
      rw [sem_dec, Function.update_self, hreg1, hs, List.length_cons]; omega
    obtain ⟨s3, t3, he3, ⟨h3, r3⟩, ht3⟩ := ih (Op.sem x w (.dec c) s1) hr2 h1
    have hg := gate_len g
    refine ⟨s3, (t1 + 1) + t3 + 1, .loopT (by simp [Cond.eval, hs]) (.seq he1 (.op _ _)) he3,
      ⟨h3, ?_⟩, ?_⟩
    · rw [r3, sem_dec, Function.update_idem, hreg1]
    · rw [List.flatMap_cons, List.length_append]
      omega

/-! ### Shape of the input -/

theorem encode_shape (I : Instance) :
    I.encode = List.replicate I.depthBound true ++ false ::
      (List.replicate I.gates.length true ++ false ::
        (I.gates.flatMap Gate.encode ++ (List.replicate I.input.length true ++ false ::
          (I.input ++ (List.replicate I.output true ++ false :: []))))) := by
  simp [Instance.encode, unary]

theorem encode_len (I : Instance) :
    I.encode.length = I.depthBound + I.gates.length + (I.gates.flatMap Gate.encode).length +
      2 * I.input.length + I.output + 4 := by
  rw [encode_shape]
  simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  omega

/-- What follows the gate records in the encoding. -/
def tailOf (I : Instance) : List Bool :=
  List.replicate I.input.length true ++ false ::
    (I.input ++ (List.replicate I.output true ++ false :: []))

theorem valid_input (I : Instance) (hV : I.Valid) (g : ℕ) (hg : g < I.gates.length) (i : ℕ)
    (hi : I.gates[g] = .input i) : i < I.input.length := by
  have hv := hV.2 g hg
  cases hd : I.depthBound with
  | zero =>
    rw [hd] at hv
    simpa [Circuit.valueWithin, List.getElem?_eq_getElem hg, hi] using hv
  | succ d =>
    rw [hd] at hv
    simpa [Circuit.valueWithin, List.getElem?_eq_getElem hg, hi] using hv

theorem flat_split (C : List Gate) (a : ℕ) (ha : a < C.length) :
    C.flatMap Gate.encode = (C.take a).flatMap Gate.encode ++
      (C[a].encode ++ (C.drop (a + 1)).flatMap Gate.encode) := by
  rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons ha, ← List.flatMap_append,
    List.take_append_drop]

/-! ### Moving to the first gate record -/

/-- Put the input head on the first gate record and the number of gates into `rG`. -/
def gotoGates : Prog NR :=
  .seq inHome (.seq (.op (.mov rTmp (rg 3))) (.seq (inFwd rTmp) (.seq (.op .inR)
    (.seq skipOnes (.seq (.op .inR) (.seq (.op (.clr rG)) (.seq (countOnes rG) (.op .inR))))))))

theorem gotoGates_inS : pInS (fun q => q = rG ∨ q = rTmp) gotoGates := by
  simp [gotoGates, inHome, inFwd, skipOnes, countOnes, pInS, Op.inS]

theorem gotoGates_noCat : pNoCat gotoGates := by
  simp [gotoGates, inHome, inFwd, skipOnes, countOnes, pNoCat, opNoCat]

theorem gotoGates_spec (pre : List Bool) (I : Instance) (s : St NR)
    (h3 : s.reg (rg 3) = pre.length) (hG : I.gates.length < 2 ^ w)
    (hih : s.ih ≤ (pre ++ I.encode).length + 1) :
    Terminates (pre ++ I.encode) w gotoGates s
      (fun s' => Cur (pre ++ I.encode) s'.ih (I.gates.flatMap Gate.encode ++ tailOf I) ∧
        s'.reg rG = I.gates.length)
      (5 * (pre ++ I.encode).length + 12) := by
  have e1 := exec_inHome (x := pre ++ I.encode) (w := w) s.ih s rfl
  have hs2 : (Op.sem (pre ++ I.encode) w (.mov rTmp (rg 3)) { s with ih := 0 }).reg rTmp
      = pre.length := by
    show (setReg { s with ih := 0 } rTmp (s.reg (rg 3))).reg rTmp = pre.length
    rw [setReg_reg_self, h3]
  have hb : (Op.sem (pre ++ I.encode) w (.mov rTmp (rg 3)) { s with ih := 0 }).ih + pre.length
      ≤ (pre ++ I.encode).length + 1 := by
    show 0 + pre.length ≤ (pre ++ I.encode).length + 1
    rw [List.length_append]; omega
  have e3 := exec_inFwd (x := pre ++ I.encode) (w := w) rTmp pre.length _ hs2 hb
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = { setReg (Op.sem (pre ++ I.encode) w (.mov rTmp (rg 3))
    { s with ih := 0 }) rTmp 0 with ih := (Op.sem (pre ++ I.encode) w (.mov rTmp (rg 3))
    { s with ih := 0 }).ih + pre.length } := ⟨_, rfl⟩
  rw [← hs3] at e3
  have hi3 : s3.ih = pre.length := by
    rw [hs3]; show 0 + pre.length = pre.length; omega
  have hc : Cur (pre ++ I.encode) (Op.sem (pre ++ I.encode) w .inR s3).ih
      (List.replicate I.depthBound true ++ false ::
      (List.replicate I.gates.length true ++ false ::
        (I.gates.flatMap Gate.encode ++ tailOf I))) := by
    refine ⟨pre, ?_, ?_⟩
    · conv_lhs => rw [encode_shape]
      rfl
    · show (if s3.ih ≤ (pre ++ I.encode).length then s3.ih + 1 else s3.ih) = pre.length + 1
      rw [if_pos (by rw [hi3, List.length_append]; omega), hi3]
  have k2 : Terminates (pre ++ I.encode) w
      (.seq skipOnes (.seq (.op .inR) (.seq (.op (.clr rG)) (.seq (countOnes rG) (.op .inR)))))
      (Op.sem (pre ++ I.encode) w .inR s3)
      (fun s' => Cur (pre ++ I.encode) s'.ih (I.gates.flatMap Gate.encode ++ tailOf I) ∧
        s'.reg rG = I.gates.length) _ :=
    Terminates.seq (skipOnes_spec I.depthBound _ hc) fun s5 ⟨h5, _⟩ =>
    tOp (tOp (Terminates.seq (countOnes_spec rG I.gates.length _ (cur_inR (w := w) h5)
      (by simpa using hG)) fun s6 ⟨h6, r6⟩ =>
      Terminates.op' ⟨cur_inR h6, by simp [r6]⟩))
  obtain ⟨s', t, he, hq, ht⟩ := k2
  have hlen := encode_len I
  have hxl : (pre ++ I.encode).length = pre.length + I.encode.length := List.length_append
  exact ⟨s', _, .seq e1 (.seq (.op _ _) (.seq e3 (.seq (.op _ _) he))), hq, by omega⟩

/-! ### Reading a gate record -/

theorem tBound {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B B' : ℕ}
    (h1 : Terminates x w P s Q B) (h2 : B ≤ B') : Terminates x w P s Q B' :=
  h1.mono (fun _ h => h) h2

theorem cur_cast {p : ℕ} {r r' : List Bool} (h : Cur x p r) (e : r = r') : Cur x p r' := e ▸ h

theorem cur_at_gate {p : ℕ} (C : List Gate) (a : ℕ) (T : List Bool) (ha : a < C.length)
    (h : Cur x p (C.flatMap Gate.encode ++ T)) :
    Cur x p ((C.take a).flatMap Gate.encode ++
      (C[a].encode ++ ((C.drop (a + 1)).flatMap Gate.encode ++ T))) := by
  refine cur_cast h ?_
  conv_lhs => rw [flat_split C a ha]
  simp [List.append_assoc]

theorem split_at (l T : List Bool) (i : ℕ) (hi : i < l.length) :
    l ++ T = l.take i ++ (l[i] :: (l.drop (i + 1) ++ T)) := by
  have h1 : l.take i ++ (l[i] :: l.drop (i + 1)) = l := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  calc l ++ T = (l.take i ++ (l[i] :: l.drop (i + 1))) ++ T := by rw [h1]
    _ = _ := by rw [List.append_assoc, List.cons_append]

/-- What `gateRec` leaves in its output registers for gate number `a`. -/
def RecPost (C : Circuit) (x' : List Bool) (a : ℕ) (s' : St NR) : Prop :=
  s'.reg rL = nx C a 0 ∧ s'.reg rR = nx C a 1 ∧
  s'.reg rF0 = B (gop C x' a false false) ∧ s'.reg rF1 = B (gop C x' a false true) ∧
  s'.reg rF2 = B (gop C x' a true false) ∧ s'.reg rF3 = B (gop C x' a true true)

theorem RecPost_op {C : Circuit} {x' : List Bool} {a : ℕ} {s' : St NR}
    {f : Bool → Bool → Bool} {l r : ℕ} (hget : C[a]? = some (.op f l r))
    (h : s'.reg rL = l ∧ s'.reg rR = r ∧ s'.reg rF0 = B (f false false) ∧
      s'.reg rF1 = B (f false true) ∧ s'.reg rF2 = B (f true false) ∧
      s'.reg rF3 = B (f true true)) : RecPost C x' a s' := by
  simpa [RecPost, nx, gop, hget] using h

theorem RecPost_const {C : Circuit} {x' : List Bool} {a : ℕ} {s' : St NR} {c : Bool}
    (hget : C[a]? = some (.const c))
    (h : s'.reg rL = a ∧ s'.reg rR = a ∧ s'.reg rF0 = B c ∧ s'.reg rF1 = B c ∧
      s'.reg rF2 = B c ∧ s'.reg rF3 = B c) : RecPost C x' a s' := by
  simpa [RecPost, nx, gop, hget] using h

theorem RecPost_input {C : Circuit} {x' : List Bool} {a : ℕ} {s' : St NR} {i : ℕ}
    (hget : C[a]? = some (.input i))
    (h : s'.reg rL = a ∧ s'.reg rR = a ∧ s'.reg rF0 = B (x'.getD i false) ∧
      s'.reg rF1 = B (x'.getD i false) ∧ s'.reg rF2 = B (x'.getD i false) ∧
      s'.reg rF3 = B (x'.getD i false)) : RecPost C x' a s' := by
  simpa [RecPost, nx, gop, hget] using h

theorem RecPost_none {C : Circuit} {x' : List Bool} {a : ℕ} {s' : St NR}
    (hget : C[a]? = none)
    (h : s'.reg rL = a ∧ s'.reg rR = a ∧ s'.reg rF0 = 0 ∧ s'.reg rF1 = 0 ∧
      s'.reg rF2 = 0 ∧ s'.reg rF3 = 0) : RecPost C x' a s' := by
  simpa [RecPost, nx, gop, hget] using h

/-- Read an operation record (head on its first symbol). -/
def rdOp : Prog NR :=
  .seq (.op .inR) (.seq (rdBit rF0) (.seq (.op .inR) (.seq (rdBit rF1) (.seq (.op .inR)
  (.seq (rdBit rF2) (.seq (.op .inR) (.seq (rdBit rF3) (.seq (.op .inR) (.seq (.op (.clr rL))
  (.seq (countOnes rL) (.seq (.op .inR) (.seq (.op (.clr rR)) (countOnes rR)))))))))))))

theorem rdOp_spec (hw : 1 < 2 ^ w) (s : St NR) {f : Bool → Bool → Bool} {l r : ℕ}
    {rest : List Bool}
    (h : Cur x s.ih (true :: f false false :: f false true :: f true false :: f true true ::
      (List.replicate l true ++ false :: (List.replicate r true ++ false :: rest))))
    (hl : l < 2 ^ w) (hr : r < 2 ^ w) :
    Terminates x w rdOp s (fun s' => s'.reg rL = l ∧ s'.reg rR = r ∧
      s'.reg rF0 = B (f false false) ∧ s'.reg rF1 = B (f false true) ∧
      s'.reg rF2 = B (f true false) ∧ s'.reg rF3 = B (f true true))
      (1 + (3 + (1 + (3 + (1 + (3 + (1 + (3 + (1 + (1 + ((3 * l + 1) +
        (1 + (1 + (3 * r + 1)))))))))))))) :=
  tOp (Terminates.seq (rdBit_spec rF0 hw _ (cur_inR (w := w) h)) fun s1 ⟨c1, r1⟩ =>
  tOp (Terminates.seq (rdBit_spec rF1 hw _ (cur_inR (w := w) c1)) fun s2 ⟨c2, r2⟩ =>
  tOp (Terminates.seq (rdBit_spec rF2 hw _ (cur_inR (w := w) c2)) fun s3 ⟨c3, r3⟩ =>
  tOp (Terminates.seq (rdBit_spec rF3 hw _ (cur_inR (w := w) c3)) fun s4 ⟨c4, r4⟩ =>
  tOp (tOp (Terminates.seq (countOnes_spec rL l _ (cur_inR (w := w) c4) (by simpa using hl))
    fun s5 ⟨c5, r5⟩ =>
  tOp (tOp (Terminates.mono (countOnes_spec rR r _ (cur_inR (w := w) c5) (by simpa using hr))
    (fun s6 ⟨_, r6⟩ => by simp [r6, r5, r4, r3, r2, r1]) le_rfl))))))))

def cp : Prog NR := .seq (.op (.mov rF1 rF0)) (.seq (.op (.mov rF2 rF0)) (.op (.mov rF3 rF0)))

/-- Read a constant record (head on its second symbol). -/
def rdConst : Prog NR := .seq (.op .inR) (.seq (rdBit rF0) cp)

theorem rdConst_spec (hw : 1 < 2 ^ w) (s : St NR) {c : Bool} {rest : List Bool}
    (h : Cur x s.ih (true :: c :: rest)) :
    Terminates x w rdConst s (fun s' => s'.reg rL = s.reg rL ∧ s'.reg rR = s.reg rR ∧
      s'.reg rF0 = B c ∧ s'.reg rF1 = B c ∧ s'.reg rF2 = B c ∧ s'.reg rF3 = B c)
      (1 + (3 + (1 + (1 + 1)))) :=
  tOp (Terminates.seq (rdBit_spec rF0 hw _ (cur_inR (w := w) h)) fun s1 ⟨_, r1⟩ =>
    tOp (tOp (Terminates.op' (by simp [r1]))))

/-- Read an input record (head on its second symbol): fetch the input bit it names. -/
def rdInput : Prog NR :=
  .seq (.op .inR) (.seq (.op (.clr rI)) (.seq (countOnes rI)
  (.seq gotoGates (.seq (.op (.mov rC rG)) (.seq (gateLoop rC) (.seq skipOnes (.seq (.op .inR)
  (.seq (inFwd rI) (.seq (rdBit rF0) cp)))))))))

theorem rdInput_spec (pre : List Bool) (I : Instance)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (s : St NR) {idx : ℕ} {rest : List Bool}
    (h : Cur (pre ++ I.encode) s.ih (false :: (List.replicate idx true ++ false :: rest)))
    (hidx : idx < I.input.length) (h3 : s.reg (rg 3) = pre.length) :
    Terminates (pre ++ I.encode) w rdInput s (fun s' => s'.reg rL = s.reg rL ∧
      s'.reg rR = s.reg rR ∧
      s'.reg rF0 = B (I.input.getD idx false) ∧ s'.reg rF1 = B (I.input.getD idx false) ∧
      s'.reg rF2 = B (I.input.getD idx false) ∧ s'.reg rF3 = B (I.input.getD idx false))
      (12 * (pre ++ I.encode).length + 30) := by
  have hlen := encode_len I
  have hxl : (pre ++ I.encode).length = pre.length + I.encode.length := List.length_append
  have hw : 1 < 2 ^ w := by omega
  have hGw : I.gates.length < 2 ^ w := by omega
  have hget : I.input.getD idx false = I.input[idx] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  have htk : (I.input.take idx).length = idx := by rw [List.length_take]; omega
  rw [hget]
  apply tBound
  · exact
      tOp (tOp (Terminates.seq (countOnes_spec rI idx _ (cur_inR (w := w) h)
        (by simp; omega)) fun s1 ⟨c1, r1⟩ =>
      Terminates.seq (tReg (gotoGates_spec pre I s1
        (by simp [r1, h3]) hGw (cur_le c1)) gotoGates_inS)
        fun s2 ⟨⟨c2, g2⟩, f2⟩ =>
      tOp (Terminates.seq (gateLoop_spec rC I.gates _ (by simp [g2]) c2) fun s3 ⟨c3, r3⟩ =>
      Terminates.seq (skipOnes_spec I.input.length s3 c3) fun s4 ⟨c4, r4⟩ =>
      tOp (Terminates.seq (inFwd_spec rI (l := I.input.take idx) _
          (by have e := f2 rI (by decide)
              simp [r4, r3, e, r1, htk])
          (cur_cast (cur_inR (w := w) c4) (split_at I.input _ idx hidx))) fun s5 ⟨c5, r5⟩ =>
      Terminates.seq (rdBit_spec rF0 hw s5 c5) fun s6 ⟨_, r6⟩ =>
      tOp (tOp (Terminates.op' (by
        have eL := f2 rL (by decide)
        have eR := f2 rR (by decide)
        simp [r6, r5, r4, r3, eL, eR, r1])))))))
  · omega

/-- Read the record under the head. -/
def rdRec : Prog NR :=
  .ite (.inSym (some true)) rdOp (.seq (.op .inR) (.ite (.inSym (some true)) rdConst rdInput))

theorem rdRec_spec (pre : List Bool) (I : Instance) (hV : I.Valid)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (s : St NR) (a : ℕ)
    (haG : a < I.gates.length) {T : List Bool}
    (h : Cur (pre ++ I.encode) s.ih (I.gates[a].encode ++ T))
    (h3 : s.reg (rg 3) = pre.length) (hL : s.reg rL = a) (hR : s.reg rR = a) :
    Terminates (pre ++ I.encode) w rdRec s (RecPost I.gates I.input a)
      (13 * (pre ++ I.encode).length + 40) := by
  have hlen := encode_len I
  have hxl : (pre ++ I.encode).length = pre.length + I.encode.length := List.length_append
  have hw : 1 < 2 ^ w := by omega
  have hget : I.gates[a]? = some I.gates[a] := List.getElem?_eq_getElem haG
  have hvi := valid_input I hV a haG
  have hfl : (I.gates.flatMap Gate.encode).length =
      ((I.gates.take a).flatMap Gate.encode).length + (I.gates[a].encode.length +
        ((I.gates.drop (a + 1)).flatMap Gate.encode).length) := by
    conv_lhs => rw [flat_split I.gates a haG]
    simp only [List.length_append]
  rcases hgt : I.gates[a] with idx | c | ⟨f, l, r⟩
  · rw [hgt] at h hget hfl
    have hidx := hvi idx hgt
    have h0 : Cur (pre ++ I.encode) s.ih
        (false :: false :: (List.replicate idx true ++ false :: T)) := by
      simpa [Gate.encode, unary] using h
    apply tBound
    · exact Terminates.ite (fun hc => absurd hc (by rw [cur_eval h0]; decide))
        (fun _ => tOp (Terminates.ite
          (fun hc => absurd hc (by rw [cur_eval (cur_inR (w := w) h0)]; decide))
          (fun _ => (rdInput_spec pre I hn _ (cur_inR (w := w) h0) hidx h3).mono
            (fun s' ⟨a1, a2, a3⟩ => RecPost_input hget ⟨a1.trans hL, a2.trans hR, a3⟩) le_rfl)))
    · omega
  · rw [hgt] at h hget hfl
    have h0 : Cur (pre ++ I.encode) s.ih (false :: true :: c :: T) := by
      simpa [Gate.encode] using h
    apply tBound
    · exact Terminates.ite (fun hc => absurd hc (by rw [cur_eval h0]; decide))
        (fun _ => tOp (Terminates.ite
          (fun _ => (rdConst_spec hw _ (cur_inR (w := w) h0)).mono
            (fun s' ⟨a1, a2, a3⟩ => RecPost_const hget ⟨a1.trans hL, a2.trans hR, a3⟩) le_rfl)
          (fun hc => absurd hc (by rw [cur_eval (cur_inR (w := w) h0)]; decide))))
    · omega
  · rw [hgt] at h hget hfl
    have hel : (Gate.op f l r).encode.length = l + r + 7 := by
      simp [Gate.encode, unary]; omega
    have h0 : Cur (pre ++ I.encode) s.ih (true :: f false false :: f false true ::
        f true false :: f true true ::
        (List.replicate l true ++ false :: (List.replicate r true ++ false :: T))) := by
      simpa [Gate.encode, unary] using h
    apply tBound
    · exact Terminates.ite
        (fun _ => (rdOp_spec hw s h0 (by omega) (by omega)).mono
          (fun s' hs' => RecPost_op hget hs') le_rfl)
        (fun hc => absurd hc (by rw [cur_eval h0]; decide))
    · omega

/-! ### The gate record of a given gate number -/

/-- With the gate number in `rCur`: `rL`, `rR` := the two successors on a path, and
`rF0 … rF3` := the truth table of the gate's function. -/
def gateRec : Prog NR :=
  .seq gotoGates (.seq (.op (.mov rL rCur)) (.seq (.op (.mov rR rCur)) (.seq (.op (.clr rF0))
  (.seq (.op (.clr rF1)) (.seq (.op (.clr rF2)) (.seq (.op (.clr rF3))
  (.ite (.lt rCur rG)
    (.seq (.op (.mov rC rCur)) (.seq (gateLoop rC) rdRec))
    .skip)))))))

abbrev SG : Reg → Prop := fun q => 200 ≤ q.val ∧ q.val < 210

theorem gateRec_inS : pInS SG gateRec := by
  simp [gateRec, rdRec, rdOp, rdConst, rdInput, cp, rdBit, gotoGates, gateLoop, skipGate, skipOp,
    skipConst, skipInput, inHome, inFwd, skipOnes, countOnes, pInS, Op.inS, SG]

theorem gateRec_noCat : pNoCat gateRec := by
  simp [gateRec, rdRec, rdOp, rdConst, rdInput, cp, rdBit, gotoGates, gateLoop, skipGate, skipOp,
    skipConst, skipInput, inHome, inFwd, skipOnes, countOnes, pNoCat, opNoCat]

/-- Time bound of `gateRec`. -/
def gB (n : ℕ) : ℕ := 30 * n + 100

theorem gateRec_spec (pre : List Bool) (I : Instance) (hV : I.Valid)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (s : St NR) (a : ℕ)
    (h3 : s.reg (rg 3) = pre.length) (ha : s.reg rCur = a)
    (hih : s.ih ≤ (pre ++ I.encode).length + 1) :
    Terminates (pre ++ I.encode) w gateRec s (RecPost I.gates I.input a)
      (gB (pre ++ I.encode).length) := by
  have hlen := encode_len I
  have hxl : (pre ++ I.encode).length = pre.length + I.encode.length := List.length_append
  have hGw : I.gates.length < 2 ^ w := by omega
  unfold gB
  by_cases haG : a < I.gates.length
  · have htk : (I.gates.take a).length = a := by rw [List.length_take]; omega
    have hfl : (I.gates.flatMap Gate.encode).length =
        ((I.gates.take a).flatMap Gate.encode).length + (I.gates[a].encode.length +
          ((I.gates.drop (a + 1)).flatMap Gate.encode).length) := by
      conv_lhs => rw [flat_split I.gates a haG]
      simp only [List.length_append]
    apply tBound
    · exact
        Terminates.seq (tReg (gotoGates_spec pre I s h3 hGw hih) gotoGates_inS)
          fun s1 ⟨⟨c1, g1⟩, f1⟩ =>
        tOp (tOp (tOp (tOp (tOp (tOp (Terminates.ite
          (fun _ => tOp (Terminates.seq (gateLoop_spec rC (I.gates.take a) _
              (by have e := f1 rCur (by decide)
                  simp [e, ha, htk])
              (cur_at_gate I.gates a (tailOf I) haG c1)) fun s2 ⟨c2, r2⟩ =>
            rdRec_spec pre I hV hn s2 a haG c2
              (by have e := f1 (rg 3) (by decide)
                  simp [r2, e, h3])
              (by have e := f1 rCur (by decide)
                  simp [r2, e, ha])
              (by have e := f1 rCur (by decide)
                  simp [r2, e, ha])))
          (fun hc => absurd hc (by
            have e := f1 rCur (by decide)
            simp [Cond.eval, e, ha, g1, haG]))))))))
    · omega
  · have hget : I.gates[a]? = none := List.getElem?_eq_none (by omega)
    apply tBound
    · exact
        Terminates.seq (tReg (gotoGates_spec pre I s h3 hGw hih) gotoGates_inS)
          fun s1 ⟨⟨c1, g1⟩, f1⟩ =>
        tOp (tOp (tOp (tOp (tOp (tOp (Terminates.ite
          (fun hc => absurd hc (by
            have e := f1 rCur (by decide)
            simp [Cond.eval, e, ha, g1, haG]))
          (fun _ => Terminates.skip (B := 0) (RecPost_none hget (by
            have e := f1 rCur (by decide)
            simp [e, ha])))))))))
    · omega

/-! ### More combinators -/

theorem tIteT {c : Cond NR} {p q : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hc : c.eval x s = true) (h : Terminates x w p s Q B) :
    Terminates x w (.ite c p q) s Q (B + 1) :=
  Terminates.ite (fun _ => h) (fun hc' => absurd hc (by rw [hc']; decide))

theorem tIteF {c : Cond NR} {p q : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hc : c.eval x s = false) (h : Terminates x w q s Q B) :
    Terminates x w (.ite c p q) s Q (B + 1) :=
  Terminates.ite (fun hc' => absurd hc (by rw [hc']; decide)) (fun _ => h)

theorem tSeqIteT {c : Cond NR} {p q r : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hc : c.eval x s = true) (h : Terminates x w (.seq p r) s Q B) :
    Terminates x w (.seq (.ite c p q) r) s Q (B + 1) := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  cases he with
  | seq he1 he2 => exact ⟨s', _, .seq (.iteT hc he1) he2, hq, by omega⟩

theorem tSeqIteF {c : Cond NR} {p q r : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hc : c.eval x s = false) (h : Terminates x w (.seq q r) s Q B) :
    Terminates x w (.seq (.ite c p q) r) s Q (B + 1) := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  cases he with
  | seq he1 he2 => exact ⟨s', _, .seq (.iteF hc he1) he2, hq, by omega⟩

theorem tAssoc {p q r : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w (.seq p (.seq q r)) s Q B) :
    Terminates x w (.seq (.seq p q) r) s Q B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  cases he with
  | seq he1 he2 =>
    cases he2 with
    | seq he2 he3 => exact ⟨s', _, .seq (.seq he1 he2) he3, hq, by omega⟩

theorem tSkip {r : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w r s Q B) : Terminates x w (.seq .skip r) s Q B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', _, .seq (.skip s) he, hq, by omega⟩

/-- Loop rule with a state-independent bound. -/
theorem tLoop {c : Cond NR} {p : Prog NR} (I : St NR → Prop) (μ : St NR → ℕ) (B N : ℕ)
    (hstep : ∀ s, I s → c.eval x s = true →
      Terminates x w p s (fun s' => I s' ∧ μ s' < μ s) B)
    (s : St NR) (hI : I s) (hN : μ s ≤ N) :
    Terminates x w (.loop c p) s (fun s' => I s' ∧ c.eval x s' = false) ((N + 1) * (B + 1)) :=
  (Terminates.loop I μ B hstep s hI).mono (fun _ h => h)
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hN))

theorem pInS_mono {S S' : Reg → Prop} (h : ∀ q, S q → S' q) :
    ∀ P : Prog NR, pInS S P → pInS S' P
  | .skip, _ => trivial
  | .op o, hp => by
    cases o <;> first | exact h _ hp | exact hp
  | .seq p q, hp => ⟨pInS_mono h p hp.1, pInS_mono h q hp.2⟩
  | .ite _ p q, hp => ⟨pInS_mono h p hp.1, pInS_mono h q hp.2⟩
  | .loop _ p, hp => pInS_mono h p hp

theorem pow_half (k : ℕ) : 2 ^ (k + 1) / 2 = 2 ^ k := by
  rw [pow_succ]; omega

/-! ### Path walk -/

def walkBody : Prog NR :=
  .seq (.op (.shr rQ)) (.seq (.op (.dec rJ)) (.seq gateRec
    (.ite (.lt rRem rQ) (.op (.mov rCur rL)) (.seq (.op (.sub rRem rQ)) (.op (.mov rCur rR))))))

/-- With `rCur = g0`, `rJ = len`, `rQ = 2 ^ len`, `rRem = m < 2 ^ len`:
`rCur := slabGate C len g0 m`. -/
def walk : Prog NR := .loop (.neg (.zero rJ)) walkBody

abbrev SW : Reg → Prop := fun q => (170 ≤ q.val ∧ q.val < 174) ∨ (200 ≤ q.val ∧ q.val < 210)

theorem gateRec_inSW : pInS SW gateRec := pInS_mono (fun _ h => Or.inr h) _ gateRec_inS

theorem walk_inS : pInS SW walk := by
  simp [walk, walkBody, pInS, Op.inS, gateRec_inSW]
  decide

theorem walk_noCat : pNoCat walk := by
  simp [walk, walkBody, pNoCat, opNoCat, gateRec_noCat]

theorem walk_spec (pre : List Bool) (I : Instance) (hV : I.Valid)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (g0 len m : ℕ) (s : St NR)
    (h3 : s.reg (rg 3) = pre.length) (hih : s.ih ≤ (pre ++ I.encode).length + 1)
    (hJ : s.reg rJ = len) (hQ : s.reg rQ = 2 ^ len) (hR : s.reg rRem = m) (hm : m < 2 ^ len)
    (hC : s.reg rCur = g0) :
    Terminates (pre ++ I.encode) w walk s (fun s' => s'.reg rCur = slabGate I.gates len g0 m)
      ((len + 1) * (gB (pre ++ I.encode).length + 6 + 1)) := by
  have key := tLoop (x := pre ++ I.encode) (w := w) (c := .neg (.zero rJ)) (p := walkBody)
    (fun s' => ∃ j, j ≤ len ∧ s'.reg rJ = j ∧ s'.reg rQ = 2 ^ j ∧ s'.reg rRem = m % 2 ^ j ∧
      s'.reg rCur = slabGate I.gates (len - j) g0 (m / 2 ^ j) ∧ s'.reg (rg 3) = pre.length ∧
      s'.ih ≤ (pre ++ I.encode).length + 1)
    (fun s' => s'.reg rJ) (gB (pre ++ I.encode).length + 6) len
    (by
      rintro s' ⟨j, hj, hJ', hQ', hR', hC', h3', hih'⟩ hc
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp [Cond.eval, hJ'] at hc
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hms := mod_step m k
      have hws := walk_step I.gates g0 len m k hj
      apply tBound
      · exact tOp (tOp (Terminates.seq (tRI (gateRec_spec pre I hV hn _
            (slabGate I.gates (len - (k + 1)) g0 (m / 2 ^ (k + 1)))
            (by simp [h3']) (by simp [hC']) hih') gateRec_inS hih')
          fun s1 ⟨⟨vL, vR, _⟩, f1, ih1⟩ => by
            have eRem : s1.reg rRem = m % 2 ^ (k + 1) := by
              rw [f1 rRem (by decide)]; simp [hR']
            have eQ : s1.reg rQ = 2 ^ k := by
              rw [f1 rQ (by decide)]; simp [hQ', pow_half]
            have eJ : s1.reg rJ = k := by
              rw [f1 rJ (by decide)]; simp [hJ']
            have e3 : s1.reg (rg 3) = pre.length := by
              rw [f1 (rg 3) (by decide)]; simp [h3']
            by_cases hlt : m % 2 ^ (k + 1) < 2 ^ k
            · have hd : m / 2 ^ k % 2 = 0 := hms.1.1 hlt
              have hmk : m % 2 ^ k = m % 2 ^ (k + 1) := by rw [hms.2, if_pos hlt]
              refine tIteT (B := 1 + 1) (by simp [Cond.eval, eRem, eQ, hlt])
                (Terminates.op ?_ (by norm_num))
              refine ⟨⟨k, by omega, ?_, ?_, ?_, ?_, ?_, ih1⟩, ?_⟩
              · simp [eJ]
              · simp [eQ]
              · simp [eRem, hmk]
              · rw [sem_mov, Function.update_self, vL, hws, hd]
              · simp [e3]
              · simp [eJ, hJ']
            · have hd : m / 2 ^ k % 2 = 1 := by
                have h1 := hms.1
                have h2 : m / 2 ^ k % 2 ≠ 0 := fun h0 => hlt (h1.2 h0)
                omega
              have hmk : m % 2 ^ k = m % 2 ^ (k + 1) - 2 ^ k := by rw [hms.2, if_neg hlt]
              refine tIteF (by simp [Cond.eval, eRem, eQ, hlt]) (tOp (Terminates.op' ?_))
              refine ⟨⟨k, by omega, ?_, ?_, ?_, ?_, ?_, ih1⟩, ?_⟩
              · simp [eJ]
              · simp [eQ]
              · simp [eRem, eQ, hmk]
              · rw [sem_mov, Function.update_self, sem_sub,
                  Function.update_of_ne (by simp), vR, hws, hd]
              · simp [e3]
              · simp [eJ, hJ']))
      · omega)
    s ⟨len, le_rfl, hJ, hQ, by rw [hR, Nat.mod_eq_of_lt hm], by simp [hC, slabGate], h3, hih⟩
    (le_of_eq hJ)
  refine key.mono ?_ le_rfl
  rintro s' ⟨⟨j, hj, hJ', hQ', hR', hC', -⟩, hc⟩
  have hj0 : j = 0 := by simpa [Cond.eval, hJ'] using hc
  subst hj0
  simpa using hC'

/-! ### Registers of the main program -/

abbrev rPow : Reg := rg 180
abbrev rT : Reg := rg 181
abbrev rH : Reg := rg 182
abbrev rTc : Reg := rg 183
abbrev rVal : Reg := rg 184
abbrev rIr : Reg := rg 185
abbrev rPr : Reg := rg 186
abbrev rBr : Reg := rg 187
abbrev rUm : Reg := rg 188
abbrev rUq : Reg := rg 189
abbrev rLb : Reg := rg 190
abbrev rc : Reg := rg 191
abbrev rT2 : Reg := rg 192

/-! ### `rPow := 2 ^ b` -/

def pPow : Prog NR :=
  .seq (.op (.clr rPow)) (.seq (.op (.inc rPow)) (.seq (.op (.mov rc (rg 1)))
    (.loop (.neg (.zero rc)) (.seq (.op (.shl rPow)) (.op (.dec rc))))))

theorem pPow_spec (b : ℕ) (hb : b < w) (s : St NR) (h1 : s.reg (rg 1) = b) :
    Terminates x w pPow s (fun s' => s'.reg rPow = 2 ^ b)
      (1 + (1 + (1 + (b + 1) * (1 + 1 + 1)))) := by
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have key := tLoop (x := x) (w := w) (c := .neg (.zero rc))
    (p := .seq (.op (.shl rPow)) (.op (.dec rc)))
    (fun s' => ∃ j, j ≤ b ∧ s'.reg rc = j ∧ s'.reg rPow = 2 ^ (b - j))
    (fun s' => s'.reg rc) (1 + 1) b
    (by
      rintro s' ⟨j, hj, hc', hp'⟩ hc
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp [Cond.eval, hc'] at hc
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hpow : 2 * 2 ^ (b - (k + 1)) = 2 ^ (b - k) := by
        rw [← pow_succ']; congr 1; omega
      have hlt : 2 * 2 ^ (b - (k + 1)) < 2 ^ w := by
        rw [hpow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have e : (2 * s'.reg rPow) % 2 ^ w = 2 ^ (b - k) := by
        rw [hp', Nat.mod_eq_of_lt hlt, hpow]
      refine tOp (Terminates.op' ⟨⟨k, by omega, ?_, ?_⟩, ?_⟩)
      · simp [hc']
      · simp [e]
      · simp [hc'])
  refine tOp (tOp (tOp ((key _ ⟨b, le_rfl, by simp [h1], ?_⟩ (by simp [h1])).mono ?_ le_rfl)))
  · simp [Nat.mod_eq_of_lt hw]
  · rintro s' ⟨⟨j, hj, hc', hp'⟩, hc⟩
    have hj0 : j = 0 := by simpa [Cond.eval, hc'] using hc
    subst hj0
    simpa using hp'

/-! ### Comparing two registers -/

/-- `rg 99 := 1` if the two registers are equal, else `0`. -/
def eqOut (a b : Reg) : Prog NR :=
  .ite (.lt a b) (.op (.clr (rg 99)))
    (.ite (.lt b a) (.op (.clr (rg 99))) (.seq (.op (.clr (rg 99))) (.op (.inc (rg 99)))))

theorem eqOut_spec (hw : 1 < 2 ^ w) (a b : Reg) (s : St NR) :
    Terminates x w (eqOut a b) s
      (fun s' => s'.reg (rg 99) = if s.reg a = s.reg b then 1 else 0) (1 + 1 + 1 + 1) := by
  rcases lt_trichotomy (s.reg a) (s.reg b) with h | h | h
  · refine tIteT (by simp [Cond.eval, h]) (Terminates.op ?_ (by norm_num))
    have hne : s.reg a ≠ s.reg b := by omega
    simp [hne]
  · refine tIteF (by simp [Cond.eval, h]) (tIteF (by simp [Cond.eval, h])
      (tOp (Terminates.op' ?_)))
    simp [h, Nat.mod_eq_of_lt hw]
  · refine tIteF (by simp [Cond.eval]; omega) (tIteT (by simp [Cond.eval, h])
      (Terminates.op ?_ (by norm_num)))
    have hne : s.reg a ≠ s.reg b := by omega
    simp [hne]

/-! ### Number of ones and number of trailing ones of `i` -/

def pH : Prog NR :=
  .seq (.op (.mov rT (rg 96))) (.seq (.op (.clr rH))
    (.loop (.neg (.zero rT)) (.seq (.ite (.odd rT) (.op (.inc rH)) .skip) (.op (.shr rT)))))

theorem pH_spec (i : ℕ) (hi : (Nat.digits 2 i).sum < 2 ^ w) (s : St NR)
    (h96 : s.reg (rg 96) = i) :
    Terminates x w pH s (fun s' => s'.reg rH = (Nat.digits 2 i).sum)
      (1 + (1 + (i + 1) * (1 + 1 + 1 + 1))) := by
  have key := tLoop (x := x) (w := w) (c := .neg (.zero rT))
    (p := .seq (.ite (.odd rT) (.op (.inc rH)) .skip) (.op (.shr rT)))
    (fun s' => s'.reg rH + (Nat.digits 2 (s'.reg rT)).sum = (Nat.digits 2 i).sum)
    (fun s' => s'.reg rT) (1 + 1 + 1) i
    (by
      intro s' hinv hc
      have ht0 : 0 < s'.reg rT := by
        rcases Nat.eq_zero_or_pos (s'.reg rT) with h0 | h0
        · simp [Cond.eval, h0] at hc
        · exact h0
      have hds := dsum_step (s'.reg rT) ht0
      rcases Nat.mod_two_eq_zero_or_one (s'.reg rT) with hpar | hpar
      · refine tSeqIteF (by simp [Cond.eval, hpar]) (tSkip (Terminates.op ?_ (by norm_num)))
        refine ⟨?_, ?_⟩
        · simp
          omega
        · simp
          omega
      · have hmod : (s'.reg rH + 1) % 2 ^ w = s'.reg rH + 1 := Nat.mod_eq_of_lt (by omega)
        refine tSeqIteT (by simp [Cond.eval, hpar]) (tOp (Terminates.op' ?_))
        refine ⟨?_, ?_⟩
        · simp [hmod]
          omega
        · simp
          omega)
  refine tOp (tOp ((key _ (by simp [h96]) (by simp [h96])).mono ?_ le_rfl))
  rintro s' ⟨hinv, hc⟩
  have h0 : s'.reg rT = 0 := by simpa [Cond.eval] using hc
  rw [h0] at hinv
  simpa using hinv

def pT : Prog NR :=
  .seq (.op (.mov rT (rg 96))) (.seq (.op (.clr rTc))
    (.loop (.odd rT) (.seq (.op (.inc rTc)) (.op (.shr rT)))))

theorem pT_spec (i : ℕ) (hi : padicValNat 2 (i + 1) < 2 ^ w) (s : St NR)
    (h96 : s.reg (rg 96) = i) :
    Terminates x w pT s (fun s' => s'.reg rTc = padicValNat 2 (i + 1))
      (1 + (1 + (i + 1) * (1 + 1 + 1))) := by
  have key := tLoop (x := x) (w := w) (c := .odd rT)
    (p := .seq (.op (.inc rTc)) (.op (.shr rT)))
    (fun s' => s'.reg rTc + padicValNat 2 (s'.reg rT + 1) = padicValNat 2 (i + 1))
    (fun s' => s'.reg rT) (1 + 1) i
    (by
      intro s' hinv hc
      have hpar : s'.reg rT % 2 = 1 := by simpa [Cond.eval] using hc
      have hpv := pv_odd (s'.reg rT) hpar
      have hmod : (s'.reg rTc + 1) % 2 ^ w = s'.reg rTc + 1 := Nat.mod_eq_of_lt (by omega)
      refine tOp (Terminates.op' ⟨?_, ?_⟩)
      · simp [hmod]
        omega
      · simp
        omega)
  refine tOp (tOp ((key _ (by simp [h96]) (by simp [h96])).mono ?_ le_rfl))
  rintro s' ⟨hinv, hc⟩
  have hpar : s'.reg rT % 2 = 0 := by
    have : ¬ s'.reg rT % 2 = 1 := by simpa [Cond.eval] using hc
    omega
  rw [pv_even _ hpar] at hinv
  simpa using hinv

/-! ### `rUm := u % 2 ^ h`, `rUq := 2 ^ h` -/

def pA : Prog NR :=
  .seq (.op (.mov rUm (rg 97))) (.seq (.op (.mov rUq rPow)) (.seq (.op (.mov rc (rg 1)))
    (.seq (.op (.sub rc rH))
      (.loop (.neg (.zero rc)) (.seq (.op (.shr rUq))
        (.seq (.ite (.lt rUm rUq) .skip (.op (.sub rUm rUq))) (.op (.dec rc))))))))

theorem pA_spec (b h u : ℕ) (hh : h ≤ b) (hu : u < 2 ^ b) (s : St NR)
    (h97 : s.reg (rg 97) = u) (hP : s.reg rPow = 2 ^ b) (h1 : s.reg (rg 1) = b)
    (hH : s.reg rH = h) :
    Terminates x w pA s (fun s' => s'.reg rUm = u % 2 ^ h ∧ s'.reg rUq = 2 ^ h)
      (1 + (1 + (1 + (1 + (b + 1) * (1 + (1 + 1 + 1) + 1))))) := by
  have key := tLoop (x := x) (w := w) (c := .neg (.zero rc))
    (p := .seq (.op (.shr rUq))
        (.seq (.ite (.lt rUm rUq) .skip (.op (.sub rUm rUq))) (.op (.dec rc))))
    (fun s' => ∃ k, h ≤ k ∧ k ≤ b ∧ s'.reg rc = k - h ∧ s'.reg rUq = 2 ^ k ∧
      s'.reg rUm = u % 2 ^ k)
    (fun s' => s'.reg rc) (1 + (1 + 1 + 1)) b
    (by
      rintro s' ⟨k, hk1, hk2, hc', hq', hm'⟩ hc
      have hk0 : k - h ≠ 0 := by
        intro h0
        simp [Cond.eval, hc', h0] at hc
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hms := mod_step u k'
      have eq2 : s'.reg rUq / 2 = 2 ^ k' := by rw [hq', pow_half]
      by_cases hlt : u % 2 ^ (k' + 1) < 2 ^ k'
      · have hmk : u % 2 ^ k' = u % 2 ^ (k' + 1) := by rw [hms.2, if_pos hlt]
        refine tOp (tSeqIteT (by simp [Cond.eval, hm', eq2, hlt])
          (tSkip (Terminates.op ?_ (by norm_num))))
        refine ⟨⟨k', by omega, by omega, ?_, ?_, ?_⟩, ?_⟩
        · simp [hc']
          omega
        · simp [eq2]
        · simp [hm', hmk]
        · simp [hc']
          omega
      · have hmk : u % 2 ^ k' = u % 2 ^ (k' + 1) - 2 ^ k' := by rw [hms.2, if_neg hlt]
        refine tOp (tSeqIteF (by simp [Cond.eval, hm', eq2, hlt])
          (tOp (Terminates.op' ?_)))
        refine ⟨⟨k', by omega, by omega, ?_, ?_, ?_⟩, ?_⟩
        · simp [hc']
          omega
        · simp [eq2]
        · simp [hm', eq2, hmk]
        · simp [hc']
          omega)
  refine tOp (tOp (tOp (tOp ((key _ ⟨b, hh, le_rfl, by simp [h1, hH], by simp [hP],
    by simp [h97, Nat.mod_eq_of_lt hu]⟩ (by simp [h1])).mono ?_ le_rfl))))
  rintro s' ⟨⟨k, hk1, hk2, hc', hq', hm'⟩, hc⟩
  have hk0 : k - h = 0 := by simpa [Cond.eval, hc'] using hc
  have hkh : k = h := by omega
  subst hkh
  exact ⟨hm', hq'⟩

/-! ### Applying a gate function -/

/-- `rVal := f (rLb, rVal)` for the truth table in `rF0 … rF3`. -/
def applyF : Prog NR :=
  .ite (.zero rLb)
    (.ite (.zero rVal) (.op (.mov rVal rF0)) (.op (.mov rVal rF1)))
    (.ite (.zero rVal) (.op (.mov rVal rF2)) (.op (.mov rVal rF3)))

theorem applyF_spec (s : St NR) (l v : Bool) (f : Bool → Bool → Bool)
    (hL : s.reg rLb = B l) (hV : s.reg rVal = B v)
    (h0 : s.reg rF0 = B (f false false)) (h1 : s.reg rF1 = B (f false true))
    (h2 : s.reg rF2 = B (f true false)) (h3 : s.reg rF3 = B (f true true)) :
    Terminates x w applyF s (fun s' => s'.reg rVal = B (f l v)) (1 + 1 + 1) := by
  cases l <;> cases v
  · exact tIteT (by simp [Cond.eval, hL]) (tIteT (by simp [Cond.eval, hV])
      (Terminates.op' (by simp [h0])))
  · exact tIteT (by simp [Cond.eval, hL]) (tIteF (by simp [Cond.eval, hV])
      (Terminates.op' (by simp [h1])))
  · exact tIteF (by simp [Cond.eval, hL]) (tIteT (by simp [Cond.eval, hV])
      (Terminates.op' (by simp [h2])))
  · exact tIteF (by simp [Cond.eval, hL]) (tIteF (by simp [Cond.eval, hV])
      (Terminates.op' (by simp [h3])))

/-! ### One pop -/

/-- With `rg 64 = g`, `rIr = m`, `rPr = 2 ^ len`, `rBr = len`: apply the function of the gate
`slabGate C len g m` to `(rLb, rVal)`. -/
def popTail : Prog NR :=
  .seq (.op (.mov rCur (rg 64))) (.seq (.op (.mov rRem rIr)) (.seq (.op (.mov rQ rPr))
    (.seq (.op (.mov rJ rBr)) (.seq walk (.seq gateRec applyF)))))

abbrev ST : Reg → Prop := fun q => SW q ∨ q = rVal

theorem walk_inST : pInS ST walk := pInS_mono (fun _ h => Or.inl h) _ walk_inS

theorem gateRec_inST : pInS ST gateRec := pInS_mono (fun _ h => Or.inl h) _ gateRec_inSW

theorem popTail_inS : pInS ST popTail := by
  simp [popTail, applyF, pInS, Op.inS, walk_inST, gateRec_inST]
  decide

theorem popTail_noCat : pNoCat popTail := by
  simp [popTail, applyF, pNoCat, opNoCat, walk_noCat, gateRec_noCat]

/-- Time bound of `popTail` for paths of length at most `bb`. -/
def PT (n bb : ℕ) : ℕ := 7 + (bb + 1) * (gB n + 6 + 1) + gB n

theorem popTail_spec (pre : List Bool) (I : Instance) (hV : I.Valid)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (g len m : ℕ) (l v : Bool) (bb : ℕ)
    (hbb : len ≤ bb) (s : St NR)
    (h3 : s.reg (rg 3) = pre.length) (hih : s.ih ≤ (pre ++ I.encode).length + 1)
    (h64 : s.reg (rg 64) = g) (hIr : s.reg rIr = m) (hPr : s.reg rPr = 2 ^ len)
    (hBr : s.reg rBr = len) (hm : m < 2 ^ len) (hLb : s.reg rLb = B l)
    (hVal : s.reg rVal = B v) :
    Terminates (pre ++ I.encode) w popTail s
      (fun s' => s'.reg rVal = B (gop I.gates I.input (slabGate I.gates len g m) l v))
      (PT (pre ++ I.encode).length bb) := by
  apply tBound
  · exact
      tOp (tOp (tOp (tOp (Terminates.seq (tRI (walk_spec pre I hV hn g len m _ (by simp [h3]) hih
          (by simp [hBr]) (by simp [hPr]) (by simp [hIr]) hm (by simp [h64])) walk_inS hih)
        fun s1 ⟨vC, f1, ih1⟩ =>
        Terminates.seq (tRI (gateRec_spec pre I hV hn s1 _
            ((f1 (rg 3) (by decide)).trans (by simp [h3])) vC ih1) gateRec_inS ih1)
        fun s2 ⟨hrec, f2, ih2⟩ =>
          applyF_spec s2 l v (gop I.gates I.input (slabGate I.gates len g m))
            ((f2 rLb (by decide)).trans ((f1 rLb (by decide)).trans (by simp [hLb])))
            ((f2 rVal (by decide)).trans ((f1 rVal (by decide)).trans (by simp [hVal])))
            hrec.2.2.1 hrec.2.2.2.1 hrec.2.2.2.2.1 hrec.2.2.2.2.2))))
  · have hmul := Nat.mul_le_mul_right (gB (pre ++ I.encode).length + 6 + 1)
      (Nat.add_le_add_right hbb 1)
    unfold PT
    omega

/-- Invariant of the pop loop after `r` pops. -/
def PopInv (pre : List Bool) (I : Instance) (b g i u h t : ℕ) (bit : Bool) (r : ℕ)
    (s' : St NR) : Prop :=
  r ≤ t ∧ s'.reg rTc = t - r ∧ s'.reg rIr = i / 2 ^ r ∧
  s'.reg rPr = 2 ^ (b - r) ∧ s'.reg rBr = b - r ∧ s'.reg rUm = u % 2 ^ (h - r) ∧
  s'.reg rUq = 2 ^ (h - r) ∧
  s'.reg rVal = B (popsNum (slabOp I.gates I.input b g) i h u r bit) ∧
  s'.reg (rg 3) = pre.length ∧ s'.reg (rg 64) = g ∧
  s'.ih ≤ (pre ++ I.encode).length + 1

theorem popStep (pre : List Bool) (I : Instance) (hV : I.Valid)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (b g i u h t r : ℕ) (bit l : Bool)
    (hr1 : r + 1 ≤ t) (ht : t ≤ h) (hh : h ≤ b) (hi : i < 2 ^ b)
    (hl : l = u.testBit (h - (r + 1))) (S : St NR)
    (hTc : S.reg rTc = t - (r + 1)) (hIr : S.reg rIr = i / 2 ^ (r + 1))
    (hPr : S.reg rPr = 2 ^ (b - (r + 1))) (hBr : S.reg rBr = b - (r + 1))
    (hUm : S.reg rUm = u % 2 ^ (h - (r + 1))) (hUq : S.reg rUq = 2 ^ (h - (r + 1)))
    (hLb : S.reg rLb = B l)
    (hVal : S.reg rVal = B (popsNum (slabOp I.gates I.input b g) i h u r bit))
    (h3 : S.reg (rg 3) = pre.length) (h64 : S.reg (rg 64) = g)
    (hih : S.ih ≤ (pre ++ I.encode).length + 1) :
    Terminates (pre ++ I.encode) w popTail S (PopInv pre I b g i u h t bit (r + 1))
      (PT (pre ++ I.encode).length b) := by
  have hm : i / 2 ^ (r + 1) < 2 ^ (b - (r + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show b - (r + 1) + (r + 1) = b by omega]
    exact hi
  refine Terminates.mono (tRI (popTail_spec pre I hV hn g (b - (r + 1)) (i / 2 ^ (r + 1)) l _ b
    (by omega) S h3 hih h64 hIr hPr hBr hm hLb hVal) popTail_inS hih) ?_ le_rfl
  rintro s9 ⟨vV, f9, ih9⟩
  refine ⟨hr1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ih9⟩
  · rw [f9 rTc (by decide), hTc]
  · rw [f9 rIr (by decide), hIr]
  · rw [f9 rPr (by decide), hPr]
  · rw [f9 rBr (by decide), hBr]
  · rw [f9 rUm (by decide), hUm]
  · rw [f9 rUq (by decide), hUq]
  · rw [vV, hl]; rfl
  · rw [f9 (rg 3) (by decide), h3]
  · rw [f9 (rg 64) (by decide), h64]

def popBody : Prog NR :=
  .seq (.op (.shr rIr)) (.seq (.op (.shr rPr)) (.seq (.op (.dec rBr)) (.seq (.op (.dec rTc))
  (.seq (.op (.shr rUq))
  (.seq (.ite (.lt rUm rUq) (.op (.clr rLb))
      (.seq (.op (.sub rUm rUq)) (.seq (.op (.clr rLb)) (.op (.inc rLb)))))
    popTail)))))

def popLoop : Prog NR := .loop (.neg (.zero rTc)) popBody

abbrev SP : Reg → Prop := fun q =>
  (170 ≤ q.val ∧ q.val < 174) ∨ (183 ≤ q.val ∧ q.val < 191) ∨ (200 ≤ q.val ∧ q.val < 210)

theorem popTail_inSP : pInS SP popTail := by
  refine pInS_mono ?_ _ popTail_inS
  rintro q ((h | h) | rfl)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · decide

theorem popLoop_inS : pInS SP popLoop := by
  simp [popLoop, popBody, pInS, Op.inS, popTail_inSP]
  decide

theorem popLoop_noCat : pNoCat popLoop := by
  simp [popLoop, popBody, pNoCat, opNoCat, popTail_noCat]

theorem popLoop_spec (pre : List Bool) (I : Instance) (hV : I.Valid)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (b g i u h t : ℕ) (bit : Bool)
    (ht : t ≤ h) (hh : h ≤ b) (hi : i < 2 ^ b) (s : St NR)
    (h3 : s.reg (rg 3) = pre.length) (hih : s.ih ≤ (pre ++ I.encode).length + 1)
    (h64 : s.reg (rg 64) = g) (hTc : s.reg rTc = t) (hIr : s.reg rIr = i)
    (hPr : s.reg rPr = 2 ^ b) (hBr : s.reg rBr = b) (hUm : s.reg rUm = u % 2 ^ h)
    (hUq : s.reg rUq = 2 ^ h) (hVal : s.reg rVal = B bit) :
    Terminates (pre ++ I.encode) w popLoop s
      (fun s' => s'.reg rVal = B (popsNum (slabOp I.gates I.input b g) i h u t bit) ∧
        s'.reg rUm = u % 2 ^ (h - t) ∧ s'.reg rUq = 2 ^ (h - t))
      ((t + 1) * (PT (pre ++ I.encode).length b + 10 + 1)) := by
  have hw : 1 < 2 ^ w := by omega
  have key := tLoop (x := pre ++ I.encode) (w := w) (c := .neg (.zero rTc)) (p := popBody)
    (fun s' => ∃ r, PopInv pre I b g i u h t bit r s')
    (fun s' => s'.reg rTc) (PT (pre ++ I.encode).length b + 10) t
    (by
      rintro s' ⟨r, hr, eTc, eIr, ePr, eBr, eUm, eUq, eVal, e3, e64, eih⟩ hc
      have hrt : r < t := by
        rcases Nat.lt_or_ge r t with h | h
        · exact h
        · have h0 : t - r = 0 := by omega
          simp [Cond.eval, eTc, h0] at hc
      obtain ⟨k, hk⟩ : ∃ k, h - r = k + 1 := ⟨h - r - 1, by omega⟩
      have hk' : h - (r + 1) = k := by omega
      have hms := mod_step u k
      have eIr2 : s'.reg rIr / 2 = i / 2 ^ (r + 1) := by
        rw [eIr, Nat.div_div_eq_div_mul, ← pow_succ]
      have ePr2 : s'.reg rPr / 2 = 2 ^ (b - (r + 1)) := by
        rw [ePr, show b - r = (b - (r + 1)) + 1 by omega, pow_half]
      have eBr2 : s'.reg rBr - 1 = b - (r + 1) := by rw [eBr]; omega
      have eTc2 : s'.reg rTc - 1 = t - (r + 1) := by rw [eTc]; omega
      have eUq2 : s'.reg rUq / 2 = 2 ^ k := by rw [eUq, hk, pow_half]
      have eUq3 : s'.reg rUq / 2 = 2 ^ (h - (r + 1)) := by rw [eUq2, hk']
      have eUm2 : s'.reg rUm = u % 2 ^ (k + 1) := by rw [eUm, hk]
      by_cases hlt : u % 2 ^ (k + 1) < 2 ^ k
      · have hmk : u % 2 ^ k = u % 2 ^ (k + 1) := by rw [hms.2, if_pos hlt]
        have htb : false = u.testBit (h - (r + 1)) := by rw [hk', testBit_of_lt u k hlt]
        have eUm3 : s'.reg rUm = u % 2 ^ (h - (r + 1)) := by rw [eUm2, hk', hmk]
        apply tBound
        · exact tOp (tOp (tOp (tOp (tOp (tSeqIteT (by simp [Cond.eval, eUm2, eUq2, hlt])
            (tOp (Terminates.mono (popStep pre I hV hn b g i u h t r bit false hrt ht hh hi htb _
              (by simp [eTc2]) (by simp [eIr2]) (by simp [ePr2]) (by simp [eBr2])
              (by simp [eUm3]) (by simp [eUq3]) (by simp) (by simp [eVal]) (by simp [e3])
              (by simp [e64]) eih)
              (fun s9 h9 => ⟨⟨r + 1, h9⟩, by
                show s9.reg rTc < s'.reg rTc
                rw [h9.2.1, eTc]; omega⟩) le_rfl)))))))
        · omega
      · have hmk : u % 2 ^ k = u % 2 ^ (k + 1) - 2 ^ k := by rw [hms.2, if_neg hlt]
        have htb : true = u.testBit (h - (r + 1)) := by rw [hk', testBit_of_not_lt u k hlt]
        have eUm3 : s'.reg rUm - s'.reg rUq / 2 = u % 2 ^ (h - (r + 1)) := by
          rw [eUm2, eUq2, hk', hmk]
        apply tBound
        · exact tOp (tOp (tOp (tOp (tOp (tSeqIteF (by simp [Cond.eval, eUm2, eUq2, hlt])
            (tAssoc (tOp (tAssoc (tOp (tOp
              (Terminates.mono (popStep pre I hV hn b g i u h t r bit true hrt ht hh hi htb _
              (by simp [eTc2]) (by simp [eIr2]) (by simp [ePr2]) (by simp [eBr2])
              (by simp [eUm3]) (by simp [eUq3]) (by simp [Nat.mod_eq_of_lt hw])
              (by simp [eVal]) (by simp [e3]) (by simp [e64]) eih)
              (fun s9 h9 => ⟨⟨r + 1, h9⟩, by
                show s9.reg rTc < s'.reg rTc
                rw [h9.2.1, eTc]; omega⟩) le_rfl)))))))))))
        · omega)
    s ⟨0, Nat.zero_le _, by simpa using hTc, by simpa using hIr, by simpa using hPr,
      by simpa using hBr, by simpa using hUm, by simpa using hUq, by simpa [popsNum] using hVal,
      h3, h64, hih⟩ (le_of_eq hTc)
  refine key.mono ?_ le_rfl
  rintro s' ⟨⟨r, hr, eTc, eIr, ePr, eBr, eUm, eUq, eVal, -⟩, hc⟩
  have h0 : t - r = 0 := by simpa [Cond.eval, eTc] using hc
  have hrt : r = t := by omega
  subst hrt
  exact ⟨eVal, eUm, eUq⟩

/-! ### Final comparison -/

def pFin : Prog NR :=
  .ite (.zero rVal) (eqOut rUm (rg 98))
    (.ite (.lt (rg 98) rUq) (.op (.clr (rg 99)))
      (.seq (.op (.mov rT2 (rg 98))) (.seq (.op (.sub rT2 rUq)) (eqOut rUm rT2))))

theorem pFin_spec (hw : 1 < 2 ^ w) (val : Bool) (um q v : ℕ) (s : St NR)
    (hVal : s.reg rVal = B val) (hUm : s.reg rUm = um) (hUq : s.reg rUq = q)
    (h98 : s.reg (rg 98) = v) :
    Terminates x w pFin s
      (fun s' => s'.reg (rg 99) = if um + (if val then q else 0) = v then 1 else 0) 8 := by
  cases val with
  | false =>
    apply tBound
    · exact tIteT (by simp [Cond.eval, hVal])
        (Terminates.mono (eqOut_spec hw rUm (rg 98) s)
          (fun s' h => by rw [h, hUm, h98]; simp) le_rfl)
    · norm_num
  | true =>
    by_cases hvq : v < q
    · apply tBound
      · exact tIteF (by simp [Cond.eval, hVal]) (tIteT (by simp [Cond.eval, h98, hUq, hvq])
          (Terminates.op' (by
            have hne : um + q ≠ v := by omega
            simp [hne])))
      · norm_num
    · apply tBound
      · exact tIteF (by simp [Cond.eval, hVal]) (tIteF (by simp [Cond.eval, h98, hUq, hvq])
          (tOp (tOp (Terminates.mono (eqOut_spec hw rUm rT2 _)
            (fun s' h => by
              have e : (um = v - q) ↔ (um + q = v) := by omega
              simp [h, hUm, h98, hUq, e]) le_rfl))))
      · norm_num

/-! ### The catalytic read -/

def catSkip : Prog NR :=
  .loop (.neg (.zero rc)) (.seq (.op (.mov rT2 rG)) (.seq (catFwd rT2) (.op (.dec rc))))

theorem catSkip_inS : pInS (fun q => q = rc ∨ q = rT2) catSkip := by
  simp [catSkip, catFwd, pInS, Op.inS]

theorem catSkip_spec (G : ℕ) : ∀ (k : ℕ) (s : St NR), s.reg rc = k → s.reg rG = G →
    s.ch + k * G ≤ s.cat.length →
    ∃ s' t, Exec x w catSkip s s' t ∧ s'.ch = s.ch + k * G ∧ s'.cat = s.cat ∧
      t ≤ k * (3 * G + 4) + 1 := by
  intro k
  induction k with
  | zero =>
    intro s hc _ _
    exact ⟨s, 1, .loopF (by simp [Cond.eval, hc]), by simp, rfl, by omega⟩
  | succ k ih =>
    intro s hc hG hlen
    have hmul : (k + 1) * G = k * G + G := Nat.succ_mul k G
    have hS1 : (Op.sem x w (.mov rT2 rG) s).reg rT2 = G := by simp [hG]
    have e2 := exec_catFwd (x := x) (w := w) rT2 G (Op.sem x w (.mov rT2 rG) s) hS1
      (by show s.ch + G ≤ s.cat.length; omega)
    obtain ⟨S3, hS3⟩ : ∃ S3 : St NR, S3 = Op.sem x w (.dec rc)
      { setReg (Op.sem x w (.mov rT2 rG) s) rT2 0 with
        ch := (Op.sem x w (.mov rT2 rG) s).ch + G } := ⟨_, rfl⟩
    have hb : Exec x w (.seq (.op (.mov rT2 rG)) (.seq (catFwd rT2) (.op (.dec rc)))) s S3
        (1 + ((3 * G + 1) + 1)) := by
      rw [hS3]; exact .seq (.op _ _) (.seq e2 (.op _ _))
    have h1 : S3.reg rc = k := by rw [hS3]; simp [hc]
    have h2 : S3.reg rG = G := by rw [hS3]; simp [hG]
    have h3 : S3.ch = s.ch + G := by rw [hS3]; rfl
    have h4 : S3.cat = s.cat := by rw [hS3]; rfl
    obtain ⟨s', t, he, hch, hcat, ht⟩ := ih S3 h1 h2 (by rw [h3, h4]; omega)
    refine ⟨s', (1 + ((3 * G + 1) + 1)) + t + 1, .loopT (by simp [Cond.eval, hc]) hb he,
      by rw [hch, h3]; omega, hcat.trans h4, ?_⟩
    have hm2 : (k + 1) * (3 * G + 4) = k * (3 * G + 4) + (3 * G + 4) := Nat.succ_mul _ _
    omega

/-- With `rG = G`, `rCur = lam`, `rVal = 0`: `rVal :=` the catalytic cell at address
`(sl - 1) * G + lam`, where `sl = rg 4`. -/
def catRd : Prog NR :=
  .seq catHome (.seq (.op (.mov rc (rg 4))) (.seq (.op (.dec rc)) (.seq catSkip
    (.seq (.op (.mov rT2 rCur)) (.seq (catFwd rT2)
      (.ite (.catSym (some true)) (.op (.inc rVal)) .skip))))))

theorem catRd_spec (hw : 1 < 2 ^ w) (G sl lam : ℕ) (s : St NR) (h4 : s.reg (rg 4) = sl)
    (hG : s.reg rG = G) (hC : s.reg rCur = lam) (hV : s.reg rVal = 0)
    (hlen : (sl - 1) * G + lam < s.cat.length) :
    ∃ s' t, Exec x w catRd s s' t ∧
      s'.reg rVal = B (s.cat.getD ((sl - 1) * G + lam) false) ∧
      s'.ch = (sl - 1) * G + lam ∧
      t ≤ 2 * s.ch + (sl - 1) * (3 * G + 4) + 3 * lam + 8 := by
  have e0 := exec_catHome (x := x) (w := w) s.ch s rfl
  obtain ⟨S1, hS1⟩ : ∃ S1 : St NR, S1 = Op.sem x w (.dec rc)
    (Op.sem x w (.mov rc (rg 4)) { s with ch := 0 }) := ⟨_, rfl⟩
  have a1 : S1.reg rc = sl - 1 := by rw [hS1]; simp [h4]
  have a2 : S1.reg rG = G := by rw [hS1]; simp [hG]
  have a3 : S1.ch = 0 := by rw [hS1]; rfl
  have a4 : S1.cat = s.cat := by rw [hS1]; rfl
  have a5 : S1.reg rCur = lam := by rw [hS1]; simp [hC]
  have a6 : S1.reg rVal = 0 := by rw [hS1]; simp [hV]
  obtain ⟨s2, t2, he2, hch2, hcat2, ht2⟩ :=
    catSkip_spec (x := x) (w := w) G (sl - 1) S1 a1 a2 (by rw [a3, a4]; omega)
  have f2 := (frame_of_inS he2 catSkip_inS).1
  have b5 : s2.reg rCur = lam := by rw [f2 rCur (by decide), a5]
  have b6 : s2.reg rVal = 0 := by rw [f2 rVal (by decide), a6]
  have hS3 : (Op.sem x w (.mov rT2 rCur) s2).reg rT2 = lam := by simp [b5]
  have e4 := exec_catFwd (x := x) (w := w) rT2 lam (Op.sem x w (.mov rT2 rCur) s2) hS3
    (by show s2.ch + lam ≤ s2.cat.length; rw [hch2, hcat2, a3, a4]; omega)
  obtain ⟨S4, hS4⟩ : ∃ S4 : St NR, S4 = { setReg (Op.sem x w (.mov rT2 rCur) s2) rT2 0 with
    ch := (Op.sem x w (.mov rT2 rCur) s2).ch + lam } := ⟨_, rfl⟩
  rw [← hS4] at e4
  have c1 : S4.ch = (sl - 1) * G + lam := by
    rw [hS4]; show s2.ch + lam = _; rw [hch2, a3]; omega
  have c2 : S4.cat = s.cat := by rw [hS4]; show s2.cat = _; rw [hcat2, a4]
  have c3 : S4.reg rVal = 0 := by rw [hS4]; simp [b6]
  have hgetD : s.cat.getD ((sl - 1) * G + lam) false = s.cat[(sl - 1) * G + lam] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hcond : Cond.eval x (.catSym (some true)) S4 = s.cat[(sl - 1) * G + lam] := by
    simp only [Cond.eval, c1, c2, List.getElem?_eq_getElem hlen]
    cases s.cat[(sl - 1) * G + lam] <;> rfl
  rw [hgetD]
  cases hv : s.cat[(sl - 1) * G + lam] with
  | true =>
    rw [hv] at hcond
    subst hS1
    refine ⟨Op.sem x w (.inc rVal) S4, _, .seq e0 (.seq (.op _ _) (.seq (.op _ _) (.seq he2
      (.seq (.op _ _) (.seq e4 (.iteT hcond (.op _ _))))))), ?_, c1, by omega⟩
    simp [c3, Nat.mod_eq_of_lt hw]
  | false =>
    rw [hv] at hcond
    subst hS1
    exact ⟨S4, _, .seq e0 (.seq (.op _ _) (.seq (.op _ _) (.seq he2
      (.seq (.op _ _) (.seq e4 (.iteF hcond (.skip _))))))), by simp [c3], c1, by omega⟩

/-! ### The leaf bit -/

def pBit : Prog NR :=
  .seq (.op (.clr rVal)) (.ite (.zero (rg 67)) .skip
    (.seq gotoGates (.ite (.lt rCur rG) catRd .skip)))

abbrev SB : Reg → Prop := fun q => q = rVal ∨ q = rG ∨ q = rTmp ∨ q = rc ∨ q = rT2

theorem pBit_inS : pInS SB pBit := by
  simp [pBit, catRd, catSkip, catHome, catFwd, gotoGates, inHome, inFwd, skipOnes, countOnes,
    pInS, Op.inS]
  decide

/-- Time bound of `pBit`. -/
def bitB (n L Z : ℕ) : ℕ := 2 * Z + L * (3 * n + 4) + 3 * n + 8

theorem pBit_spec (pre : List Bool) (I : Instance)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (L sl lam Z : ℕ) (mode : Bool) (s : St NR)
    (h3 : s.reg (rg 3) = pre.length) (hih : s.ih ≤ (pre ++ I.encode).length + 1)
    (h4 : s.reg (rg 4) = sl) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L)
    (h67 : s.reg (rg 67) = if mode then 1 else 0) (hC : s.reg rCur = lam)
    (hZ1 : L * I.gates.length ≤ Z) (hZ2 : Z ≤ s.cat.length) (hch : s.ch ≤ Z) :
    Terminates (pre ++ I.encode) w pBit s
      (fun s' => s'.reg rVal = B (mode && (decide (lam < I.gates.length) &&
          s.cat.getD ((sl - 1) * I.gates.length + lam) false)) ∧ s'.ch ≤ Z)
      (bitB (pre ++ I.encode).length L Z + 5 * (pre ++ I.encode).length + 20) := by
  have hlen := encode_len I
  have hxl : (pre ++ I.encode).length = pre.length + I.encode.length := List.length_append
  have hw : 1 < 2 ^ w := by omega
  have hGw : I.gates.length < 2 ^ w := by omega
  cases mode with
  | false =>
    apply tBound
    · exact tOp (tIteT (by simp [Cond.eval, h67]) (Terminates.skip (B := 0) ⟨by simp, hch⟩))
    · omega
  | true =>
    apply tBound
    · exact tOp (tIteF (by simp [Cond.eval, h67]) (Terminates.seq
        (tFr (gotoGates_spec pre I _ (by simp [h3]) hGw hih) gotoGates_inS gotoGates_noCat hih)
        fun s1 ⟨⟨c1, g1⟩, f1, ih1⟩ =>
          show Terminates (pre ++ I.encode) w _ s1 _ (bitB (pre ++ I.encode).length L Z + 1) from by
          have e4 : s1.reg (rg 4) = sl := by rw [f1.1 (rg 4) (by decide)]; simp [h4]
          have eC : s1.reg rCur = lam := by rw [f1.1 rCur (by decide)]; simp [hC]
          have eV : s1.reg rVal = 0 := by rw [f1.1 rVal (by decide)]; simp
          have ecat : s1.cat = s.cat := f1.2.1
          have ech : s1.ch = s.ch := f1.2.2.2
          by_cases hlam : lam < I.gates.length
          · refine tIteT (by simp [Cond.eval, eC, g1, hlam]) ?_
            have hsG : (sl - 1) * I.gates.length + I.gates.length = sl * I.gates.length := by
              rw [← Nat.succ_mul]; congr 1; omega
            have hLG : sl * I.gates.length ≤ L * I.gates.length :=
              Nat.mul_le_mul_right _ hsl2
            obtain ⟨s', t, he, hv, hc', ht⟩ := catRd_spec (x := pre ++ I.encode) hw
              I.gates.length sl lam s1 e4 g1 eC eV (by rw [ecat]; omega)
            have hm : (sl - 1) * (3 * I.gates.length + 4) ≤
                L * (3 * (pre ++ I.encode).length + 4) :=
              Nat.mul_le_mul (by omega) (by omega)
            refine ⟨s', t, he, ⟨?_, ?_⟩, (?_ : t ≤ bitB (pre ++ I.encode).length L Z)⟩
            · rw [hv, ecat]; simp [hlam]
            · rw [hc']; omega
            · unfold bitB; omega
          · exact tIteF (by simp [Cond.eval, eC, g1, hlam])
              (Terminates.skip (B := bitB (pre ++ I.encode).length L Z)
                ⟨by simp [eV, hlam], by rw [ech]; exact hch⟩)))
    · omega

/-- Enrich a specification with the frame (without the catalytic head). -/
theorem tFrC {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hS : pInS S P) (hih : s.ih ≤ x.length + 1) :
    Terminates x w P s (fun s' => Q s' ∧ Frame S s s' ∧ s'.ih ≤ x.length + 1) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, frame_of_inS he hS, ih_le he hih⟩, ht⟩

/-! ### After the leaf bit -/

def restP : Prog NR :=
  .seq pH (.seq pT (.seq pA (.seq (.op (.mov rIr (rg 96))) (.seq (.op (.mov rPr rPow))
    (.seq (.op (.mov rBr (rg 1))) (.seq popLoop pFin))))))

abbrev SH : Reg → Prop := fun q => q = rT ∨ q = rH
abbrev STT : Reg → Prop := fun q => q = rT ∨ q = rTc
abbrev SA : Reg → Prop := fun q => q = rUm ∨ q = rUq ∨ q = rc

theorem pH_inS : pInS SH pH := by
  simp [pH, pInS, Op.inS, SH]

theorem pT_inS : pInS STT pT := by
  simp [pT, pInS, Op.inS, STT]

theorem pA_inS : pInS SA pA := by
  simp [pA, pInS, Op.inS, SA]

/-- Time bound of `restP`. -/
def restB (n b i : ℕ) : ℕ := 7 * (i + 1) + 5 * (b + 1) + (b + 1) * (PT n b + 10 + 1) + 30

theorem restP_spec (pre : List Bool) (I : Instance) (hV : I.Valid)
    (hn : (pre ++ I.encode).length + 2 < 2 ^ w) (b g i u v : ℕ) (bit : Bool) (hbw : b < w)
    (hi : i < 2 ^ b) (hu : u < 2 ^ b) (s : St NR)
    (h3 : s.reg (rg 3) = pre.length) (hih : s.ih ≤ (pre ++ I.encode).length + 1)
    (h1 : s.reg (rg 1) = b) (h64 : s.reg (rg 64) = g) (h96 : s.reg (rg 96) = i)
    (h97 : s.reg (rg 97) = u) (h98 : s.reg (rg 98) = v) (hP : s.reg rPow = 2 ^ b)
    (hVal : s.reg rVal = B bit) :
    Terminates (pre ++ I.encode) w restP s
      (fun s' => s'.reg (rg 99) =
        if stepNum (slabOp I.gates I.input b g) i bit u = v then 1 else 0)
      (restB (pre ++ I.encode).length b i) := by
  have hw : 1 < 2 ^ w := by omega
  have hh : (Nat.digits 2 i).sum ≤ b := dsum_le b i hi
  have ht : padicValNat 2 (i + 1) ≤ (Nat.digits 2 i).sum := pv_le_dsum i
  have hbw' : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  apply tBound
  · exact
      Terminates.seq (tRI (pH_spec i (by omega) s h96) pH_inS hih) fun s1 ⟨vH, f1, i1⟩ =>
      Terminates.seq (tRI (pT_spec i (by omega) s1 ((f1 _ (by decide)).trans h96)) pT_inS i1)
        fun s2 ⟨vT, f2, i2⟩ =>
      Terminates.seq (tRI (pA_spec b _ u hh hu s2
          ((f2 _ (by decide)).trans ((f1 _ (by decide)).trans h97))
          ((f2 _ (by decide)).trans ((f1 _ (by decide)).trans hP))
          ((f2 _ (by decide)).trans ((f1 _ (by decide)).trans h1))
          ((f2 _ (by decide)).trans vH)) pA_inS i2) fun s3 ⟨⟨vUm, vUq⟩, f3, i3⟩ =>
      tOp (tOp (tOp (Terminates.seq (tRI (tBound (popLoop_spec pre I hV hn b g i u _ _ bit
          ht hh hi _
          (by simp [f3 (rg 3) (by decide), f2 (rg 3) (by decide), f1 (rg 3) (by decide), h3])
          i3
          (by simp [f3 (rg 64) (by decide), f2 (rg 64) (by decide), f1 (rg 64) (by decide),
            h64])
          (by simp [f3 rTc (by decide), vT])
          (by simp [f3 (rg 96) (by decide), f2 (rg 96) (by decide), f1 (rg 96) (by decide),
            h96])
          (by simp [f3 rPow (by decide), f2 rPow (by decide), f1 rPow (by decide), hP])
          (by simp [f3 (rg 1) (by decide), f2 (rg 1) (by decide), f1 (rg 1) (by decide), h1])
          (by simp [vUm]) (by simp [vUq])
          (by simp [f3 rVal (by decide), f2 rVal (by decide), f1 rVal (by decide), hVal]))
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right (ht.trans hh) 1))) popLoop_inS i3)
        fun s4 ⟨⟨vV, vUm', vUq'⟩, f4, i4⟩ =>
        Terminates.mono (pFin_spec hw _ _ _ v s4 vV vUm' vUq'
          ((f4 _ (by decide)).trans (by
            simp [f3 (rg 98) (by decide), f2 (rg 98) (by decide), f1 (rg 98) (by decide),
              h98])))
          (fun s5 h5 => h5) le_rfl)))
  · unfold restB
    omega

theorem restP_inS : pInS (fun q : Reg => q = rg 99 ∨ 160 ≤ q.val) restP := by
  simp [restP, pH, pT, pA, popLoop, popBody, popTail, applyF, pFin, eqOut, walk, walkBody,
    gateRec, rdRec, rdOp, rdConst, rdInput, cp, rdBit, gotoGates, gateLoop, skipGate, skipOp,
    skipConst, skipInput, inHome, inFwd, skipOnes, countOnes, pInS, Op.inS]

theorem restP_noCat : pNoCat restP := by
  simp [restP, pH, pT, pA, popLoop_noCat, pFin, eqOut, pNoCat, opNoCat]

/-! ### The program -/

def pLeaf : Prog NR :=
  .seq (.op (.mov rCur (rg 64))) (.seq (.op (.mov rRem (rg 96))) (.seq (.op (.mov rQ rPow))
    (.seq (.op (.mov rJ (rg 1))) walk)))

theorem pLeaf_inS : pInS SW pLeaf := by
  simp [pLeaf, pInS, Op.inS, walk_inS]
  decide

theorem pLeaf_noCat : pNoCat pLeaf := by
  simp [pLeaf, pNoCat, opNoCat, walk_noCat]

abbrev SPw : Reg → Prop := fun q => q = rPow ∨ q = rc

theorem pPow_inS : pInS SPw pPow := by
  simp [pPow, pInS, Op.inS, SPw]

theorem pPow_noCat : pNoCat pPow := by
  simp [pPow, pNoCat, opNoCat]

theorem eqOut_inS (a b : Reg) : pInS (fun q : Reg => q = rg 99) (eqOut a b) := by
  simp [eqOut, pInS, Op.inS]

theorem eqOut_noCat (a b : Reg) : pNoCat (eqOut a b) := by
  simp [eqOut, pNoCat, opNoCat]

def mainP : Prog NR := .seq pLeaf (.seq pBit restP)

/-- The program of the theorem. -/
def prog : Prog NR := .seq pPow (.ite (.lt (rg 96) rPow) mainP (eqOut (rg 97) (rg 98)))

abbrev SAll : Reg → Prop := fun q => q = rg 99 ∨ 160 ≤ q.val

theorem prog_inS : pInS SAll prog := by
  simp [SAll, prog, mainP, pLeaf, pBit, catRd, catSkip, catHome, catFwd, pPow,
    restP, pH, pT, pA, popLoop, popBody, popTail, applyF, pFin, eqOut, walk, walkBody,
    gateRec, rdRec, rdOp, rdConst, rdInput, cp, rdBit, gotoGates, gateLoop, skipGate, skipOp,
    skipConst, skipInput, inHome, inFwd, skipOnes, countOnes, pInS, Op.inS]

/-! ### Time arithmetic -/

theorem size_le (G b L n : ℕ) (hn : 2 ≤ n) (hG : G ≤ n) :
    (Layout.mk G b L).size ≤ (L + 1) * n ^ 300 * 2 ^ (300 * b) := by
  simp only [Layout.size, Layout.block, Layout.E, Layout.W]
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have h1 : (2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128 = 2 ^ 128 * 2 ^ (256 * b) := by ring
  have h2 : (2 : ℕ) ^ 128 ≤ n ^ 128 := Nat.pow_le_pow_left hn 128
  have h3 : 2 ^ (300 * b) = 2 ^ b * 2 ^ (256 * b) * 2 ^ (43 * b) := by ring
  have h4 : n ^ 300 = n * n ^ 128 * n ^ 170 * n := by ring
  have hA : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hC : 1 ≤ 2 ^ (256 * b) := Nat.one_le_two_pow
  have hD : 1 ≤ 2 ^ (43 * b) := Nat.one_le_two_pow
  have hP : 1 ≤ n ^ 128 := Nat.one_le_pow _ _ (by omega)
  have hQ : 1 ≤ n ^ 170 := Nat.one_le_pow _ _ (by omega)
  rw [h1, h3, h4]
  generalize 2 ^ b = A at *
  generalize 2 ^ (256 * b) = C at *
  generalize 2 ^ (43 * b) = D at *
  generalize n ^ 128 = P at *
  generalize n ^ 170 = Q at *
  generalize (2 : ℕ) ^ 128 = T at *
  have hX : 1 ≤ A * P * C := Nat.mul_pos (Nat.mul_pos hA hP) hC
  have hQD : 2 ≤ Q * D * n := by
    calc 2 ≤ n := hn
      _ = 1 * n := (Nat.one_mul n).symm
      _ ≤ Q * D * n := Nat.mul_le_mul (Nat.mul_pos hQ hD) le_rfl
  calc (L + 1) * G + L * b * G * (T * C)
      ≤ (L + 1) * n + (L + 1) * A * n * (P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hG)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ L) hb) hG)
            (Nat.mul_le_mul h2 le_rfl))
    _ = (L + 1) * n * 1 + (L + 1) * n * (A * P * C) := by ring
    _ ≤ (L + 1) * n * (A * P * C) + (L + 1) * n * (A * P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hX) le_rfl
    _ = (L + 1) * n * (A * P * C) * 2 := by ring
    _ ≤ (L + 1) * n * (A * P * C) * (Q * D * n) := Nat.mul_le_mul le_rfl hQD
    _ = (L + 1) * (n * P * Q * n) * (A * C * D) := by ring

/-- Time bound of the whole program. -/
def TB (n b L Z i : ℕ) : ℕ :=
  3 * (b + 1) + (b + 1) * (gB n + 6 + 1) + bitB n L Z + 5 * n + restB n b i + 40

theorem TB_poly (A Z : ℕ) (hA : 2 ≤ A) : TB A A A Z A ≤ 2 * Z + 1000 * A ^ 3 := by
  have e2 : 2 * A ≤ A ^ 2 := by nlinarith
  have e3 : 2 * A ^ 2 ≤ A ^ 3 := by nlinarith
  have e4 : 4 * A ≤ A ^ 3 := by nlinarith
  have e5 : 8 ≤ A ^ 3 := by nlinarith
  unfold TB restB PT bitB gB
  nlinarith [e2, e3, e4, e5]

theorem TB_mono (n b L Z i A : ℕ) (hn : n ≤ A) (hb : b ≤ A) (hL : L ≤ A) (hi : i ≤ A) :
    TB n b L Z i ≤ TB A A A Z A := by
  unfold TB restB PT bitB gB
  gcongr

theorem final_bound (L b n G Z i T : ℕ) (hn : 2 ≤ n) (hG : G ≤ n)
    (hZ : Z ≤ (Layout.mk G b L).size) (hi : i < 2 ^ b) (hT : T ≤ TB n b L Z i) :
    T ≤ ((L + 1) * n * 2 ^ b) ^ 302 := by
  have hsz := size_le G b L n hn hG
  have hnA : n ≤ (L + 1) * n * 2 ^ b := by
    calc n = 1 * n * 1 := by ring
      _ ≤ (L + 1) * n * 2 ^ b :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos L) le_rfl) Nat.one_le_two_pow
  have hLA : L ≤ (L + 1) * n * 2 ^ b := by
    calc L ≤ (L + 1) * 1 * 1 := by omega
      _ ≤ (L + 1) * n * 2 ^ b :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) Nat.one_le_two_pow
  have hbA : 2 ^ b ≤ (L + 1) * n * 2 ^ b := by
    calc 2 ^ b = 1 * 1 * 2 ^ b := by ring
      _ ≤ (L + 1) * n * 2 ^ b :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos L) (by omega)) le_rfl
  have hb2 : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have h1 : (L + 1) * n ^ 300 * 2 ^ (300 * b) ≤ ((L + 1) * n * 2 ^ b) ^ 300 := by
    rw [mul_pow, mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) le_rfl)
      (le_of_eq (by rw [Nat.mul_comm]))
  have hZ' : Z ≤ ((L + 1) * n * 2 ^ b) ^ 300 := le_trans hZ (le_trans hsz h1)
  have hbA' : b ≤ (L + 1) * n * 2 ^ b := le_trans hb2 hbA
  have hiA : i ≤ (L + 1) * n * 2 ^ b := le_trans hi.le hbA
  have hA2 : 2 ≤ (L + 1) * n * 2 ^ b := le_trans hn hnA
  have hm := TB_mono n b L Z i _ hnA hbA' hLA hiA
  have hp := TB_poly ((L + 1) * n * 2 ^ b) Z hA2
  generalize (L + 1) * n * 2 ^ b = A at *
  have h10 : 1000 ≤ A ^ 10 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA2 10)
  have h3 : 1000 * A ^ 3 ≤ A ^ 300 := by
    calc 1000 * A ^ 3 ≤ A ^ 10 * A ^ 3 := Nat.mul_le_mul_right _ h10
      _ = A ^ 13 := by ring
      _ ≤ A ^ 300 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 3 ≤ A ^ 2 := by nlinarith
  calc T ≤ 2 * Z + 1000 * A ^ 3 := le_trans hT (le_trans hm hp)
    _ ≤ 2 * A ^ 300 + A ^ 300 := by omega
    _ = 3 * A ^ 300 := by ring
    _ ≤ A ^ 2 * A ^ 300 := Nat.mul_le_mul_right _ h4
    _ = A ^ 302 := by ring

theorem bit_eq (G b L sl lam : ℕ) (cat : List Bool) (mode : Bool) (h1 : 1 ≤ sl)
    (h2 : sl ≤ L) :
    vecBit (if mode then ((memOf (Layout.mk G b L) cat).buf sl).1 else 0) lam =
      (mode && (decide (lam < G) && cat.getD ((sl - 1) * G + lam) false)) := by
  cases mode with
  | false => simp [vecBit_zero]
  | true => simp [vecBit_buf G b L sl lam cat h1 h2]

/-! ### Main theorem -/

theorem main (pre : List Bool) (I : Instance) (hV : I.Valid) (b L w : ℕ) (hb : 1 ≤ b)
    (sl g i u v : ℕ) (mode : Bool) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L)
    (hg : g < I.gates.length) (hu : u < 2 ^ b) (s : St NR)
    (hcs : CoreState pre I b L w 2 s) (h4 : s.reg (rg 4) = sl) (h64 : s.reg (rg 64) = g)
    (h67 : s.reg (rg 67) = if mode then 1 else 0) (h96 : s.reg (rg 96) = i)
    (h97 : s.reg (rg 97) = u) (h98 : s.reg (rg 98) = v) :
    Terminates (pre ++ I.encode) w prog s
      (fun s' =>
        s'.reg (rg 99) =
          (if (if i < 2 ^ b then
                stepNum (slabOp I.gates I.input b g) i
                  (vecBit
                    (if mode then
                      ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                    else 0)
                    (slabGate I.gates b g i)) u = v
              else u = v) then 1 else 0) ∧
        (∀ q : Reg, q.val < 160 → q.val ≠ 99 → s'.reg q = s.reg q) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 2 s')
      (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ 302) := by
  obtain ⟨hok, h0, h1, h2, h3, hih, hch, hsz, hwc⟩ := hcs
  have hn : (pre ++ I.encode).length + 2 < 2 ^ w := by
    have h := hok (rg 0)
    rw [h0] at h
    exact h
  have hw : 1 < 2 ^ w := by omega
  have hbw : b < w := by omega
  have hlen := encode_len I
  have hxl : (pre ++ I.encode).length = pre.length + I.encode.length := List.length_append
  have hn2 : 2 ≤ (pre ++ I.encode).length := by omega
  have hGn : I.gates.length ≤ (pre ++ I.encode).length := by omega
  have hZ1 : L * I.gates.length ≤ (Layout.mk I.gates.length b L).size := by
    unfold Layout.size
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ L)) (Nat.le_add_right _ _)
  have core : Terminates (pre ++ I.encode) w prog s
      (fun s' =>
        s'.reg (rg 99) =
          (if (if i < 2 ^ b then
                stepNum (slabOp I.gates I.input b g) i
                  (vecBit
                    (if mode then
                      ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                    else 0)
                    (slabGate I.gates b g i)) u = v
              else u = v) then 1 else 0) ∧
        s'.ch ≤ (Layout.mk I.gates.length b L).size)
      (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ 302) := by
    by_cases hi2 : i < 2 ^ b
    · apply tBound
      · exact
          Terminates.seq (tFr (pPow_spec b hbw s h1) pPow_inS pPow_noCat hih)
            fun s1 ⟨vP, f1, i1⟩ =>
          tIteT (by simp [Cond.eval, f1.1 (rg 96) (by decide), h96, vP, hi2])
            (Terminates.seq (tFr (tOp (tOp (tOp (tOp (walk_spec pre I hV hn g b i _
                (by simp [f1.1 (rg 3) (by decide), h3]) i1
                (by simp [f1.1 (rg 1) (by decide), h1])
                (by simp [vP])
                (by simp [f1.1 (rg 96) (by decide), h96]) hi2
                (by simp [f1.1 (rg 64) (by decide), h64]))))))
                pLeaf_inS pLeaf_noCat i1) fun s2 ⟨vC, f2, i2⟩ =>
            Terminates.seq (tFrC (pBit_spec pre I hn L sl _ _ mode s2
                ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h3)) i2
                ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h4)) hsl1 hsl2
                ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h67)) vC hZ1
                (by rw [f2.2.1, f1.2.1]; exact hsz)
                (by rw [f2.2.2.2, f1.2.2.2]; exact hch)) pBit_inS i2)
              fun s3 ⟨⟨vV, hc3⟩, f3, i3⟩ =>
            Terminates.mono (tFr (restP_spec pre I hV hn b g i u v _ hbw hi2 hu s3
                ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans
                  ((f1.1 _ (by decide)).trans h3))) i3
                ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans
                  ((f1.1 _ (by decide)).trans h1)))
                ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans
                  ((f1.1 _ (by decide)).trans h64)))
                ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans
                  ((f1.1 _ (by decide)).trans h96)))
                ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans
                  ((f1.1 _ (by decide)).trans h97)))
                ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans
                  ((f1.1 _ (by decide)).trans h98)))
                ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans vP))
                vV) restP_inS restP_noCat i3)
              (fun s4 ⟨vR, f4, _⟩ => ⟨by
                have ecat : s2.cat = s.cat := f2.2.1.trans f1.2.1
                rw [vR, ecat]
                simp only [if_pos hi2, bit_eq I.gates.length b L sl _ s.cat mode hsl1 hsl2],
                by rw [f4.2.2.2]; exact hc3⟩) le_rfl)
      · refine final_bound L b _ I.gates.length _ i _ hn2 hGn le_rfl hi2 ?_
        unfold TB
        omega
    · apply tBound
      · exact
          Terminates.seq (tFr (pPow_spec b hbw s h1) pPow_inS pPow_noCat hih)
            fun s1 ⟨vP, f1, i1⟩ =>
          tIteF (by simp [Cond.eval, f1.1 (rg 96) (by decide), h96, vP, hi2])
            (Terminates.mono (tFr (eqOut_spec hw (rg 97) (rg 98) s1)
                (eqOut_inS _ _) (eqOut_noCat _ _) i1)
              (fun s2 ⟨v2, f2, _⟩ => ⟨by
                rw [v2, f1.1 (rg 97) (by decide), f1.1 (rg 98) (by decide), h97, h98]
                simp only [if_neg hi2],
                by rw [f2.2.2.2, f1.2.2.2]; exact hch⟩) le_rfl)
      · refine final_bound L b _ I.gates.length (Layout.mk I.gates.length b L).size 0 _
          hn2 hGn le_rfl (by positivity) ?_
        unfold TB
        omega
  obtain ⟨s', t, he, ⟨hval, hch'⟩, ht⟩ := core
  have hf := frame_of_inS he prog_inS
  have notS : ∀ q : Reg, q.val < 160 → q.val ≠ 99 → ¬ SAll q := by
    rintro q hq1 hq2 (rfl | h)
    · exact hq2 (by decide)
    · omega
  refine ⟨s', t, he, ⟨hval, fun q hq1 hq2 => hf.1 q (notS q hq1 hq2), hf.2.1, hf.2.2, ?_⟩, ht⟩
  unfold CoreState
  exact ⟨he.regOK hok, by rw [hf.1 (rg 0) (by decide), h0], by rw [hf.1 (rg 1) (by decide), h1],
    by rw [hf.1 (rg 2) (by decide), h2], by rw [hf.1 (rg 3) (by decide), h3], ih_le he hih, hch',
    by rw [hf.2.1]; exact hsz, hwc⟩

end CatalyticNC2.SolMatrixBit

theorem solution :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (sl g i u v : ℕ) (mode : Bool), 1 ≤ sl → sl ≤ L → g < I.gates.length →
            i < 2 ^ (b + 1) - 1 → u < 2 ^ b → v < 2 ^ b →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 4) = sl →
              s.reg (CatalyticMatching.Impl.rg 64) = g →
              s.reg (CatalyticMatching.Impl.rg 67) = (if mode then 1 else 0) →
              s.reg (CatalyticMatching.Impl.rg 96) = i →
              s.reg (CatalyticMatching.Impl.rg 97) = u →
              s.reg (CatalyticMatching.Impl.rg 98) = v →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 99) =
                    (if (if i < 2 ^ b then
                          stepNum (slabOp I.gates I.input b g) i
                            (vecBit
                              (if mode then
                                ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                              else 0)
                              (slabGate I.gates b g i)) u = v
                        else u = v) then 1 else 0) ∧
                  (∀ q : CatalyticMatching.Impl.Reg, q.val < 160 → q.val ≠ 99 →
                    s'.reg q = s.reg q) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by
  exact ⟨CatalyticNC2.SolMatrixBit.prog, 2, 302,
    fun pre I hV b L w hb sl g i u v mode hsl1 hsl2 hg _ hu _ s hcs h4 h64 h67 h96 h97 h98 =>
      CatalyticNC2.SolMatrixBit.main pre I hV b L w hb sl g i u v mode hsl1 hsl2 hg hu s hcs
        h4 h64 h67 h96 h97 h98⟩
