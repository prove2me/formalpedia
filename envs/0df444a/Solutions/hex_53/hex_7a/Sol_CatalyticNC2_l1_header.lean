-- Prove2me | solution 1 for CatalyticNC2.l1_header
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:40:17.528052+00:00
-- url     : https://prove2.me/submissions/c739a77d-7af6-4306-b935-692a8eab2f26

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

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolHeader

variable {x : List Bool} {w : ℕ}

/-! ### Syntactic write sets -/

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

/-! ### Cursor layer -/

/-- The input head at position `p` sits on the first symbol of the suffix `rest` of `x`. -/
def Cur (x : List Bool) (p : ℕ) (rest : List Bool) : Prop :=
  ∃ u : List Bool, x = u ++ rest ∧ p = u.length + 1

theorem cur_cast {p : ℕ} {r r' : List Bool} (h : Cur x p r) (e : r = r') : Cur x p r' := e ▸ h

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

/-! ### Macros -/

theorem step_spec {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    Terminates x w (.op .inR) s (fun s' => Cur x s'.ih rest) 1 :=
  Terminates.op' (cur_inR h)

/-- Advance over a run of ones, stopping on the terminating zero. -/
def skipOnes : Prog NR := .loop (.inSym (some true)) (.op .inR)

theorem skipOnes_spec {rest : List Bool} : ∀ (k : ℕ) (s : St NR),
    Cur x s.ih (List.replicate k true ++ false :: rest) →
    Terminates x w skipOnes s (fun s' => Cur x s'.ih (false :: rest)) (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s h
    have h' : Cur x s.ih (false :: rest) := by simpa using h
    exact ⟨s, 1, .loopF (cur_eval h'), h', by omega⟩
  | succ k ih =>
    intro s h
    have h' : Cur x s.ih (true :: (List.replicate k true ++ false :: rest)) := by
      simpa [List.replicate_succ] using h
    obtain ⟨s2, t2, he2, h2, ht2⟩ := ih _ (cur_inR (w := w) h')
    exact ⟨s2, 1 + t2 + 1, .loopT (cur_eval h') (.op _ _) he2, h2, by omega⟩

/-- Count a run of ones into `r`, stopping on the terminating zero. -/
def countOnes (r : Reg) : Prog NR :=
  .loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR))

theorem countOnes_spec (r : Reg) {rest : List Bool} : ∀ (k : ℕ) (s : St NR),
    Cur x s.ih (List.replicate k true ++ false :: rest) → s.reg r + k < 2 ^ w →
    Terminates x w (countOnes r) s
      (fun s' => Cur x s'.ih (false :: rest) ∧ s'.reg r = s.reg r + k) (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s h _
    have h' : Cur x s.ih (false :: rest) := by simpa using h
    exact ⟨s, 1, .loopF (cur_eval h'), ⟨h', rfl⟩, by omega⟩
  | succ k ih =>
    intro s h hv
    have h' : Cur x s.ih (true :: (List.replicate k true ++ false :: rest)) := by
      simpa [List.replicate_succ] using h
    have hmod : (s.reg r + 1) % 2 ^ w = s.reg r + 1 := Nat.mod_eq_of_lt (by omega)
    have hr : (Op.sem x w .inR (Op.sem x w (.inc r) s)).reg r = s.reg r + 1 := by
      show (setReg s r ((s.reg r + 1) % 2 ^ w)).reg r = s.reg r + 1
      rw [setReg_reg_self, hmod]
    have hc1 : Cur x (Op.sem x w .inR (Op.sem x w (.inc r) s)).ih
        (List.replicate k true ++ false :: rest) :=
      cur_inR (s := Op.sem x w (.inc r) s) h'
    obtain ⟨s2, t2, he2, ⟨h2, h2r⟩, ht2⟩ := ih _ hc1 (by rw [hr]; omega)
    exact ⟨s2, (1 + 1) + t2 + 1, .loopT (cur_eval h') (.seq (.op _ _) (.op _ _)) he2,
      ⟨h2, by rw [h2r, hr]; omega⟩, by omega⟩

/-- Advance the head by the value of register `r` (which is cleared). -/
theorem skipK_spec (r : Reg) {l rest : List Bool} (s : St NR) (hr : s.reg r = l.length)
    (h : Cur x s.ih (l ++ rest)) :
    Terminates x w (inFwd r) s (fun s' => Cur x s'.ih rest) (3 * l.length + 1) :=
  ⟨_, _, exec_inFwd r l.length s hr (cur_bound h), cur_skip h, le_rfl⟩

/-! ### Skipping one gate record -/

def skipOp : Prog NR :=
  .seq (.op .inR) (.seq (.op .inR) (.seq (.op .inR) (.seq (.op .inR) (.seq (.op .inR)
    (.seq skipOnes (.seq (.op .inR) (.seq skipOnes (.op .inR))))))))

def skipConst : Prog NR := .seq (.op .inR) (.op .inR)

def skipInput : Prog NR := .seq (.op .inR) (.seq skipOnes (.op .inR))

def skipGate : Prog NR :=
  .ite (.inSym (some true)) skipOp
    (.seq (.op .inR) (.ite (.inSym (some true)) skipConst skipInput))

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
  Terminates.seq (skipOnes_spec l _ h5) fun _ h6 =>
  Terminates.seq (step_spec h6) fun _ h7 =>
  Terminates.seq (skipOnes_spec r _ h7) fun _ h8 => step_spec h8

theorem skipConst_spec {s : St NR} {a b : Bool} {rest : List Bool}
    (h : Cur x s.ih (a :: b :: rest)) :
    Terminates x w skipConst s (fun s' => Cur x s'.ih rest) (1 + 1) :=
  Terminates.seq (step_spec h) fun _ h1 => step_spec h1

theorem skipInput_spec {s : St NR} {a : Bool} {i : ℕ} {rest : List Bool}
    (h : Cur x s.ih (a :: (List.replicate i true ++ false :: rest))) :
    Terminates x w skipInput s (fun s' => Cur x s'.ih rest) (1 + ((2 * i + 1) + 1)) :=
  Terminates.seq (step_spec h) fun _ h1 =>
  Terminates.seq (skipOnes_spec i _ h1) fun _ h2 => step_spec h2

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

/-! ### The gate loop -/

def gateLoop (c : Reg) : Prog NR :=
  .loop (.neg (.zero c)) (.seq skipGate (.op (.dec c)))

theorem gateLoop_spec (c : Reg) {rest : List Bool} : ∀ (gs : List Gate) (s : St NR),
    s.reg c = gs.length → Cur x s.ih (gs.flatMap Gate.encode ++ rest) →
    Terminates x w (gateLoop c) s (fun s' => Cur x s'.ih rest)
      (3 * (gs.flatMap Gate.encode).length + 1) := by
  intro gs
  induction gs with
  | nil =>
    intro s hs h
    exact ⟨s, 1, .loopF (by simp [Cond.eval, hs]), by simpa using h, by omega⟩
  | cons g gs ih =>
    intro s hs h
    have h' : Cur x s.ih (g.encode ++ (gs.flatMap Gate.encode ++ rest)) := by
      simpa [List.flatMap_cons, List.append_assoc] using h
    obtain ⟨s1, t1, he1, h1, ht1⟩ := skipGate_spec (w := w) g s h'
    have hf := frame_of_inS he1 skipGate_inS
    have hr1 : s1.reg c = gs.length + 1 := by
      rw [hf.1 c (fun hh => hh), hs, List.length_cons]
    have hr2 : (Op.sem x w (.dec c) s1).reg c = gs.length := by
      show (setReg s1 c (s1.reg c - 1)).reg c = gs.length
      rw [setReg_reg_self, hr1]; omega
    obtain ⟨s3, t3, he3, h3, ht3⟩ := ih (Op.sem x w (.dec c) s1) hr2 h1
    have hg := gate_len g
    refine ⟨s3, (t1 + 1) + t3 + 1, .loopT (by simp [Cond.eval, hs]) (.seq he1 (.op _ _)) he3,
      h3, ?_⟩
    rw [List.flatMap_cons, List.length_append]
    omega

/-! ### The three parts of the program -/

theorem rg64 : 64 ≤ (rg 64).val := by decide
theorem rg65 : 64 ≤ (rg 65).val := by decide

/-- Move the head onto the first symbol of the encoding. -/
def progA : Prog NR :=
  .seq inHome (.seq (.op (.mov (rg 64) (rg 3))) (.seq (inFwd (rg 64)) (.op .inR)))

theorem partA_spec (pre enc : List Bool) (s : St NR) (h3 : s.reg (rg 3) = pre.length) :
    Terminates (pre ++ enc) w progA s (fun s' => Cur (pre ++ enc) s'.ih enc)
      ((2 * s.ih + 1) + (1 + ((3 * pre.length + 1) + 1))) := by
  have e1 := exec_inHome (x := pre ++ enc) (w := w) s.ih s rfl
  have hs2 : (Op.sem (pre ++ enc) w (.mov (rg 64) (rg 3)) { s with ih := 0 }).reg (rg 64)
      = pre.length := by
    show (setReg { s with ih := 0 } (rg 64) (s.reg (rg 3))).reg (rg 64) = pre.length
    rw [setReg_reg_self, h3]
  have hb : (Op.sem (pre ++ enc) w (.mov (rg 64) (rg 3)) { s with ih := 0 }).ih + pre.length
      ≤ (pre ++ enc).length + 1 := by
    show 0 + pre.length ≤ (pre ++ enc).length + 1
    rw [List.length_append]; omega
  have e3 := exec_inFwd (x := pre ++ enc) (w := w) (rg 64) pre.length _ hs2 hb
  refine ⟨_, _, .seq e1 (.seq (.op _ _) (.seq e3 (.op _ _))), ⟨pre, rfl, ?_⟩, le_rfl⟩
  show (if 0 + pre.length ≤ (pre ++ enc).length then 0 + pre.length + 1 else 0 + pre.length)
    = pre.length + 1
  rw [if_pos (by rw [List.length_append]; omega)]; omega

/-- Skip the depth bound and count the number of gates into register 7. -/
def progB : Prog NR :=
  .seq skipOnes (.seq (.op .inR) (.seq (.op (.clr (rg 7))) (.seq (countOnes (rg 7)) (.op .inR))))

theorem partB_spec (D G : ℕ) (rest : List Bool) (s : St NR)
    (h : Cur x s.ih (List.replicate D true ++ false :: (List.replicate G true ++ false :: rest)))
    (hG : G < 2 ^ w) :
    Terminates x w progB s (fun s' => Cur x s'.ih rest ∧ s'.reg (rg 7) = G)
      ((2 * D + 1) + (1 + (1 + ((3 * G + 1) + 1)))) := by
  obtain ⟨s1, t1, he1, h1, ht1⟩ := skipOnes_spec (w := w) D s h
  have h2 : Cur x (Op.sem x w (.clr (rg 7)) (Op.sem x w .inR s1)).ih
      (List.replicate G true ++ false :: rest) := cur_inR (w := w) h1
  have hr : (Op.sem x w (.clr (rg 7)) (Op.sem x w .inR s1)).reg (rg 7) = 0 :=
    setReg_reg_self _ _ _
  obtain ⟨s4, t4, he4, ⟨h4, h4r⟩, ht4⟩ :=
    countOnes_spec (w := w) (rg 7) G _ h2 (by rw [hr]; omega)
  refine ⟨_, _, .seq he1 (.seq (.op _ _) (.seq (.op _ _) (.seq he4 (.op _ _)))),
    ⟨cur_inR h4, ?_⟩, by omega⟩
  show s4.reg (rg 7) = G
  rw [h4r, hr]; omega

/-- Skip the gate records, the input length and the input bits; count the output index
into register 8. -/
def progC : Prog NR :=
  .seq (.op (.mov (rg 64) (rg 7))) (.seq (gateLoop (rg 64)) (.seq (.op (.clr (rg 65)))
    (.seq (countOnes (rg 65)) (.seq (.op .inR) (.seq (inFwd (rg 65)) (.seq (.op (.clr (rg 8)))
      (countOnes (rg 8))))))))

theorem progC_inS : pInS (fun q => q = rg 8 ∨ 64 ≤ q.val) progC := by
  simp [progC, gateLoop, skipGate, skipOp, skipConst, skipInput, skipOnes, countOnes, inFwd,
    pInS, Op.inS, rg64, rg65]

theorem partC_spec (gs : List Gate) (inp : List Bool) (o : ℕ) (s : St NR)
    (h7 : s.reg (rg 7) = gs.length)
    (h : Cur x s.ih (gs.flatMap Gate.encode ++ (List.replicate inp.length true ++ false ::
      (inp ++ (List.replicate o true ++ false :: [])))))
    (hm : inp.length < 2 ^ w) (ho : o < 2 ^ w) :
    Terminates x w progC s (fun s' => s'.reg (rg 8) = o ∧ s'.reg (rg 7) = gs.length)
      (1 + ((3 * (gs.flatMap Gate.encode).length + 1) + (1 + ((3 * inp.length + 1) +
        (1 + ((3 * inp.length + 1) + (1 + (3 * o + 1)))))))) := by
  have hr0 : (Op.sem x w (.mov (rg 64) (rg 7)) s).reg (rg 64) = gs.length := by
    show (setReg s (rg 64) (s.reg (rg 7))).reg (rg 64) = gs.length
    rw [setReg_reg_self, h7]
  obtain ⟨s2, t2, he2, h2, ht2⟩ := gateLoop_spec (w := w) (rg 64) gs _ hr0 h
  have hr3 : (Op.sem x w (.clr (rg 65)) s2).reg (rg 65) = 0 := setReg_reg_self _ _ _
  obtain ⟨s4, t4, he4, ⟨h4, h4r⟩, ht4⟩ :=
    countOnes_spec (w := w) (rg 65) inp.length (Op.sem x w (.clr (rg 65)) s2) h2
      (by rw [hr3]; omega)
  have h5 : Cur x (Op.sem x w .inR s4).ih (inp ++ (List.replicate o true ++ false :: [])) :=
    cur_inR h4
  have hr5 : (Op.sem x w .inR s4).reg (rg 65) = inp.length := by
    show s4.reg (rg 65) = _
    rw [h4r, hr3]; omega
  obtain ⟨s6, t6, he6, h6, ht6⟩ := skipK_spec (w := w) (rg 65) _ hr5 h5
  have hr7 : (Op.sem x w (.clr (rg 8)) s6).reg (rg 8) = 0 := setReg_reg_self _ _ _
  obtain ⟨s8, t8, he8, ⟨-, h8r⟩, ht8⟩ :=
    countOnes_spec (w := w) (rg 8) o (Op.sem x w (.clr (rg 8)) s6) h6 (by rw [hr7]; omega)
  have he : Exec x w progC s s8 (1 + (t2 + (1 + (t4 + (1 + (t6 + (1 + t8))))))) :=
    .seq (.op _ _) (.seq he2 (.seq (.op _ _) (.seq he4 (.seq (.op _ _) (.seq he6
      (.seq (.op _ _) he8))))))
  have hf := frame_of_inS he progC_inS
  have hn7 : ¬ (rg 7 = rg 8 ∨ 64 ≤ (rg 7).val) := by decide
  refine ⟨s8, _, he, ⟨by rw [h8r, hr7]; omega, by rw [hf.1 (rg 7) hn7, h7]⟩, by omega⟩

/-! ### Assembly -/

def prog : Prog NR := .seq progA (.seq progB progC)

theorem prog_inS : pInS (fun q => q = rg 7 ∨ q = rg 8 ∨ 64 ≤ q.val) prog := by
  simp [prog, progA, progB, progC, inHome, gateLoop, skipGate, skipOp, skipConst, skipInput,
    skipOnes, countOnes, inFwd, pInS, Op.inS, rg64, rg65]

theorem prog_noCat : pNoCat prog := by
  simp [prog, progA, progB, progC, inHome, gateLoop, skipGate, skipOp, skipConst, skipInput,
    skipOnes, countOnes, inFwd, pNoCat, opNoCat]

theorem notS (q : Reg) (hq : q.val < 64) (h7 : q.val ≠ 7) (h8 : q.val ≠ 8) :
    ¬ (q = rg 7 ∨ q = rg 8 ∨ 64 ≤ q.val) := by
  rintro (rfl | rfl | h)
  · exact h7 (rg_val (by norm_num))
  · exact h8 (rg_val (by norm_num))
  · omega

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

theorem width_fact (n w : ℕ) (h : logBudget n ≤ w) : n + 2 < 2 ^ w := by
  have h1 : n + 2 < 2 ^ logBudget n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ logBudget n ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h
  omega

theorem time_bound (n p D G K m o ih tA tB tC : ℕ)
    (hn : n = p + (D + G + K + 2 * m + o + 4)) (hG : 1 ≤ G) (hih : ih ≤ n + 1)
    (hA : tA ≤ (2 * ih + 1) + (1 + ((3 * p + 1) + 1)))
    (hB : tB ≤ (2 * D + 1) + (1 + (1 + ((3 * G + 1) + 1))))
    (hC : tC ≤ 1 + ((3 * K + 1) + (1 + ((3 * m + 1) + (1 + ((3 * m + 1) + (1 + (3 * o + 1))))))))
    : tA + (tB + tC) ≤ n ^ 3 := by
  have h5 : 5 ≤ n := by omega
  have hlin : tA + (tB + tC) ≤ 5 * 5 * n := by omega
  have h25 : 5 * 5 * n ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul h5 h5) le_rfl
  have hcube : n ^ 3 = n * n * n := by ring
  rw [hcube]
  exact le_trans hlin h25

theorem main (pre : List Bool) (I : Instance) (hV : I.Valid) (b L w : ℕ) (s : St NR)
    (hs : CoreState pre I b L w 1 s) :
    Terminates (pre ++ I.encode) w prog s
      (fun s' =>
        s'.reg (rg 7) = I.gates.length ∧
        s'.reg (rg 8) = I.output ∧
        (∀ q : Reg, q.val < 64 → q.val ≠ 7 → q.val ≠ 8 → s'.reg q = s.reg q) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 1 s')
      ((pre ++ I.encode).length ^ 3) := by
  obtain ⟨hok, h0, h1, h2, h3, hih, hch, hlay, hw⟩ := hs
  have hlen := encode_len I
  have hn : (pre ++ I.encode).length = pre.length + (I.depthBound + I.gates.length +
      (I.gates.flatMap Gate.encode).length + 2 * I.input.length + I.output + 4) := by
    rw [List.length_append, hlen]
  have hW : (pre ++ I.encode).length + 2 < 2 ^ w := width_fact _ _ (by omega)
  have hG1 : 1 ≤ I.gates.length := by have := hV.1; omega
  have hGw : I.gates.length < 2 ^ w := by omega
  have hmw : I.input.length < 2 ^ w := by omega
  have how : I.output < 2 ^ w := by omega
  obtain ⟨sA, tA, heA, hA, htA⟩ := partA_spec (w := w) pre I.encode s h3
  obtain ⟨sB, tB, heB, ⟨hB, hB7⟩, htB⟩ :=
    partB_spec (w := w) I.depthBound I.gates.length _ sA (cur_cast hA (encode_shape I)) hGw
  obtain ⟨sC, tC, heC, ⟨hC8, hC7⟩, htC⟩ :=
    partC_spec (w := w) I.gates I.input I.output sB hB7 hB hmw how
  have he : Exec (pre ++ I.encode) w prog s sC (tA + (tB + tC)) := .seq heA (.seq heB heC)
  have hf := frame_of_inS he prog_inS
  have hheads := he.heads hih (hch.trans hlay)
  have hch' := ch_of_noCat he prog_noCat
  have htime := time_bound _ _ _ _ _ _ _ _ tA tB tC hn hG1 hih htA htB htC
  refine ⟨sC, _, he, ⟨hC7, hC8, fun q hq h7 h8 => hf.1 q (notS q hq h7 h8), hf.2.1, hf.2.2, ?_⟩,
    htime⟩
  unfold CoreState
  refine ⟨he.regOK hok, ?_, ?_, ?_, ?_, hheads.1, ?_, ?_, hw⟩
  · rw [hf.1 (rg 0) (notS _ (by decide) (by decide) (by decide)), h0]
  · rw [hf.1 (rg 1) (notS _ (by decide) (by decide) (by decide)), h1]
  · rw [hf.1 (rg 2) (notS _ (by decide) (by decide) (by decide)), h2]
  · rw [hf.1 (rg 3) (notS _ (by decide) (by decide) (by decide)), h3]
  · rw [hch']; exact hch
  · rw [hf.2.1]; exact hlay

end CatalyticNC2.SolHeader

theorem solution :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ) (s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR),
          CoreState pre I b L w c s →
          CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
            (fun s' =>
              s'.reg (CatalyticMatching.Impl.rg 7) = I.gates.length ∧
              s'.reg (CatalyticMatching.Impl.rg 8) = I.output ∧
              (∀ q : CatalyticMatching.Impl.Reg, q.val < 64 → q.val ≠ 7 → q.val ≠ 8 →
                s'.reg q = s.reg q) ∧
              s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
            ((pre ++ I.encode).length ^ k) :=
  ⟨CatalyticNC2.SolHeader.prog, 1, 3, fun pre I hV b L w s hs =>
    CatalyticNC2.SolHeader.main pre I hV b L w s hs⟩
