-- Prove2me | solution 1 for RecoveryStorage3SUM.FN.fn_prep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:00:06.205279+00:00
-- url     : https://prove2.me/submissions/43ef0147-20e8-4caf-a96a-d46baf6e7287

import Mathlib
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine
import Definitions.hex_07.hex_36.Def_RecoveryStorage3SUM_FNLayout
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Theorems.hex_0a.hex_1d.Thm_RecoveryStorage3SUM_FN_fn_param_bounds


set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

structure Env where
  N : ℕ
  f : ℕ → ℕ
  ω : Coins

noncomputable abbrev Env.run (E : Env) {w : ℕ} (P : List OInstr) (t pc c : ℕ)
    (m : ℤ → BitVec w) : Option (ℤ → BitVec w) := oexec E.N E.f P E.ω t pc c m

def upd {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) : ℤ → BitVec w :=
  fun x => if x = a then v else m x

theorem upd_eq {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) (x : ℤ) :
    upd m a v x = if x = a then v else m x := rfl

@[simp] theorem upd_same {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) : upd m a v a = v := by
  simp [upd_eq]

theorem upd_ne {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) (x : ℤ) (h : x ≠ a) :
    upd m a v x = m x := by simp [upd_eq, h]

theorem upd_upd {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v v' : BitVec w) :
    upd (upd m a v) a v' = upd m a v' := by
  funext x; simp only [upd_eq]; split_ifs <;> rfl

def oval (E : Env) {w : ℕ} (v : BitVec w) : BitVec w :=
  BitVec.ofNat w (if 0 ≤ v.toInt ∧ v.toInt < E.N then E.f v.toInt.toNat else 0)

noncomputable def cval (E : Env) {w : ℕ} (c : ℕ) (v : BitVec w) : BitVec w :=
  BitVec.ofNat w (draw (E.ω c) v.toNat)

inductive Op where
  | one (i : ℤ)
  | add (i j k : ℤ)
  | sub (i j k : ℤ)
  | mul (i j k : ℤ)
  | udiv (i j k : ℤ)
  | umod (i j k : ℤ)
  | load (i j : ℤ)
  | store (i j : ℤ)
  | coin (i j : ℤ)
  | orc (i j : ℤ)

def Op.toO : Op → OInstr
  | .one i => .base (.one i)
  | .add i j k => .base (.add i j k)
  | .sub i j k => .base (.sub i j k)
  | .mul i j k => .base (.mul i j k)
  | .udiv i j k => .base (.udiv i j k)
  | .umod i j k => .base (.umod i j k)
  | .load i j => .base (.load i j)
  | .store i j => .base (.store i j)
  | .coin i j => .base (.coin i j)
  | .orc i j => .eval i j

def Op.dc : Op → ℕ
  | .coin _ _ => 1
  | _ => 0

noncomputable def Op.run (E : Env) {w : ℕ} (o : Op) (c : ℕ) (m : ℤ → BitVec w) : ℤ → BitVec w :=
  match o with
  | .one a => upd m a 1
  | .add a b d => upd m a (m b + m d)
  | .sub a b d => upd m a (m b - m d)
  | .mul a b d => upd m a (m b * m d)
  | .udiv a b d => upd m a (m b / m d)
  | .umod a b d => upd m a (m b % m d)
  | .load a b => upd m a (m (m b).toInt)
  | .store a b => upd m (m a).toInt (m b)
  | .coin a b => upd m a (cval E c (m b))
  | .orc a b => upd m a (oval E (m b))

theorem oexec_op (E : Env) {w : ℕ} (P : List OInstr) (o : Op) (t pc c : ℕ) (m : ℤ → BitVec w)
    (h : P.getD pc (.base .halt) = o.toO) :
    E.run P (t + 1) pc c m = E.run P t (pc + 1) (c + o.dc) (o.run E c m) := by
  cases o <;> simp only [Env.run, oexec, h, Op.toO, Op.run, Op.dc, oval, cval] <;> rfl

theorem oexec_bltz (E : Env) {w : ℕ} (P : List OInstr) (i : ℤ) (l t pc c : ℕ)
    (m : ℤ → BitVec w) (h : P.getD pc (.base .halt) = .base (.bltz i l)) :
    E.run P (t + 1) pc c m = E.run P t (if (m i).toInt < 0 then l else pc + 1) c m := by
  simp only [Env.run, oexec, h]

theorem oexec_halt (E : Env) {w : ℕ} (P : List OInstr) (t pc c : ℕ)
    (m : ℤ → BitVec w) (h : P.getD pc (.base .halt) = .base .halt) :
    E.run P (t + 1) pc c m = some m := by
  simp only [Env.run, oexec, h]

theorem oexec_past_end (E : Env) {w : ℕ} (P : List OInstr) (t pc c : ℕ)
    (m : ℤ → BitVec w) (h : P.length ≤ pc) :
    E.run P (t + 1) pc c m = some m :=
  oexec_halt E P t pc c m (List.getD_eq_default _ _ h)

theorem oexec_mono (E : Env) {w : ℕ} (P : List OInstr) :
    ∀ (t pc c : ℕ) (m out : ℤ → BitVec w), E.run P t pc c m = some out →
      ∀ t', t ≤ t' → E.run P t' pc c m = some out := by
  intro t
  induction t with
  | zero => intro pc c m out h; simp [Env.run, oexec] at h
  | succ t ih =>
    intro pc c m out h t' ht'
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    simp only [Env.run, oexec] at h ⊢
    rcases hP : P.getD pc (.base .halt) with I | ⟨i, j⟩
    · cases I <;> simp only [hP] at h ⊢ <;> first
        | exact h
        | exact ih _ _ _ _ h _ (by omega)
    · simp only [hP] at h ⊢; exact ih _ _ _ _ h _ (by omega)

def Reach (E : Env) {w : ℕ} (P : List OInstr) (pc c : ℕ) (m : ℤ → BitVec w) (pc' c' : ℕ)
    (m' : ℤ → BitVec w) (k : ℕ) : Prop :=
  ∀ fuel, E.run P (k + fuel) pc c m = E.run P fuel pc' c' m'

theorem Reach.refl (E : Env) {w : ℕ} (P : List OInstr) (pc c : ℕ) (m : ℤ → BitVec w) :
    Reach E P pc c m pc c m 0 := fun fuel => by rw [Nat.zero_add]

theorem Reach.trans {E : Env} {w : ℕ} {P : List OInstr} {pc1 c1 pc2 c2 pc3 c3 : ℕ}
    {m1 m2 m3 : ℤ → BitVec w} {k1 k2 : ℕ} (h1 : Reach E P pc1 c1 m1 pc2 c2 m2 k1)
    (h2 : Reach E P pc2 c2 m2 pc3 c3 m3 k2) : Reach E P pc1 c1 m1 pc3 c3 m3 (k1 + k2) :=
  fun fuel => by rw [Nat.add_assoc, h1, h2]

theorem Reach.congr {E : Env} {w : ℕ} {P : List OInstr} {pc c pc' c' pc'' c'' : ℕ}
    {m m' : ℤ → BitVec w} {k k' : ℕ} (h : Reach E P pc c m pc' c' m' k) (e1 : pc' = pc'')
    (e2 : c' = c'') (e3 : k = k') : Reach E P pc c m pc'' c'' m' k' := e1 ▸ e2 ▸ e3 ▸ h

theorem Reach.op {E : Env} {w : ℕ} {P : List OInstr} {o : Op} {pc c : ℕ} (m : ℤ → BitVec w)
    (h : P.getD pc (.base .halt) = o.toO) :
    Reach E P pc c m (pc + 1) (c + o.dc) (o.run E c m) 1 := fun fuel => by
  rw [Nat.add_comm 1 fuel]; exact oexec_op E P o fuel pc c m h

theorem Reach.bltzT {E : Env} {w : ℕ} {P : List OInstr} {i : ℤ} {l pc c : ℕ}
    {m : ℤ → BitVec w} (h : P.getD pc (.base .halt) = .base (.bltz i l)) (hc : (m i).toInt < 0) :
    Reach E P pc c m l c m 1 := fun fuel => by
  rw [Nat.add_comm 1 fuel, oexec_bltz E P i l fuel pc c m h, if_pos hc]

theorem Reach.bltzF {E : Env} {w : ℕ} {P : List OInstr} {i : ℤ} {l pc c : ℕ}
    {m : ℤ → BitVec w} (h : P.getD pc (.base .halt) = .base (.bltz i l)) (hc : ¬ (m i).toInt < 0) :
    Reach E P pc c m (pc + 1) c m 1 := fun fuel => by
  rw [Nat.add_comm 1 fuel, oexec_bltz E P i l fuel pc c m h, if_neg hc]

theorem Reach.halts {E : Env} {w : ℕ} {P : List OInstr} {pc c pc' c' : ℕ}
    {m m' : ℤ → BitVec w} {k : ℕ} (h : Reach E P pc c m pc' c' m' k)
    (hh : P.getD pc' (.base .halt) = .base .halt) :
    ∀ T, k + 1 ≤ T → E.run P T pc c m = some m' := by
  intro T hT
  obtain ⟨j, rfl⟩ : ∃ j, T = k + (j + 1) := ⟨T - k - 1, by omega⟩
  rw [h]; exact oexec_halt E P j pc' c' m' hh

def Contains (P : List OInstr) (base : ℕ) (code : List OInstr) : Prop :=
  ∀ i < code.length, P[base + i]? = code[i]?

theorem Contains.left {P : List OInstr} {base : ℕ} {a b : List OInstr}
    (h : Contains P base (a ++ b)) : Contains P base a := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem Contains.right {P : List OInstr} {base : ℕ} {a b : List OInstr}
    (h : Contains P base (a ++ b)) : Contains P (base + a.length) b := by
  intro i hi
  have := h (a.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem Contains.congr {P : List OInstr} {b b' : ℕ} {c : List OInstr}
    (h : Contains P b c) (e : b = b') : Contains P b' c := e ▸ h

theorem Contains.getD {P : List OInstr} {base : ℕ} {a : List OInstr}
    (h : Contains P base a) (i : ℕ) (hi : i < a.length) :
    P.getD (base + i) (.base .halt) = a[i] := by
  rw [List.getD_eq_getElem?_getD, h i hi]; simp [hi]

theorem Contains.self (code rest : List OInstr) : Contains (code ++ rest) 0 code := by
  intro i hi; rw [Nat.zero_add, List.getElem?_append_left hi]

structure Cfg where
  j1 : ℤ
  j2 : ℤ
  hne : j1 ≠ j2

noncomputable def setJ (E : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) : ℤ → BitVec w :=
  (Op.sub cfg.j2 cfg.j2 cfg.j1).run E 0 ((Op.sub cfg.j2 cfg.j1 cfg.j1).run E 0
    ((Op.one cfg.j1).run E 0 m))

theorem setJ_env (E E' : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) : setJ E cfg m = setJ E' cfg m :=
  rfl

theorem setJ_ne (E : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) (x : ℤ) (h1 : x ≠ cfg.j1)
    (h2 : x ≠ cfg.j2) : setJ E cfg m x = m x := by
  simp [setJ, Op.run, upd_eq, h1, h2]

inductive Stmt where
  | skip
  | op (o : Op)
  | seq (a b : Stmt)
  | ite (c : ℤ) (a b : Stmt)
  | loop (c : ℤ) (body : Stmt)

def jumpCode (cfg : Cfg) (target : ℕ) : List OInstr :=
  [.base (.one cfg.j1), .base (.sub cfg.j2 cfg.j1 cfg.j1), .base (.sub cfg.j2 cfg.j2 cfg.j1),
   .base (.bltz cfg.j2 target)]

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + b.size + 4 + a.size
  | .loop _ body => 1 + 4 + body.size + 4

def Stmt.code (cfg : Cfg) : Stmt → ℕ → List OInstr
  | .skip, _ => []
  | .op o, _ => [o.toO]
  | .seq a b, base => a.code cfg base ++ b.code cfg (base + a.size)
  | .ite c a b, base =>
      [.base (.bltz c (base + 1 + b.size + 4))] ++ b.code cfg (base + 1) ++
        jumpCode cfg (base + 1 + b.size + 4 + a.size) ++ a.code cfg (base + 1 + b.size + 4)
  | .loop c body, base =>
      [.base (.bltz c (base + 5))] ++ jumpCode cfg (base + 5 + body.size + 4) ++
        body.code cfg (base + 5) ++ jumpCode cfg base

theorem Stmt.code_length (cfg : Cfg) (s : Stmt) (base : ℕ) :
    (s.code cfg base).length = s.size := by
  induction s generalizing base with
  | skip => rfl
  | op => rfl
  | seq a b iha ihb => simp [Stmt.code, Stmt.size, iha, ihb]
  | ite c a b iha ihb => simp [Stmt.code, Stmt.size, iha, ihb, jumpCode]; omega
  | loop c body ih => simp [Stmt.code, Stmt.size, ih, jumpCode]; omega

inductive Exec (cfg : Cfg) (E : Env) {w : ℕ} :
    Stmt → (ℤ → BitVec w) → ℕ → ℕ → (ℤ → BitVec w) → ℕ → Prop where
  | skip (m c) : Exec cfg E .skip m c 0 m c
  | op (o m c) : Exec cfg E (.op o) m c 1 (o.run E c m) (c + o.dc)
  | seq (a b m c m1 c1 m2 c2 t1 t2) (ha : Exec cfg E a m c t1 m1 c1)
      (hb : Exec cfg E b m1 c1 t2 m2 c2) : Exec cfg E (.seq a b) m c (t1 + t2) m2 c2
  | iteT (x a b m c m' c' t) (hc : (m x).toInt < 0) (ha : Exec cfg E a m c t m' c') :
      Exec cfg E (.ite x a b) m c (t + 1) m' c'
  | iteF (x a b m c m' c' t) (hc : ¬ (m x).toInt < 0) (hb : Exec cfg E b m c t m' c') :
      Exec cfg E (.ite x a b) m c (t + 5) (setJ E cfg m') c'
  | loopF (x body m c) (hc : ¬ (m x).toInt < 0) :
      Exec cfg E (.loop x body) m c 5 (setJ E cfg m) c
  | loopT (x body m c m1 c1 m2 c2 t1 t2) (hc : (m x).toInt < 0)
      (hb : Exec cfg E body m c t1 m1 c1)
      (hrest : Exec cfg E (.loop x body) (setJ E cfg m1) c1 t2 m2 c2) :
      Exec cfg E (.loop x body) m c (t1 + 5 + t2) m2 c2

theorem bv_zero_sub_one_toInt (w : ℕ) (hw : 0 < w) : ((0 : BitVec w) - 1).toInt < 0 := by
  have : (0 : BitVec w) - 1 = BitVec.allOnes w := by
    rw [← BitVec.neg_one_eq_allOnes]; simp
  rw [this, BitVec.toInt_allOnes, if_pos hw]; norm_num

theorem jump_reach (E : Env) (cfg : Cfg) (P : List OInstr) {w : ℕ} (hw : 0 < w)
    (base target c : ℕ) (h : Contains P base (jumpCode cfg target)) (m : ℤ → BitVec w) :
    Reach E P base c m target c (setJ E cfg m) 4 := by
  have e0 := h.getD 0 (by simp [jumpCode])
  have e1 := h.getD 1 (by simp [jumpCode])
  have e2 := h.getD 2 (by simp [jumpCode])
  have e3 := h.getD 3 (by simp [jumpCode])
  simp only [jumpCode, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at e0 e1 e2 e3
  have r0 := Reach.op (E := E) (o := .one cfg.j1) (c := c) m e0
  have r1 := Reach.op (E := E) (o := .sub cfg.j2 cfg.j1 cfg.j1) (c := c + 0)
    ((Op.one cfg.j1).run E c m) e1
  have r2 := Reach.op (E := E) (o := .sub cfg.j2 cfg.j2 cfg.j1) (c := c + 0 + 0)
    ((Op.sub cfg.j2 cfg.j1 cfg.j1).run E (c + 0) ((Op.one cfg.j1).run E c m)) e2
  have hneg : ((setJ E cfg m) cfg.j2).toInt < 0 := by
    have h1 := cfg.hne
    simp only [setJ, Op.run, upd_eq, if_neg h1, if_neg (Ne.symm h1), if_true, sub_self]
    exact bv_zero_sub_one_toInt w hw
  have r3 := Reach.bltzT (E := E) (c := c) (m := setJ E cfg m) e3 hneg
  have := ((r0.trans r1).trans r2)
  simp only [Op.dc, Nat.add_zero] at this
  have := this.trans (Reach.congr r3 rfl rfl rfl)
  refine Reach.congr ?_ rfl rfl rfl
  convert this using 2

theorem Stmt.reach (cfg : Cfg) {E : Env} {w : ℕ} (hw : 0 < w)
    {s : Stmt} {m m' : ℤ → BitVec w} {c c' t : ℕ}
    (hex : Exec cfg E s m c t m' c') :
    ∀ (P : List OInstr) (base : ℕ), Contains P base (s.code cfg base) →
      Reach E P base c m (base + s.size) c' m' t := by
  induction hex with
  | skip m c => intro P base _; simpa [Stmt.size] using Reach.refl E P base c m
  | op o m c =>
    intro P base hP
    have e := hP.getD 0 (by simp [Stmt.code])
    simp only [Stmt.code, List.getElem_cons_zero, Nat.add_zero] at e
    simpa [Stmt.size] using Reach.op (E := E) (c := c) m e
  | seq a b m c m1 c1 m2 c2 t1 t2 ha hb iha ihb =>
    intro P base hP
    simp only [Stmt.code] at hP
    have h1 := iha P base hP.left
    have h2 := ihb P (base + a.size) (by
      have := hP.right; rwa [Stmt.code_length] at this)
    have := h1.trans h2
    simpa [Stmt.size, Nat.add_assoc] using this
  | iteT x a b m c m' c' t hc ha iha =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzT (E := E) (c := c) e hc
    have hA := hP.right.congr (b' := base + 1 + b.size + 4)
      (by simp [Stmt.code_length, jumpCode]; omega)
    have h2 := iha P (base + 1 + b.size + 4) hA
    refine Reach.congr (h1.trans h2) ?_ rfl ?_
    · simp [Stmt.size]; omega
    · omega
  | iteF x a b m c m' c' t hc hb ihb =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzF (E := E) (c := c) e hc
    have hB := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h2 := ihb P (base + 1) hB
    have hJ := hP.left.right.congr (b' := base + 1 + b.size) (by simp [Stmt.code_length]; omega)
    have h3 := jump_reach E cfg P hw _ _ c' hJ m'
    refine Reach.congr ((h1.trans h2).trans h3) ?_ rfl ?_
    · simp [Stmt.size]; omega
    · omega
  | loopF x body m c hc =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzF (E := E) (c := c) e hc
    have hJ := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h3 := jump_reach E cfg P hw _ _ c hJ m
    refine Reach.congr (h1.trans h3) ?_ rfl ?_
    · simp [Stmt.size]; omega
    · omega
  | loopT x body m c m1 c1 m2 c2 t1 t2 hc hb hrest ihb ihrest =>
    intro P base hP
    have hP0 := hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzT (E := E) (c := c) e hc
    have hBd := hP.left.right.congr (b' := base + 5) (by simp [jumpCode])
    have h2 := ihb P (base + 5) hBd
    have hJ := hP.right.congr (b' := base + 5 + body.size)
      (by simp [jumpCode, Stmt.code_length]; omega)
    have h3 := jump_reach E cfg P hw _ base c1 hJ m1
    have h4 := ihrest P base hP0
    refine Reach.congr (((h1.trans h2).trans h3).trans h4) rfl rfl ?_
    omega

theorem Stmt.sim (cfg : Cfg) {E : Env} {w : ℕ} (hw : 0 < w)
    {s : Stmt} {m m' : ℤ → BitVec w} {c c' t : ℕ}
    (hex : Exec cfg E s m c t m' c') (P : List OInstr) (base : ℕ)
    (hP : Contains P base (s.code cfg base)) (fuel : ℕ) :
    oexec E.N E.f P E.ω (t + fuel) base c m =
      oexec E.N E.f P E.ω fuel (base + (s.code cfg base).length) c' m' := by
  rw [Stmt.code_length]; exact Stmt.reach cfg hw hex P base hP fuel

def Stmt.prog (cfg : Cfg) (s : Stmt) : List OInstr := s.code cfg 0 ++ [.base .halt]

theorem Stmt.prog_run (cfg : Cfg) {E : Env} {w : ℕ} (hw : 0 < w)
    {s : Stmt} {m m' : ℤ → BitVec w} {c c' t : ℕ}
    (hex : Exec cfg E s m c t m' c') :
    ∀ T, t + 1 ≤ T → oexec E.N E.f (s.prog cfg) E.ω T 0 c m = some m' := by
  have h1 := Stmt.reach cfg hw hex (s.prog cfg) 0 (Contains.self _ _)
  refine h1.halts ?_
  simp only [Stmt.prog, Nat.zero_add]
  rw [List.getD_append_right _ _ _ _ (by rw [Stmt.code_length])]
  simp [Stmt.code_length]

theorem exec_eq_oexec {w : ℕ} (N : ℕ) (f : ℕ → ℕ) (P : List Instr) (ω : Coins) :
    ∀ (t pc c : ℕ) (m : ℤ → BitVec w),
      exec P ω t pc c m = oexec N f (P.map OInstr.base) ω t pc c m := by
  intro t
  induction t with
  | zero => intro pc c m; simp [exec, oexec]
  | succ t ih =>
    intro pc c m
    have hg : (P.map OInstr.base).getD pc (.base .halt) = .base (P.getD pc .halt) :=
      List.getD_map P Instr.halt OInstr.base
    rw [exec, oexec, hg]
    cases P.getD pc .halt <;> simp only [ih]

def unbase : OInstr → Instr
  | .base I => I
  | .eval _ _ => .halt

def Op.EvalFree : Op → Prop
  | .orc _ _ => False
  | _ => True

def Op.CoinFree : Op → Prop
  | .coin _ _ => False
  | _ => True

def Stmt.EvalFree : Stmt → Prop
  | .skip => True
  | .op o => o.EvalFree
  | .seq a b => a.EvalFree ∧ b.EvalFree
  | .ite _ a b => a.EvalFree ∧ b.EvalFree
  | .loop _ b => b.EvalFree

def Stmt.CoinFree : Stmt → Prop
  | .skip => True
  | .op o => o.CoinFree
  | .seq a b => a.CoinFree ∧ b.CoinFree
  | .ite _ a b => a.CoinFree ∧ b.CoinFree
  | .loop _ b => b.CoinFree

theorem Stmt.code_evalFree (cfg : Cfg) (s : Stmt) (hs : s.EvalFree) (base : ℕ) :
    (s.code cfg base).map (OInstr.base ∘ unbase) = s.code cfg base := by
  induction s generalizing base with
  | skip => rfl
  | op o => cases o <;> simp_all [Stmt.code, Stmt.EvalFree, Op.EvalFree, Op.toO, unbase]
  | seq a b iha ihb =>
    simp only [Stmt.EvalFree] at hs; simp [Stmt.code, List.map_append, iha hs.1, ihb hs.2]
  | ite x a b iha ihb =>
    simp only [Stmt.EvalFree] at hs
    simp [Stmt.code, List.map_append, iha hs.1, ihb hs.2, jumpCode, unbase]
  | loop x b ih =>
    simp only [Stmt.EvalFree] at hs
    simp [Stmt.code, List.map_append, ih hs, jumpCode, unbase]

theorem Stmt.exec_prog (cfg : Cfg) (s : Stmt) (hs : s.EvalFree) {w : ℕ} (N : ℕ) (f : ℕ → ℕ)
    (ω : Coins) (t pc c : ℕ) (m : ℤ → BitVec w) :
    exec ((s.prog cfg).map unbase) ω t pc c m = oexec N f (s.prog cfg) ω t pc c m := by
  rw [exec_eq_oexec N f, List.map_map]
  congr 1
  simp only [Stmt.prog, List.map_append, Stmt.code_evalFree cfg s hs]
  rfl

theorem Stmt.code_coinFree (cfg : Cfg) (s : Stmt) (hs : s.CoinFree) (base : ℕ) (i j : ℤ) :
    OInstr.base (.coin i j) ∉ s.code cfg base := by
  induction s generalizing base with
  | skip => simp [Stmt.code]
  | op o => cases o <;> simp_all [Stmt.code, Stmt.CoinFree, Op.CoinFree, Op.toO]
  | seq a b iha ihb =>
    simp only [Stmt.CoinFree] at hs; simp [Stmt.code, iha hs.1, ihb hs.2]
  | ite x a b iha ihb =>
    simp only [Stmt.CoinFree] at hs; simp [Stmt.code, iha hs.1, ihb hs.2, jumpCode]
  | loop x b ih =>
    simp only [Stmt.CoinFree] at hs; simp [Stmt.code, ih hs, jumpCode]

theorem Stmt.prog_coinFree (cfg : Cfg) (s : Stmt) (hs : s.CoinFree) :
    OCoinFree (s.prog cfg) := by
  intro i j h
  simp only [Stmt.prog, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact s.code_coinFree cfg hs 0 i j h
  · cases h

theorem Exec.coin_const {cfg : Cfg} {E : Env} {w : ℕ} {s : Stmt} {m m' : ℤ → BitVec w}
    {c c' t : ℕ} (h : Exec cfg E s m c t m' c') (hs : s.CoinFree) : c' = c := by
  induction h with
  | skip => rfl
  | op o m c => cases o <;> simp_all [Stmt.CoinFree, Op.CoinFree, Op.dc]
  | seq a b m c m1 c1 m2 c2 t1 t2 _ _ iha ihb =>
    simp only [Stmt.CoinFree] at hs; rw [ihb hs.2, iha hs.1]
  | iteT x a b m c m' c' t _ _ ih => exact ih (by simp only [Stmt.CoinFree] at hs; exact hs.1)
  | iteF x a b m c m' c' t _ _ ih => exact ih (by simp only [Stmt.CoinFree] at hs; exact hs.2)
  | loopF => rfl
  | loopT x body m c m1 c1 m2 c2 t1 t2 _ _ _ ihb ihr =>
    rw [ihr hs, ihb (by simpa [Stmt.CoinFree] using hs)]

end RS3_RR


set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

abbrev NV : ℕ := 64
abbrev NA : ℕ := 32

def hcfg : Cfg := ⟨-1, -2, by decide⟩

def TONE : ℤ := -3
def TA : ℤ := -4
def TB : ℤ := -5
def TN : ℤ := -6

def vaddr (x : Fin NV) : ℤ := -(16 + (x : ℤ))
def aaddr (t : Fin NA) (k : ℕ) : ℤ := -(100 + 32 * (k : ℤ) + (t : ℤ))

def Tmp (a : ℤ) : Prop := -15 ≤ a ∧ a ≤ -1

def bnatF (dst : ℤ) : ℕ → ℕ → Stmt
  | 0, _ => .op (.sub dst dst dst)
  | f + 1, n =>
    if n = 0 then .op (.sub dst dst dst)
    else if n % 2 = 0 then .seq (bnatF dst f (n / 2)) (.op (.add dst dst dst))
    else .seq (bnatF dst f (n / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE)))

def bnat (dst : ℤ) (n : ℕ) : Stmt := bnatF dst n n

theorem bnatF_fuel (dst : ℤ) : ∀ f g n : ℕ, n ≤ f → n ≤ g → bnatF dst f n = bnatF dst g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have : n = 0 := by omega
    subst this; cases g <;> simp [bnatF]
  | succ f ih =>
    intro g n hf hg
    by_cases hn : n = 0
    · subst hn; cases g <;> simp [bnatF]
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [bnatF, if_neg hn]
      rw [ih g' (n / 2) (by omega) (by omega)]

theorem bnat_zero (dst : ℤ) : bnat dst 0 = .op (.sub dst dst dst) := rfl

theorem bnat_succ (dst : ℤ) (k : ℕ) : bnat dst (k + 1) =
    if (k + 1) % 2 = 0 then .seq (bnat dst ((k + 1) / 2)) (.op (.add dst dst dst))
    else .seq (bnat dst ((k + 1) / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE))) := by
  unfold bnat
  rw [bnatF, if_neg (Nat.succ_ne_zero k), bnatF_fuel dst k ((k + 1) / 2) ((k + 1) / 2) (by omega) le_rfl]

theorem bnat_exec {w : ℕ} (E : Env) (dst : ℤ) (hd : dst ≠ TONE) (n : ℕ) :
    ∀ (m : ℤ → BitVec w) (c : ℕ), m TONE = 1 →
      Exec hcfg E (bnat dst n) m c (bnat dst n).size (upd m dst (BitVec.ofNat w n)) c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m c hone
    match n with
    | 0 =>
      rw [bnat_zero]
      have := Exec.op (cfg := hcfg) (E := E) (.sub dst dst dst) m c
      simp only [Op.run, Op.dc, BitVec.sub_self, Nat.add_zero] at this
      simpa [Stmt.size] using this
    | k + 1 =>
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have E1 := ih _ hlt m c hone
      by_cases hev : (k + 1) % 2 = 0
      · rw [bnat_succ, if_pos hev]
        have E2 := Exec.op (cfg := hcfg) (E := E) (.add dst dst dst)
          (upd m dst (BitVec.ofNat w ((k + 1) / 2))) c
        have E3 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 E2
        simp only [Op.run, Op.dc, upd_upd, Nat.add_zero] at E3
        have hv : (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst) = BitVec.ofNat w (k + 1) := by
          rw [upd_same, ← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E3
        simpa [Stmt.size] using E3
      · rw [bnat_succ, if_neg hev]
        have E2 := Exec.op (cfg := hcfg) (E := E) (.add dst dst dst)
          (upd m dst (BitVec.ofNat w ((k + 1) / 2))) c
        simp only [Op.run, Op.dc, upd_upd, Nat.add_zero] at E2
        have E3 := Exec.op (cfg := hcfg) (E := E) (.add dst dst TONE)
          (upd m dst (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst)) c
        simp only [Op.run, Op.dc, upd_upd, Nat.add_zero] at E3
        have E4 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ _ E2 E3)
        have hv : (upd m dst (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst) dst +
            upd m dst (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst) TONE) = BitVec.ofNat w (k + 1) := by
          simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hd), hone]
          rw [show (1 : BitVec w) = BitVec.ofNat w 1 from rfl]
          simp only [← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E4
        simpa [Stmt.size, Nat.add_assoc] using E4

def bconst (dst : ℤ) (c : ℤ) : Stmt :=
  if 0 ≤ c then .seq (.op (.one TONE)) (bnat dst c.toNat)
  else .seq (.op (.one TONE)) (.seq (bnat dst (-c).toNat)
    (.seq (.op (.sub TN TN TN)) (.op (.sub dst TN dst))))

theorem bconst_exec {w : ℕ} (E : Env) (dst : ℤ) (hd : dst ≠ TONE)
    (hdn : dst ≠ TN) (k : ℤ) (m : ℤ → BitVec w) (c : ℕ) :
    ∃ m', Exec hcfg E (bconst dst k) m c (bconst dst k).size m' c ∧ m' dst = BitVec.ofInt w k ∧
      ∀ x, x ≠ dst → x ≠ TONE → x ≠ TN → m' x = m x := by
  have E1 := Exec.op (cfg := hcfg) (E := E) (.one TONE) m c
  simp only [Op.dc, Nat.add_zero] at E1
  have h1 : (Op.one TONE).run E c m TONE = 1 := by simp [Op.run]
  by_cases hc : 0 ≤ k
  · simp only [bconst, if_pos hc]
    have E2 := bnat_exec E dst hd k.toNat _ c h1
    refine ⟨_, by simpa [Stmt.size] using Exec.seq _ _ _ _ _ _ _ _ _ _ E1 E2, ?_, ?_⟩
    · rw [upd_same, ← BitVec.ofInt_natCast]; congr 1; omega
    · intro x h1 h2 _; simp [upd_eq, Op.run, h1, h2]
  · simp only [bconst, if_neg hc]
    have E2 := bnat_exec E dst hd (-k).toNat _ c h1
    set m2 := upd ((Op.one TONE).run E c m) dst (BitVec.ofNat w (-k).toNat)
    have E3 := Exec.op (cfg := hcfg) (E := E) (.sub TN TN TN) m2 c
    simp only [Op.dc, Nat.add_zero] at E3
    have E4 := Exec.op (cfg := hcfg) (E := E) (.sub dst TN dst) ((Op.sub TN TN TN).run E c m2) c
    simp only [Op.dc, Nat.add_zero] at E4
    have E5 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ _ E2
      (Exec.seq _ _ _ _ _ _ _ _ _ _ E3 E4))
    refine ⟨_, by simpa [Stmt.size] using E5, ?_, ?_⟩
    · simp only [Op.run, upd_same, upd_ne _ _ _ _ hdn, BitVec.sub_self, BitVec.zero_sub, m2]
      rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_neg]; congr 1; omega
    · intro x h1 h2 h3
      simp [Op.run, upd_eq, h1, h2, h3, m2]

structure St (w : ℕ) where
  v : Fin NV → BitVec w
  a : Fin NA → ℕ → BitVec w
  e : ℕ → BitVec w

def St.setv {w : ℕ} (A : St w) (x : Fin NV) (u : BitVec w) : St w :=
  ⟨Function.update A.v x u, A.a, A.e⟩
def St.seta {w : ℕ} (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) : St w :=
  ⟨A.v, Function.update A.a t (Function.update (A.a t) k u), A.e⟩
def St.sete {w : ℕ} (A : St w) (n : ℕ) (u : BitVec w) : St w :=
  ⟨A.v, A.a, Function.update A.e n u⟩

def St.nat {w : ℕ} (A : St w) (x : Fin NV) : ℕ := (A.v x).toInt.toNat

def Rep {w : ℕ} (m : ℤ → BitVec w) (A : St w) : Prop :=
  (∀ x, m (vaddr x) = A.v x) ∧ (∀ t k, m (aaddr t k) = A.a t k) ∧ (∀ n : ℕ, m n = A.e n)

theorem vaddr_ne_aaddr (x : Fin NV) (t : Fin NA) (k : ℕ) : vaddr x ≠ aaddr t k := by
  unfold vaddr aaddr; have : (x : ℕ) < 64 := x.isLt; omega
theorem vaddr_ne_nat (x : Fin NV) (n : ℕ) : vaddr x ≠ (n : ℤ) := by unfold vaddr; omega
theorem aaddr_ne_nat (t : Fin NA) (k n : ℕ) : aaddr t k ≠ (n : ℤ) := by unfold aaddr; omega
theorem vaddr_inj {x y : Fin NV} (h : vaddr x = vaddr y) : x = y := by
  unfold vaddr at h; ext; omega
theorem aaddr_inj {t s : Fin NA} {k l : ℕ} (h : aaddr t k = aaddr s l) : t = s ∧ k = l := by
  unfold aaddr at h; have : (t : ℕ) < 32 := t.isLt; have : (s : ℕ) < 32 := s.isLt
  constructor
  · ext; omega
  · omega
theorem tmp_ne_vaddr {a : ℤ} (h : Tmp a) (x : Fin NV) : a ≠ vaddr x := by
  unfold Tmp at h; unfold vaddr; omega
theorem tmp_ne_aaddr {a : ℤ} (h : Tmp a) (t : Fin NA) (k : ℕ) : a ≠ aaddr t k := by
  unfold Tmp at h; unfold aaddr; omega
theorem tmp_ne_nat {a : ℤ} (h : Tmp a) (n : ℕ) : a ≠ (n : ℤ) := by unfold Tmp at h; omega

theorem Rep.of_eq {w : ℕ} {m m' : ℤ → BitVec w} {A : St w} (h : Rep m A)
    (hm : ∀ x, ¬ Tmp x → m' x = m x) : Rep m' A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · rw [hm _ (fun h => tmp_ne_vaddr h x rfl), h1]
  · rw [hm _ (fun h => tmp_ne_aaddr h t k rfl), h2]
  · rw [hm _ (fun h => tmp_ne_nat h n rfl), h3]

theorem Rep.tmp {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) {a : ℤ} (ha : Tmp a)
    (u : BitVec w) : Rep (upd m a u) A :=
  h.of_eq (fun x hx => by simp only [upd_eq]; rw [if_neg]; rintro rfl; exact hx ha)

theorem Rep.jump {w : ℕ} (E : Env) {m : ℤ → BitVec w} {A : St w} (h : Rep m A) :
    Rep (setJ E hcfg m) A := by
  unfold setJ
  simp only [Op.run]
  exact ((h.tmp (by unfold Tmp hcfg; decide) _).tmp (by unfold Tmp hcfg; decide) _).tmp
    (by unfold Tmp hcfg; decide) _

theorem Rep.setv {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) (x : Fin NV) (u : BitVec w) :
    Rep (upd m (vaddr x) u) (A.setv x u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.setv, Function.update_apply]
    by_cases hy : y = x
    · subst hy; simp
    · rw [if_neg (fun e => hy (vaddr_inj e)), if_neg hy, h1]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_aaddr x t k e.symm), h2]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_nat x n e.symm), h3]

theorem Rep.seta {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) (t : Fin NA) (k : ℕ)
    (u : BitVec w) : Rep (upd m (aaddr t k) u) (A.seta t k u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.seta]; rw [if_neg (vaddr_ne_aaddr y t k), h1]
  · simp only [upd_eq, St.seta, Function.update_apply]
    by_cases hs : s = t
    · subst hs
      by_cases hl : l = k
      · subst hl; simp
      · rw [if_neg (fun e => hl (aaddr_inj e).2), h2]; simp [hl]
    · rw [if_neg (fun e => hs (aaddr_inj e).1), if_neg hs, h2]
  · simp only [upd_eq, St.seta]; rw [if_neg (fun e => aaddr_ne_nat t k n e.symm), h3]

theorem Rep.sete {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) (n : ℕ)
    (u : BitVec w) : Rep (upd m (n : ℤ) u) (A.sete n u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_⟩
  · simp only [upd_eq, St.sete]; rw [if_neg (vaddr_ne_nat y n), h1]
  · simp only [upd_eq, St.sete]; rw [if_neg (aaddr_ne_nat s l n), h2]
  · simp only [upd_eq, St.sete, Function.update_apply]
    by_cases hp : p = n
    · subst hp; simp
    · rw [if_neg (fun e => hp (by exact_mod_cast e)), if_neg hp, h3]

def St.init {w : ℕ} (m : ℤ → BitVec w) : St w := ⟨fun _ => 0, fun _ _ => 0, fun n => m n⟩

theorem Rep.init {w : ℕ} (m : ℤ → BitVec w) (h : ∀ x : ℤ, x < 0 → m x = 0) : Rep m (St.init m) := by
  refine ⟨fun x => h _ (by unfold vaddr; omega), fun t k => h _ (by unfold aaddr; omega),
    fun n => rfl⟩

theorem loadWords_neg (w : ℕ) (ws : List ℤ) (x : ℤ) (hx : x < 0) : loadWords w ws x = 0 := by
  simp [loadWords, hx]

theorem queryMemory_neg (w : ℕ) (mP : ℤ → BitVec w) (q : List ℤ) (x : ℤ) (hx : x < 0) :
    queryMemory w mP q x = 0 := by
  simp [queryMemory, hx]

theorem Rep.loadWords (w : ℕ) (ws : List ℤ) :
    Rep (MatroidSensOracle.loadWords w ws) (St.init (MatroidSensOracle.loadWords w ws)) :=
  Rep.init _ (loadWords_neg w ws)

theorem Rep.queryMemory (w : ℕ) (mP : ℤ → BitVec w) (q : List ℤ) :
    Rep (MatroidSensOracle.queryMemory w mP q) (St.init (MatroidSensOracle.queryMemory w mP q)) :=
  Rep.init _ (queryMemory_neg w mP q)

inductive HS where
  | skip
  | setc (x : Fin NV) (c : ℤ)
  | mov (x y : Fin NV)
  | add (x y z : Fin NV)
  | sub (x y z : Fin NV)
  | mul (x y z : Fin NV)
  | udiv (x y z : Fin NV)
  | umod (x y z : Fin NV)
  | aget (x : Fin NV) (t : Fin NA) (i : Fin NV)
  | aset (t : Fin NA) (i y : Fin NV)
  | eget (x p : Fin NV)
  | eset (p y : Fin NV)
  | coin (x y : Fin NV)
  | orc (x y : Fin NV)
  | seq (a b : HS)
  | ite (c : Fin NV) (a b : HS)
  | loop (c : Fin NV) (body : HS)

def addrCode (t : Fin NA) (i : Fin NV) : Stmt :=
  .seq (bconst TA 32) (.seq (.op (.mul TA TA (vaddr i)))
    (.seq (bconst TB (-(100 + (t : ℤ)))) (.op (.sub TB TB TA))))

def HS.compile : HS → Stmt
  | .skip => .skip
  | .setc x c => bconst (vaddr x) c
  | .mov x y => .seq (.op (.sub TA TA TA)) (.op (.add (vaddr x) (vaddr y) TA))
  | .add x y z => .op (.add (vaddr x) (vaddr y) (vaddr z))
  | .sub x y z => .op (.sub (vaddr x) (vaddr y) (vaddr z))
  | .mul x y z => .op (.mul (vaddr x) (vaddr y) (vaddr z))
  | .udiv x y z => .op (.udiv (vaddr x) (vaddr y) (vaddr z))
  | .umod x y z => .op (.umod (vaddr x) (vaddr y) (vaddr z))
  | .aget x t i => .seq (addrCode t i) (.op (.load (vaddr x) TB))
  | .aset t i y => .seq (addrCode t i) (.op (.store TB (vaddr y)))
  | .eget x p => .op (.load (vaddr x) (vaddr p))
  | .eset p y => .op (.store (vaddr p) (vaddr y))
  | .coin x y => .op (.coin (vaddr x) (vaddr y))
  | .orc x y => .op (.orc (vaddr x) (vaddr y))
  | .seq a b => .seq a.compile b.compile
  | .ite c a b => .ite (vaddr c) a.compile b.compile
  | .loop c b => .loop (vaddr c) b.compile

def Win (w k : ℕ) : Prop := 100 + 32 * k + 32 ≤ 2 ^ (w - 1)

def cA (t : Fin NA) : ℕ := (addrCode t 0).size + 1

def cC (c : ℤ) : ℕ := (bconst 0 c).size

inductive HExec {w : ℕ} (E : Env) : HS → St w → ℕ → ℕ → St w → ℕ → Prop where
  | skip (A c) : HExec E .skip A c 0 A c
  | setc (x k A c) : HExec E (.setc x k) A c (cC k) (A.setv x (BitVec.ofInt w k)) c
  | mov (x y A c) : HExec E (.mov x y) A c 2 (A.setv x (A.v y)) c
  | add (x y z A c) : HExec E (.add x y z) A c 1 (A.setv x (A.v y + A.v z)) c
  | sub (x y z A c) : HExec E (.sub x y z) A c 1 (A.setv x (A.v y - A.v z)) c
  | mul (x y z A c) : HExec E (.mul x y z) A c 1 (A.setv x (A.v y * A.v z)) c
  | udiv (x y z A c) : HExec E (.udiv x y z) A c 1 (A.setv x (A.v y / A.v z)) c
  | umod (x y z A c) : HExec E (.umod x y z) A c 1 (A.setv x (A.v y % A.v z)) c
  | aget (x t i A c) (h0 : 0 ≤ (A.v i).toInt) (hw : Win w (A.nat i)) :
      HExec E (.aget x t i) A c (cA t) (A.setv x (A.a t (A.nat i))) c
  | aset (t i y A c) (h0 : 0 ≤ (A.v i).toInt) (hw : Win w (A.nat i)) :
      HExec E (.aset t i y) A c (cA t) (A.seta t (A.nat i) (A.v y)) c
  | eget (x p A c) (h0 : 0 ≤ (A.v p).toInt) :
      HExec E (.eget x p) A c 1 (A.setv x (A.e (A.nat p))) c
  | eset (p y A c) (h0 : 0 ≤ (A.v p).toInt) :
      HExec E (.eset p y) A c 1 (A.sete (A.nat p) (A.v y)) c
  | coin (x y A c) : HExec E (.coin x y) A c 1 (A.setv x (cval E c (A.v y))) (c + 1)
  | orc (x y A c) : HExec E (.orc x y) A c 1 (A.setv x (oval E (A.v y))) c
  | seq (a b A c A1 c1 A2 c2 t1 t2) (ha : HExec E a A c t1 A1 c1)
      (hb : HExec E b A1 c1 t2 A2 c2) : HExec E (.seq a b) A c (t1 + t2) A2 c2
  | iteT (x a b A c A' c' t) (hc : (A.v x).toInt < 0) (ha : HExec E a A c t A' c') :
      HExec E (.ite x a b) A c (t + 1) A' c'
  | iteF (x a b A c A' c' t) (hc : ¬ (A.v x).toInt < 0) (hb : HExec E b A c t A' c') :
      HExec E (.ite x a b) A c (t + 5) A' c'
  | loopF (x body A c) (hc : ¬ (A.v x).toInt < 0) : HExec E (.loop x body) A c 5 A c
  | loopT (x body A c A1 c1 A2 c2 t1 t2) (hc : (A.v x).toInt < 0)
      (hb : HExec E body A c t1 A1 c1) (hrest : HExec E (.loop x body) A1 c1 t2 A2 c2) :
      HExec E (.loop x body) A c (t1 + 5 + t2) A2 c2

theorem bconst_size_indep (d d' : ℤ) (c : ℤ) : (bconst d c).size = (bconst d' c).size := by
  have hn : ∀ n : ℕ, (bnat d n).size = (bnat d' n).size := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [bnat_zero, Stmt.size]
      | k + 1 =>
        rw [bnat_succ, bnat_succ]
        split_ifs <;> simp [Stmt.size, ih ((k + 1) / 2) (by omega)]
  unfold bconst; split_ifs <;> simp [Stmt.size, hn]

theorem toInt_addr {w : ℕ} (v : BitVec w) (t : Fin NA) (h0 : 0 ≤ v.toInt)
    (hw : Win w v.toInt.toNat) :
    (BitVec.ofInt w (-(100 + (t : ℤ))) - BitVec.ofInt w 32 * v).toInt =
      aaddr t v.toInt.toNat := by
  have hv : v = BitVec.ofInt w v.toInt := by simp
  have e : BitVec.ofInt w (-(100 + (t : ℤ))) - BitVec.ofInt w 32 * v =
      BitVec.ofInt w (aaddr t v.toInt.toNat) := by
    conv_lhs => rw [hv]
    rw [← BitVec.ofInt_mul, sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    congr 1; unfold aaddr; omega
  rw [e, BitVec.toInt_ofInt]
  unfold Win at hw
  have hW : 1 ≤ w := by
    by_contra hc; push Not at hc; interval_cases w; simp at hw
  have hp : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hw' : (100 + 32 * (v.toInt.toNat : ℤ) + 32) ≤ 2 ^ (w - 1) := by exact_mod_cast hw
  unfold aaddr
  have ht' : (t : ℕ) < 32 := t.isLt
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem addrCode_exec {w : ℕ} (E : Env) (m : ℤ → BitVec w) (c : ℕ) (A : St w)
    (h : Rep m A) (t : Fin NA) (i : Fin NV) (h0 : 0 ≤ (A.v i).toInt) (hw : Win w (A.nat i)) :
    ∃ m', Exec hcfg E (addrCode t i) m c (addrCode t i).size m' c ∧ Rep m' A ∧
      (m' TB).toInt = aaddr t (A.nat i) := by
  obtain ⟨m1, E1, v1, o1⟩ := bconst_exec E TA (by decide) (by decide) 32 m c
  have E2 := Exec.op (cfg := hcfg) (E := E) (.mul TA TA (vaddr i)) m1 c
  simp only [Op.dc, Nat.add_zero] at E2
  set m2 := (Op.mul TA TA (vaddr i)).run E c m1
  obtain ⟨m3, E3, v3, o3⟩ := bconst_exec E TB (by decide) (by decide) (-(100 + (t : ℤ))) m2 c
  have E4 := Exec.op (cfg := hcfg) (E := E) (.sub TB TB TA) m3 c
  simp only [Op.dc, Nat.add_zero] at E4
  have E5 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ _ E2
    (Exec.seq _ _ _ _ _ _ _ _ _ _ E3 E4))
  have hTmpA : Tmp TA := by unfold Tmp TA; decide
  have hTmpB : Tmp TB := by unfold Tmp TB; decide
  have hR1 : Rep m1 A := h.of_eq (fun x hx => by
    apply o1 <;> rintro rfl <;> exact hx (by simp [Tmp, TA, TONE, TN]))
  have hR2 : Rep m2 A := hR1.tmp hTmpA _
  have hR3 : Rep m3 A := hR2.of_eq (fun x hx => by
    apply o3 <;> rintro rfl <;> exact hx (by simp [Tmp, TB, TONE, TN]))
  have hs : (addrCode t i).size = (bconst TA 32).size +
      (1 + ((bconst TB (-(100 + (t : ℤ)))).size + 1)) := by simp [addrCode, Stmt.size]
  refine ⟨_, by rw [hs]; exact E5, hR3.tmp hTmpB _, ?_⟩
  simp only [upd_same]
  have a3 : m3 TA = m2 TA := o3 TA (by decide) (by decide) (by decide)
  have a2 : m2 TA = BitVec.ofInt w 32 * A.v i := by
    simp only [m2, Op.run, upd_same, v1]
    rw [hR1.1]
  rw [v3, a3, a2]
  exact toInt_addr (A.v i) t h0 hw

theorem HExec.sim {w : ℕ} {E : Env} {s : HS} {A A' : St w} {c c' t : ℕ}
    (h : HExec E s A c t A' c') :
    ∀ m, Rep m A → ∃ m', Exec hcfg E s.compile m c t m' c' ∧ Rep m' A' := by
  induction h with
  | skip A c => intro m hm; exact ⟨m, Exec.skip m c, hm⟩
  | setc x k A c =>
    intro m hm
    obtain ⟨m', E1, v, o⟩ := bconst_exec E (vaddr x) (by unfold vaddr TONE; omega)
      (by unfold vaddr TN; omega) k m c
    refine ⟨m', by rw [cC, bconst_size_indep 0 (vaddr x)]; exact E1, ?_⟩
    have : m' = upd (fun y => if y = TONE ∨ y = TN then m' y else m y) (vaddr x)
        (BitVec.ofInt w k) := by
      funext y; simp only [upd_eq]
      by_cases hy : y = vaddr x
      · rw [if_pos hy, ← v, hy]
      · rw [if_neg hy]; split_ifs with hh
        · rfl
        · push Not at hh; exact o y hy hh.1 hh.2
    rw [this]
    refine Rep.setv (hm.of_eq (fun y hy => ?_)) x _
    rw [if_neg]; rintro (rfl | rfl) <;> exact hy (by simp [Tmp, TONE, TN])
  | mov x y A c =>
    intro m hm
    have E1 := Exec.seq _ _ _ _ _ _ _ _ _ _ (Exec.op (cfg := hcfg) (E := E) (.sub TA TA TA) m c)
      (Exec.op (cfg := hcfg) (E := E) (.add (vaddr x) (vaddr y) TA) _ _)
    simp only [Op.dc, Nat.add_zero] at E1
    refine ⟨_, by simpa [HS.compile] using E1, ?_⟩
    have hT : Tmp TA := by unfold Tmp TA; decide
    have hm1 := hm.tmp hT ((m TA) - (m TA))
    simp only [Op.run]
    have : upd m TA (m TA - m TA) (vaddr y) + upd m TA (m TA - m TA) TA = A.v y := by
      rw [upd_same, upd_ne _ _ _ _ (tmp_ne_vaddr hT y).symm, BitVec.sub_self, BitVec.add_zero]
      exact hm.1 y
    rw [this]; exact hm1.setv x _
  | add x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | sub x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | mul x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | udiv x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | umod x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | aget x t i A c h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec E m c A hm t i h0 hw
    have E2 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1
      (Exec.op (cfg := hcfg) (E := E) (.load (vaddr x) TB) m1 c)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile, Op.dc] using E2, ?_⟩
    simp only [Op.run, hb, R1.2.1]; exact R1.setv x _
  | aset t i y A c h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec E m c A hm t i h0 hw
    have E2 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1
      (Exec.op (cfg := hcfg) (E := E) (.store TB (vaddr y)) m1 c)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile, Op.dc] using E2, ?_⟩
    simp only [Op.run, hb, R1.1]; exact R1.seta t _ _
  | eget x p A c h0 =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]
    have : m (A.v p).toInt = A.e (A.nat p) := by
      rw [← hm.2.2]; unfold St.nat; congr 1; omega
    rw [this]; exact hm.setv x _
  | eset p y A c h0 =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]
    have : (A.v p).toInt = ((A.nat p : ℕ) : ℤ) := by unfold St.nat; omega
    rw [this]; exact hm.sete _ _
  | coin x y A c =>
    intro m hm; refine ⟨_, Exec.op (.coin (vaddr x) (vaddr y)) m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | orc x y A c =>
    intro m hm; refine ⟨_, Exec.op (.orc (vaddr x) (vaddr y)) m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | seq a b A c A1 c1 A2 c2 t1 t2 _ _ iha ihb =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := iha m hm
    obtain ⟨m2, E2, R2⟩ := ihb m1 R1
    exact ⟨m2, Exec.seq _ _ _ _ _ _ _ _ _ _ E1 E2, R2⟩
  | iteT x a b A c A' c' t hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨m1, Exec.iteT _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1⟩
  | iteF x a b A c A' c' t hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨_, Exec.iteF _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1.jump E⟩
  | loopF x body A c hc =>
    intro m hm
    exact ⟨_, Exec.loopF _ _ _ _ (by rw [hm.1]; exact hc), hm.jump E⟩
  | loopT x body A c A1 c1 A2 c2 t1 t2 hc _ _ ihb ihr =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ihb m hm
    obtain ⟨m2, E2, R2⟩ := ihr _ (R1.jump E)
    exact ⟨m2, Exec.loopT _ _ _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1 E2, R2⟩

def HS.prog (s : HS) : List OInstr := s.compile.prog hcfg

theorem HExec.run {w : ℕ} (hw : 0 < w) {E : Env} {s : HS} {A A' : St w} {c c' t : ℕ}
    (h : HExec E s A c t A' c') (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m', Rep m' A' ∧ ∀ T, t + 1 ≤ T → oexec E.N E.f s.prog E.ω T 0 c m = some m' := by
  obtain ⟨m', E1, R⟩ := h.sim m hm
  exact ⟨m', R, Stmt.prog_run hcfg hw E1⟩

def HS.EvalFree : HS → Prop
  | .orc _ _ => False
  | .seq a b => a.EvalFree ∧ b.EvalFree
  | .ite _ a b => a.EvalFree ∧ b.EvalFree
  | .loop _ b => b.EvalFree
  | _ => True

def HS.CoinFree : HS → Prop
  | .coin _ _ => False
  | .seq a b => a.CoinFree ∧ b.CoinFree
  | .ite _ a b => a.CoinFree ∧ b.CoinFree
  | .loop _ b => b.CoinFree
  | _ => True

theorem bnat_free (dst : ℤ) (n : ℕ) : (bnat dst n).EvalFree ∧ (bnat dst n).CoinFree := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [bnat_zero, Stmt.EvalFree, Stmt.CoinFree, Op.EvalFree, Op.CoinFree]
    | k + 1 =>
      have := ih ((k + 1) / 2) (by omega)
      rw [bnat_succ]
      split_ifs <;> simp_all [Stmt.EvalFree, Stmt.CoinFree, Op.EvalFree, Op.CoinFree]

theorem bconst_free (dst : ℤ) (k : ℤ) : (bconst dst k).EvalFree ∧ (bconst dst k).CoinFree := by
  have h1 := bnat_free dst k.toNat
  have h2 := bnat_free dst (-k).toNat
  unfold bconst; split_ifs <;> simp_all [Stmt.EvalFree, Stmt.CoinFree, Op.EvalFree, Op.CoinFree]

theorem HS.compile_evalFree (s : HS) (hs : s.EvalFree) : s.compile.EvalFree := by
  induction s with
  | setc x k => exact (bconst_free _ _).1
  | aget x t i =>
    simp [HS.compile, addrCode, Stmt.EvalFree, Op.EvalFree, (bconst_free _ _).1]
  | aset t i y =>
    simp [HS.compile, addrCode, Stmt.EvalFree, Op.EvalFree, (bconst_free _ _).1]
  | seq a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | ite x a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | loop x b ih => exact ih hs
  | orc => exact hs.elim
  | _ => simp [HS.compile, Stmt.EvalFree, Op.EvalFree]

theorem HS.compile_coinFree (s : HS) (hs : s.CoinFree) : s.compile.CoinFree := by
  induction s with
  | setc x k => exact (bconst_free _ _).2
  | aget x t i =>
    simp [HS.compile, addrCode, Stmt.CoinFree, Op.CoinFree, (bconst_free _ _).2]
  | aset t i y =>
    simp [HS.compile, addrCode, Stmt.CoinFree, Op.CoinFree, (bconst_free _ _).2]
  | seq a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | ite x a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | loop x b ih => exact ih hs
  | coin => exact hs.elim
  | _ => simp [HS.compile, Stmt.CoinFree, Op.CoinFree]

theorem HS.prog_coinFree (s : HS) (hs : s.CoinFree) : OCoinFree s.prog :=
  Stmt.prog_coinFree hcfg _ (s.compile_coinFree hs)

theorem HS.exec_prog (s : HS) (hs : s.EvalFree) {w : ℕ} (N : ℕ) (f : ℕ → ℕ)
    (ω : Coins) (t pc c : ℕ) (m : ℤ → BitVec w) :
    exec (s.prog.map unbase) ω t pc c m = oexec N f s.prog ω t pc c m :=
  Stmt.exec_prog hcfg _ (s.compile_evalFree hs) N f ω t pc c m

end RS3_RR


set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

abbrev iv (w : ℕ) (x : ℤ) : BitVec w := BitVec.ofInt w x

theorem iv_add (w : ℕ) (x y : ℤ) : iv w (x + y) = iv w x + iv w y := BitVec.ofInt_add x y

theorem iv_neg (w : ℕ) (x : ℤ) : iv w (-x) = - iv w x := by
  apply BitVec.eq_of_toInt_eq
  simp only [iv, BitVec.toInt_ofInt, BitVec.toInt_neg]
  rw [Int.bmod_neg_bmod]

theorem iv_sub (w : ℕ) (x y : ℤ) : iv w (x - y) = iv w x - iv w y := by
  rw [sub_eq_add_neg, iv_add, iv_neg, BitVec.sub_eq_add_neg]

theorem iv_mul (w : ℕ) (x y : ℤ) : iv w (x * y) = iv w x * iv w y := BitVec.ofInt_mul x y

theorem iv_one (w : ℕ) : iv w 1 = 1 := by
  apply BitVec.eq_of_toNat_eq; simp [iv]

theorem iv_zero (w : ℕ) : iv w 0 = 0 := by simp [iv]

theorem iv_toInt {w : ℕ} (x : BitVec w) : iv w x.toInt = x := BitVec.ofInt_toInt

theorem toInt_iv {w : ℕ} {x : ℤ} (h1 : -(2 ^ w : ℤ) ≤ 2 * x) (h2 : 2 * x < 2 ^ w) :
    (iv w x).toInt = x := by
  simp only [iv, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> linarith

theorem toInt_iv_nat {w : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h : x < 2 ^ (w - 1)) : (iv w x).toInt = x := by
  rcases w with _ | w
  · simp at h; have : x = 0 := by omega
    subst this; simp
  · apply toInt_iv
    · have : (0 : ℤ) ≤ 2 ^ (w + 1) := by positivity
      linarith
    · simp only [Nat.add_sub_cancel] at h
      rw [pow_succ]; linarith

theorem toNat_iv {w : ℕ} {x : ℤ} (h1 : 0 ≤ x) (h2 : x < 2 ^ w) :
    (iv w x).toNat = x.toNat := by
  simp only [iv, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt h1 (by exact_mod_cast h2)]

theorem toInt_range {w : ℕ} (x : BitVec w) :
    -(2 ^ w : ℤ) ≤ 2 * x.toInt ∧ 2 * x.toInt < 2 ^ w := by
  constructor
  · have := BitVec.le_two_mul_toInt (x := x); exact_mod_cast this
  · have := BitVec.two_mul_toInt_lt (x := x); exact_mod_cast this

theorem toInt_sub_same_sign {w : ℕ} {x y : BitVec w} (h : (x.toInt < 0 ↔ y.toInt < 0)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  have hx := BitVec.toInt_lt (x := x); have hx' := BitVec.le_toInt (x := x)
  have hy := BitVec.toInt_lt (x := y); have hy' := BitVec.le_toInt (x := y)
  apply Int.bmod_eq_of_le_mul_two
  · rcases w with _ | w
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (w + 1) : ℕ) : ℤ) = 2 * 2 ^ w := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega
  · rcases w with _ | w
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (w + 1) : ℕ) : ℤ) = 2 * 2 ^ w := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega

theorem sub_toInt_lt {w : ℕ} {x y : BitVec w} (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    (x - y).toInt < 0 ↔ x.toInt < y.toInt := by
  rw [toInt_sub_same_sign (by constructor <;> intro h <;> omega)]; omega

theorem toInt_add_one {w : ℕ} {x : BitVec w} {k : ℕ} (hx : x.toInt = k) (hk : (k : ℤ) + 1 < 2 ^ (w - 1)) :
    (x + 1).toInt = k + 1 := by
  rw [← iv_toInt x, hx, ← iv_one, ← iv_add]
  exact toInt_iv_nat (by positivity) hk

section
variable {w : ℕ}

@[simp] theorem St.setv_v (A : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV) :
    (A.setv x u).v y = if y = x then u else A.v y := by
  simp [St.setv, Function.update_apply]
@[simp] theorem St.setv_a (A : St w) (x : Fin NV) (u : BitVec w) : (A.setv x u).a = A.a := rfl
@[simp] theorem St.setv_e (A : St w) (x : Fin NV) (u : BitVec w) : (A.setv x u).e = A.e := rfl
@[simp] theorem St.seta_v (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) :
    (A.seta t k u).v = A.v := rfl
@[simp] theorem St.seta_e (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) :
    (A.seta t k u).e = A.e := rfl
@[simp] theorem St.seta_a (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) (s : Fin NA) (l : ℕ) :
    (A.seta t k u).a s l = if s = t ∧ l = k then u else A.a s l := by
  simp only [St.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem St.sete_v (A : St w) (n : ℕ) (u : BitVec w) : (A.sete n u).v = A.v := rfl
@[simp] theorem St.sete_a (A : St w) (n : ℕ) (u : BitVec w) : (A.sete n u).a = A.a := rfl
@[simp] theorem St.sete_e (A : St w) (n : ℕ) (u : BitVec w) (p : ℕ) :
    (A.sete n u).e p = if p = n then u else A.e p := by
  simp [St.sete, Function.update_apply]

end

variable {w : ℕ} {E : Env}

def seqs : List HS → HS
  | [] => .skip
  | s :: r => .seq s (seqs r)

def Runs (E : Env) (s : HS) (A : St w) (c : ℕ) (k : ℕ) (Post : St w → ℕ → Prop) : Prop :=
  ∃ t A' c', HExec E s A c t A' c' ∧ Post A' c' ∧ t ≤ k

theorem Runs.seq {s1 s2 : HS} {A : St w} {c k1 k2 : ℕ} {P1 P2 : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 P1) (h2 : ∀ A1 c1, P1 A1 c1 → Runs E s2 A1 c1 k2 P2) :
    Runs E (.seq s1 s2) A c (k1 + k2) P2 := by
  obtain ⟨t1, A1, c1, E1, p1, ht1⟩ := h1
  obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := h2 A1 c1 p1
  exact ⟨t1 + t2, A2, c2, HExec.seq _ _ _ _ _ _ _ _ _ _ E1 E2, p2, by omega⟩

theorem Runs.mono {s : HS} {A : St w} {c k k' : ℕ} {P P' : St w → ℕ → Prop}
    (h : Runs E s A c k P) (hk : k ≤ k') (hP : ∀ A' c', P A' c' → P' A' c') :
    Runs E s A c k' P' := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  exact ⟨t, A', c', E1, hP _ _ p, by omega⟩

theorem Runs.ite {x : Fin NV} {a b : HS} {A : St w} {c ka kb : ℕ} {P : St w → ℕ → Prop}
    (ha : (A.v x).toInt < 0 → Runs E a A c ka P) (hb : ¬ (A.v x).toInt < 0 → Runs E b A c kb P) :
    Runs E (.ite x a b) A c (max ka kb + 5) P := by
  by_cases hc : (A.v x).toInt < 0
  · obtain ⟨t, A', c', E1, p, ht⟩ := ha hc
    exact ⟨t + 1, A', c', HExec.iteT _ _ _ _ _ _ _ _ hc E1, p, by omega⟩
  · obtain ⟨t, A', c', E1, p, ht⟩ := hb hc
    exact ⟨t + 5, A', c', HExec.iteF _ _ _ _ _ _ _ _ hc E1, p, by omega⟩

theorem Runs.iteT' {x : Fin NV} {a b : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (hc : (A.v x).toInt < 0) (h : Runs E a A c k P) : Runs E (.ite x a b) A c (k + 1) P := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  exact ⟨t + 1, A', c', HExec.iteT _ _ _ _ _ _ _ _ hc E1, p, by omega⟩

theorem Runs.iteF' {x : Fin NV} {a b : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (hc : ¬ (A.v x).toInt < 0) (h : Runs E b A c k P) : Runs E (.ite x a b) A c (k + 5) P := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  exact ⟨t + 5, A', c', HExec.iteF _ _ _ _ _ _ _ _ hc E1, p, by omega⟩

theorem Runs.prim {s : HS} {A A' : St w} {c c' t : ℕ} (h : HExec E s A c t A' c') :
    Runs E s A c t (fun B d => B = A' ∧ d = c') :=
  ⟨t, A', c', h, ⟨rfl, rfl⟩, le_refl _⟩

theorem Runs.step {s1 s2 : HS} {A A1 : St w} {c c1 t1 k2 : ℕ} {P : St w → ℕ → Prop}
    (h1 : HExec E s1 A c t1 A1 c1) (h2 : Runs E s2 A1 c1 k2 P) :
    Runs E (.seq s1 s2) A c (t1 + k2) P :=
  Runs.seq (Runs.prim h1) (fun _ _ h => h.1 ▸ h.2 ▸ h2)

theorem Runs.step' {s1 s2 : HS} {A A1 : St w} {c c1 t1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : HExec E s1 A c t1 A1 c1) (h2 : Runs E s2 A1 c1 k2 P) (hk : t1 + k2 ≤ k) :
    Runs E (.seq s1 s2) A c k P :=
  (Runs.step h1 h2).mono hk (fun _ _ h => h)

theorem Runs.seq' {s1 s2 : HS} {A : St w} {c k1 k2 k : ℕ} {P1 P2 : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 P1) (h2 : ∀ A1 c1, P1 A1 c1 → Runs E s2 A1 c1 k2 P2) (hk : k1 + k2 ≤ k) :
    Runs E (.seq s1 s2) A c k P2 :=
  (Runs.seq h1 h2).mono hk (fun _ _ h => h)

theorem Runs.skip (A : St w) (c : ℕ) : Runs E .skip A c 0 (fun B d => B = A ∧ d = c) :=
  Runs.prim (HExec.skip A c)

theorem Runs.done {A : St w} {c : ℕ} {P : St w → ℕ → Prop} (h : P A c) : Runs E .skip A c 0 P :=
  ⟨0, A, c, HExec.skip A c, h, le_rfl⟩

theorem Runs.run (hw : 0 < w) {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧ oexec E.N E.f s.prog E.ω (k + 1) 0 c m = some m' := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  obtain ⟨m', R, H⟩ := E1.run hw m hm
  exact ⟨m', A', c', p, R, H _ (by omega)⟩

theorem Runs.run_exec (hw : 0 < w) {s : HS} (hs : s.EvalFree) {A : St w} {c k : ℕ}
    {P : St w → ℕ → Prop} (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧ exec (s.prog.map unbase) E.ω (k + 1) 0 c m = some m' := by
  obtain ⟨m', A', c', p, R, H⟩ := h.run hw m hm
  exact ⟨m', A', c', p, R, by rw [HS.exec_prog s hs E.N E.f]; exact H⟩

theorem hloop_count (x : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → St w → ℕ → Prop)
    (hc : ∀ k A c, k ≤ N → Inv k A c → (A.v x).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → Runs E body A c (cost k) (Inv (k + 1))) :
    ∀ A c, Inv 0 A c →
      Runs E (.loop x body) A c ((∑ k ∈ Finset.range N, (cost k + 5)) + 5) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A c, Inv k A c →
      Runs E (.loop x body) A c ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5) (Inv N) by
    intro A c h; simpa using H N 0 (by omega) A c h
  intro j
  induction j with
  | zero =>
    intro k hk A c h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, c, HExec.loopF _ _ _ _ ?_, h, by simp⟩
    rw [hc k A c le_rfl h]; simp
  | succ j ih =>
    intro k hk A c h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, c1, E1, p1, ht1⟩ := hstep k hlt A c h
    obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := ih (k + 1) (by omega) A1 c1 p1
    refine ⟨t1 + 5 + t2, A2, c2, ?_, p2, ?_⟩
    · exact HExec.loopT x body A c A1 c1 A2 c2 t1 t2 (by rw [hc k A c hlt.le h]; omega) E1 E2
    · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem hloop_count' (x : Fin NV) (body : HS) (N cost : ℕ) (Inv : ℕ → St w → ℕ → Prop)
    (hc : ∀ k A c, k ≤ N → Inv k A c → (A.v x).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → Runs E body A c cost (Inv (k + 1))) :
    ∀ A c, Inv 0 A c → Runs E (.loop x body) A c (N * (cost + 5) + 5) (Inv N) := by
  intro A c h
  have := hloop_count (E := E) x body N (fun _ => cost) Inv hc hstep A c h
  simpa [Finset.sum_const, Finset.card_range] using this

theorem hloop_while (x : Fin NV) (body : HS) (Inv : St w → ℕ → Prop) (μ : St w → ℕ) (cost : ℕ)
    (hstep : ∀ A c, Inv A c → (A.v x).toInt < 0 →
      Runs E body A c cost (fun A' c' => Inv A' c' ∧ μ A' < μ A)) :
    ∀ A c, Inv A c → Runs E (.loop x body) A c (μ A * (cost + 5) + 5)
      (fun A' c' => Inv A' c' ∧ ¬ (A'.v x).toInt < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro c h
    by_cases hc : (A.v x).toInt < 0
    · obtain ⟨t1, A1, c1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A c h hc
      obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl c1 p1
      refine ⟨t1 + 5 + t2, A2, c2, HExec.loopT x body A c A1 c1 A2 c2 t1 t2 hc E1 E2, p2, ?_⟩
      have : μ A1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ A1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ⟨5, A, c, HExec.loopF _ _ _ _ hc, ⟨h, hc⟩, by omega⟩

theorem cC_m1 : cC (-1) = 6 := by decide
theorem cC_0 : cC 0 = 2 := by decide
theorem cC_1 : cC 1 = 4 := by decide
theorem cA_le (t : Fin NA) : cA t ≤ 30 := by revert t; decide

theorem bnat_size_le (d : ℤ) : ∀ n : ℕ, (bnat d n).size ≤ 2 * Nat.log 2 n + 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [bnat_zero, Stmt.size]
    | k + 1 =>
      have h := ih ((k + 1) / 2) (by omega)
      rw [bnat_succ]
      by_cases hk : (k + 1) / 2 = 0
      · have : k = 0 := by omega
        subst this; simp [Stmt.size, bnat_zero]
      · have hl : Nat.log 2 ((k + 1) / 2) = Nat.log 2 (k + 1) - 1 := Nat.log_div_base 2 (k + 1)
        have hl1 : 1 ≤ Nat.log 2 (k + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
        split_ifs <;> simp only [Stmt.size] <;> omega

theorem cC_le (k : ℤ) : cC k ≤ 2 * Nat.log 2 k.natAbs + 7 := by
  unfold cC bconst
  split_ifs with h
  · have := bnat_size_le 0 k.toNat
    have e : k.toNat = k.natAbs := by omega
    simp only [Stmt.size]; rw [e] at this ⊢; omega
  · have := bnat_size_le 0 (-k).toNat
    have e : (-k).toNat = k.natAbs := by omega
    simp only [Stmt.size]; rw [e] at this ⊢; omega

theorem setc_toInt {k : ℤ} (h0 : 0 ≤ k) (h : k < 2 ^ (w - 1)) : (BitVec.ofInt w k).toInt = k :=
  toInt_iv_nat h0 h

def ltS (x y r d : Fin NV) : HS :=
  .ite x (.ite y (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) (.setc r (-1)))
    (.ite y (.setc r 0) (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))))

def eqS (x y r d u : Fin NV) : HS :=
  .seq (.sub d x y) (.ite d (.setc r 0)
    (.seq (.setc u 0) (.seq (.sub u u d) (.ite u (.setc r 0) (.setc r (-1))))))

def bTrue (w : ℕ) : BitVec w := BitVec.ofInt w (-1)
def bFalse (w : ℕ) : BitVec w := BitVec.ofInt w 0

theorem ltS_runs (x y r d : Fin NV) (A : St w) (c : ℕ) :
    Runs E (ltS x y r d) A c 40 (fun A' c' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue w else bFalse w) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e ∧ c' = c) := by
  set P : St w → ℕ → Prop := fun A' c' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue w else bFalse w) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e ∧ c' = c with hP
  have hsub : ((A.v x).toInt < 0 ↔ (A.v y).toInt < 0) →
      Runs E (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) A c 20 P := by
    intro hs
    have hd := toInt_sub_same_sign hs
    set A1 := A.setv d (A.v x - A.v y) with hA1
    have hA1d : (A1.v d).toInt = (A.v x).toInt - (A.v y).toInt := by simp [A1, hd]
    by_cases hlt : (A.v x).toInt < (A.v y).toInt
    · refine ⟨1 + (cC (-1) + 1), A1.setv r (BitVec.ofInt w (-1)), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c)
          (HExec.iteT _ _ _ _ _ _ _ _ (by rw [hA1d]; omega) (HExec.setc r (-1) A1 c)), ?_,
          by norm_num [cC_m1]⟩
      refine ⟨by simp [if_pos hlt, bTrue], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl, rfl⟩
    · refine ⟨1 + (cC 0 + 5), A1.setv r (BitVec.ofInt w 0), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c)
          (HExec.iteF _ _ _ _ _ _ _ _ (by rw [hA1d]; omega) (HExec.setc r 0 A1 c)), ?_,
          by norm_num [cC_0]⟩
      refine ⟨by simp [if_neg hlt, bFalse], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl, rfl⟩
  unfold ltS
  by_cases hx : (A.v x).toInt < 0 <;> by_cases hy : (A.v y).toInt < 0
  · exact (Runs.iteT' hx (Runs.iteT' hy (hsub (by tauto)))).mono (by omega) (fun _ _ h => h)
  · refine (Runs.iteT' hx (Runs.iteF' hy (Runs.prim (HExec.setc r (-1) A c)))).mono
      (by norm_num [cC_m1]) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨by simp [if_pos (show (A.v x).toInt < (A.v y).toInt by omega), bTrue],
      fun z hz _ => by simp [hz], rfl, rfl, rfl⟩
  · refine (Runs.iteF' hx (Runs.iteT' hy (Runs.prim (HExec.setc r 0 A c)))).mono
      (by norm_num [cC_0]) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨by simp [if_neg (show ¬ (A.v x).toInt < (A.v y).toInt by omega), bFalse],
      fun z hz _ => by simp [hz], rfl, rfl, rfl⟩
  · exact (Runs.iteF' hx (Runs.iteF' hy (hsub (by tauto)))).mono (by omega) (fun _ _ h => h)

theorem bv_eq_of_sub {x y : BitVec w} (h1 : ¬ (x - y).toInt < 0)
    (h2 : ¬ (BitVec.ofInt w 0 - (x - y)).toInt < 0) : x = y := by
  set D := x - y with hD
  have hD0 : D = 0 := by
    by_contra hne
    apply h2
    have hlt : 0 < D.toInt := by
      rcases lt_or_eq_of_le (not_lt.mp h1) with h | h
      · exact h
      · exact absurd (BitVec.toInt_inj.mp (by rw [← h]; simp)) hne
    rw [show BitVec.ofInt w 0 = 0 by simp, zero_sub, BitVec.toInt_neg]
    have hlt2 := BitVec.toInt_lt (x := D)
    rcases w with _ | w
    · simp at hlt hlt2; omega
    · have h2' : (2:ℤ) ^ (w + 1) = 2 * 2 ^ w := by ring
      rw [Int.bmod_eq_of_le_mul_two] <;> simp only [Nat.add_sub_cancel] at hlt2 <;> push_cast <;> omega
  exact sub_eq_zero.mp hD0

theorem eqS_runs (x y r d u : Fin NV) (hdu : d ≠ u) (A : St w) (c : ℕ) :
    Runs E (eqS x y r d u) A c 40 (fun A' c' =>
      A'.v r = (if A.v x = A.v y then bTrue w else bFalse w) ∧
      (∀ z, z ≠ r → z ≠ d → z ≠ u → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e ∧ c' = c) := by
  unfold eqS
  set A1 := A.setv d (A.v x - A.v y) with hA1
  have hA1d : A1.v d = A.v x - A.v y := by simp [A1]
  by_cases h1 : (A1.v d).toInt < 0
  · have hne : A.v x ≠ A.v y := by
      intro he; rw [hA1d, he, BitVec.sub_self] at h1; simp at h1
    refine ⟨1 + (cC 0 + 1), A1.setv r (BitVec.ofInt w 0), c,
      HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c)
        (HExec.iteT _ _ _ _ _ _ _ _ h1 (HExec.setc r 0 A1 c)), ?_, by norm_num [cC_0]⟩
    exact ⟨by simp [if_neg hne, bFalse], fun z hz hz' _ => by simp [A1, hz, hz'], rfl, rfl, rfl⟩
  · set A2 := A1.setv u (BitVec.ofInt w 0) with hA2
    set A3 := A2.setv u (A2.v u - A2.v d) with hA3
    have hA3u : A3.v u = BitVec.ofInt w 0 - (A.v x - A.v y) := by
      simp [A3, A2, A1, hdu]
    by_cases h2 : (A3.v u).toInt < 0
    · have hne : A.v x ≠ A.v y := by
        intro he; rw [hA3u, he, BitVec.sub_self] at h2; simp at h2
      refine ⟨1 + ((cC 0 + (1 + (cC 0 + 1))) + 5), A3.setv r (BitVec.ofInt w 0), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c) (HExec.iteF _ _ _ _ _ _ _ _ h1
          (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.setc u 0 A1 c)
            (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub u u d A2 c)
            (HExec.iteT _ _ _ _ _ _ _ _ h2 (HExec.setc r 0 A3 c))))), ?_, by norm_num [cC_0]⟩
      exact ⟨by simp [if_neg hne, bFalse],
        fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''], rfl, rfl, rfl⟩
    · have he : A.v x = A.v y := bv_eq_of_sub (by rwa [hA1d] at h1) (by rwa [hA3u] at h2)
      refine ⟨1 + ((cC 0 + (1 + (cC (-1) + 5))) + 5), A3.setv r (BitVec.ofInt w (-1)), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c) (HExec.iteF _ _ _ _ _ _ _ _ h1
          (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.setc u 0 A1 c)
            (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub u u d A2 c)
            (HExec.iteF _ _ _ _ _ _ _ _ h2 (HExec.setc r (-1) A3 c))))), ?_,
        by norm_num [cC_0, cC_m1]⟩
      exact ⟨by simp [if_pos he, bTrue],
        fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''], rfl, rfl, rfl⟩

def forLoop (i n cv one : Fin NV) (body : HS) : HS :=
  .seq (.setc one 1) (.seq (.setc i 0) (.seq (.sub cv i n)
    (.loop cv (.seq body (.seq (.add i i one) (.sub cv i n))))))

theorem forLoop_runs (i n cv one : Fin NV) (hin : i ≠ n) (hicv : i ≠ cv) (hione : i ≠ one)
    (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (body : HS) (N cost : ℕ) (hN : (N : ℤ) < 2 ^ (w - 1))
    (Inv : ℕ → St w → ℕ → Prop)
    (hframe : ∀ k A c (x : Fin NV) (u : BitVec w), (x = i ∨ x = cv ∨ x = one) → Inv k A c →
      Inv k (A.setv x u) c)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → (A.v i).toInt = k → A.v one = 1 →
      (A.v n).toInt = N →
      Runs E body A c cost (fun A' c' => Inv (k + 1) A' c' ∧ A'.v i = A.v i ∧ A'.v n = A.v n ∧
        A'.v one = A.v one)) :
    ∀ A c, Inv 0 A c → (A.v n).toInt = N →
      Runs E (forLoop i n cv one body) A c (N * (cost + 7) + 12)
        (fun A' c' => Inv N A' c' ∧ (A'.v n).toInt = N) := by
  intro A c h0 hn0
  have hN0 : (0 : ℤ) ≤ N := by positivity
  let Inv' : ℕ → St w → ℕ → Prop := fun k B d =>
    Inv k B d ∧ (B.v i).toInt = k ∧ B.v one = 1 ∧ (B.v n).toInt = N ∧ (B.v cv).toInt = k - N
  have hloop := hloop_count' (E := E) cv (.seq body (.seq (.add i i one) (.sub cv i n))) N
    (cost + 2) Inv' (fun k B d _ h => h.2.2.2.2) (by
      intro k hk B d ⟨hI, hi, hone, hn, _⟩
      refine Runs.seq (hstep k hk B d hI hi hone hn) ?_
      rintro B1 d1 ⟨hI1, hi1, hn1, hone1⟩
      refine Runs.step' (HExec.add i i one B1 d1) ((Runs.prim (HExec.sub cv i n _ d1)).mono le_rfl ?_)
        le_rfl
      rintro B2 d2 ⟨rfl, rfl⟩
      have hvi : ((B1.v i) + B1.v one).toInt = (k : ℤ) + 1 := by
        rw [hone1, hone, hi1]
        exact toInt_add_one hi (by omega)
      refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl) hI1), ?_, ?_,
        ?_, ?_⟩
      · simp only [St.setv_v, if_neg hicv, if_true]; push_cast; exact hvi
      · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm]; rw [hone1, hone]
      · simp only [St.setv_v, if_neg hncv, if_neg hin.symm]; rw [hn1, hn]
      · simp only [St.setv_v, if_true, if_neg hin.symm]
        rw [toInt_sub_same_sign (by rw [hn1, hn, hvi]; constructor <;> intro h <;> omega), hn1, hn,
          hvi]
        push_cast; ring)
  refine Runs.step (HExec.setc one 1 A c) (Runs.step (HExec.setc i 0 _ c)
    (Runs.step (HExec.sub cv i n _ c) ((hloop _ c ?_).mono le_rfl ?_))) |>.mono ?_ (fun _ _ h => h)
  · refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl)
      (hframe _ _ _ _ _ (Or.inr (Or.inr rfl)) h0)), ?_, ?_, ?_, ?_⟩
    · simp only [St.setv_v, if_neg hicv, if_true]; simp
    · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm, if_true]; exact iv_one w
    · simp only [St.setv_v, if_neg hncv, if_neg hin.symm, if_neg hnone]; exact hn0
    · simp only [St.setv_v, if_true, if_neg hin.symm, if_neg hnone, if_neg hione]
      rw [toInt_sub_same_sign (by simp; omega)]; simp [hn0]
  · rintro B d ⟨hI, -, -, hn, -⟩; exact ⟨hI, hn⟩
  · rw [cC_1, cC_0]; nlinarith

def copyArr (t t' : Fin NA) (i n cv one x : Fin NV) : HS :=
  forLoop i n cv one (.seq (.aget x t i) (.aset t' i x))

theorem Win.mono {k l : ℕ} (h : Win w l) (hkl : k ≤ l) : Win w k := by
  unfold Win at *; omega

theorem copyArr_runs (t t' : Fin NA) (htt : t ≠ t') (i n cv one x : Fin NV) (hin : i ≠ n)
    (hicv : i ≠ cv) (hione : i ≠ one) (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (hxi : x ≠ i) (hxn : x ≠ n) (hxone : x ≠ one)
    (N : ℕ) (hN : (N : ℤ) < 2 ^ (w - 1)) (hW : Win w N) (A : St w) (c : ℕ)
    (hn : (A.v n).toInt = N) :
    Runs E (copyArr t t' i n cv one x) A c (N * 67 + 12) (fun A' c' =>
      c' = c ∧ A'.e = A.e ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → A'.v z = A.v z) ∧
      (∀ s, s ≠ t' → A'.a s = A.a s) ∧
      (∀ l, A'.a t' l = if l < N then A.a t l else A.a t' l)) := by
  let Inv : ℕ → St w → ℕ → Prop := fun k B d =>
    d = c ∧ B.e = A.e ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → B.v z = A.v z) ∧
      (∀ s, s ≠ t' → B.a s = A.a s) ∧ (∀ l, B.a t' l = if l < k then A.a t l else A.a t' l)
  have H := forLoop_runs (E := E) i n cv one hin hicv hione hncv hnone hcvone
    (.seq (.aget x t i) (.aset t' i x)) N 60 hN Inv ?_ ?_ A c
    ⟨rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun l => by simp⟩ hn
  · refine H.mono (by omega) ?_
    rintro B d ⟨hI, -⟩; exact hI
  · rintro k B d y u hy ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, fun z a b e f => ?_, h4, h5⟩
    simp only [St.setv_v]
    rw [if_neg (by rintro rfl; rcases hy with rfl | rfl | rfl <;> contradiction)]
    exact h3 z a b e f
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi _ hnB
    have h0 : 0 ≤ (B.v i).toInt := by rw [hi]; positivity
    have hnat : B.nat i = k := by unfold St.nat; rw [hi]; simp
    have hw : Win w (B.nat i) := by rw [hnat]; exact hW.mono hk.le
    have h0' : 0 ≤ ((B.setv x (B.a t (B.nat i))).v i).toInt := by
      simp only [St.setv_v, if_neg hxi.symm]; exact h0
    have hnat' : (B.setv x (B.a t (B.nat i))).nat i = k := by
      unfold St.nat; simp only [St.setv_v, if_neg hxi.symm]; rw [hi]; simp
    have hw' : Win w ((B.setv x (B.a t (B.nat i))).nat i) := by
      rw [hnat']; exact hW.mono hk.le
    refine Runs.step' (HExec.aget x t i B d h0 hw)
      ((Runs.prim (HExec.aset t' i x _ d h0' hw')).mono (k' := 30) (cA_le t') ?_)
      (by have := cA_le t; omega)
    rintro B2 d2 ⟨rfl, rfl⟩
    refine ⟨⟨h1, h2, fun z a b e f => ?_, fun s hs => ?_, fun l => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.seta_v, St.setv_v, if_neg f]; exact h3 z a b e f
    · funext l; simp only [St.seta_a, St.setv_a, hs, false_and, if_false]; rw [h4 s hs]
    · rw [St.seta_a, hnat']
      simp only [St.setv_a, true_and, St.setv_v, if_true, hnat]
      by_cases hl : l = k
      · subst hl; rw [if_pos rfl, if_pos (by omega), h4 t htt]
      · rw [if_neg hl, h5 l]
        by_cases hlk : l < k
        · rw [if_pos hlk, if_pos (by omega)]
        · rw [if_neg hlk, if_neg (by omega)]
    · simp only [St.seta_v, St.setv_v, if_neg hxi.symm]
    · simp only [St.seta_v, St.setv_v, if_neg hxn.symm]
    · simp only [St.seta_v, St.setv_v, if_neg hxone.symm]

def sumHS : HS :=
  .seq (.setc 4 0) (.seq (.eget 1 4) (.seq (.setc 6 0)
    (.seq (forLoop 0 1 2 3 (.seq (.add 4 0 3) (.seq (.eget 5 4) (.add 6 6 5))))
      (.seq (.setc 4 0) (.eset 4 6)))))

theorem sumHS_evalFree : sumHS.EvalFree := by
  simp [sumHS, forLoop, HS.EvalFree]

theorem loadWords_nat (w : ℕ) (ws : List ℤ) (k : ℕ) :
    loadWords w ws (k : ℤ) = BitVec.ofInt w (ws.getD k 0) := by
  simp [loadWords]

theorem sumHS_runs (xs : List ℤ) (hn : (xs.length : ℤ) + 1 < 2 ^ (w - 1)) (c : ℕ) :
    Runs E sumHS (St.init (loadWords w ((xs.length : ℤ) :: xs))) c (10 * xs.length + 20)
      (fun A' _ => A'.e 0 = BitVec.ofInt w xs.sum) := by
  set N := xs.length with hNdef
  set A0 := St.init (loadWords w ((N : ℤ) :: xs)) with hA0
  have he0 : ∀ k : ℕ, A0.e k = BitVec.ofInt w (((N : ℤ) :: xs).getD k 0) := fun k =>
    loadWords_nat w _ k

  set A1 := A0.setv 4 (BitVec.ofInt w 0)
  have hp1 : 0 ≤ (A1.v 4).toInt := by simp [A1]
  have hp1n : A1.nat 4 = 0 := by simp [A1, St.nat]
  set A2 := A1.setv 1 (A1.e (A1.nat 4))
  set A3 := A2.setv 6 (BitVec.ofInt w 0)
  have hn3 : (A3.v 1).toInt = N := by
    simp only [A3, A2, St.setv_v, hp1n]
    simp only [Fin.isValue, Fin.reduceEq, if_false, if_true, A1, St.setv_e, he0, List.getD_cons_zero]
    exact toInt_iv_nat (by positivity) (by omega)
  let Inv : ℕ → St w → ℕ → Prop := fun k B _ =>
    B.e = A0.e ∧ B.v 6 = BitVec.ofInt w (xs.take k).sum
  have hL := forLoop_runs (E := E) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.add 4 0 3) (.seq (.eget 5 4) (.add 6 6 5))) N 3 (by omega)
    Inv ?_ ?_ A3 c ⟨rfl, by simp [A3]⟩ hn3
  · refine Runs.step' (HExec.setc 4 0 A0 c) (Runs.step' (HExec.eget 1 4 A1 c hp1)
      (Runs.step' (HExec.setc 6 0 A2 c) (Runs.seq' (k2 := 3) hL ?_ le_rfl) le_rfl) le_rfl) ?_
    · rintro B d ⟨⟨hBe, hBacc⟩, -⟩
      have hq : 0 ≤ ((B.setv 4 (BitVec.ofInt w 0)).v 4).toInt := by simp
      refine Runs.step' (HExec.setc 4 0 B d) ((Runs.prim (HExec.eset 4 6 _ d hq)).mono
        le_rfl ?_) (by simp [cC_0])
      rintro B' d' ⟨rfl, rfl⟩
      have : (B.setv 4 (BitVec.ofInt w 0)).nat 4 = 0 := by simp [St.nat]
      simp only [this, St.sete_e, if_true, St.setv_v, Fin.isValue, Fin.reduceEq, if_false, hBacc,
        hNdef, List.take_length]
    · simp only [cC_0]; omega
  · rintro k B d y u hy ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [St.setv_v]
    rw [if_neg (by rcases hy with rfl | rfl | rfl <;> decide)]; exact h2
  · intro k hk B d ⟨h1, h2⟩ hi hone _
    set B1 := B.setv 4 (B.v 0 + B.v 3)
    have hp : (B1.v 4).toInt = (k : ℤ) + 1 := by
      simp only [B1, St.setv_v, if_true, hone]; exact toInt_add_one hi (by omega)
    have hp0 : 0 ≤ (B1.v 4).toInt := by rw [hp]; positivity
    have hpn : B1.nat 4 = k + 1 := by unfold St.nat; rw [hp]; omega
    refine Runs.step' (HExec.add 4 0 3 B d) (Runs.step' (HExec.eget 5 4 B1 d hp0)
      ((Runs.prim (HExec.add 6 6 5 _ d)).mono (le_refl _) ?_) le_rfl) le_rfl
    rintro B' d' ⟨rfl, rfl⟩
    have hx : B1.e (B1.nat 4) = BitVec.ofInt w xs[k] := by
      rw [hpn]; simp only [B1, St.setv_e, h1, he0, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ hk]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [B1, h1]
    · simp only [St.setv_v, if_true, Fin.isValue, Fin.reduceEq, if_false, hx]
      simp only [B1, St.setv_v, Fin.isValue, Fin.reduceEq, if_false, h2]
      rw [List.sum_take_succ _ _ hk, ← iv_add]
    · simp [B1]
    · simp [B1]
    · simp [B1]

theorem sum_example (w : ℕ) (xs : List ℤ) (hn : (xs.length : ℤ) + 1 < 2 ^ (w - 1)) (ω : Coins) :
    ∃ m, exec (sumHS.prog.map unbase) ω (10 * xs.length + 20 + 1) 0 0
        (loadWords w ((xs.length : ℤ) :: xs)) = some m ∧ m 0 = BitVec.ofInt w xs.sum := by
  have hw : 0 < w := by
    rcases w with _ | w
    · simp at hn; omega
    · omega
  have H := sumHS_runs (E := ⟨0, fun _ => 0, ω⟩) xs hn 0
  obtain ⟨m', A', c', hP, R, hrun⟩ := H.run_exec hw sumHS_evalFree _ (Rep.loadWords w _)
  refine ⟨m', hrun, ?_⟩
  have := R.2.2 0
  simp only [Nat.cast_zero] at this
  rw [this, hP]

theorem draw_lt (u : unitInterval) {M : ℕ} (hM : 0 < M) : draw u M < M := by
  unfold draw; omega

theorem cval_toNat (E : Env) {w : ℕ} (c : ℕ) (v : BitVec w) (hv : 0 < v.toNat) :
    (cval E c v).toNat = draw (E.ω c) v.toNat ∧ draw (E.ω c) v.toNat < v.toNat := by
  have h1 := draw_lt (E.ω c) hv
  have h2 := v.isLt
  refine ⟨?_, h1⟩
  unfold cval; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem oval_toNat (E : Env) {w : ℕ} (v : BitVec w) (h0 : 0 ≤ v.toInt) (hN : v.toInt < E.N)
    (hf : E.f v.toInt.toNat < 2 ^ w) : (oval E v).toNat = E.f v.toInt.toNat := by
  unfold oval; rw [if_pos ⟨h0, hN⟩, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]

theorem Runs.run_le (hw : 0 < w) {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧
      ∀ T, k + 1 ≤ T → oexec E.N E.f s.prog E.ω T 0 c m = some m' := by
  obtain ⟨m', A', c', p, R, H⟩ := h.run hw m hm
  exact ⟨m', A', c', p, R, fun T hT => oexec_mono E _ _ _ _ _ _ H T hT⟩

end RS3_RR


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

variable {w : ℕ} {E : Env}

abbrev nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_add (a b : ℕ) : nv w a + nv w b = nv w (a + b) := by
  rw [← iv_add]; rfl

theorem nv_mul (a b : ℕ) : nv w a * nv w b = nv w (a * b) := by
  rw [← iv_mul]; rfl

theorem nv_sub (a b : ℕ) (h : b ≤ a) : nv w a - nv w b = nv w (a - b) := by
  rw [← iv_sub]; congr 1; push_cast [Nat.cast_sub h]; ring

theorem nv_toInt {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) h

theorem nv_toNat {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  rw [toNat_iv (by positivity) (by linarith)]; simp

theorem nv_udiv {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    nv w a / nv w b = nv w (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, nv_toNat ha, nv_toNat hb, nv_toNat]
  have : ((a / b : ℕ) : ℤ) ≤ a := by exact_mod_cast Nat.div_le_self a b
  linarith

theorem nv_umod {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    nv w a % nv w b = nv w (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, nv_toNat ha, nv_toNat hb, nv_toNat]
  have : ((a % b : ℕ) : ℤ) ≤ a := by exact_mod_cast Nat.mod_le a b
  linarith

theorem nv_lt_iff {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    (nv w a - nv w b).toInt < 0 ↔ a < b := by
  rw [sub_toInt_lt (by rw [nv_toInt ha]; positivity) (by rw [nv_toInt hb]; positivity),
    nv_toInt ha, nv_toInt hb]
  exact_mod_cast Iff.rfl

theorem nv_nonneg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : 0 ≤ (nv w a).toInt := by
  rw [nv_toInt ha]; positivity

theorem nv_not_neg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : ¬ (nv w a).toInt < 0 := by
  rw [nv_toInt ha]; omega

theorem nv_ofNat (a : ℕ) : BitVec.ofNat w a = nv w a := by
  simp [nv, iv, BitVec.ofInt_natCast]

theorem natv {A : St w} {x : Fin NV} {a : ℕ} (h : A.v x = nv w a) (ha : (a : ℤ) < 2 ^ (w - 1)) :
    A.nat x = a := by
  unfold St.nat; rw [h, nv_toInt ha]; simp

theorem Runs.bind {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P) :
    Runs E (.seq s1 s2) A c (k1 + k2) P :=
  Runs.seq h1 (fun _ _ h => h.1 ▸ h.2 ▸ h2)

theorem Runs.bind' {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P)
    (hk : k1 + k2 ≤ k) : Runs E (.seq s1 s2) A c k P :=
  (Runs.bind h1 h2).mono hk (fun _ _ h => h)

theorem Runs.last {s : HS} {A A1 : St w} {c c1 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s A c k (fun B d => B = A1 ∧ d = c1)) (hP : P A1 c1) : Runs E s A c k P :=
  h1.mono le_rfl (fun _ _ h => h.1 ▸ h.2 ▸ hP)

theorem r_setc (x : Fin NV) (k : ℤ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (cC k) (fun B d => B = A.setv x (BitVec.ofInt w k) ∧ d = c) :=
  Runs.prim (HExec.setc x k A c)

theorem r_setn (x : Fin NV) (k : ℕ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (2 * Nat.log 2 k + 7) (fun B d => B = A.setv x (nv w k) ∧ d = c) :=
  (Runs.prim (HExec.setc x k A c)).mono (by have := cC_le (k : ℤ); simpa using this)
    (fun _ _ h => h)

theorem r_mov (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mov x y) A c 2 (fun B d => B = A.setv x (A.v y) ∧ d = c) :=
  Runs.prim (HExec.mov x y A c)

theorem r_add (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.add x y z) A c 1 (fun B d => B = A.setv x (A.v y + A.v z) ∧ d = c) :=
  Runs.prim (HExec.add x y z A c)

theorem r_sub (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.sub x y z) A c 1 (fun B d => B = A.setv x (A.v y - A.v z) ∧ d = c) :=
  Runs.prim (HExec.sub x y z A c)

theorem r_mul (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mul x y z) A c 1 (fun B d => B = A.setv x (A.v y * A.v z) ∧ d = c) :=
  Runs.prim (HExec.mul x y z A c)

theorem r_udiv (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.udiv x y z) A c 1 (fun B d => B = A.setv x (A.v y / A.v z) ∧ d = c) :=
  Runs.prim (HExec.udiv x y z A c)

theorem r_umod (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.umod x y z) A c 1 (fun B d => B = A.setv x (A.v y % A.v z) ∧ d = c) :=
  Runs.prim (HExec.umod x y z A c)

theorem r_orc (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.orc x y) A c 1 (fun B d => B = A.setv x (oval E (A.v y)) ∧ d = c) :=
  Runs.prim (HExec.orc x y A c)

theorem r_coin (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.coin x y) A c 1 (fun B d => B = A.setv x (cval E c (A.v y)) ∧ d = c + 1) :=
  Runs.prim (HExec.coin x y A c)

theorem r_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aget x t i) A c 30 (fun B d => B = A.setv x (A.a t k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aget (E := E) x t i A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_aset (t : Fin NA) (i y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aset t i y) A c 30 (fun B d => B = A.seta t k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aset (E := E) t i y A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_eget (x p : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eget x p) A c 1 (fun B d => B = A.setv x (A.e k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eget (E := E) x p A c h0
  rw [hn] at this
  exact Runs.prim this

theorem r_eset (p y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eset p y) A c 1 (fun B d => B = A.sete k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eset (E := E) p y A c h0
  rw [hn] at this
  exact Runs.prim this

def VFr (A B : St w) (S : List (Fin NV)) : Prop := ∀ x, x ∉ S → B.v x = A.v x

def AFr (A B : St w) (S : List (Fin NA)) : Prop := ∀ t, t ∉ S → B.a t = A.a t

theorem VFr.refl (A : St w) (S : List (Fin NV)) : VFr A A S := fun _ _ => rfl
theorem AFr.refl (A : St w) (S : List (Fin NA)) : AFr A A S := fun _ _ => rfl

theorem VFr.setv {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (x : Fin NV) (hx : x ∈ S)
    (u : BitVec w) : VFr A (B.setv x u) S := by
  intro y hy
  simp only [St.setv_v]
  rw [if_neg (by rintro rfl; exact hy hx)]
  exact h y hy

theorem VFr.seta {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (t : Fin NA) (k : ℕ)
    (u : BitVec w) : VFr A (B.seta t k u) S := h

theorem VFr.sete {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (k : ℕ)
    (u : BitVec w) : VFr A (B.sete k u) S := h

theorem AFr.setv {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (x : Fin NV)
    (u : BitVec w) : AFr A (B.setv x u) S := h

theorem AFr.sete {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (k : ℕ)
    (u : BitVec w) : AFr A (B.sete k u) S := h

theorem AFr.seta {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (t : Fin NA) (ht : t ∈ S)
    (k : ℕ) (u : BitVec w) : AFr A (B.seta t k u) S := by
  intro s hs
  funext l
  simp only [St.seta_a]
  rw [if_neg (by rintro ⟨rfl, -⟩; exact hs ht)]
  exact congrFun (h s hs) l

theorem VFr.trans {A B C : St w} {S : List (Fin NV)} (h1 : VFr A B S) (h2 : VFr B C S) :
    VFr A C S := fun x hx => (h2 x hx).trans (h1 x hx)

theorem AFr.trans {A B C : St w} {S : List (Fin NA)} (h1 : AFr A B S) (h2 : AFr B C S) :
    AFr A C S := fun x hx => (h2 x hx).trans (h1 x hx)

theorem VFr.mono {A B : St w} {S S' : List (Fin NV)} (h : VFr A B S) (hS : S ⊆ S') :
    VFr A B S' := fun x hx => h x (fun h' => hx (hS h'))

theorem AFr.mono {A B : St w} {S S' : List (Fin NA)} (h : AFr A B S) (hS : S ⊆ S') :
    AFr A B S' := fun x hx => h x (fun h' => hx (hS h'))

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

def st (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) : ℕ := (l.filter fun x => key x < v).length

def blk (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) : List ℕ := l.filter fun x => key x = v

def FM (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) : List ℕ := (List.range V).flatMap (blk l key)

theorem st_succ (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) :
    st l key (v + 1) = st l key v + (blk l key v).length := by
  unfold st blk
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases h1 : key a < v
    · have h2 : key a < v + 1 := by omega
      have h3 : ¬ key a = v := by omega
      rw [if_pos (by simpa using h2), if_pos (by simpa using h1), if_neg (by simpa using h3)]
      simp only [List.length_cons]; omega
    · by_cases h2 : key a = v
      · have h4 : key a < v + 1 := by omega
        rw [if_pos (by simpa using h4), if_neg (by simpa using h1), if_pos (by simpa using h2)]
        simp only [List.length_cons]; omega
      · have h4 : ¬ key a < v + 1 := by omega
        rw [if_neg (by simpa using h4), if_neg (by simpa using h1), if_neg (by simpa using h2)]
        exact ih

theorem st_zero (l : List ℕ) (key : ℕ → ℕ) : st l key 0 = 0 := by simp [st]

theorem st_mono (l : List ℕ) (key : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : st l key a ≤ st l key b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [st_succ]; have := ih (by omega); omega
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

theorem st_full (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (h : ∀ x ∈ l, key x < V) :
    st l key V = l.length := by
  unfold st; rw [List.filter_eq_self.mpr (fun x hx => by simpa using h x hx)]

theorem FM_succ (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) :
    FM l key (V + 1) = FM l key V ++ blk l key V := by
  simp [FM, List.range_succ, List.flatMap_append]

theorem FM_length (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) : (FM l key V).length = st l key V := by
  induction V with
  | zero => simp [FM, st]
  | succ V ih => rw [FM_succ, List.length_append, ih, st_succ]

theorem blk_take_succ (l : List ℕ) (key : ℕ → ℕ) (v p : ℕ) (hp : p < l.length) :
    blk (l.take (p + 1)) key v =
      blk (l.take p) key v ++ (if key l[p] = v then [l[p]] else []) := by
  unfold blk
  rw [List.take_add_one, List.getElem?_eq_getElem hp, List.filter_append]
  congr 1
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

theorem blk_take_length_le (l : List ℕ) (key : ℕ → ℕ) (v p : ℕ) :
    (blk (l.take p) key v).length ≤ (blk l key v).length := by
  unfold blk
  exact (List.take_sublist p l).filter _ |>.length_le

theorem blk_take_length_lt (l : List ℕ) (key : ℕ → ℕ) (p : ℕ) (hp : p < l.length) :
    (blk (l.take p) key (key l[p])).length < (blk l key (key l[p])).length := by
  have h1 := blk_take_length_le l key (key l[p]) (p + 1)
  rw [blk_take_succ l key _ p hp, if_pos rfl, List.length_append] at h1
  simp at h1; omega

theorem blk_take_full (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) :
    blk (l.take l.length) key v = blk l key v := by
  rw [List.take_length]

theorem count_FM (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (a : ℕ) :
    (FM l key V).count a = if key a < V then l.count a else 0 := by
  induction V with
  | zero => simp [FM]
  | succ V ih =>
    rw [FM_succ, List.count_append, ih]
    have hf : List.count a (blk l key V) = if key a = V then l.count a else 0 := by
      unfold blk
      split_ifs with hh
      · exact List.count_filter (by simpa using hh)
      · rw [List.count_eq_zero]; intro hm; simp at hm; exact hh hm.2
    rw [hf]
    by_cases h : key a < V
    · have : key a ≠ V := by omega
      simp [h, this, show key a < V + 1 by omega]
    · by_cases h' : key a = V
      · simp [h, h']
      · simp [h, h', show ¬ key a < V + 1 by omega]

theorem FM_perm (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (h : ∀ x ∈ l, key x < V) :
    (FM l key V).Perm l := by
  rw [List.perm_iff_count]
  intro a
  rw [count_FM]
  split_ifs with ha
  · rfl
  · symm; rw [List.count_eq_zero]; intro hm; exact ha (h a hm)

theorem getD_append_left' (l1 l2 : List ℕ) (q : ℕ) (h : q < l1.length) :
    (l1 ++ l2).getD q 0 = l1.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (l1 l2 : List ℕ) (q : ℕ) (h : l1.length ≤ q) :
    (l1 ++ l2).getD q 0 = l2.getD (q - l1.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem FM_getD_of_blocks {α : Type} (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (enc : ℕ → α)
    (out : ℕ → α)
    (hb : ∀ v < V, ∀ r < (blk l key v).length, out (st l key v + r) = enc ((blk l key v).getD r 0)) :
    ∀ q < st l key V, out q = enc ((FM l key V).getD q 0) := by
  induction V with
  | zero => intro q hq; simp [st] at hq
  | succ V ih =>
    intro q hq
    rw [FM_succ]
    by_cases hq' : q < st l key V
    · rw [getD_append_left' _ _ _ (by rw [FM_length]; exact hq')]
      exact ih (fun v hv r hr => hb v (by omega) r hr) q hq'
    · rw [getD_append_right' _ _ _ (by rw [FM_length]; omega), FM_length]
      rw [st_succ] at hq
      have := hb V (by omega) (q - st l key V) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact this

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

variable {w : ℕ} {E : Env}

theorem v_of_toInt {B : St w} {x : Fin NV} {k : ℕ} (h : (B.v x).toInt = k) : B.v x = nv w k := by
  rw [← iv_toInt (B.v x), h]

theorem win_lt {k : ℕ} (h : Win w k) : (k : ℤ) < 2 ^ (w - 1) := by
  unfold Win at h
  have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

theorem win_lt' {k : ℕ} (h : Win w k) : (k : ℤ) + 1 < 2 ^ (w - 1) := by
  unfold Win at h
  have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

theorem nv_zero_eq : BitVec.ofInt w 0 = nv w 0 := by simp [nv, iv]

theorem nv_one_eq : (1 : BitVec w) = nv w 1 := by rw [nv, Nat.cast_one, iv_one]

def csS : List (Fin NV) := [20, 22, 23, 32, 33, 34, 35, 36]

def csClear (CNT : Fin NA) (VV : Fin NV) : HS :=
  forLoop 20 VV 22 23 (.seq (.setc 32 0) (.aset CNT 20 32))

def csCount (KEY IN CNT : Fin NA) (nV : Fin NV) : HS :=
  forLoop 20 nV 22 23 (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.add 35 35 23) (.aset CNT 34 35)))))

def csPrefix (CNT : Fin NA) (VV : Fin NV) : HS :=
  .seq (.setc 36 0) (forLoop 20 VV 22 23 (.seq (.aget 35 CNT 20) (.seq (.aset CNT 20 36)
    (.add 36 36 35))))

def csPlace (KEY IN OUT CNT : Fin NA) (nV : Fin NV) : HS :=
  forLoop 20 nV 22 23 (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.aset OUT 35 33) (.seq (.add 35 35 23) (.aset CNT 34 35))))))

def csort (KEY IN OUT CNT : Fin NA) (nV VV : Fin NV) : HS :=
  .seq (csClear CNT VV) (.seq (csCount KEY IN CNT nV) (.seq (csPrefix CNT VV)
    (csPlace KEY IN OUT CNT nV)))

theorem notin_cs {x : Fin NV} (h : x ∉ csS) :
    (20 : Fin NV) ≠ x ∧ (22 : Fin NV) ≠ x ∧ (23 : Fin NV) ≠ x ∧ (32 : Fin NV) ≠ x ∧
      (33 : Fin NV) ≠ x ∧ (34 : Fin NV) ≠ x ∧ (35 : Fin NV) ≠ x ∧ (36 : Fin NV) ≠ x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h (by decide))

theorem frame_cs {x : Fin NV} (hx : x = 20 ∨ x = 22 ∨ x = 23) : x ∈ csS := by
  rcases hx with rfl | rfl | rfl <;> decide

section clear

theorem csClear_runs (CNT : Fin NA) (VV : Fin NV) (hVV : VV ∉ csS) (A : St w) (c V : ℕ)
    (hV : A.v VV = nv w V) (hW : Win w V) :
    Runs E (csClear CNT VV) A c (V * 39 + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
      AFr A B [CNT] ∧ ∀ v < V, B.a CNT v = nv w 0) := by
  have hVlt := win_lt hW
  obtain ⟨h20, h22, h23, h32, -, -, -, -⟩ := notin_cs hVV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [CNT] ∧ ∀ v < k, B.a CNT v = nv w 0
  have H := forLoop_runs (E := E) 20 VV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.setc 32 0) (.aset CNT 20 32)) V 32 hVlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    (by rw [hV, nv_toInt hVlt])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, h5⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi hone hn
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    refine Runs.bind' (r_setc 32 0 B d) (Runs.last (r_aset CNT 20 32 _ d (k := k)
      (by simp [hBi]) (win_lt hkW) hkW) ?_) (by rw [cC_0])
    refine ⟨⟨h1, h2, (h3.setv 32 (by decide) _).seta _ _ _,
      (h4.setv _ _).seta CNT (by simp) _ _, fun v hv => ?_⟩, by simp, by simp [h32.symm], by simp⟩
    simp only [St.seta_a, St.setv_a, St.setv_v, if_true, true_and]
    by_cases hvk : v = k
    · rw [if_pos hvk, nv_zero_eq]
    · rw [if_neg hvk]; exact h5 v (by omega)

end clear

theorem map_range_getElem (inp : ℕ → ℕ) (n k : ℕ) (hk : k < n) :
    ((List.range n).map inp)[k]'(by simpa using hk) = inp k := by simp

theorem all_keys (inp key : ℕ → ℕ) (n V : ℕ) (hkV : ∀ p < n, key (inp p) < V) :
    ∀ x ∈ (List.range n).map inp, key x < V := by
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact hkV p hp

theorem st_le_len (l : List ℕ) (key : ℕ → ℕ) (V v : ℕ) (hall : ∀ x ∈ l, key x < V) :
    st l key v ≤ l.length := by
  unfold st; exact List.length_filter_le _ _

theorem place_out_step {α : Type} (l : List ℕ) (key : ℕ → ℕ) (V k : ℕ) (hk : k < l.length)
    (hall : ∀ x ∈ l, key x < V) (enc : ℕ → α) (out : ℕ → α)
    (hout : ∀ v < V, ∀ r < (blk (l.take k) key v).length,
      out (st l key v + r) = enc ((blk (l.take k) key v).getD r 0)) :
    ∀ v < V, ∀ r < (blk (l.take (k + 1)) key v).length,
      (fun q => if q = st l key (key l[k]) + (blk (l.take k) key (key l[k])).length then enc l[k]
        else out q) (st l key v + r) = enc ((blk (l.take (k + 1)) key v).getD r 0) := by
  intro v hv r hr
  set v0 := key l[k] with hv0
  have hlt0 := blk_take_length_lt l key k hk
  rw [← hv0] at hlt0
  have hst0 := st_succ l key v0
  rw [blk_take_succ l key v k hk] at hr ⊢
  by_cases hvv : v0 = v
  · subst hvv
    rw [if_pos rfl] at hr ⊢
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hrr : r = (blk (l.take k) key v0).length
    · subst hrr
      simp only [if_true]
      rw [getD_append_right' _ _ _ le_rfl]; simp
    · have hrl : r < (blk (l.take k) key v0).length := by omega
      simp only [show ¬ (st l key v0 + r = st l key v0 + (blk (l.take k) key v0).length) by omega,
        if_false]
      rw [getD_append_left' _ _ _ hrl]
      exact hout v0 hv r hrl
  · rw [if_neg (show ¬ (key l[k] = v) from hvv)] at hr ⊢
    rw [List.append_nil] at hr ⊢
    have hne : st l key v + r ≠ st l key v0 + (blk (l.take k) key v0).length := by
      have hlen := blk_take_length_le l key v k
      rcases Nat.lt_or_gt_of_ne hvv with h | h
      ·
        have := st_mono l key (show v0 + 1 ≤ v by omega)
        omega
      ·
        have := st_mono l key (show v + 1 ≤ v0 by omega)
        have := st_succ l key v
        omega
    simp only [hne, if_false]
    exact hout v hv r hr

theorem csCount_runs (KEY IN CNT : Fin NA) (nV : Fin NV) (hnV : nV ∉ csS) (hIC : IN ≠ CNT)
    (hKC : KEY ≠ CNT) (A : St w) (c n V Bd : ℕ) (inp key : ℕ → ℕ)
    (hn : A.v nV = nv w n) (hin : ∀ p < n, A.a IN p = nv w (inp p))
    (hkey : ∀ p < n, A.a KEY (inp p) = nv w (key (inp p))) (hkV : ∀ p < n, key (inp p) < V)
    (hnB : n ≤ Bd) (hVB : V ≤ Bd) (hiB : ∀ p < n, inp p ≤ Bd) (hW : Win w Bd)
    (hz : ∀ v < V, A.a CNT v = nv w 0) :
    Runs E (csCount KEY IN CNT nV) A c (n * 128 + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [CNT] ∧
      ∀ v < V, B.a CNT v = nv w (blk ((List.range n).map inp) key v).length) := by
  set l := (List.range n).map inp with hl
  have hlen : l.length = n := by simp [l]
  have hnlt := win_lt (hW.mono hnB)
  obtain ⟨h20, h22, h23, -, h33, h34, h35, -⟩ := notin_cs hnV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [CNT] ∧ ∀ v < V, B.a CNT v = nv w (blk (l.take k) key v).length
  have H := forLoop_runs (E := E) 20 nV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.add 35 35 23) (.aset CNT 34 35))))) n 121 hnlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => by simpa [blk] using hz v hv⟩
    (by rw [hn, nv_toInt hnlt])
  · refine H.mono (by omega) (fun B d h => ?_)
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, fun v hv => ?_⟩
    rw [h5 v hv, ← hlen, List.take_length]
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, h5⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi hone hnB'
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono (by omega)
    have e1 : B.a IN k = nv w (inp k) := by
      rw [h4 IN (by simp [hIC])]; exact hin k hk
    have e2 : B.a KEY (inp k) = nv w (key (inp k)) := by
      rw [h4 KEY (by simp [hKC])]; exact hkey k hk
    have hxW : Win w (inp k) := hW.mono (hiB k hk)
    have hvW : Win w (key (inp k)) := hW.mono (by have := hkV k hk; omega)
    have hlk : l[k]'(by omega) = inp k := by simp [l]
    have hkl : k < l.length := by omega
    set len := (blk (l.take k) key (key (inp k))).length with hlen'
    have e3 : B.a CNT (key (inp k)) = nv w len := h5 _ (hkV k hk)
    have hlenB : len + 1 ≤ Bd := by
      have := blk_take_length_lt l key k hkl
      rw [hlk] at this
      have h' : (blk l key (key (inp k))).length ≤ l.length := List.length_filter_le _ _
      omega
    have hlenlt := win_lt (hW.mono hlenB)
    refine Runs.bind' (r_aget 33 IN 20 B d (k := k) (by simp [hBi]) (win_lt hkW) hkW)
      (Runs.bind' (r_aget 34 KEY 33 _ d (k := inp k) (by simp [e1]) (win_lt hxW) hxW)
      (Runs.bind' (r_aget 35 CNT 34 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW)
      (Runs.bind' (r_add 35 35 23 _ d)
      (Runs.last (r_aset CNT 34 35 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW) ?_)
      le_rfl) le_rfl) le_rfl) le_rfl
    refine ⟨⟨h1, h2, ?_, ?_, fun v hv => ?_⟩, ?_, ?_, ?_⟩
    · exact ((((h3.setv 33 (by decide) _).setv 34 (by decide) _).setv 35 (by decide) _).setv 35
        (by decide) _).seta _ _ _
    · exact (((((h4.setv _ _).setv _ _).setv _ _).setv _ _).seta CNT (by simp) _ _)
    · simp only [St.seta_a, St.setv_a, St.setv_v, if_true, true_and, Fin.isValue, Fin.reduceEq,
        if_false]
      rw [blk_take_succ l key v k hkl, hlk]
      by_cases hvk : v = key (inp k)
      · subst hvk
        rw [if_pos rfl, e3, hone, nv_one_eq, nv_add]
        simp [hlen']
      · rw [if_neg hvk, h5 v hv, if_neg (Ne.symm hvk), List.append_nil]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp

theorem csPrefix_runs (CNT : Fin NA) (VV : Fin NV) (hVV : VV ∉ csS) (A : St w) (c V Bd : ℕ)
    (l : List ℕ) (key : ℕ → ℕ) (hV : A.v VV = nv w V) (hVB : V ≤ Bd) (hW : Win w Bd)
    (hcnt : ∀ v < V, A.a CNT v = nv w (blk l key v).length) :
    Runs E (csPrefix CNT VV) A c (V * 68 + 14) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [CNT] ∧ ∀ v < V, B.a CNT v = nv w (st l key v)) := by
  have hVlt := win_lt (hW.mono hVB)
  obtain ⟨h20, h22, h23, -, -, -, h35, h36⟩ := notin_cs hVV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [CNT] ∧ B.v 36 = nv w (st l key k) ∧
    ∀ v < V, B.a CNT v = nv w (if v < k then st l key v else (blk l key v).length)
  have H := forLoop_runs (E := E) 20 VV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.aget 35 CNT 20) (.seq (.aset CNT 20 36) (.add 36 36 35))) V 61 hVlt
    Inv ?_ ?_ (A.setv 36 (BitVec.ofInt w 0)) c
    ⟨rfl, rfl, VFr.refl _ _ |>.setv 36 (by decide) _, AFr.refl _ _,
      by simp [st_zero, nv_zero_eq], fun v hv => by simpa using hcnt v hv⟩
    (by rw [St.setv_v, if_neg (Ne.symm h36), hV, nv_toInt hVlt])
  · refine Runs.bind' (r_setc 36 0 A c) (H.mono le_rfl (fun B d h => ?_)) (by rw [cC_0]; omega)
    obtain ⟨⟨h1, h2, h3, h4, -, h6⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, fun v hv => ?_⟩
    rw [h6 v hv, if_pos hv]
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, ?_, h6⟩
    rcases hx with rfl | rfl | rfl <;> simpa using h5
  · intro k hk B d ⟨h1, h2, h3, h4, h5, h6⟩ hi hone hn
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono (by omega)
    have e1 : B.a CNT k = nv w (blk l key k).length := by rw [h6 k hk, if_neg (lt_irrefl k)]
    refine Runs.bind' (r_aget 35 CNT 20 B d (k := k) hBi (win_lt hkW) hkW)
      (Runs.bind' (r_aset CNT 20 36 _ d (k := k) (by simp [hBi]) (win_lt hkW) hkW)
      (Runs.last (r_add 36 36 35 _ d) ?_) le_rfl) le_rfl
    refine ⟨⟨h1, h2, ?_, ?_, ?_, fun v hv => ?_⟩, ?_, ?_, ?_⟩
    · exact (((h3.setv 35 (by decide) _).seta _ _ _).setv 36 (by decide) _)
    · exact ((((h4.setv _ _).seta CNT (by simp) _ _)).setv _ _)
    · simp only [St.setv_v, St.seta_v, if_true, Fin.isValue, Fin.reduceEq, if_false]
      rw [h5, e1, nv_add, st_succ]
    · simp only [St.setv_a, St.seta_a, St.setv_v, if_true, true_and, Fin.isValue, Fin.reduceEq,
        if_false]
      by_cases hvk : v = k
      · subst hvk; rw [if_pos rfl, h5, if_pos (by omega)]
      · rw [if_neg hvk, h6 v hv]
        by_cases hvk' : v < k
        · rw [if_pos hvk', if_pos (by omega)]
        · rw [if_neg hvk', if_neg (by omega)]
    · simp
    · simp [h35.symm, h36.symm]
    · simp

theorem csPlace_runs (KEY IN OUT CNT : Fin NA) (nV : Fin NV) (hnV : nV ∉ csS) (hIC : IN ≠ CNT)
    (hKC : KEY ≠ CNT) (hIO : IN ≠ OUT) (hKO : KEY ≠ OUT) (hOC : OUT ≠ CNT)
    (A : St w) (c n V Bd : ℕ) (inp key : ℕ → ℕ)
    (hn : A.v nV = nv w n) (hin : ∀ p < n, A.a IN p = nv w (inp p))
    (hkey : ∀ p < n, A.a KEY (inp p) = nv w (key (inp p))) (hkV : ∀ p < n, key (inp p) < V)
    (hnB : n ≤ Bd) (hVB : V ≤ Bd) (hiB : ∀ p < n, inp p ≤ Bd) (hW : Win w Bd)
    (hcnt : ∀ v < V, A.a CNT v = nv w (st ((List.range n).map inp) key v)) :
    Runs E (csPlace KEY IN OUT CNT nV) A c (n * 158 + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [OUT, CNT] ∧
      ∀ q < n, B.a OUT q = nv w ((FM ((List.range n).map inp) key V).getD q 0)) := by
  set l := (List.range n).map inp with hl
  have hlen : l.length = n := by simp [l]
  have hall : ∀ x ∈ l, key x < V := all_keys inp key n V hkV
  have hnlt := win_lt (hW.mono hnB)
  obtain ⟨h20, h22, h23, -, h33, h34, h35, -⟩ := notin_cs hnV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [OUT, CNT] ∧
    (∀ v < V, B.a CNT v = nv w (st l key v + (blk (l.take k) key v).length)) ∧
    (∀ v < V, ∀ r < (blk (l.take k) key v).length,
      B.a OUT (st l key v + r) = nv w ((blk (l.take k) key v).getD r 0))
  have H := forLoop_runs (E := E) 20 nV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.aset OUT 35 33) (.seq (.add 35 35 23) (.aset CNT 34 35)))))) n 151 hnlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => by simpa [blk] using hcnt v hv,
      fun v _ r hr => by simp [blk] at hr⟩
    (by rw [hn, nv_toInt hnlt])
  · refine H.mono (by omega) (fun B d h => ?_)
    obtain ⟨⟨h1, h2, h3, h4, -, h6⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, fun q hq => ?_⟩
    have hb : ∀ v < V, ∀ r < (blk l key v).length,
        B.a OUT (st l key v + r) = nv w ((blk l key v).getD r 0) := by
      intro v hv r hr
      have := h6 v hv r (by rwa [← hlen, List.take_length])
      rwa [← hlen, List.take_length] at this
    exact FM_getD_of_blocks l key V (nv w) (B.a OUT) hb q
      (by rw [st_full l key V hall, hlen]; exact hq)
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, h5, h6⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5, h6⟩ hi hone hnB'
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono (by omega)
    have e1 : B.a IN k = nv w (inp k) := by
      rw [h4 IN (by simp [hIC, hIO])]; exact hin k hk
    have e2 : B.a KEY (inp k) = nv w (key (inp k)) := by
      rw [h4 KEY (by simp [hKC, hKO])]; exact hkey k hk
    have hxW : Win w (inp k) := hW.mono (hiB k hk)
    have hkl : k < l.length := by omega
    have hlk : l[k]'hkl = inp k := by simp [l]
    have hv0 : key (inp k) < V := hkV k hk
    set pos := st l key (key (inp k)) + (blk (l.take k) key (key (inp k))).length with hpos
    have e3 : B.a CNT (key (inp k)) = nv w pos := h5 _ hv0
    have hposB : pos + 1 ≤ Bd := by
      have h1' := blk_take_length_lt l key k hkl
      rw [hlk] at h1'
      have h2' := st_succ l key (key (inp k))
      have h3' := st_mono l key (show key (inp k) + 1 ≤ V by omega)
      have h4' := st_full l key V hall
      calc pos + 1 ≤ st l key (key (inp k) + 1) := by rw [h2', hpos]; omega
        _ ≤ st l key V := h3'
        _ = n := by rw [h4', hlen]
        _ ≤ Bd := hnB
    have hvW : Win w (key (inp k)) := hW.mono (by omega)
    have hpW : Win w pos := hW.mono (by omega)
    refine Runs.bind' (r_aget 33 IN 20 B d (k := k) hBi (win_lt hkW) hkW)
      (Runs.bind' (r_aget 34 KEY 33 _ d (k := inp k) (by simp [e1]) (win_lt hxW) hxW)
      (Runs.bind' (r_aget 35 CNT 34 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW)
      (Runs.bind' (r_aset OUT 35 33 _ d (k := pos) (by simp [e3]) (win_lt hpW) hpW)
      (Runs.bind' (r_add 35 35 23 _ d)
      (Runs.last (r_aset CNT 34 35 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW) ?_)
      le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    refine ⟨⟨h1, h2, ?_, ?_, fun v hv => ?_, fun v hv r hr => ?_⟩, ?_, ?_, ?_⟩
    · exact (((((h3.setv 33 (by decide) _).setv 34 (by decide) _).setv 35 (by decide) _).seta
        _ _ _).setv 35 (by decide) _).seta _ _ _
    · exact (((((h4.setv _ _).setv _ _).setv _ _).seta OUT (by simp) _ _).setv _ _).seta CNT
        (by simp) _ _
    · simp only [St.seta_a, St.setv_a, St.setv_v, St.seta_v, if_true, true_and, Fin.isValue,
        Fin.reduceEq, if_false, hOC.symm, false_and]
      rw [blk_take_succ l key v k hkl, hlk]
      by_cases hvk : v = key (inp k)
      · subst hvk
        rw [if_pos rfl, e3, hone, nv_one_eq, nv_add]
        simp [hpos, Nat.add_assoc]
      · rw [if_neg hvk, h5 v hv, if_neg (Ne.symm hvk), List.append_nil]
    · have := place_out_step l key V k hkl hall (nv w) (B.a OUT) h6 v hv r hr
      simp only [hlk] at this
      simp only [St.seta_a, St.setv_a, St.setv_v, St.seta_v, if_true, true_and, Fin.isValue,
        Fin.reduceEq, if_false, hOC, false_and, e1]
      rw [← this]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp

theorem csort_runs (KEY IN OUT CNT : Fin NA) (nV VV : Fin NV) (hnV : nV ∉ csS) (hVV : VV ∉ csS)
    (hIC : IN ≠ CNT) (hKC : KEY ≠ CNT) (hIO : IN ≠ OUT) (hKO : KEY ≠ OUT) (hOC : OUT ≠ CNT)
    (A : St w) (c n V Bd : ℕ) (inp key : ℕ → ℕ)
    (hn : A.v nV = nv w n) (hV : A.v VV = nv w V) (hin : ∀ p < n, A.a IN p = nv w (inp p))
    (hkey : ∀ p < n, A.a KEY (inp p) = nv w (key (inp p))) (hkV : ∀ p < n, key (inp p) < V)
    (hnB : n ≤ Bd) (hVB : V ≤ Bd) (hiB : ∀ p < n, inp p ≤ Bd) (hW : Win w Bd) :
    Runs E (csort KEY IN OUT CNT nV VV) A c (300 * (n + V) + 60) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [OUT, CNT] ∧
      ∀ q < n, B.a OUT q = nv w ((FM ((List.range n).map inp) key V).getD q 0)) := by
  have hC := csClear_runs (E := E) CNT VV hVV A c V hV (hW.mono hVB)
  refine Runs.seq' hC (fun B1 d1 ⟨a1, a2, a3, a4, a5⟩ => ?_) (k2 := n * 128 + 12 + (V * 68 + 14) +
    (n * 158 + 12) + 3) (by omega)
  have hn1 : B1.v nV = nv w n := by rw [a3 nV hnV, hn]
  have hV1 : B1.v VV = nv w V := by rw [a3 VV hVV, hV]
  have hin1 : ∀ p < n, B1.a IN p = nv w (inp p) := by
    intro p hp; rw [a4 IN (by simp [hIC])]; exact hin p hp
  have hkey1 : ∀ p < n, B1.a KEY (inp p) = nv w (key (inp p)) := by
    intro p hp; rw [a4 KEY (by simp [hKC])]; exact hkey p hp
  refine Runs.seq' (csCount_runs (E := E) KEY IN CNT nV hnV hIC hKC B1 d1 n V Bd inp key hn1 hin1
    hkey1 hkV hnB hVB hiB hW a5) (fun B2 d2 ⟨b1, b2, b3, b4, b5⟩ => ?_)
    (k2 := V * 68 + 14 + (n * 158 + 12) + 3) (by omega)
  have hV2 : B2.v VV = nv w V := by rw [b3 VV hVV, hV1]
  refine Runs.seq' (csPrefix_runs (E := E) CNT VV hVV B2 d2 V Bd _ key hV2 hVB hW b5)
    (fun B3 d3 ⟨c1, c2, c3, c4, c5⟩ => ?_) (k2 := n * 158 + 12 + 3) (by omega)
  have hn3 : B3.v nV = nv w n := by rw [c3 nV hnV, b3 nV hnV, hn1]
  have hin3 : ∀ p < n, B3.a IN p = nv w (inp p) := by
    intro p hp; rw [c4 IN (by simp [hIC]), b4 IN (by simp [hIC])]; exact hin1 p hp
  have hkey3 : ∀ p < n, B3.a KEY (inp p) = nv w (key (inp p)) := by
    intro p hp; rw [c4 KEY (by simp [hKC]), b4 KEY (by simp [hKC])]; exact hkey1 p hp
  refine (csPlace_runs (E := E) KEY IN OUT CNT nV hnV hIC hKC hIO hKO hOC B3 d3 n V Bd inp key hn3
    hin3 hkey3 hkV hnB hVB hiB hW c5).mono (by omega) ?_
  rintro B4 d4 ⟨e1, e2, e3, e4, e5⟩
  refine ⟨by rw [e1, c1, b1, a1], by rw [e2, c2, b2, a2], ?_, ?_, e5⟩
  · exact a3.trans (b3.trans (c3.trans e3))
  · exact (a4.mono (by simp)).trans ((b4.mono (by simp)).trans ((c4.mono (by simp)).trans e4))

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

variable {w : ℕ} {E : Env}

theorem forLoopV_runs (i n cv one : Fin NV) (hin : i ≠ n) (hicv : i ≠ cv) (hione : i ≠ one)
    (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (body : HS) (N : ℕ) (cost : ℕ → ℕ) (hN : (N : ℤ) < 2 ^ (w - 1))
    (Inv : ℕ → St w → ℕ → Prop)
    (hframe : ∀ k A c (x : Fin NV) (u : BitVec w), (x = i ∨ x = cv ∨ x = one) → Inv k A c →
      Inv k (A.setv x u) c)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → (A.v i).toInt = k → A.v one = 1 →
      (A.v n).toInt = N →
      Runs E body A c (cost k) (fun A' c' => Inv (k + 1) A' c' ∧ A'.v i = A.v i ∧ A'.v n = A.v n ∧
        A'.v one = A.v one)) :
    ∀ A c, Inv 0 A c → (A.v n).toInt = N →
      Runs E (forLoop i n cv one body) A c ((∑ k ∈ Finset.range N, (cost k + 7)) + 12)
        (fun A' c' => Inv N A' c' ∧ (A'.v n).toInt = N) := by
  intro A c h0 hn0
  have hN0 : (0 : ℤ) ≤ N := by positivity
  let Inv' : ℕ → St w → ℕ → Prop := fun k B d =>
    Inv k B d ∧ (B.v i).toInt = k ∧ B.v one = 1 ∧ (B.v n).toInt = N ∧ (B.v cv).toInt = k - N
  have hloop := hloop_count (E := E) cv (.seq body (.seq (.add i i one) (.sub cv i n))) N
    (fun k => cost k + 2) Inv' (fun k B d _ h => h.2.2.2.2) (by
      intro k hk B d ⟨hI, hi, hone, hn, _⟩
      refine Runs.seq (hstep k hk B d hI hi hone hn) ?_
      rintro B1 d1 ⟨hI1, hi1, hn1, hone1⟩
      refine Runs.step' (HExec.add i i one B1 d1) ((Runs.prim (HExec.sub cv i n _ d1)).mono le_rfl ?_)
        le_rfl
      rintro B2 d2 ⟨rfl, rfl⟩
      have hvi : ((B1.v i) + B1.v one).toInt = (k : ℤ) + 1 := by
        rw [hone1, hone, hi1]
        exact toInt_add_one hi (by omega)
      refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl) hI1), ?_, ?_,
        ?_, ?_⟩
      · simp only [St.setv_v, if_neg hicv, if_true]; push_cast; exact hvi
      · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm]; rw [hone1, hone]
      · simp only [St.setv_v, if_neg hncv, if_neg hin.symm]; rw [hn1, hn]
      · simp only [St.setv_v, if_true, if_neg hin.symm]
        rw [toInt_sub_same_sign (by rw [hn1, hn, hvi]; constructor <;> intro h <;> omega), hn1, hn,
          hvi]
        push_cast; ring)
  refine Runs.step (HExec.setc one 1 A c) (Runs.step (HExec.setc i 0 _ c)
    (Runs.step (HExec.sub cv i n _ c) ((hloop _ c ?_).mono le_rfl ?_))) |>.mono ?_ (fun _ _ h => h)
  · refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl)
      (hframe _ _ _ _ _ (Or.inr (Or.inr rfl)) h0)), ?_, ?_, ?_, ?_⟩
    · simp only [St.setv_v, if_neg hicv, if_true]; simp
    · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm, if_true]; exact iv_one w
    · simp only [St.setv_v, if_neg hncv, if_neg hin.symm, if_neg hnone]; exact hn0
    · simp only [St.setv_v, if_true, if_neg hin.symm, if_neg hnone, if_neg hione]
      rw [toInt_sub_same_sign (by simp; omega)]; simp [hn0]
  · rintro B d ⟨hI, -, -, hn, -⟩; exact ⟨hI, hn⟩
  · rw [cC_1, cC_0]
    have : ∑ k ∈ Finset.range N, (cost k + 2 + 5) = ∑ k ∈ Finset.range N, (cost k + 7) := by
      apply Finset.sum_congr rfl; intro k _; omega
    omega

theorem harm_pow (M : ℕ) : ∀ K : ℕ, ∑ i ∈ Finset.range (2 ^ K), M / (i + 1) ≤ M * (K + 1) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h2 : ∑ j ∈ Finset.range (2 ^ K), M / (2 ^ K + j + 1) ≤ M := by
      calc ∑ j ∈ Finset.range (2 ^ K), M / (2 ^ K + j + 1)
          ≤ ∑ j ∈ Finset.range (2 ^ K), M / 2 ^ K := by
            apply Finset.sum_le_sum; intro j _
            exact Nat.div_le_div_left (by omega) (by positivity)
        _ = 2 ^ K * (M / 2 ^ K) := by simp
        _ ≤ M := Nat.mul_div_le M (2 ^ K)
    have : M * (K + 1 + 1) = M * (K + 1) + M := by ring
    omega

theorem harm_le (M : ℕ) :
    ∑ k ∈ Finset.range M, M / (k + 2) ≤ M * (Nat.log 2 M + 2) := by
  have h1 : ∑ k ∈ Finset.range M, M / (k + 2) ≤ ∑ i ∈ Finset.range (M + 1), M / (i + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hK : M + 1 ≤ 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h2 : ∑ i ∈ Finset.range (M + 1), M / (i + 1) ≤
      ∑ i ∈ Finset.range (2 ^ (Nat.log 2 M + 1)), M / (i + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hK)
  have h3 := harm_pow M (Nat.log 2 M + 1)
  simp only [show Nat.log 2 M + 1 + 1 = Nat.log 2 M + 2 by ring] at h3
  omega

def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem bit_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bit p = bit q := by
  unfold bit; by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem bit_le (p : Prop) [Decidable p] : bit p ≤ 1 := by unfold bit; split_ifs <;> omega

def sieveInner : HS := .loop 45 (.seq (.aset 0 43 27) (.seq (.add 43 43 42) (.sub 45 43 44)))

def sieveBody : HS := .seq (.setc 41 2) (.seq (.add 42 24 41) (.seq (.add 43 42 42)
  (.seq (.add 44 10 27) (.seq (.sub 45 43 44) sieveInner))))

def sieve : HS := .seq (.add 10 0 0) (forLoop 24 10 26 27 sieveBody)

def sieveS : List (Fin NV) := [10, 24, 26, 27, 41, 42, 43, 44, 45]

theorem dvd_window {ii r y : ℕ} (hii : 0 < ii) (hd : ii ∣ y) (hne : y ≠ r * ii) :
    y < (r + 1) * ii ↔ y < r * ii := by
  obtain ⟨a, rfl⟩ := hd
  constructor
  · intro h
    have h1 : a < r + 1 := by
      by_contra hc
      have : ii * (r + 1) ≤ ii * a := Nat.mul_le_mul_left ii (by omega)
      rw [mul_comm (r + 1)] at h; omega
    have h2 : a ≠ r := by rintro rfl; exact hne (mul_comm _ _)
    have : ii * a < ii * r := (Nat.mul_lt_mul_left hii).2 (by omega)
    rw [mul_comm r]; exact this
  · intro h; have : r * ii ≤ (r + 1) * ii := Nat.mul_le_mul_right _ (by omega); omega

theorem sieveInner_runs (B : St w) (c M ii Bd : ℕ) (hii : 2 ≤ ii) (hiiM : ii ≤ M + 1)
    (hMB : 2 * M + 2 ≤ Bd) (hW : Win w Bd) (old : ℕ → Prop) [DecidablePred old]
    (h42 : B.v 42 = nv w ii) (h44 : B.v 44 = nv w (M + 1)) (h43 : B.v 43 = nv w (2 * ii))
    (h45 : B.v 45 = B.v 43 - B.v 44) (h27 : B.v 27 = nv w 1)
    (hcell : ∀ y ≤ M, B.a 0 y = nv w (bit (old y))) :
    Runs E sieveInner B c ((M / ii) * 37 + 5) (fun B' d => d = c ∧ B'.e = B.e ∧
      VFr B B' [43, 45] ∧ AFr B B' [0] ∧
      ∀ y ≤ M, B'.a 0 y = nv w (bit (old y ∨ (ii ∣ y ∧ ii < y)))) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : St w → ℕ → Prop := fun B' d => d = c ∧ B'.e = B.e ∧ VFr B B' [43, 45] ∧
    AFr B B' [0] ∧ ∃ r, 2 ≤ r ∧ r * ii ≤ 2 * M + 2 ∧ B'.v 43 = nv w (r * ii) ∧
      B'.v 45 = B'.v 43 - B'.v 44 ∧
      ∀ y ≤ M, B'.a 0 y = nv w (bit (old y ∨ (ii ∣ y ∧ ii < y ∧ y < r * ii)))
  let μ : St w → ℕ := fun B' => (M + ii - (B'.v 43).toNat) / ii
  have H := hloop_while (E := E) 45 (.seq (.aset 0 43 27) (.seq (.add 43 43 42) (.sub 45 43 44)))
    Inv μ 32 ?_ B c ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, 2, le_rfl, by omega, by rw [h43],
      h45, fun y hy => by
        rw [hcell y hy]; congr 1; apply bit_congr; constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨⟨a, rfl⟩, h1, h2⟩)
          · exact h
          · exfalso
            rcases a with _ | _ | a
            · simp at h1
            · simp at h1
            · nlinarith⟩
  · refine H.mono ?_ (fun B' d h => ?_)
    · have : μ B = (M + ii - 2 * ii) / ii := by
        simp only [μ, h43]; rw [nv_toNat (hlt _ (by omega))]
      have h2 : (M + ii - 2 * ii) / ii ≤ M / ii := Nat.div_le_div_right (by omega)
      rw [this]; nlinarith
    · obtain ⟨⟨h1, h2, h3, h4, r, hr, hrB, hr43, hr45, hc⟩, hex⟩ := h
      refine ⟨h1, h2, h3, h4, fun y hy => ?_⟩
      have h44' : B'.v 44 = nv w (M + 1) := by rw [h3 44 (by decide), h44]
      rw [hr45, hr43, h44', nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hex
      rw [hc y hy]; congr 1; apply bit_congr; constructor
      · rintro (h | ⟨a, b, -⟩); exact Or.inl h; exact Or.inr ⟨a, b⟩
      · rintro (h | ⟨a, b⟩); exact Or.inl h; exact Or.inr ⟨a, b, by omega⟩
  · rintro B' d ⟨h1, h2, h3, h4, r, hr, hrB, hr43, hr45, hc⟩ hcond
    have h44' : B'.v 44 = nv w (M + 1) := by rw [h3 44 (by decide), h44]
    have h42' : B'.v 42 = nv w ii := by rw [h3 42 (by decide), h42]
    have h27' : B'.v 27 = nv w 1 := by rw [h3 27 (by decide), h27]
    rw [hr45, hr43, h44', nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hcond
    have hrW : Win w (r * ii) := hW.mono (by omega)
    have hr1 : (r + 1) * ii = r * ii + ii := by ring
    refine Runs.bind' (r_aset 0 43 27 B' d (k := r * ii) hr43 (win_lt hrW) hrW)
      (Runs.bind' (r_add 43 43 42 _ d) (Runs.last (r_sub 45 43 44 _ d) ?_) le_rfl) le_rfl
    have hadd : nv w (r * ii) + nv w ii = nv w ((r + 1) * ii) := by rw [nv_add]; congr 1; ring
    refine ⟨⟨h1, h2, ((h3.seta _ _ _).setv 43 (by decide) _).setv 45 (by decide) _,
      ((h4.seta 0 (by decide) _ _).setv _ _).setv _ _, r + 1, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have : (r + 1) * ii = r * ii + ii := by ring
      omega
    · simp only [St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, St.seta_v]
      rw [hr43, h42', hadd]
    · simp [St.setv_v, Fin.isValue]
    · intro y hy
      simp only [St.setv_a, St.seta_a, if_true, true_and]
      by_cases hyr : y = r * ii
      · rw [if_pos hyr, h27']; congr 1
        unfold bit; rw [if_pos]; right
        refine ⟨⟨r, by rw [hyr, mul_comm]⟩, by rw [hyr]; nlinarith, by rw [hyr]; nlinarith⟩
      · rw [if_neg hyr, hc y hy]; congr 1; apply bit_congr
        constructor
        · rintro (h | ⟨a, b, e⟩); exact Or.inl h
          exact Or.inr ⟨a, b, by nlinarith⟩
        · rintro (h | ⟨a, b, e⟩); exact Or.inl h
          exact Or.inr ⟨a, b, (dvd_window (by omega) a hyr).mp e⟩
    · have e1 : (B'.seta 0 (r * ii) (B'.v 27)).v 43 = nv w (r * ii) := hr43
      simp only [μ, St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, St.seta_v]
      rw [hr43, h42', hadd, nv_toNat (hlt _ (by omega)), nv_toNat (hlt _ (by omega))]
      have e2 : M + ii - (r + 1) * ii + ii = M + ii - r * ii := by
        have : (r + 1) * ii = r * ii + ii := by ring
        omega
      rw [← e2, Nat.add_div_right _ (by omega)]
      omega

def marked (k y : ℕ) : Prop := ∃ d ∈ Finset.Ico 2 (k + 2), d ∣ y ∧ d < y

instance (k y : ℕ) : Decidable (marked k y) := by unfold marked; infer_instance

theorem marked_succ (k y : ℕ) : marked (k + 1) y ↔ marked k y ∨ ((k + 2) ∣ y ∧ k + 2 < y) := by
  unfold marked
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, h3⟩
    by_cases hd : d = k + 2
    · subst hd; exact Or.inr h3
    · exact Or.inl ⟨d, ⟨h1, by omega⟩, h3⟩
  · rintro (⟨d, ⟨h1, h2⟩, h3⟩ | h)
    · exact ⟨d, ⟨h1, by omega⟩, h3⟩
    · exact ⟨k + 2, ⟨by omega, by omega⟩, h⟩

theorem marked_iff (M y : ℕ) (h2 : 2 ≤ y) (hy : y ≤ M) : marked M y ↔ ¬ y.Prime := by
  unfold marked
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨d, ⟨h1, -⟩, hd, hdy⟩ hp
    rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega
  · intro hp
    have hlt := (Nat.not_prime_iff_minFac_lt h2).1 hp
    have hmp := Nat.minFac_prime (show y ≠ 1 by omega)
    exact ⟨y.minFac, ⟨hmp.two_le, by omega⟩, Nat.minFac_dvd y, hlt⟩

theorem sieve_runs (A : St w) (c N Bd : ℕ) (hNB : 4 * N + 2 ≤ Bd) (hW : Win w Bd)
    (h0 : A.v 0 = nv w N) (hz : ∀ y ≤ 2 * N, A.a 0 y = nv w 0) :
    Runs E sieve A c (37 * (2 * N) * (Nat.log 2 (2 * N) + 2) + 25 * (2 * N) + 13)
      (fun B d => d = c ∧ B.e = A.e ∧ VFr A B sieveS ∧ AFr A B [0] ∧ B.v 10 = nv w (2 * N) ∧
        ∀ y ≤ 2 * N, B.a 0 y = nv w (bit (marked (2 * N) y))) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  set M := 2 * N with hM
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B sieveS ∧
    AFr A B [0] ∧ B.v 10 = nv w M ∧ ∀ y ≤ M, B.a 0 y = nv w (bit (marked k y))
  have A1 : (A.setv 10 (A.v 0 + A.v 0)).v 10 = nv w M := by
    simp only [St.setv_v, if_true, h0, nv_add, hM, two_mul]
  have H := forLoopV_runs (E := E) 24 10 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) sieveBody M (fun k => M / (k + 2) * 37 + 18) (hlt M (by omega)) Inv
    ?_ ?_ (A.setv 10 (A.v 0 + A.v 0)) c
    ⟨rfl, rfl, (VFr.refl _ _).setv 10 (by decide) _, AFr.refl _ _, A1, fun y hy => by
      simp only [St.setv_a]; (rw [hz y hy]) <;> simp [bit, marked]⟩
    (by rw [A1, nv_toInt (hlt M (by omega))])
  · refine Runs.bind' (r_add 10 0 0 A c) (H.mono le_rfl (fun B d h => h.1)) ?_
    have h1 := harm_le M
    have h2 : ∀ n, ∑ k ∈ Finset.range n, (M / (k + 2) * 37 + 18 + 7) =
        37 * ∑ k ∈ Finset.range n, M / (k + 2) + 25 * n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    rw [h2]; nlinarith
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5, h6⟩
    have hx' : x ≠ 10 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨h1, h2, h3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, h4, ?_, h6⟩
    simp only [St.setv_v]; rw [if_neg (Ne.symm hx')]; exact h5
  · intro k hk B d ⟨h1, h2, h3, h4, h5, h6⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hone' : B.v 27 = nv w 1 := by rw [hone, nv_one_eq]
    have hsv : ∀ (C : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV), (C.setv x u).v y =
        if y = x then u else C.v y := fun C x u y => by simp
    refine Runs.bind' (r_setn 41 2 B d) (Runs.bind' (r_add 42 24 41 _ d) (Runs.bind'
      (r_add 43 42 42 _ d) (Runs.bind' (r_add 44 10 27 _ d) (Runs.bind' (r_sub 45 43 44 _ d)
      ((sieveInner_runs (E := E) _ d M (k + 2) Bd (by omega) (by omega) (by omega) hW (marked k)
        ?g42 ?g44 ?g43 ?g45 ?g27 ?gc).mono le_rfl ?post) le_rfl) le_rfl) le_rfl) le_rfl) ?cost
    case g42 =>
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, nv_add]
    case g44 =>
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h5, hone', nv_add]
    case g43 =>
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, nv_add]
      congr 1; ring
    case g45 => simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false]
    case g27 => simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hone']
    case gc => simpa using h6
    case cost => norm_num [Nat.log]; omega
    case post =>
      rintro B' d' ⟨e1, e2, e3, e4, e5⟩
      refine ⟨⟨e1.trans h1, e2.trans h2, ?_, ?_, ?_, fun y hy => ?_⟩, ?_, ?_, ?_⟩
      · intro x hx
        have : x ≠ 41 ∧ x ≠ 42 ∧ x ≠ 43 ∧ x ≠ 44 ∧ x ≠ 45 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
        rw [e3 x (fun h => by simp at h; omega)]
        simp only [hsv]
        rw [if_neg this.2.2.2.2, if_neg this.2.2.2.1, if_neg this.2.2.1, if_neg this.2.1,
          if_neg this.1]
        exact h3 x hx
      · intro t ht; rw [e4 t ht]; exact h4 t ht
      · rw [e3 10 (by decide)]; simpa using h5
      · rw [e5 y hy]; congr 1; apply bit_congr; rw [marked_succ]
      · rw [e3 24 (by decide)]; simp
      · rw [e3 10 (by decide)]; simp
      · rw [e3 27 (by decide)]; simp

def pscanLoop : HS := .loop 49 (.seq (.add 2 2 50) (.seq (.aget 47 0 2) (.sub 49 48 47)))

def pscan : HS := .seq (.seq (.setc 41 2) (.seq (.mov 2 0) (.seq (.sub 46 0 41)
  (.ite 46 (.mov 2 41) .skip)))) (.seq (.setc 48 0) (.seq (.setc 50 1)
  (.seq (.aget 47 0 2) (.seq (.sub 49 48 47) pscanLoop))))

def pscanS : List (Fin NV) := [2, 41, 46, 47, 48, 49, 50]

open RecoveryStorage3SUM.FN in
theorem pscan_runs (A : St w) (c N Bd : ℕ) (hN : 1 ≤ N) (hP2 : primeAbove N ≤ 2 * N)
    (hNB : 4 * N + 2 ≤ Bd) (hW : Win w Bd) (h0 : A.v 0 = nv w N)
    (hcell : ∀ y ≤ 2 * N, A.a 0 y = nv w (bit (marked (2 * N) y))) :
    Runs E pscan A c (74 * N + 70) (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧
      VFr A B pscanS ∧ B.v 2 = nv w (primeAbove N)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  set P := primeAbove N with hP
  have hPspec : N ≤ P ∧ P.Prime := Nat.find_spec (Nat.exists_infinite_primes N)
  have hPmin : ∀ x, N ≤ x → x.Prime → P ≤ x := fun x h1 h2 => Nat.find_min' _ ⟨h1, h2⟩
  have hP2' : 2 ≤ P := hPspec.2.two_le
  set M := 2 * N with hM
  have hsv : ∀ (C : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV), (C.setv x u).v y =
      if y = x then u else C.v y := fun C x u y => by simp

  set x0 := max N 2 with hx0
  let Q1 : St w → ℕ → Prop := fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B pscanS ∧
    B.v 2 = nv w x0 ∧ B.v 41 = nv w 2
  have H1 : Runs E (.seq (.setc 41 2) (.seq (.mov 2 0) (.seq (.sub 46 0 41)
      (.ite 46 (.mov 2 41) .skip)))) A c 19 Q1 := by
    refine Runs.bind' (r_setn 41 2 A c) (Runs.bind' (r_mov 2 0 _ c) (Runs.bind' (r_sub 46 0 41 _ c)
      (Runs.ite (ka := 2) (kb := 0) ?_ ?_) le_rfl) le_rfl) (by norm_num [Nat.log])
    · intro hneg
      have hNlt : N < 2 := by
        simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h0] at hneg
        rwa [nv_lt_iff (hlt N (by omega)) (hlt 2 (by omega))] at hneg
      refine (r_mov 2 41 _ c).mono le_rfl (fun B d h => ?_)
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
      · exact (((((VFr.refl A _).setv 41 (by decide) _).setv 2 (by decide) _).setv 46 (by decide)
          _).setv 2 (by decide) _)
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false]
        congr 1; omega
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false]
    · intro hneg
      have hNlt : ¬ N < 2 := by
        simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h0] at hneg
        rwa [nv_lt_iff (hlt N (by omega)) (hlt 2 (by omega))] at hneg
      refine (Runs.skip _ c).mono (by omega) (fun B d h => ?_)
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
      · exact ((((VFr.refl A _).setv 41 (by decide) _).setv 2 (by decide) _).setv 46 (by decide) _)
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h0]
        congr 1; omega
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false]
  let Inv : St w → ℕ → Prop := fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B pscanS ∧
    ∃ x, x0 ≤ x ∧ x ≤ P ∧ B.v 2 = nv w x ∧ B.v 48 = nv w 0 ∧ B.v 50 = nv w 1 ∧
      B.v 49 = nv w 0 - nv w (bit (marked M x))
  let μ : St w → ℕ := fun B => P - (B.v 2).toNat
  have HL := hloop_while (E := E) 49 (.seq (.add 2 2 50) (.seq (.aget 47 0 2) (.sub 49 48 47)))
    Inv μ 32 ?step
  case step =>
    rintro B d ⟨h1, h2, h3, h4, x, hx1, hx2, hx3, hx48, hx50, hx49⟩ hcond
    rw [hx49, nv_lt_iff (hlt 0 (by omega)) (hlt _ (by have := bit_le (marked M x); omega))]
      at hcond
    have hmk : marked M x := by by_contra hc; unfold bit at hcond; rw [if_neg hc] at hcond; omega
    have hxP : x < P := by
      rcases Nat.lt_or_ge x P with h | h
      · exact h
      · exfalso; have hxe : x = P := by omega
        exact (marked_iff M x (by omega) (by omega)).1 hmk (hxe ▸ hPspec.2)
    have hW1 : Win w (x + 1) := hW.mono (by omega)
    have e2 : (B.setv 2 (B.v 2 + B.v 50)).v 2 = nv w (x + 1) := by
      simp only [hsv, if_true, hx3, hx50, nv_add]
    refine Runs.bind' (r_add 2 2 50 B d) (Runs.bind' (r_aget 47 0 2 _ d (k := x + 1) e2
      (win_lt hW1) hW1) (Runs.last (r_sub 49 48 47 _ d) ?_) le_rfl) le_rfl
    refine ⟨⟨h1, h2, h3, ((h4.setv 2 (by decide) _).setv 47 (by decide) _).setv 49 (by decide) _,
      x + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hx3, hx50, nv_add]
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hx48]
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hx50]
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hx48, St.setv_a]
      rw [h3, hcell (x + 1) (by omega)]
    · simp only [μ, hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hx3, hx50, nv_add]
      rw [nv_toNat (hlt _ (by omega)), nv_toNat (hlt _ (by omega))]; omega
  refine Runs.seq' (k2 := 74 * N + 51) H1 (fun B d hB => ?_) (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  have hx0W : Win w x0 := hW.mono (by omega)
  refine Runs.bind' (r_setn 48 0 B d) (Runs.bind' (r_setn 50 1 _ d) (Runs.bind'
    (r_aget 47 0 2 _ d (k := x0) (by simp [hsv, h5]) (win_lt hx0W) hx0W)
    (Runs.bind' (r_sub 49 48 47 _ d) ((HL _ d ?i0).mono le_rfl ?post) le_rfl) le_rfl) le_rfl) ?cost
  case i0 =>
    refine ⟨h1, h2, h3, ((((h4.setv 48 (by decide) _).setv 50 (by decide) _).setv 47 (by decide)
      _).setv 49 (by decide) _), x0, le_rfl, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h5]
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false]
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false]
    · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a]
      rw [h3, hcell x0 (by omega)]
  case post =>
    rintro B' d' ⟨⟨e1, e2, e3, e4, x, hx1, hx2, hx3, -, -, hx49⟩, hex⟩
    refine ⟨e1, e2, e3, e4, ?_⟩
    rw [hx49, nv_lt_iff (hlt 0 (by omega)) (hlt _ (by have := bit_le (marked M x); omega))]
      at hex
    have hmk : ¬ marked M x := by
      intro hc; unfold bit at hex; rw [if_pos hc] at hex; omega
    have hpr : x.Prime := by
      by_contra hc; exact hmk ((marked_iff M x (by omega) (by omega)).2 hc)
    rw [hx3]; congr 1
    exact le_antisymm hx2 (hPmin x (by omega) hpr)
  case cost =>
    simp only [μ, hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h5]
    rw [nv_toNat (hlt _ (by omega))]
    have hl : Nat.log 2 0 = 0 := by simp
    have hl1 : Nat.log 2 1 = 0 := by simp
    rw [hl, hl1]
    have : P - x0 ≤ 2 * N := by omega
    nlinarith

open RecoveryStorage3SUM.FN in

def gcnt (N : ℕ) (f : ℕ → ℕ) (k v : ℕ) : ℕ :=
  ((Finset.range k).filter (fun x => gExt N f x = v)).card

open RecoveryStorage3SUM.FN in
theorem gcnt_succ (N : ℕ) (f : ℕ → ℕ) (k v : ℕ) :
    gcnt N f (k + 1) v = gcnt N f k v + (if gExt N f k = v then 1 else 0) := by
  unfold gcnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

open RecoveryStorage3SUM.Rainbow in
theorem collCount_eq (P : ℕ) (g : ℕ → ℕ) (hg : ∀ x < P, g x < P) :
    collCount P g = ∑ v ∈ Finset.range P,
      ((Finset.range P).filter (fun x => g x = v)).card *
        ((Finset.range P).filter (fun x => g x = v)).card := by
  unfold collCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun uv : ℕ × ℕ => g uv.1) (t := Finset.range P)
    (by intro uv huv; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at huv
        rw [Finset.mem_coe, Finset.mem_range]; exact hg _ (Finset.mem_range.1 huv.1.1))]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.card_product]
  congr 1
  ext ⟨u, u'⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, ⟨h2, by rw [← h3, h4]⟩⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩; exact ⟨⟨⟨h1, h2⟩, by rw [h4, h3]⟩, h4⟩

theorem oval_nv (N : ℕ) (f : ℕ → ℕ) (hEN : E.N = N) (hEf : E.f = f) (k : ℕ) (hk : k < N)
    (hkw : (k : ℤ) < 2 ^ (w - 1)) : oval E (nv w k) = nv w (f k) := by
  unfold oval
  rw [nv_toInt hkw, hEN, hEf, if_pos ⟨by positivity, by simpa using hk⟩, nv_ofNat]
  simp

theorem hsv' (C : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV) : (C.setv x u).v y =
    if y = x then u else C.v y := by simp

def histBody : HS := .seq (.sub 46 24 0) (.seq (.ite 46 (.orc 47 24) (.mov 47 24))
  (.seq (.aget 48 1 47) (.seq (.add 48 48 27) (.aset 1 47 48))))

def hist : HS := forLoop 24 2 26 27 histBody

def histS : List (Fin NV) := [24, 26, 27, 46, 47, 48]

open RecoveryStorage3SUM.FN in
theorem hist_runs (A : St w) (c N P Bd : ℕ) (f : ℕ → ℕ) (hEN : E.N = N) (hEf : E.f = f)
    (hNP : N ≤ P) (hPB : P ≤ Bd) (hW : Win w Bd) (hf : ∀ x < N, f x < N)
    (h0 : A.v 0 = nv w N) (h2 : A.v 2 = nv w P) (hz : ∀ v < P, A.a 1 v = nv w 0) :
    Runs E hist A c (76 * P + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B histS ∧
      AFr A B [1] ∧ ∀ v < P, B.a 1 v = nv w (gcnt N f P v)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B histS ∧
    AFr A B [1] ∧ ∀ v < P, B.a 1 v = nv w (gcnt N f k v)
  have H := forLoop_runs (E := E) 24 2 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) histBody P 69 (hlt P hPB) Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => by rw [hz v hv]; simp [gcnt]⟩
    (by rw [h2, nv_toInt (hlt P hPB)])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hB0 : B.v 0 = nv w N := by rw [e3 0 (by decide), h0]
    have hone' : B.v 27 = nv w 1 := by rw [hone, nv_one_eq]
    have hg : gExt N f k < P := by
      unfold gExt; split_ifs with h
      · have := hf k h; omega
      · omega
    have hgW : Win w (gExt N f k) := hW.mono (by omega)
    set B1 := B.setv 46 (B.v 24 - B.v 0) with hB1
    have Hite : Runs E (.ite 46 (.orc 47 24) (.mov 47 24)) B1 d 7
        (fun B' d' => B' = B1.setv 47 (nv w (gExt N f k)) ∧ d' = d) := by
      refine Runs.ite (ka := 1) (kb := 2) (fun hc => ?_) (fun hc => ?_)
      · have hkN : k < N := by
          rw [hB1, hsv', if_pos rfl, hBi, hB0, nv_lt_iff (hlt k (by omega)) (hlt N (by omega))]
            at hc
          exact hc
        refine (r_orc 47 24 B1 d).mono le_rfl (fun B' d' h => ⟨?_, h.2⟩)
        rw [h.1]; congr 1
        rw [hB1, hsv', if_neg (by decide), hBi, oval_nv N f hEN hEf k hkN (hlt k (by omega))]
        unfold gExt; rw [if_pos hkN]
      · have hkN : ¬ k < N := by
          rw [hB1, hsv', if_pos rfl, hBi, hB0, nv_lt_iff (hlt k (by omega)) (hlt N (by omega))]
            at hc
          exact hc
        refine (r_mov 47 24 B1 d).mono le_rfl (fun B' d' h => ⟨?_, h.2⟩)
        rw [h.1]; congr 1
        rw [hB1, hsv', if_neg (by decide), hBi]
        unfold gExt; rw [if_neg hkN]
    have ha : (B1.setv 47 (nv w (gExt N f k))).v 47 = nv w (gExt N f k) := by simp
    refine Runs.bind' (r_sub 46 24 0 B d) (Runs.bind' Hite (Runs.bind'
      (r_aget 48 1 47 _ d (k := gExt N f k) ha (win_lt hgW) hgW) (Runs.bind' (r_add 48 48 27 _ d)
      (Runs.last (r_aset 1 47 48 _ d (k := gExt N f k) (by simp [hsv', ha]) (win_lt hgW) hgW) ?_)
      le_rfl) le_rfl) le_rfl) le_rfl
    refine ⟨⟨e1, e2, ?_, ?_, fun v hv => ?_⟩, ?_, ?_, ?_⟩
    · exact (((((e3.setv 46 (by decide) _).setv 47 (by decide) _).setv 48 (by decide) _).setv 48
        (by decide) _).seta _ _ _)
    · exact (((((e4.setv _ _).setv _ _).setv _ _).setv _ _).seta 1 (by decide) _ _)
    · simp only [hB1, St.seta_a, St.setv_a, if_true, true_and, hsv', Fin.isValue, Fin.reduceEq,
        if_false]
      rw [gcnt_succ]
      by_cases hvk : v = gExt N f k
      · subst hvk
        rw [if_pos rfl, if_pos rfl, e5 _ hv, hone', nv_add]
      · rw [if_neg hvk, e5 v hv, if_neg (Ne.symm hvk), Nat.add_zero]
    · simp [hsv', hB1]
    · simp [hsv', hB1]
    · simp [hsv', hB1]

def qsum : HS := .seq (.setc 3 0) (forLoop 24 2 26 27 (.seq (.aget 48 1 24) (.seq (.mul 48 48 48)
  (.add 3 3 48))))

theorem qsum_runs (A : St w) (c P Bd : ℕ) (cnt : ℕ → ℕ) (hPB : P ≤ Bd) (hW : Win w Bd)
    (h2 : A.v 2 = nv w P) (hc : ∀ v < P, A.a 1 v = nv w (cnt v)) :
    Runs E qsum A c (39 * P + 14) (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧
      VFr A B [3, 24, 26, 27, 48] ∧ B.v 3 = nv w (∑ v ∈ Finset.range P, cnt v * cnt v)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧
    VFr A B [3, 24, 26, 27, 48] ∧ B.v 3 = nv w (∑ v ∈ Finset.range k, cnt v * cnt v)
  have H := forLoop_runs (E := E) 24 2 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.aget 48 1 24) (.seq (.mul 48 48 48) (.add 3 3 48))) P 32
    (hlt P hPB) Inv ?_ ?_ (A.setv 3 (BitVec.ofInt w 0)) c
    ⟨rfl, rfl, rfl, (VFr.refl _ _).setv 3 (by decide) _, by simp [nv_zero_eq]⟩
    (by rw [hsv', if_neg (by decide), h2, nv_toInt (hlt P hPB)])
  · exact Runs.bind' (r_setc 3 0 A c) (H.mono le_rfl (fun B d h => h.1)) (by rw [cC_0]; omega)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    have hx3 : x ≠ 3 := by rcases hx with rfl | rfl | rfl <;> decide
    exact ⟨e1, e2, e3, e4.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u,
      by rw [hsv', if_neg (Ne.symm hx3)]; exact e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono (by omega)
    refine Runs.bind' (r_aget 48 1 24 B d (k := k) hBi (win_lt hkW) hkW) (Runs.bind'
      (r_mul 48 48 48 _ d) (Runs.last (r_add 3 3 48 _ d) ?_) le_rfl) le_rfl
    refine ⟨⟨e1, e2, e3, ((e4.setv 48 (by decide) _).setv 48 (by decide) _).setv 3 (by decide) _,
      ?_⟩, ?_, ?_, ?_⟩
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a]
      rw [e5, e3, hc k hk, nv_mul, nv_add, Finset.sum_range_succ]
    · simp [hsv']
    · simp [hsv']
    · simp [hsv']

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

def lgLoop : HS := .loop 55 (.seq (.add 9 9 50) (.seq (.mul 51 51 52) (.sub 55 51 54)))

def lgProg : HS := .seq (.setc 9 0) (.seq (.setc 51 2) (.seq (.setc 50 1) (.seq (.setc 52 2)
  (.seq (.add 53 0 52) (.seq (.add 54 53 50) (.seq (.sub 55 51 54) lgLoop))))))

def lgS : List (Fin NV) := [9, 50, 51, 52, 53, 54, 55]

theorem lgProg_runs (A : St w) (c N Bd : ℕ) (hNB : 2 * N + 6 ≤ Bd) (hW : Win w Bd)
    (h0 : A.v 0 = nv w N) :
    Runs E lgProg A c (13 * N + 60) (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B lgS ∧
      B.v 9 = nv w (Nat.log 2 (N + 2)) ∧ B.v 50 = nv w 1 ∧ B.v 52 = nv w 2) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : St w → ℕ → Prop := fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B lgS ∧
    B.v 50 = nv w 1 ∧ B.v 52 = nv w 2 ∧ B.v 54 = nv w (N + 3) ∧
    ∃ j, B.v 9 = nv w j ∧ B.v 51 = nv w (2 ^ (j + 1)) ∧ 2 ^ j ≤ N + 2 ∧ B.v 55 = B.v 51 - B.v 54
  let μ : St w → ℕ := fun B => N + 3 - (B.v 51).toNat
  have HL := hloop_while (E := E) 55 (.seq (.add 9 9 50) (.seq (.mul 51 51 52) (.sub 55 51 54)))
    Inv μ 3 ?step
  case step =>
    rintro B d ⟨e1, e2, e3, e4, e50, e52, e54, j, hj9, hj51, hj, hj55⟩ hcond
    have hpow : 2 ^ (j + 1) ≤ 2 * (N + 2) := by rw [pow_succ]; omega
    rw [hj55, hj51, e54, nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hcond
    refine Runs.bind' (r_add 9 9 50 B d) (Runs.bind' (r_mul 51 51 52 _ d)
      (Runs.last (r_sub 55 51 54 _ d) ?_) le_rfl) le_rfl
    have hp2 : nv w (2 ^ (j + 1)) * nv w 2 = nv w (2 ^ (j + 1 + 1)) := by
      rw [nv_mul, pow_succ 2 (j + 1)]
    refine ⟨⟨e1, e2, e3, ((e4.setv 9 (by decide) _).setv 51 (by decide) _).setv 55 (by decide) _,
      ?_, ?_, ?_, j + 1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]; exact e50
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]; exact e52
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]; exact e54
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, hj9, e50, nv_add]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, hj51, e52, hp2]
    · omega
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    · simp only [μ, hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, hj51, e52, hp2]
      have : 2 ^ (j + 1 + 1) ≤ 4 * (N + 2) := by rw [pow_succ]; omega
      rw [nv_toNat (hlt _ (by omega)), nv_toNat (hlt _ (by omega)), pow_succ 2 (j + 1)]
      have : 0 < 2 ^ (j + 1) := by positivity
      omega
  refine Runs.bind' (r_setn 9 0 A c) (Runs.bind' (r_setn 51 2 _ c) (Runs.bind' (r_setn 50 1 _ c)
    (Runs.bind' (r_setn 52 2 _ c) (Runs.bind' (r_add 53 0 52 _ c) (Runs.bind' (r_add 54 53 50 _ c)
    (Runs.bind' (r_sub 55 51 54 _ c) ((HL _ c ?i0).mono le_rfl ?post) le_rfl) le_rfl) le_rfl)
    le_rfl) le_rfl) le_rfl) ?cost
  case i0 =>
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, 0, ?_, ?_, by simp, ?_⟩
    · exact ((((((((VFr.refl A _).setv 9 (by decide) _).setv 51 (by decide) _).setv 50 (by decide)
        _).setv 52 (by decide) _).setv 53 (by decide) _).setv 54 (by decide) _).setv 55 (by decide) _)
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h0, nv_add]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]; rfl
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
  case post =>
    rintro B d ⟨⟨e1, e2, e3, e4, e50, e52, e54, j, hj9, hj51, hj, hj55⟩, hex⟩
    have hpow : 2 ^ (j + 1) ≤ 2 * (N + 2) := by rw [pow_succ]; omega
    rw [hj55, hj51, e54, nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hex
    refine ⟨e1, e2, e3, e4, ?_, e50, e52⟩
    rw [hj9, Nat.log_eq_of_pow_le_of_lt_pow hj (by omega)]
  case cost =>
    simp only [μ, hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    rw [nv_toNat (hlt _ (by omega))]
    norm_num [Nat.log]
    omega

def parA (D : ℕ) : HS := .seq (.setc 56 D) (.seq (.add 57 9 50) (.seq (.mul 4 56 57)
  (.seq (.mul 58 2 2) (.seq (.setc 59 32) (.seq (.mul 60 59 3) (.seq (.udiv 5 58 60)
  (.seq (.mul 61 1 2) (.seq (.mul 62 3 4) (.udiv 63 61 62)))))))))

def parAS : List (Fin NV) := [4, 5, 56, 57, 58, 59, 60, 61, 62, 63]

theorem parA_runs (D : ℕ) (A : St w) (c T P Q lg Bd : ℕ) (hW : Win w Bd)
    (h1 : A.v 1 = nv w T) (h2 : A.v 2 = nv w P) (h3 : A.v 3 = nv w Q) (h9 : A.v 9 = nv w lg)
    (h50 : A.v 50 = nv w 1) (hb1 : P * P ≤ Bd) (hb2 : 32 * Q ≤ Bd) (hb3 : T * P ≤ Bd)
    (hb4 : Q * (D * (lg + 1)) ≤ Bd) :
    Runs E (parA D) A c (2 * Nat.log 2 D + 32) (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧
      VFr A B parAS ∧ B.v 4 = nv w (D * (lg + 1)) ∧ B.v 5 = nv w (P ^ 2 / (32 * Q)) ∧
      B.v 63 = nv w (T * P / (Q * (D * (lg + 1))))) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  refine Runs.bind' (r_setn 56 D A c) (Runs.bind' (r_add 57 9 50 _ c) (Runs.bind' (r_mul 4 56 57 _ c)
    (Runs.bind' (r_mul 58 2 2 _ c) (Runs.bind' (r_setn 59 32 _ c) (Runs.bind' (r_mul 60 59 3 _ c)
    (Runs.bind' (r_udiv 5 58 60 _ c) (Runs.bind' (r_mul 61 1 2 _ c) (Runs.bind' (r_mul 62 3 4 _ c)
    (Runs.last (r_udiv 63 61 62 _ c) ?_) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    le_rfl) ?_
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have : x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 56 ∧ x ≠ 57 ∧ x ≠ 58 ∧ x ≠ 59 ∧ x ≠ 60 ∧ x ≠ 61 ∧ x ≠ 62 ∧
          x ≠ 63 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
      obtain ⟨n4, n5, n56, n57, n58, n59, n60, n61, n62, n63⟩ := this
      simp only [hsv', if_neg n4, if_neg n5, if_neg n56, if_neg n57, if_neg n58, if_neg n59,
        if_neg n60, if_neg n61, if_neg n62, if_neg n63]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h9, h50, nv_add, nv_mul]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h2, h3, nv_mul]
      rw [nv_udiv (hlt _ hb1) (hlt _ hb2), pow_two]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h1, h2, h3, h9, h50, nv_add,
        nv_mul]
      rw [nv_udiv (hlt _ hb3) (hlt _ hb4)]
  · norm_num [Nat.log]

def tLoop : HS := .loop 42 (.seq (.add 6 6 50) (.seq (.add 40 6 50) (.seq (.mul 40 40 40)
  (.sub 42 40 41))))

def tProg : HS := .seq (.setc 6 0) (.seq (.add 40 6 50) (.seq (.mul 40 40 40) (.seq (.add 41 63 50)
  (.seq (.sub 42 40 41) tLoop))))

def tS : List (Fin NV) := [6, 40, 41, 42]

theorem tProg_runs (A : St w) (c X Bd : ℕ) (hXB : 3 * X + 2 ≤ Bd) (hW : Win w Bd)
    (h63 : A.v 63 = nv w X) (h50 : A.v 50 = nv w 1) :
    Runs E tProg A c (9 * X + 25) (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B tS ∧
      B.v 6 = nv w (Nat.sqrt X)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : St w → ℕ → Prop := fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B tS ∧
    B.v 50 = nv w 1 ∧ B.v 41 = nv w (X + 1) ∧
    ∃ t, B.v 6 = nv w t ∧ t * t ≤ X ∧ B.v 40 = nv w ((t + 1) * (t + 1)) ∧ B.v 42 = B.v 40 - B.v 41
  let μ : St w → ℕ := fun B => X + 1 - (B.v 6).toNat
  have tle : ∀ t, t * t ≤ X → t ≤ X := fun t ht => by nlinarith
  have HL := hloop_while (E := E) 42 (.seq (.add 6 6 50) (.seq (.add 40 6 50) (.seq (.mul 40 40 40)
    (.sub 42 40 41)))) Inv μ 4 ?step
  case step =>
    rintro B d ⟨e1, e2, e3, e4, e50, e41, t, ht6, ht, ht40, ht42⟩ hcond
    have htX := tle t ht
    have hb : (t + 1) * (t + 1) ≤ 3 * X + 1 := by nlinarith
    rw [ht42, ht40, e41, nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hcond
    refine Runs.bind' (r_add 6 6 50 B d) (Runs.bind' (r_add 40 6 50 _ d) (Runs.bind'
      (r_mul 40 40 40 _ d) (Runs.last (r_sub 42 40 41 _ d) ?_) le_rfl) le_rfl) le_rfl
    refine ⟨⟨e1, e2, e3, (((e4.setv 6 (by decide) _).setv 40 (by decide) _).setv 40 (by decide)
      _).setv 42 (by decide) _, ?_, ?_, t + 1, ?_, by omega, ?_, ?_⟩, ?_⟩
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]; exact e50
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]; exact e41
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, ht6, e50, nv_add]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, ht6, e50, nv_add, nv_mul]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    · simp only [μ, hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, ht6, e50, nv_add]
      rw [nv_toNat (hlt _ (by omega)), nv_toNat (hlt _ (by omega))]
      omega
  refine Runs.bind' (r_setn 6 0 A c) (Runs.bind' (r_add 40 6 50 _ c) (Runs.bind' (r_mul 40 40 40 _ c)
    (Runs.bind' (r_add 41 63 50 _ c) (Runs.bind' (r_sub 42 40 41 _ c)
    ((HL _ c ?i0).mono le_rfl ?post) le_rfl) le_rfl) le_rfl) le_rfl) ?cost
  case i0 =>
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, 0, ?_, by simp, ?_, ?_⟩
    · exact (((((VFr.refl A _).setv 6 (by decide) _).setv 40 (by decide) _).setv 40 (by decide)
        _).setv 41 (by decide) _).setv 42 (by decide) _
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]; exact h50
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h63, h50, nv_add]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h50, nv_add, nv_mul]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
  case post =>
    rintro B d ⟨⟨e1, e2, e3, e4, e50, e41, t, ht6, ht, ht40, ht42⟩, hex⟩
    have htX := tle t ht
    have hb : (t + 1) * (t + 1) ≤ 3 * X + 1 := by nlinarith
    rw [ht42, ht40, e41, nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hex
    refine ⟨e1, e2, e3, e4, ?_⟩
    rw [ht6, Nat.eq_sqrt.mpr ⟨ht, by omega⟩]
  case cost =>
    simp only [μ, hsv', Fin.isValue, Fin.reduceEq, if_false, if_true]
    rw [nv_toNat (hlt _ (by omega))]
    norm_num [Nat.log]
    omega

def parB1 : HS := .seq (.udiv 7 5 6) (.seq (.mul 43 7 6) (.seq (.setc 44 8) (.seq (.mul 45 44 2)
  (.seq (.mul 45 45 4) (.seq (.add 46 45 43) (.seq (.sub 46 46 50) (.udiv 8 46 43)))))))

def parB1S : List (Fin NV) := [7, 8, 43, 44, 45, 46]

theorem parB1_runs (A : St w) (c M0 t P l Bd : ℕ) (hW : Win w Bd)
    (h5 : A.v 5 = nv w M0) (h6 : A.v 6 = nv w t) (h2 : A.v 2 = nv w P) (h4 : A.v 4 = nv w l)
    (h50 : A.v 50 = nv w 1) (hM0 : M0 ≤ Bd) (ht : t ≤ Bd) (hl : 1 ≤ 8 * P * l)
    (hb : 8 * P * l + M0 / t * t ≤ Bd) :
    Runs E parB1 A c 20 (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B parB1S ∧
      B.v 7 = nv w (M0 / t) ∧
      B.v 8 = nv w ((8 * P * l + M0 / t * t - 1) / (M0 / t * t))) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  refine Runs.bind' (r_udiv 7 5 6 A c) (Runs.bind' (r_mul 43 7 6 _ c) (Runs.bind' (r_setn 44 8 _ c)
    (Runs.bind' (r_mul 45 44 2 _ c) (Runs.bind' (r_mul 45 45 4 _ c) (Runs.bind' (r_add 46 45 43 _ c)
    (Runs.bind' (r_sub 46 46 50 _ c) (Runs.last (r_udiv 8 46 43 _ c) ?_) le_rfl) le_rfl) le_rfl)
    le_rfl) le_rfl) le_rfl) ?_
  · have hdiv : nv w M0 / nv w t = nv w (M0 / t) := nv_udiv (hlt _ hM0) (hlt _ ht)
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro x hx
      have : x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 43 ∧ x ≠ 44 ∧ x ≠ 45 ∧ x ≠ 46 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
      obtain ⟨n7, n8, n43, n44, n45, n46⟩ := this
      simp only [hsv', if_neg n7, if_neg n8, if_neg n43, if_neg n44, if_neg n45, if_neg n46]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h5, h6, hdiv]
    · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h5, h6, h2, h4, h50, hdiv,
        nv_mul, nv_add]
      rw [nv_sub _ _ (by omega), nv_udiv (hlt _ (by omega)) (hlt _ (by omega))]
  · norm_num [Nat.log]

def parB2 : HS := .seq (.add 11 7 6) (.seq (.add 11 11 6) (.seq (.mul 12 8 11) (.seq (.mul 13 8 7)
  (.seq (.sub 47 5 50) (.seq (.sub 48 6 50) (.sub 49 5 6))))))

def parB2S : List (Fin NV) := [11, 12, 13, 47, 48, 49]

theorem parB2_runs (A : St w) (c M0 t m ell : ℕ)
    (h5 : A.v 5 = nv w M0) (h6 : A.v 6 = nv w t) (h7 : A.v 7 = nv w m) (h8 : A.v 8 = nv w ell)
    (h50 : A.v 50 = nv w 1) :
    Runs E parB2 A c 7 (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B parB2S ∧
      B.v 11 = nv w (m + 2 * t) ∧ B.v 12 = nv w (ell * (m + 2 * t)) ∧ B.v 13 = nv w (ell * m) ∧
      B.v 47 = nv w M0 - nv w 1 ∧ B.v 48 = nv w t - nv w 1 ∧ B.v 49 = nv w M0 - nv w t) := by
  refine Runs.bind' (r_add 11 7 6 A c) (Runs.bind' (r_add 11 11 6 _ c) (Runs.bind'
    (r_mul 12 8 11 _ c) (Runs.bind' (r_mul 13 8 7 _ c) (Runs.bind' (r_sub 47 5 50 _ c)
    (Runs.bind' (r_sub 48 6 50 _ c) (Runs.last (r_sub 49 5 6 _ c) ?_) le_rfl) le_rfl) le_rfl)
    le_rfl) le_rfl) le_rfl
  have e11 : nv w m + nv w t + nv w t = nv w (m + 2 * t) := by rw [nv_add, nv_add]; congr 1; ring
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have : x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 47 ∧ x ≠ 48 ∧ x ≠ 49 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
    obtain ⟨n11, n12, n13, n47, n48, n49⟩ := this
    simp only [hsv', if_neg n11, if_neg n12, if_neg n13, if_neg n47, if_neg n48, if_neg n49]
  · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h7, h6, e11]
  · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h7, h6, h8, e11, nv_mul]
  · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h7, h8, nv_mul]
  · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h5, h50]
  · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h6, h50]
  · simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, h5, h6]

theorem notin_sub {x : Fin NV} {S S' : List (Fin NV)} (h : ∀ y ∈ S, y ∈ S') (hx : x ∉ S') :
    x ∉ S := fun hs => hx (h x hs)

def mkPar (N T D P Q : ℕ) : Params :=
  let l := lam D N
  let M0 := prodTarget P Q
  let t := chainLen P Q T l
  let m := M0 / t
  ⟨P, Q, l, M0, t, m, (8 * P * l + m * t - 1) / (m * t)⟩

theorem params_eq (N T D : ℕ) (f : ℕ → ℕ) :
    params N T D f = mkPar N T D (primeAbove N) (collCount (primeAbove N) (gExt N f)) := rfl

def parProg (D : ℕ) : HS := .seq lgProg (.seq (parA D) (.seq tProg (.seq parB1 parB2)))

def parS : List (Fin NV) := [4, 5, 6, 7, 8, 9, 11, 12, 13, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
  50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem parProg_runs (D : ℕ) (hD : 1 ≤ D) (A : St w) (c N T P Q Bd : ℕ) (hW : Win w Bd)
    (hN : 1 ≤ N) (hTN : T ≤ N) (hNP : N ≤ P) (hP2 : P ≤ 2 * N) (hPQ : P ≤ Q) (hQ : Q ≤ P ^ 2)
    (hBd : 200 * D * (N + 3) ^ 3 ≤ Bd)
    (h0 : A.v 0 = nv w N) (h1 : A.v 1 = nv w T) (h2 : A.v 2 = nv w P) (h3 : A.v 3 = nv w Q) :
    Runs E (parProg D) A c (22 * N + 2 * Nat.log 2 D + 144) (fun B d => d = c ∧ B.e = A.e ∧
      B.a = A.a ∧ VFr A B parS ∧
      B.v 9 = nv w (Nat.log 2 (N + 2)) ∧ B.v 50 = nv w 1 ∧
      B.v 4 = nv w (mkPar N T D P Q).l ∧ B.v 5 = nv w (mkPar N T D P Q).M0 ∧
      B.v 6 = nv w (mkPar N T D P Q).t ∧ B.v 7 = nv w (mkPar N T D P Q).m ∧
      B.v 8 = nv w (mkPar N T D P Q).ell ∧
      B.v 11 = nv w ((mkPar N T D P Q).m + 2 * (mkPar N T D P Q).t) ∧
      B.v 12 = nv w ((mkPar N T D P Q).ell * ((mkPar N T D P Q).m + 2 * (mkPar N T D P Q).t)) ∧
      B.v 13 = nv w ((mkPar N T D P Q).ell * (mkPar N T D P Q).m) ∧
      B.v 47 = nv w (mkPar N T D P Q).M0 - nv w 1 ∧ B.v 48 = nv w (mkPar N T D P Q).t - nv w 1 ∧
      B.v 49 = nv w (mkPar N T D P Q).M0 - nv w (mkPar N T D P Q).t) := by
  set lg := Nat.log 2 (N + 2) with hlg
  have hlgN : lg ≤ N + 2 := Nat.log_le_self 2 (N + 2)
  set l := D * (lg + 1) with hl
  have hl1 : 1 ≤ l := by rw [hl]; nlinarith
  have hlB : l ≤ D * (N + 3) := by rw [hl]; exact Nat.mul_le_mul_left _ (by omega)
  set X := T * P / (Q * l) with hX
  have hXT : X ≤ T := by
    rw [hX]; apply Nat.div_le_of_le_mul
    have : P ≤ Q * l := by nlinarith
    calc T * P ≤ T * (Q * l) := Nat.mul_le_mul_left _ this
      _ = Q * l * T := by ring
  set M0 := P ^ 2 / (32 * Q) with hM0
  have hM0P : M0 ≤ P ^ 2 := Nat.div_le_self _ _
  set t := Nat.sqrt X with ht
  have htX : t ≤ X := Nat.sqrt_le_self X
  have hmt : M0 / t * t ≤ M0 := Nat.div_mul_le_self M0 t
  have hQ' : Q ≤ P * P := by rw [pow_two] at hQ; exact hQ
  have hM0P' : M0 ≤ P * P := by rw [← pow_two]; exact hM0P
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (N + 3) * (N + 3) * (N + 3) := ⟨_, rfl⟩
  have hN3 : (N + 3) ^ 3 = Z := by rw [hZ]; ring
  rw [hN3] at hBd
  have hZ1 : N + 3 ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hP4 : P * P ≤ 4 * Z := by
    rw [hZ]
    calc P * P ≤ (2 * (N + 3)) * (2 * (N + 3)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * ((N + 3) * (N + 3)) := by ring
      _ ≤ 4 * ((N + 3) * (N + 3) * (N + 3)) := Nat.mul_le_mul_left _
          (Nat.le_mul_of_pos_right _ (by omega))
  have hTP : T * P ≤ P * P := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = D * Z := ⟨_, rfl⟩
  have hYZ : Z ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_assoc, ← hY] at hBd
  have hPW : P * P ≤ 4 * ((N + 3) * (N + 3)) := by
    calc P * P ≤ (2 * (N + 3)) * (2 * (N + 3)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * ((N + 3) * (N + 3)) := by ring
  have hb4 : Q * l ≤ 4 * Y := by
    calc Q * l ≤ (4 * ((N + 3) * (N + 3))) * (D * (N + 3)) := Nat.mul_le_mul (by omega) hlB
      _ = 4 * (D * ((N + 3) * (N + 3) * (N + 3))) := by ring
      _ = 4 * Y := by rw [hY, hZ]
  have hPl : 8 * P * l ≤ 16 * Y := by
    calc 8 * P * l ≤ 8 * (2 * (N + 3)) * (D * (N + 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hlB
      _ = 16 * (D * ((N + 3) * (N + 3))) := by ring
      _ ≤ 16 * (D * Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by
          rw [hZ]; exact Nat.le_mul_of_pos_right _ (by omega)))
      _ = 16 * Y := by rw [hY]
  refine Runs.seq' (lgProg_runs (E := E) A c N Bd (by omega) hW h0) (fun B1 d1 hB1 => ?_)
    (k2 := 9 * N + 2 * Nat.log 2 D + 84) (by omega)
  obtain ⟨e1, e2, e3, e4, e9, e50, e52⟩ := hB1
  have f : ∀ x ∉ lgS, B1.v x = A.v x := e4
  refine Runs.seq' (parA_runs (E := E) D B1 d1 T P Q lg Bd hW (by rw [f 1 (by decide), h1])
    (by rw [f 2 (by decide), h2]) (by rw [f 3 (by decide), h3]) e9 e50 (by omega)
    (by omega) (by omega) (show Q * l ≤ Bd by omega)) (fun B2 d2 hB2 => ?_)
    (k2 := 9 * N + 52) (by omega)
  obtain ⟨g1, g2, g3, g4, g4', g5, g63⟩ := hB2
  have g : ∀ x ∉ parAS, B2.v x = B1.v x := g4
  refine Runs.seq' (tProg_runs (E := E) B2 d2 X Bd (by omega) hW g63
    (by rw [g 50 (by decide), e50])) (fun B3 d3 hB3 => ?_) (k2 := 27) (by omega)
  obtain ⟨k1, k2, k3, k4, k6⟩ := hB3
  have k : ∀ x ∉ tS, B3.v x = B2.v x := k4
  refine Runs.seq' (parB1_runs (E := E) B3 d3 M0 t P l Bd hW (by rw [k 5 (by decide), g5])
    k6 (by rw [k 2 (by decide), g 2 (by decide), f 2 (by decide), h2])
    (by rw [k 4 (by decide), g4']) (by rw [k 50 (by decide), g 50 (by decide), e50])
    (show M0 ≤ Bd by omega) (show t ≤ Bd by omega) (show 1 ≤ 8 * P * l from le_trans hl1 (Nat.le_mul_of_pos_left l (by omega)))
    (show 8 * P * l + M0 / t * t ≤ Bd by omega)) (fun B4 d4 hB4 => ?_)
    (k2 := 7) le_rfl
  obtain ⟨m1, m2, m3, m4, m7, m8⟩ := hB4
  have mm : ∀ x ∉ parB1S, B4.v x = B3.v x := m4
  refine (parB2_runs (E := E) B4 d4 M0 t (M0 / t) _ (by rw [mm 5 (by decide), k 5 (by decide), g5])
    (by rw [mm 6 (by decide), k6]) m7 m8
    (by rw [mm 50 (by decide), k 50 (by decide), g 50 (by decide), e50])).mono le_rfl ?_
  rintro B d ⟨n1, n2, n3, n4, n11, n12, n13, n47, n48, n49⟩
  have nn : ∀ x ∉ parB2S, B.v x = B4.v x := n4
  refine ⟨n1.trans (m1.trans (k1.trans (g1.trans e1))), n2.trans (m2.trans (k2.trans
    (g2.trans e2))), n3.trans (m3.trans (k3.trans (g3.trans e3))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    n11, n12, n13, n47, n48, n49⟩
  · intro x hx
    rw [nn x (notin_sub (by decide) hx), mm x (notin_sub (by decide) hx),
      k x (notin_sub (by decide) hx), g x (notin_sub (by decide) hx),
      f x (notin_sub (by decide) hx)]
  · rw [nn 9 (by decide), mm 9 (by decide), k 9 (by decide), g 9 (by decide), e9]
  · rw [nn 50 (by decide), mm 50 (by decide), k 50 (by decide), g 50 (by decide), e50]
  · rw [nn 4 (by decide), mm 4 (by decide), k 4 (by decide), g4']; rfl
  · rw [nn 5 (by decide), mm 5 (by decide), k 5 (by decide), g5]; rfl
  · rw [nn 6 (by decide), mm 6 (by decide), k6]; rfl
  · rw [nn 7 (by decide), m7]; rfl
  · rw [nn 8 (by decide), m8]; rfl

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

theorem cval_nv (c P : ℕ) (hP : (P : ℤ) < 2 ^ (w - 1)) :
    cval E c (nv w P) = nv w (draw (E.ω c) P) := by
  unfold cval; rw [nv_toNat hP, nv_ofNat]

def coins : HS := forLoop 24 12 26 27 (.seq (.coin 46 2) (.aset 2 24 46))

theorem coins_runs (A : St w) (c P nc Bd : ℕ) (hW : Win w Bd) (hPB : P ≤ Bd) (hnB : nc ≤ Bd)
    (h2 : A.v 2 = nv w P) (h12 : A.v 12 = nv w nc) :
    Runs E coins A c (38 * nc + 12) (fun B d => d = c + nc ∧ B.e = A.e ∧
      VFr A B [24, 26, 27, 46] ∧ AFr A B [2] ∧
      ∀ q < nc, B.a 2 q = nv w (draw (E.ω (c + q)) P)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c + k ∧ B.e = A.e ∧
    VFr A B [24, 26, 27, 46] ∧ AFr A B [2] ∧ ∀ q < k, B.a 2 q = nv w (draw (E.ω (c + q)) P)
  have H := forLoop_runs (E := E) 24 12 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.coin 46 2) (.aset 2 24 46)) nc 31 (hlt nc hnB) Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    (by rw [h12, nv_toInt (hlt nc hnB)])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hB2 : B.v 2 = nv w P := by rw [e3 2 (by decide), h2]
    have hkW : Win w k := hW.mono (by omega)
    refine Runs.seq' (k2 := 30) (r_coin 46 2 B d) (fun B1 d1 h => ?_) le_rfl
    obtain ⟨rfl, rfl⟩ := h
    refine (r_aset 2 24 46 _ _ (k := k) (by simp [hsv', hBi]) (win_lt hkW) hkW).mono le_rfl ?_
    rintro B' d' ⟨rfl, rfl⟩
    refine ⟨⟨by rw [e1]; ring, e2, (e3.setv 46 (by decide) _).seta _ _ _,
      (e4.setv _ _).seta 2 (by decide) _ _, fun q hq => ?_⟩, by simp [hsv'], by simp [hsv'],
      by simp [hsv']⟩
    simp only [St.seta_a, St.setv_a, if_true, true_and]
    by_cases hqk : q = k
    · subst hqk; rw [if_pos rfl, hsv', if_pos rfl, hB2, cval_nv _ _ (hlt P hPB), e1]
    · rw [if_neg hqk]; exact e5 q (by omega)

def walkBody : HS := .seq (.add 51 28 28) (.seq (.add 51 51 41) (.seq (.aget 52 2 51)
  (.seq (.add 51 51 31) (.seq (.aget 53 2 51) (.seq (.seq (.sub 54 40 0)
  (.ite 54 (.orc 55 40) (.mov 55 40))) (.seq (.mul 55 52 55) (.seq (.add 55 55 53)
  (.umod 40 55 2))))))))

def walk : HS := forLoop 28 6 30 31 walkBody

def walkS : List (Fin NV) := [28, 30, 31, 40, 51, 52, 53, 54, 55]

theorem gExt_lt (N P : ℕ) (f : ℕ → ℕ) (hf : ∀ x < N, f x < N) (hNP : N ≤ P) (x : ℕ)
    (hx : x < P) : gExt N f x < P := by
  unfold gExt; split_ifs with h
  · have := hf x h; omega
  · exact hx

theorem gstep_runs (A : St w) (c N P Bd x : ℕ) (f : ℕ → ℕ) (hEN : E.N = N) (hEf : E.f = f)
    (hW : Win w Bd) (hPB : P ≤ Bd) (hNP : N ≤ P) (hxP : x < P) (h0 : A.v 0 = nv w N)
    (h40 : A.v 40 = nv w x) :
    Runs E (.seq (.sub 54 40 0) (.ite 54 (.orc 55 40) (.mov 55 40))) A c 8
      (fun B d => B = (A.setv 54 (A.v 40 - A.v 0)).setv 55 (nv w (gExt N f x)) ∧ d = c) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hc' : ((A.setv 54 (A.v 40 - A.v 0)).v 54).toInt < 0 ↔ x < N := by
    rw [hsv', if_pos rfl, h40, h0, nv_lt_iff (hlt x (by omega)) (hlt N (by omega))]
  refine Runs.bind' (r_sub 54 40 0 A c) (Runs.ite (ka := 1) (kb := 2) (fun hc => ?_)
    (fun hc => ?_)) le_rfl
  · have hkN : x < N := hc'.1 hc
    refine (r_orc 55 40 _ c).mono le_rfl (fun B' d' h => ⟨?_, h.2⟩)
    rw [h.1]; congr 1
    rw [hsv', if_neg (by decide), h40, oval_nv N f hEN hEf x hkN (hlt x (by omega))]
    unfold gExt; rw [if_pos hkN]
  · have hkN : ¬ x < N := fun h => hc (hc'.2 h)
    refine (r_mov 55 40 _ c).mono le_rfl (fun B' d' h => ⟨?_, h.2⟩)
    rw [h.1]; congr 1
    rw [hsv', if_neg (by decide), h40]
    unfold gExt; rw [if_neg hkN]

theorem chainPt_lt (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (x0 : ℕ) (hx : x0 < P) :
    ∀ k, chainPt P g hs x0 k < P := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    unfold chainPt
    split_ifs
    · unfold hstep; exact Nat.mod_lt _ (by omega)
    · exact ih

theorem chainPt_succ (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (x0 k : ℕ) (hk : k < t) :
    chainPt P g hs x0 (k + 1) = hstep P g (hs ⟨k, hk⟩) (chainPt P g hs x0 k) := by
  rw [chainPt, dif_pos hk]

theorem walk_runs (A : St w) (c N P Bd t base x0 : ℕ) (f : ℕ → ℕ) (hs : Fin t → ℕ × ℕ)
    (hEN : E.N = N) (hEf : E.f = f) (hf : ∀ x < N, f x < N) (hW : Win w Bd) (hPB : P * P ≤ Bd)
    (hNP : N ≤ P) (hbB : base + 2 * t ≤ Bd) (hx0 : x0 < P) (hhs : ∀ j, (hs j).1 < P ∧ (hs j).2 < P)
    (h0 : A.v 0 = nv w N) (h2 : A.v 2 = nv w P) (h6 : A.v 6 = nv w t) (h40 : A.v 40 = nv w x0)
    (h41 : A.v 41 = nv w base)
    (hc1 : ∀ j : Fin t, A.a 2 (base + 2 * j) = nv w (hs j).1)
    (hc2 : ∀ j : Fin t, A.a 2 (base + 2 * j + 1) = nv w (hs j).2) :
    Runs E walk A c (81 * t + 12) (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧ VFr A B walkS ∧
      B.v 40 = nv w (chainPt P (gExt N f) hs x0 t)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hP0 : 0 < P := by omega
  have hPB' : P ≤ Bd := le_trans (Nat.le_mul_self P) hPB
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧
    VFr A B walkS ∧ B.v 40 = nv w (chainPt P (gExt N f) hs x0 k)
  have H := forLoop_runs (E := E) 28 6 30 31 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) walkBody t 74 (hlt t (by omega)) Inv ?_ ?_ A c
    ⟨rfl, rfl, rfl, VFr.refl _ _, h40⟩ (by rw [h6, nv_toInt (hlt t (by omega))])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    have hx40 : x ≠ 40 := by rcases hx with rfl | rfl | rfl <;> decide
    exact ⟨e1, e2, e3, e4.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u,
      by rw [hsv', if_neg (Ne.symm hx40)]; exact e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn
    have hBi : B.v 28 = nv w k := v_of_toInt hi
    have hone' : B.v 31 = nv w 1 := by rw [hone, nv_one_eq]
    have hB0 : B.v 0 = nv w N := by rw [e4 0 (by decide), h0]
    have hB2 : B.v 2 = nv w P := by rw [e4 2 (by decide), h2]
    have hB41 : B.v 41 = nv w base := by rw [e4 41 (by decide), h41]
    set x := chainPt P (gExt N f) hs x0 k with hx
    have hxP : x < P := chainPt_lt P _ hs x0 hx0 k
    set a := (hs ⟨k, hk⟩).1 with ha
    set b := (hs ⟨k, hk⟩).2 with hb
    have haP : a < P := (hhs _).1
    have hbP : b < P := (hhs _).2
    have hgx := gExt_lt N P f hf hNP x hxP
    set gx := gExt N f x with hgxd
    have hab : a * gx + b < P * P := by
      have h1 : a * gx ≤ (P - 1) * (P - 1) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (P - 1) * (P - 1) + (P - 1) < P * P := by
        obtain ⟨q, rfl⟩ : ∃ q, P = q + 1 := ⟨P - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; nlinarith
      omega
    have i1 : nv w k + nv w k + nv w base = nv w (base + 2 * k) := by
      rw [nv_add, nv_add]; congr 1; ring
    have i2 : nv w (base + 2 * k) + nv w 1 = nv w (base + 2 * k + 1) := nv_add _ _
    have w1 : Win w (base + 2 * k) := hW.mono (by omega)
    have w2 : Win w (base + 2 * k + 1) := hW.mono (by omega)
    have ca : B.a 2 (base + 2 * k) = nv w a := by rw [e3]; simpa using hc1 ⟨k, hk⟩
    have cb : B.a 2 (base + 2 * k + 1) = nv w b := by rw [e3]; simpa using hc2 ⟨k, hk⟩
    refine Runs.bind' (r_add 51 28 28 B d) (Runs.bind' (r_add 51 51 41 _ d) (Runs.bind'
      (r_aget 52 2 51 _ d (k := base + 2 * k) ?i1 (win_lt w1) w1) (Runs.bind' (r_add 51 51 31 _ d)
      (Runs.bind' (r_aget 53 2 51 _ d (k := base + 2 * k + 1) ?i2 (win_lt w2) w2) (Runs.bind'
      (gstep_runs _ d N P Bd x f hEN hEf hW hPB' hNP hxP ?g0 ?g40) (Runs.bind' (r_mul 55 52 55 _ d)
      (Runs.bind' (r_add 55 55 53 _ d) (Runs.last (r_umod 40 55 2 _ d) ?post) le_rfl) le_rfl)
      le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
    case i1 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, hB41, i1]
    case i2 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, hB41, i1,
      hone', i2]
    case g0 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hB0]
    case g40 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false]; exact e5
    case post =>
      have vfr := ((((((((((e4.setv 51 (by decide) (B.v 28 + B.v 28)).setv 51 (by decide)
        (nv w k + nv w k + B.v 41)).setv 52 (by decide) (nv w a)).setv 51 (by decide)
        (nv w 0)).setv 53 (by decide) (nv w b)).setv 54 (by decide) (nv w 0)).setv 55 (by decide)
        (nv w 0)).setv 55 (by decide) (nv w 0)).setv 55 (by decide) (nv w 0)).setv 40 (by decide)
        (nv w 0))
      refine ⟨⟨e1, e2, by simp [e3], ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro y hy
        have : y ≠ 40 ∧ y ≠ 51 ∧ y ≠ 52 ∧ y ≠ 53 ∧ y ≠ 54 ∧ y ≠ 55 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hy (by decide))
        obtain ⟨n40, n51, n52, n53, n54, n55⟩ := this
        simp only [hsv', if_neg n40, if_neg n51, if_neg n52, if_neg n53, if_neg n54, if_neg n55]
        exact e4 y hy
      · simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, hBi, hB41, i1,
          hone', i2, ca, cb, hB2, nv_mul, nv_add]
        rw [nv_umod (hlt _ (le_of_lt (lt_of_lt_of_le hab hPB))) (hlt _ hPB'), chainPt_succ _ _ _ _ _ hk]
        rfl
      · simp [hsv']
      · simp [hsv']
      · simp [hsv']

def chainBody : HS := .seq (.udiv 56 24 7) (.seq (.umod 57 24 7) (.seq (.mul 58 56 11)
  (.seq (.add 59 58 57) (.seq (.aget 40 2 59) (.seq (.mov 60 40) (.seq (.add 41 58 7)
  (.seq walk (.seq (.aset 3 24 40) (.seq (.aset 4 24 60) (.seq (.aset 5 24 56)
  (.aset 6 24 24)))))))))))

def chains : HS := forLoop 24 13 26 27 chainBody

def chainS : List (Fin NV) := [24, 26, 27, 28, 30, 31, 40, 41, 51, 52, 53, 54, 55, 56, 57, 58, 59,
  60]

theorem chains_runs (A : St w) (c N Bd : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ)
    (hEN : E.N = N) (hEf : E.f = f) (hf : ∀ x < N, f x < N) (hW : Win w Bd)
    (hPB : pr.P * pr.P ≤ Bd) (hN : 1 ≤ N) (hNP : N ≤ pr.P) (hm : 1 ≤ pr.m)
    (hcB : pr.ell * blockLen pr ≤ Bd)
    (hdr : ∀ q < pr.ell * blockLen pr, dr q < pr.P)
    (h0 : A.v 0 = nv w N) (h2 : A.v 2 = nv w pr.P) (h6 : A.v 6 = nv w pr.t)
    (h7 : A.v 7 = nv w pr.m) (h11 : A.v 11 = nv w (blockLen pr))
    (h13 : A.v 13 = nv w (pr.ell * pr.m))
    (hcoin : ∀ q < pr.ell * blockLen pr, A.a 2 q = nv w (dr q)) :
    Runs E chains A c (pr.ell * pr.m * (81 * pr.t + 176) + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B chainS ∧ AFr A B [3, 4, 5, 6] ∧
      ∀ idx < pr.ell * pr.m,
        B.a 3 idx = nv w (chainEnd pr.P (gExt N f) (hashes pr dr (idx / pr.m))
          (dr (idx / pr.m * blockLen pr + idx % pr.m))) ∧
        B.a 4 idx = nv w (dr (idx / pr.m * blockLen pr + idx % pr.m)) ∧
        B.a 5 idx = nv w (idx / pr.m) ∧ B.a 6 idx = nv w idx) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  set m := pr.m with hmdef
  set t := pr.t with htdef
  set ell := pr.ell with helldef
  set P := pr.P with hPdef
  have hblk : blockLen pr = m + 2 * t := rfl
  have hP0 : 0 < P := by omega
  have hPB' : P ≤ Bd := le_trans (Nat.le_mul_self P) hPB
  have hniB : ell * m ≤ Bd := le_trans (Nat.mul_le_mul_left _ (by rw [hblk]; omega)) hcB
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B chainS ∧
    AFr A B [3, 4, 5, 6] ∧ ∀ idx < k,
        B.a 3 idx = nv w (chainEnd P (gExt N f) (hashes pr dr (idx / m))
          (dr (idx / m * blockLen pr + idx % m))) ∧
        B.a 4 idx = nv w (dr (idx / m * blockLen pr + idx % m)) ∧
        B.a 5 idx = nv w (idx / m) ∧ B.a 6 idx = nv w idx
  have H := forLoop_runs (E := E) 24 13 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) chainBody (ell * m) (81 * t + 169) (hlt _ hniB) Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    (by rw [h13, nv_toInt (hlt _ hniB)])
  · exact H.mono (by nlinarith) (fun B d h => h.1)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hB0 : B.v 0 = nv w N := by rw [e3 0 (by decide), h0]
    have hB2 : B.v 2 = nv w P := by rw [e3 2 (by decide), h2]
    have hB6 : B.v 6 = nv w t := by rw [e3 6 (by decide), h6]
    have hB7 : B.v 7 = nv w m := by rw [e3 7 (by decide), h7]
    have hB11 : B.v 11 = nv w (m + 2 * t) := by rw [e3 11 (by decide), h11, hblk]
    have hBa2 : B.a 2 = A.a 2 := e4 2 (by decide)
    set i := k / m with hi'
    set u := k % m with hu'
    have hil : i < ell := (Nat.div_lt_iff_lt_mul (by omega)).2 hk
    have hum : u < m := Nat.mod_lt _ (by omega)
    have hib : (i + 1) * (m + 2 * t) ≤ ell * (m + 2 * t) := Nat.mul_le_mul_right _ hil
    have hib' : i * (m + 2 * t) + (m + 2 * t) = (i + 1) * (m + 2 * t) := by ring
    have hkB : k ≤ Bd := by omega
    have hmB : m ≤ Bd := by
      have : m ≤ ell * m := Nat.le_mul_of_pos_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hil)
      omega
    have hidx' : i * (m + 2 * t) + u < ell * (m + 2 * t) :=
      calc i * (m + 2 * t) + u < i * (m + 2 * t) + (m + 2 * t) := by omega
        _ = (i + 1) * (m + 2 * t) := hib'
        _ ≤ ell * (m + 2 * t) := hib
    have hidx : i * (m + 2 * t) + u < ell * blockLen pr := by rw [hblk]; exact hidx'
    have wix : Win w (i * (m + 2 * t) + u) := hW.mono (by rw [hblk] at hcB; omega)
    have wk : Win w k := hW.mono hkB
    have hs0 : dr (i * (m + 2 * t) + u) < P := hdr _ hidx
    set x0 := dr (i * (m + 2 * t) + u) with hx0
    have v56 : nv w k / nv w m = nv w i := nv_udiv (hlt _ hkB) (hlt _ hmB)
    have v57 : nv w k % nv w m = nv w u := nv_umod (hlt _ hkB) (hlt _ hmB)

    refine Runs.bind' (r_udiv 56 24 7 B d) (Runs.bind' (r_umod 57 24 7 _ d) (Runs.bind'
      (r_mul 58 56 11 _ d) (Runs.bind' (r_add 59 58 57 _ d) (Runs.bind'
      (r_aget 40 2 59 _ d (k := i * (m + 2 * t) + u) ?ix (win_lt wix) wix) (Runs.bind'
      (r_mov 60 40 _ d) (Runs.bind' (r_add 41 58 7 _ d) (Runs.seq' (walk_runs (E := E) _ d N P Bd t
        (i * (m + 2 * t) + m) x0 f (hashes pr dr i) hEN hEf hf hW hPB hNP ?hbB hs0 ?hhs ?w0 ?w2 ?w6
        ?w40 ?w41 ?hc1 ?hc2) (fun B' d' hB' => ?rest) (k2 := 120) le_rfl) le_rfl) le_rfl) le_rfl)
      le_rfl) le_rfl) le_rfl) (by omega)
    case ix => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, hB7, hB11,
      v56, v57, nv_mul, nv_add]
    case hbB => rw [hblk] at hcB; nlinarith
    case hhs =>
      intro j
      have hj := j.2
      have h1 : i * blockLen pr + m + 2 * j + 1 < ell * blockLen pr := by rw [hblk]; omega
      exact ⟨hdr _ (by omega), hdr _ h1⟩
    case w0 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hB0]
    case w2 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hB2]
    case w6 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hB6]
    case w40 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, hBa2]
                rw [hcoin _ hidx]
    case w41 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, hB7, hB11,
      v56, nv_mul, nv_add]
    case hc1 =>
      intro j
      have hj := j.2
      simp only [St.setv_a, hBa2]
      rw [hcoin _ (by rw [hblk]; omega)]
      rfl
    case hc2 =>
      intro j
      have hj := j.2
      simp only [St.setv_a, hBa2]
      rw [hcoin _ (by rw [hblk]; omega)]
      rfl
    case rest =>
      obtain ⟨g1, g2, g3, g4, g40⟩ := hB'
      have gv : ∀ x, x ∉ walkS → B'.v x = _ := g4
      have b24 : B'.v 24 = nv w k := by
        rw [gv 24 (by decide)]; simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, hBi]
      have b60 : B'.v 60 = nv w x0 := by
        rw [gv 60 (by decide)]
        simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, St.setv_a, hBa2]
        rw [hcoin _ hidx]
      have b56 : B'.v 56 = nv w i := by
        rw [gv 56 (by decide)]
        simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, hBi, hB7, v56]
      refine Runs.bind' (r_aset 3 24 40 B' d' (k := k) b24 (win_lt wk) wk) (Runs.bind'
        (r_aset 4 24 60 _ d' (k := k) b24 (win_lt wk) wk) (Runs.bind'
        (r_aset 5 24 56 _ d' (k := k) b24 (win_lt wk) wk) (Runs.last
        (r_aset 6 24 24 _ d' (k := k) b24 (win_lt wk) wk) ?_) le_rfl) le_rfl) le_rfl
      refine ⟨⟨g1.trans e1, g2.trans e2, ?_, ?_, fun idx hidx2 => ?_⟩, ?_, ?_, ?_⟩
      · intro x hx
        have hxw : x ∉ walkS := notin_sub (by decide) hx
        have : x ≠ 40 ∧ x ≠ 41 ∧ x ≠ 56 ∧ x ≠ 57 ∧ x ≠ 58 ∧ x ≠ 59 ∧ x ≠ 60 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
        obtain ⟨n40, n41, n56, n57, n58, n59, n60⟩ := this
        show B'.v x = A.v x
        rw [gv x hxw]
        simp only [hsv', if_neg n40, if_neg n41, if_neg n56, if_neg n57, if_neg n58, if_neg n59,
          if_neg n60]
        exact e3 x hx
      · intro t' ht'
        have : t' ≠ 3 ∧ t' ≠ 4 ∧ t' ≠ 5 ∧ t' ≠ 6 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact ht' (by decide))
        funext q
        simp only [St.seta_a, St.seta_v, this.1, this.2.1, this.2.2.1, this.2.2.2, false_and,
          if_false, g3, St.setv_a]
        exact congrFun (e4 t' ht') q
      · simp only [St.seta_a, Fin.isValue, Fin.reduceEq, if_false, if_true, true_and, false_and,
          g3, St.setv_a]
        by_cases hq : idx = k
        · subst hq
          rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
          simp only [St.seta_v]
          refine ⟨?_, ?_, ?_, b24⟩
          · rw [g40]; rfl
          · simp only [St.seta_v, b60]; rfl
          · simp only [St.seta_v, b56]; rfl
        · rw [if_neg hq, if_neg hq, if_neg hq, if_neg hq]
          exact e5 idx (by omega)
      · simp only [St.seta_v]; exact b24.trans hBi.symm
      · simp only [St.seta_v]; rw [gv 13 (by decide)]; simp [hsv']
      · simp only [St.seta_v]; rw [gv 27 (by decide)]; simp [hsv']

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

theorem wloop2_runs (nV : Fin NV) (body : HS) (K base cb Bd : ℕ) (S : List (Fin NV))
    (hW : Win w Bd) (hK : K ≤ Bd) (h24 : (24 : Fin NV) ∈ S) (h26 : (26 : Fin NV) ∈ S)
    (h27 : (27 : Fin NV) ∈ S) (hn : nV ∉ S) (X Y : ℕ → BitVec w) (A : St w) (c : ℕ)
    (hA : A.v nV = nv w K)
    (hbody : ∀ k < K, ∀ B d, d = c → B.a = A.a → VFr A B S → B.v 24 = nv w k → B.v 27 = nv w 1 →
      Runs E body B d cb (fun B' d' => d' = c ∧ B'.a = A.a ∧ VFr B B' S ∧ B'.v 24 = B.v 24 ∧
        B'.v 27 = B.v 27 ∧
        B'.e = fun a => if a = base + 2 * k + 1 then Y k else if a = base + 2 * k then X k
          else B.e a)) :
    Runs E (forLoop 24 nV 26 27 body) A c (K * (cb + 7) + 12) (fun B d => d = c ∧ B.a = A.a ∧
      VFr A B S ∧ (∀ a, (a < base ∨ base + 2 * K ≤ a) → B.e a = A.e a) ∧
      ∀ k < K, B.e (base + 2 * k) = X k ∧ B.e (base + 2 * k + 1) = Y k) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hn24 : (24 : Fin NV) ≠ nV := fun h => hn (h ▸ h24)
  have hn26 : (26 : Fin NV) ≠ nV := fun h => hn (h ▸ h26)
  have hn27 : (27 : Fin NV) ≠ nV := fun h => hn (h ▸ h27)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.a = A.a ∧ VFr A B S ∧
    (∀ a, (a < base ∨ base + 2 * k ≤ a) → B.e a = A.e a) ∧
    ∀ k' < k, B.e (base + 2 * k') = X k' ∧ B.e (base + 2 * k' + 1) = Y k'
  have H := forLoop_runs (E := E) 24 nV 26 27 hn24 (by decide) (by decide) hn26.symm hn27.symm
    (by decide) body K cb (hlt K hK) Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, fun a _ => rfl, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    (by rw [hA, nv_toInt (hlt K hK)])
  · exact H.mono le_rfl (fun B d h => h.1)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> assumption) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hnn
    refine (hbody k hk B d e1 e2 e3 (v_of_toInt hi) (by rw [hone, nv_one_eq])).mono le_rfl ?_
    rintro B' d' ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨⟨g1, g2, e3.trans g3, fun a ha => ?_, fun k' hk' => ?_⟩, g4, g3 nV hn, g5⟩
    · rw [g6]
      have h1 : a ≠ base + 2 * k + 1 := by omega
      have h2 : a ≠ base + 2 * k := by omega
      simp only [if_neg h1, if_neg h2]
      exact e4 a (by omega)
    · rw [g6]; simp only []
      by_cases hkk : k' = k
      · subst hkk; simp
      · have h1 : base + 2 * k' ≠ base + 2 * k + 1 := by omega
        have h2 : base + 2 * k' ≠ base + 2 * k := by omega
        have h3 : base + 2 * k' + 1 ≠ base + 2 * k + 1 := by omega
        have h4 : base + 2 * k' + 1 ≠ base + 2 * k := by omega
        simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        exact e5 k' (by omega)

theorem wloop1_runs (nV : Fin NV) (body : HS) (K base cb Bd : ℕ) (S : List (Fin NV))
    (hW : Win w Bd) (hK : K ≤ Bd) (h24 : (24 : Fin NV) ∈ S) (h26 : (26 : Fin NV) ∈ S)
    (h27 : (27 : Fin NV) ∈ S) (hn : nV ∉ S) (X : ℕ → BitVec w) (A : St w) (c : ℕ)
    (hA : A.v nV = nv w K)
    (hbody : ∀ k < K, ∀ B d, d = c → B.a = A.a → VFr A B S → B.v 24 = nv w k → B.v 27 = nv w 1 →
      Runs E body B d cb (fun B' d' => d' = c ∧ B'.a = A.a ∧ VFr B B' S ∧ B'.v 24 = B.v 24 ∧
        B'.v 27 = B.v 27 ∧ B'.e = fun a => if a = base + k then X k else B.e a)) :
    Runs E (forLoop 24 nV 26 27 body) A c (K * (cb + 7) + 12) (fun B d => d = c ∧ B.a = A.a ∧
      VFr A B S ∧ (∀ a, (a < base ∨ base + K ≤ a) → B.e a = A.e a) ∧
      ∀ k < K, B.e (base + k) = X k) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hn24 : (24 : Fin NV) ≠ nV := fun h => hn (h ▸ h24)
  have hn26 : (26 : Fin NV) ≠ nV := fun h => hn (h ▸ h26)
  have hn27 : (27 : Fin NV) ≠ nV := fun h => hn (h ▸ h27)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.a = A.a ∧ VFr A B S ∧
    (∀ a, (a < base ∨ base + k ≤ a) → B.e a = A.e a) ∧ ∀ k' < k, B.e (base + k') = X k'
  have H := forLoop_runs (E := E) 24 nV 26 27 hn24 (by decide) (by decide) hn26.symm hn27.symm
    (by decide) body K cb (hlt K hK) Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, fun a _ => rfl, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    (by rw [hA, nv_toInt (hlt K hK)])
  · exact H.mono le_rfl (fun B d h => h.1)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> assumption) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hnn
    refine (hbody k hk B d e1 e2 e3 (v_of_toInt hi) (by rw [hone, nv_one_eq])).mono le_rfl ?_
    rintro B' d' ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨⟨g1, g2, e3.trans g3, fun a ha => ?_, fun k' hk' => ?_⟩, g4, g3 nV hn, g5⟩
    · rw [g6]
      have h1 : a ≠ base + k := by omega
      simp only [if_neg h1]
      exact e4 a (by omega)
    · rw [g6]
      by_cases hkk : k' = k
      · subst hkk; simp
      · have h1 : base + k' ≠ base + k := by omega
        simp only [if_neg h1]
        exact e5 k' (by omega)

def hashBody : HS := .seq (.udiv 56 24 6) (.seq (.umod 57 24 6) (.seq (.mul 58 56 11)
  (.seq (.add 58 58 7) (.seq (.add 59 57 57) (.seq (.add 58 58 59) (.seq (.add 60 24 24)
  (.seq (.add 60 60 61) (.seq (.aget 62 2 58) (.seq (.eset 60 62) (.seq (.add 58 58 27)
  (.seq (.add 60 60 27) (.seq (.aget 62 2 58) (.eset 60 62)))))))))))))

def hashS : List (Fin NV) := [24, 26, 27, 56, 57, 58, 59, 60, 62]

theorem hashBody_runs (A : St w) (c t m blk ell Bd : ℕ) (dr : ℕ → ℕ) (hW : Win w Bd)
    (ht : 1 ≤ t) (hblk : m + 2 * t ≤ blk) (hcB : ell * blk + 2 * (ell * t) + 9 ≤ Bd)
    (h6 : A.v 6 = nv w t) (h7 : A.v 7 = nv w m) (h11 : A.v 11 = nv w blk)
    (h61 : A.v 61 = nv w 7) (hcoin : ∀ q < ell * blk, A.a 2 q = nv w (dr q)) :
    ∀ k < ell * t, ∀ B d, d = c → B.a = A.a → VFr A B hashS → B.v 24 = nv w k →
      B.v 27 = nv w 1 →
      Runs E hashBody B d 72 (fun B' d' => d' = c ∧ B'.a = A.a ∧ VFr B B' hashS ∧
        B'.v 24 = B.v 24 ∧ B'.v 27 = B.v 27 ∧
        B'.e = fun a => if a = 7 + 2 * k + 1 then nv w (dr (k / t * blk + m + 2 * (k % t) + 1))
          else if a = 7 + 2 * k then nv w (dr (k / t * blk + m + 2 * (k % t))) else B.e a) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  intro k hk B d e1 e2 e3 h24 h27
  have g : ∀ x ∉ hashS, B.v x = A.v x := e3
  have b6 : B.v 6 = nv w t := by rw [g 6 (by decide), h6]
  have b7 : B.v 7 = nv w m := by rw [g 7 (by decide), h7]
  have b11 : B.v 11 = nv w blk := by rw [g 11 (by decide), h11]
  have b61 : B.v 61 = nv w 7 := by rw [g 61 (by decide), h61]
  set i := k / t with hi
  set j := k % t with hj
  have hil : i < ell := (Nat.div_lt_iff_lt_mul (by omega)).2 hk
  have hjt : j < t := Nat.mod_lt _ (by omega)
  have hib : (i + 1) * blk ≤ ell * blk := Nat.mul_le_mul_right _ hil
  have hib' : i * blk + blk = (i + 1) * blk := by ring
  have hc : i * blk + m + 2 * j + 1 < ell * blk := by omega
  have htB : t ≤ Bd := by
    have : t ≤ ell * t := Nat.le_mul_of_pos_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hil)
    omega
  have hkB : k ≤ Bd := by omega
  have v56 : nv w k / nv w t = nv w i := nv_udiv (hlt _ hkB) (hlt _ htB)
  have v57 : nv w k % nv w t = nv w j := nv_umod (hlt _ hkB) (hlt _ htB)
  have i58 : nv w i * nv w blk + nv w m + (nv w j + nv w j) = nv w (i * blk + m + 2 * j) := by
    rw [nv_mul, nv_add, nv_add, nv_add]; congr 1; ring
  have i58' : nv w (i * blk + m + 2 * j) + nv w 1 = nv w (i * blk + m + 2 * j + 1) := nv_add _ _
  have i60 : nv w k + nv w k + nv w 7 = nv w (7 + 2 * k) := by
    rw [nv_add, nv_add]; congr 1; ring
  have i60' : nv w (7 + 2 * k) + nv w 1 = nv w (7 + 2 * k + 1) := nv_add _ _
  have w1 : Win w (i * blk + m + 2 * j) := hW.mono (by omega)
  have w2 : Win w (i * blk + m + 2 * j + 1) := hW.mono (by omega)
  refine Runs.bind' (r_udiv 56 24 6 B d) (Runs.bind' (r_umod 57 24 6 _ d) (Runs.bind'
    (r_mul 58 56 11 _ d) (Runs.bind' (r_add 58 58 7 _ d) (Runs.bind' (r_add 59 57 57 _ d)
    (Runs.bind' (r_add 58 58 59 _ d) (Runs.bind' (r_add 60 24 24 _ d) (Runs.bind'
    (r_add 60 60 61 _ d) (Runs.bind' (r_aget 62 2 58 _ d (k := i * blk + m + 2 * j) ?a1
      (win_lt w1) w1) (Runs.bind' (r_eset 60 62 _ d (k := 7 + 2 * k) ?a2 (hlt _ (by omega)))
    (Runs.bind' (r_add 58 58 27 _ d) (Runs.bind' (r_add 60 60 27 _ d) (Runs.bind'
    (r_aget 62 2 58 _ d (k := i * blk + m + 2 * j + 1) ?a3 (win_lt w2) w2)
    (Runs.last (r_eset 60 62 _ d (k := 7 + 2 * k + 1) ?a4 (hlt _ (by omega))) ?post)
    le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    le_rfl
  case a1 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, h24, b6, b7, b11,
    v56, v57, i58]
  case a2 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, h24, b61, i60]
  case a3 => simp only [hsv', St.seta_v, St.sete_v, Fin.isValue, Fin.reduceEq, if_true, if_false,
    h24, b6, b7, b11, h27, v56, v57, i58, i58']
  case a4 => simp only [hsv', St.sete_v, Fin.isValue, Fin.reduceEq, if_true, if_false, h24, b61,
    h27, i60, i60']
  case post =>
    refine ⟨e1, by simp [e2], ?_, by simp [hsv'], by simp [hsv'], ?_⟩
    · intro x hx
      have : x ≠ 56 ∧ x ≠ 57 ∧ x ≠ 58 ∧ x ≠ 59 ∧ x ≠ 60 ∧ x ≠ 62 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
      obtain ⟨n56, n57, n58, n59, n60, n62⟩ := this
      simp only [St.sete_v, hsv', if_neg n56, if_neg n57, if_neg n58, if_neg n59, if_neg n60,
        if_neg n62]
    · funext a
      simp only [St.sete_e, St.setv_e, St.sete_v, St.setv_a, St.sete_a, hsv', Fin.isValue,
        Fin.reduceEq, if_true, if_false, h24, b6, b7, b11, h27, v56, v57, i58, i58', e2]
      rw [hcoin _ hc, hcoin _ (by omega)]

def pairsBody : HS := .seq (.aget 56 9 24) (.seq (.add 57 24 24) (.seq (.add 57 57 15)
  (.seq (.aget 58 3 56) (.seq (.eset 57 58) (.seq (.add 57 57 27) (.seq (.aget 58 4 56)
  (.eset 57 58)))))))

def pairsS : List (Fin NV) := [24, 26, 27, 56, 57, 58]

theorem pairsBody_runs (A : St w) (c ni base Bd : ℕ) (pm eK sK : ℕ → ℕ) (hW : Win w Bd)
    (hnB : base + 2 * ni + 2 ≤ Bd) (h15 : A.v 15 = nv w base)
    (hpm : ∀ k < ni, A.a 9 k = nv w (pm k)) (hpm' : ∀ k < ni, pm k < ni)
    (he : ∀ x < ni, A.a 3 x = nv w (eK x)) (hs : ∀ x < ni, A.a 4 x = nv w (sK x)) :
    ∀ k < ni, ∀ B d, d = c → B.a = A.a → VFr A B pairsS → B.v 24 = nv w k →
      B.v 27 = nv w 1 →
      Runs E pairsBody B d 95 (fun B' d' => d' = c ∧ B'.a = A.a ∧ VFr B B' pairsS ∧
        B'.v 24 = B.v 24 ∧ B'.v 27 = B.v 27 ∧
        B'.e = fun a => if a = base + 2 * k + 1 then nv w (sK (pm k))
          else if a = base + 2 * k then nv w (eK (pm k)) else B.e a) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  intro k hk B d e1 e2 e3 h24 h27
  have g : ∀ x ∉ pairsS, B.v x = A.v x := e3
  have b15 : B.v 15 = nv w base := by rw [g 15 (by decide), h15]
  have wk : Win w k := hW.mono (by omega)
  have hp := hpm' k hk
  have wp : Win w (pm k) := hW.mono (by omega)
  have i57 : nv w k + nv w k + nv w base = nv w (base + 2 * k) := by
    rw [nv_add, nv_add]; congr 1; ring
  have i57' : nv w (base + 2 * k) + nv w 1 = nv w (base + 2 * k + 1) := nv_add _ _
  have a9 : B.a 9 k = nv w (pm k) := by rw [e2]; exact hpm k hk
  refine Runs.bind' (r_aget 56 9 24 B d (k := k) h24 (win_lt wk) wk) (Runs.bind'
    (r_add 57 24 24 _ d) (Runs.bind' (r_add 57 57 15 _ d) (Runs.bind'
    (r_aget 58 3 56 _ d (k := pm k) ?a1 (win_lt wp) wp) (Runs.bind'
    (r_eset 57 58 _ d (k := base + 2 * k) ?a2 (hlt _ (by omega))) (Runs.bind'
    (r_add 57 57 27 _ d) (Runs.bind' (r_aget 58 4 56 _ d (k := pm k) ?a3 (win_lt wp) wp)
    (Runs.last (r_eset 57 58 _ d (k := base + 2 * k + 1) ?a4 (hlt _ (by omega))) ?post)
    le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
  case a1 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, a9]
  case a2 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, h24, b15, i57]
  case a3 => simp only [hsv', St.sete_v, Fin.isValue, Fin.reduceEq, if_true, if_false, a9]
  case a4 => simp only [hsv', St.sete_v, Fin.isValue, Fin.reduceEq, if_true, if_false, h24, b15,
    h27, i57, i57']
  case post =>
    refine ⟨e1, by simp [e2], ?_, by simp [hsv'], by simp [hsv'], ?_⟩
    · intro x hx
      have : x ≠ 56 ∧ x ≠ 57 ∧ x ≠ 58 := by
        refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
      obtain ⟨n56, n57, n58⟩ := this
      simp only [St.sete_v, hsv', if_neg n56, if_neg n57, if_neg n58]
    · funext a
      simp only [St.sete_e, St.setv_e, St.sete_v, St.setv_a, St.sete_a, hsv', Fin.isValue,
        Fin.reduceEq, if_true, if_false, a9, e2]
      rw [he _ hp, hs _ hp]

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

def hdrProg : HS := .seq (.setc 41 1) (.seq (.eset 41 40) (.seq (.setc 41 2) (.seq (.eset 41 0)
  (.seq (.setc 41 3) (.seq (.eset 41 2) (.seq (.setc 41 4) (.seq (.eset 41 8) (.seq (.setc 41 5)
  (.seq (.eset 41 7) (.seq (.setc 41 6) (.eset 41 6)))))))))))

theorem win_small {Bd : ℕ} (hW : Win w Bd) : ∀ k ≤ 100, (k : ℤ) < 2 ^ (w - 1) := by
  intro k hk
  unfold Win at hW
  have : ((100 + 32 * Bd + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast hW
  push_cast at this; omega

theorem hdrProg_runs (A : St w) (c : ℕ) (Bd : ℕ) (hW : Win w Bd) :
    Runs E hdrProg A c 84 (fun B d => d = c ∧ B.a = A.a ∧ VFr A B [41] ∧
      B.e 1 = A.v 40 ∧ B.e 2 = A.v 0 ∧ B.e 3 = A.v 2 ∧ B.e 4 = A.v 8 ∧ B.e 5 = A.v 7 ∧
      B.e 6 = A.v 6 ∧ ∀ a, (a = 0 ∨ 7 ≤ a) → B.e a = A.e a) := by
  have hlt := win_small hW
  refine Runs.bind' (r_setn 41 1 A c) (Runs.bind' (r_eset 41 40 _ c (k := 1) (by simp [hsv'])
    (hlt 1 (by omega))) (Runs.bind' (r_setn 41 2 _ c) (Runs.bind' (r_eset 41 0 _ c (k := 2)
    (by simp [hsv']) (hlt 2 (by omega))) (Runs.bind' (r_setn 41 3 _ c) (Runs.bind'
    (r_eset 41 2 _ c (k := 3) (by simp [hsv']) (hlt 3 (by omega))) (Runs.bind' (r_setn 41 4 _ c)
    (Runs.bind' (r_eset 41 8 _ c (k := 4) (by simp [hsv']) (hlt 4 (by omega))) (Runs.bind'
    (r_setn 41 5 _ c) (Runs.bind' (r_eset 41 7 _ c (k := 5) (by simp [hsv']) (hlt 5 (by omega)))
    (Runs.bind' (r_setn 41 6 _ c) (Runs.last (r_eset 41 6 _ c (k := 6) (by simp [hsv'])
    (hlt 6 (by omega))) ?_) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    le_rfl) le_rfl) ?_
  · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · intro x hx
      have : x ≠ 41 := by rintro rfl; exact hx (by decide)
      simp only [St.sete_v, hsv', if_neg this]
    · simp [hsv']
    · simp [hsv']
    · simp [hsv']
    · simp [hsv']
    · simp [hsv']
    · simp [hsv']
    · have h1 : a ≠ 1 := by omega
      have h2 : a ≠ 2 := by omega
      have h3 : a ≠ 3 := by omega
      have h4 : a ≠ 4 := by omega
      have h5 : a ≠ 5 := by omega
      have h6 : a ≠ 6 := by omega
      simp [h1, h2, h3, h4, h5, h6]
  · norm_num [Nat.log]

def lenProg (b : ℕ) : HS := .seq (.setc 62 b) (.seq (.add 63 9 50) (.seq (.mul 62 62 63)
  (.seq (.mul 57 57 62) (.seq (.setc 58 0) (.eset 58 57)))))

theorem lenProg_runs (b : ℕ) (A : St w) (c L lg : ℕ) (Bd : ℕ) (hW : Win w Bd)
    (h57 : A.v 57 = nv w L) (h9 : A.v 9 = nv w lg) (h50 : A.v 50 = nv w 1) :
    Runs E (lenProg b) A c (2 * Nat.log 2 b + 18) (fun B d => d = c ∧ B.a = A.a ∧
      VFr A B [57, 58, 62, 63] ∧ B.e 0 = nv w (L * (b * (lg + 1))) ∧
      ∀ a, a ≠ 0 → B.e a = A.e a) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  refine Runs.bind' (r_setn 62 b A c) (Runs.bind' (r_add 63 9 50 _ c) (Runs.bind'
    (r_mul 62 62 63 _ c) (Runs.bind' (r_mul 57 57 62 _ c) (Runs.bind' (r_setn 58 0 _ c)
    (Runs.last (r_eset 58 57 _ c (k := 0) (by simp [hsv']) (hlt 0 (by omega))) ?_) le_rfl)
    le_rfl) le_rfl) le_rfl) ?_
  · refine ⟨rfl, rfl, ?_, ?_, fun a ha => by simp [ha]⟩
    · intro x hx
      have : x ≠ 57 ∧ x ≠ 58 ∧ x ≠ 62 ∧ x ≠ 63 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
      simp only [St.sete_v, hsv', if_neg this.1, if_neg this.2.1, if_neg this.2.2.1,
        if_neg this.2.2.2]
    · simp only [St.sete_e, if_true, St.sete_v, hsv', Fin.isValue, Fin.reduceEq, if_false,
        h57, h9, h50, nv_add, nv_mul]
  · norm_num [Nat.log] <;> omega

def encA : Option ℕ → ℤ
  | some x => (x : ℤ)
  | none => -1

def invInit : HS := forLoop 24 0 26 27 (.seq (.setc 56 (-1)) (.aset 11 24 56))

theorem invInit_runs (A : St w) (c N Bd : ℕ) (hW : Win w Bd) (hNB : N ≤ Bd)
    (h0 : A.v 0 = nv w N) :
    Runs E invInit A c (43 * N + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B [24, 26, 27, 56] ∧
      AFr A B [11] ∧ ∀ y < N, B.a 11 y = iv w (-1)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧
    VFr A B [24, 26, 27, 56] ∧ AFr A B [11] ∧ ∀ y < k, B.a 11 y = iv w (-1)
  have H := forLoop_runs (E := E) 24 0 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.setc 56 (-1)) (.aset 11 24 56)) N 36 (hlt N hNB) Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    (by rw [h0, nv_toInt (hlt N hNB)])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have wk : Win w k := hW.mono (by omega)
    refine Runs.bind' (r_setc 56 (-1) B d) (Runs.last (r_aset 11 24 56 _ d (k := k)
      (by simp [hsv', hBi]) (win_lt wk) wk) ?_) (by rw [cC_m1])
    refine ⟨⟨e1, e2, (e3.setv 56 (by decide) _).seta _ _ _, (e4.setv _ _).seta 11 (by decide) _ _,
      fun y hy => ?_⟩, by simp [hsv'], by simp [hsv'], by simp [hsv']⟩
    simp only [St.seta_a, St.setv_a, if_true, true_and]
    by_cases hyk : y = k
    · rw [if_pos hyk]; simp [hsv']
    · rw [if_neg hyk]; exact e5 y (by omega)

def invFill : HS := forLoop 24 0 26 27 (.seq (.sub 56 0 27) (.seq (.sub 56 56 24)
  (.seq (.orc 57 56) (.aset 11 57 56))))

theorem invFill_runs (A : St w) (c N Bd : ℕ) (f : ℕ → ℕ) (hEN : E.N = N) (hEf : E.f = f)
    (hf : ∀ x < N, f x < N) (hW : Win w Bd) (hNB : N ≤ Bd) (h0 : A.v 0 = nv w N)
    (hinit : ∀ y < N, A.a 11 y = iv w (-1)) :
    Runs E invFill A c (40 * N + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B [24, 26, 27, 56, 57] ∧ AFr A B [11] ∧
      ∀ y < N, B.a 11 y = iv w (encA (tableQuery N f y))) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧
    VFr A B [24, 26, 27, 56, 57] ∧ AFr A B [11] ∧
    ∀ y < N, B.a 11 y = iv w (encA (((List.range' (N - k) k).filter fun x => f x = y).head?))
  have H := forLoop_runs (E := E) 24 0 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.sub 56 0 27) (.seq (.sub 56 56 24)
    (.seq (.orc 57 56) (.aset 11 57 56)))) N 33 (hlt N hNB) Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun y hy => by rw [hinit y hy]; simp [encA]⟩
    (by rw [h0, nv_toInt (hlt N hNB)])
  · refine H.mono (by omega) (fun B d h => ?_)
    obtain ⟨⟨e1, e2, e3, e4, e5⟩, -⟩ := h
    refine ⟨e1, e2, e3, e4, fun y hy => ?_⟩
    rw [e5 y hy, Nat.sub_self, ← List.range_eq_range']; rfl
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hB0 : B.v 0 = nv w N := by rw [e3 0 (by decide), h0]
    have hone' : B.v 27 = nv w 1 := by rw [hone, nv_one_eq]
    set x := N - 1 - k with hx
    have hxN : x < N := by omega
    have hfx := hf x hxN
    have v56 : nv w N - nv w 1 - nv w k = nv w x := by
      rw [nv_sub _ _ (by omega), nv_sub _ _ (by omega)]
    have v57 : oval E (nv w x) = nv w (f x) := oval_nv N f hEN hEf x hxN (hlt x (by omega))
    have wf : Win w (f x) := hW.mono (by omega)
    refine Runs.bind' (r_sub 56 0 27 B d) (Runs.bind' (r_sub 56 56 24 _ d) (Runs.bind'
      (r_orc 57 56 _ d) (Runs.last (r_aset 11 57 56 _ d (k := f x) ?a1 (win_lt wf) wf) ?post)
      le_rfl) le_rfl) le_rfl
    case a1 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, hB0, hone', hBi,
      v56, v57]
    case post =>
      refine ⟨⟨e1, e2, (((e3.setv 56 (by decide) _).setv 56 (by decide) _).setv 57 (by decide)
        _).seta _ _ _, (((e4.setv _ _).setv _ _).setv _ _).seta 11 (by decide) _ _,
        fun y hy => ?_⟩, by simp [hsv'], by simp [hsv'], by simp [hsv']⟩
      have hr : List.range' (N - (k + 1)) (k + 1) = x :: List.range' (N - k) k := by
        rw [List.range'_succ]; congr 1 <;> [omega; (congr 1; omega)]
      simp only [St.seta_a, St.setv_a, if_true, true_and, hsv', Fin.isValue, Fin.reduceEq,
        if_false, hB0, hone', hBi, v56, v57, hr, List.filter_cons]
      by_cases hy' : y = f x
      · subst hy'
        simp [encA]
      · rw [if_neg hy']
        have : decide (f x = y) = false := by simp; exact Ne.symm hy'
        rw [this]; simp only [Bool.false_eq_true, if_false]
        exact e5 y hy

def tabOutBody : HS := .seq (.aget 56 11 24) (.seq (.add 57 24 61) (.eset 57 56))

theorem tabOutBody_runs (A : St w) (c N Bd : ℕ) (hW : Win w Bd) (hNB : N + 8 ≤ Bd)
    (h61 : A.v 61 = nv w 7) :
    ∀ k < N, ∀ B d, d = c → B.a = A.a → VFr A B [24, 26, 27, 56, 57] → B.v 24 = nv w k →
      B.v 27 = nv w 1 →
      Runs E tabOutBody B d 32 (fun B' d' => d' = c ∧ B'.a = A.a ∧ VFr B B' [24, 26, 27, 56, 57] ∧
        B'.v 24 = B.v 24 ∧ B'.v 27 = B.v 27 ∧
        B'.e = fun a => if a = 7 + k then A.a 11 k else B.e a) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  intro k hk B d e1 e2 e3 h24 h27
  have b61 : B.v 61 = nv w 7 := by rw [e3 61 (by decide), h61]
  have wk : Win w k := hW.mono (by omega)
  have i57 : nv w k + nv w 7 = nv w (7 + k) := by rw [nv_add, Nat.add_comm]
  refine Runs.bind' (r_aget 56 11 24 B d (k := k) h24 (win_lt wk) wk) (Runs.bind'
    (r_add 57 24 61 _ d) (Runs.last (r_eset 57 56 _ d (k := 7 + k) (by
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, h24, b61, i57])
    (hlt _ (by omega))) ?_) le_rfl) le_rfl
  refine ⟨e1, by simp [e2], ?_, by simp [hsv'], by simp [hsv'], ?_⟩
  · intro x hx
    have : x ≠ 56 ∧ x ≠ 57 := by
      refine ⟨?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
    simp only [St.sete_v, hsv', if_neg this.1, if_neg this.2]
  · funext a
    simp [hsv', e2]

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow

theorem FM_getD_block (l : List ℕ) (key : ℕ → ℕ) (V v r : ℕ) (hv : v < V)
    (hr : r < (blk l key v).length) :
    (FM l key V).getD (st l key v + r) 0 = (blk l key v).getD r 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, V = v + 1 + d := ⟨V - (v + 1), by omega⟩
  have hsplit : FM l key (v + 1 + d) = FM l key (v + 1) ++ (List.range' (v + 1) d).flatMap
      (blk l key) := by
    unfold FM
    rw [← List.flatMap_append, List.range_eq_range', List.range_eq_range', ← List.range'_append_1]
    simp
  rw [hsplit, FM_succ]
  rw [List.append_assoc, getD_append_right' _ _ _ (by rw [FM_length]; omega), FM_length]
  rw [show st l key v + r - st l key v = r by omega]
  exact getD_append_left' _ _ _ hr

theorem map_getD_range (L : List ℕ) : (List.range L.length).map (fun p => L.getD p 0) = L := by
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem FM_pairwise (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (R : ℕ → ℕ → Prop)
    (h : l.Pairwise R) :
    (FM l key V).Pairwise (fun a b => key a < key b ∨ (key a = key b ∧ R a b)) := by
  unfold FM
  rw [List.pairwise_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · unfold blk
    exact (h.filter _).imp_of_mem (fun {a b} ha hb hab => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      exact Or.inr ⟨by rw [ha.2, hb.2], hab⟩)
  · refine (List.pairwise_lt_range).imp (fun {v v'} hvv a ha b hb => ?_)
    simp only [blk, List.mem_filter, decide_eq_true_eq] at ha hb
    exact Or.inl (by rw [ha.2, hb.2]; exact hvv)

theorem filter_div_eq_perm (m n i : ℕ) (hm : 1 ≤ m) (hi : (i + 1) * m ≤ n) (L : List ℕ)
    (hL : L.Perm (List.range n)) :
    (L.filter fun x => x / m = i).Perm ((List.range m).map fun u => i * m + u) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_filter, hL.mem_iff, List.mem_range, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x % m, Nat.mod_lt _ (by omega), ?_⟩
      have := Nat.div_add_mod x m
      rw [← h2]; linarith [mul_comm (x / m) m]
    · rintro ⟨u, hu, rfl⟩
      have h3 : (i * m + u) / m = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu]; simp
      refine ⟨?_, h3⟩
      have : i * m + m = (i + 1) * m := by ring
      omega
  · exact (hL.nodup_iff.2 List.nodup_range).filter _
  · exact List.nodup_range.map (fun a b h => by simpa using h)

theorem filter_div_lt_perm (m n i : ℕ) (hm : 1 ≤ m) (hi : i * m ≤ n) (L : List ℕ)
    (hL : L.Perm (List.range n)) :
    (L.filter fun x => x / m < i).Perm (List.range (i * m)) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_filter, hL.mem_iff, List.mem_range, decide_eq_true_eq]
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  · exact (hL.nodup_iff.2 List.nodup_range).filter _
  · exact List.nodup_range

theorem pairLe_antisymm (x y : ℤ × ℤ) (h1 : pairLe x y = true) (h2 : pairLe y x = true) :
    x = y := by
  unfold pairLe at h1 h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h1 h2
  ext <;> omega

theorem pairLe_trans (x y z : ℤ × ℤ) (h1 : pairLe x y = true) (h2 : pairLe y z = true) :
    pairLe x z = true := by
  unfold pairLe at h1 h2 ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h1 h2 ⊢
  omega

theorem pairLe_total (x y : ℤ × ℤ) : (pairLe x y || pairLe y x) = true := by
  unfold pairLe
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  omega

theorem sort_bridge (m ell P : ℕ) (hm : 1 ≤ m) (sK eK : ℕ → ℕ)
    (hs : ∀ x < ell * m, sK x < P) (he : ∀ x < ell * m, eK x < P) (i : ℕ) (hi : i < ell) :
    let L1 := FM (List.range (ell * m)) sK P
    let L2 := FM L1 eK P
    let φ : ℕ → ℤ × ℤ := fun x => ((eK x : ℤ), (sK x : ℤ))
    st L2 (fun x => x / m) i = i * m ∧ (blk L2 (fun x => x / m) i).length = m ∧
      (blk L2 (fun x => x / m) i).map φ =
        ((List.range m).map fun u => φ (i * m + u)).mergeSort pairLe := by
  intro L1 L2 φ
  have hP1 : L1.Perm (List.range (ell * m)) :=
    FM_perm _ _ _ (fun x hx => hs x (by simpa using hx))
  have hP2 : L2.Perm (List.range (ell * m)) :=
    (FM_perm _ _ _ (fun x hx => he x (by simpa using hP1.mem_iff.1 hx))).trans hP1
  have hil : (i + 1) * m ≤ ell * m := Nat.mul_le_mul_right _ hi
  have hb := filter_div_eq_perm m (ell * m) i hm hil L2 hP2
  refine ⟨?_, ?_, ?_⟩
  · unfold st
    rw [(filter_div_lt_perm m (ell * m) i hm (by nlinarith) L2 hP2).length_eq]
    simp
  · unfold blk; rw [hb.length_eq]; simp
  · symm
    apply List.Perm.eq_of_pairwise (le := fun a b => pairLe a b = true)
    · intro a b _ _ h1 h2; exact pairLe_antisymm a b h1 h2
    · exact List.pairwise_mergeSort pairLe_trans pairLe_total _
    · have h1 : L1.Pairwise (fun a b => sK a < sK b ∨ (sK a = sK b ∧ True)) :=
        FM_pairwise _ _ _ (fun _ _ => True) (List.Pairwise.imp (fun _ => trivial)
          List.pairwise_lt_range)
      have h2 := FM_pairwise L1 eK P _ h1
      unfold blk
      rw [List.pairwise_map]
      refine (h2.filter _).imp (fun {a b} hab => ?_)
      unfold pairLe
      simp only [φ, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      omega
    · refine (List.mergeSort_perm _ _).trans ?_
      unfold blk
      rw [show ((List.range m).map fun u => φ (i * m + u)) =
        ((List.range m).map fun u => i * m + u).map φ by rw [List.map_map]; rfl]
      exact (hb.map φ).symm

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

def sort3 : HS := .seq (csort 4 6 7 10 13 2) (.seq (csort 3 7 8 10 13 2) (csort 5 8 9 10 13 8))

theorem getD_lt_of_perm (L : List ℕ) (n p : ℕ) (hL : L.Perm (List.range n)) (hp : p < n) :
    L.getD p 0 < n := by
  have hlen : L.length = n := by simpa using hL.length_eq
  have hmem : L.getD p 0 ∈ L := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  simpa using hL.mem_iff.1 hmem

theorem sort3_runs (A : St w) (c n P ell m Bd : ℕ) (sK eK : ℕ → ℕ) (hm : 1 ≤ m)
    (hW : Win w Bd) (hnB : n ≤ Bd) (hPB : P ≤ Bd) (hellB : ell ≤ Bd) (hn : n = ell * m)
    (h13 : A.v 13 = nv w n) (h2 : A.v 2 = nv w P) (h8 : A.v 8 = nv w ell)
    (h6a : ∀ p < n, A.a 6 p = nv w p) (h4a : ∀ x < n, A.a 4 x = nv w (sK x))
    (h3a : ∀ x < n, A.a 3 x = nv w (eK x)) (h5a : ∀ x < n, A.a 5 x = nv w (x / m))
    (hs : ∀ x < n, sK x < P) (he : ∀ x < n, eK x < P) :
    Runs E sort3 A c (900 * n + 600 * P + 300 * ell + 180) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [7, 8, 9, 10] ∧
      ∀ q < n, B.a 9 q = nv w ((FM (FM (FM (List.range n) sK P) eK P) (fun x => x / m) ell).getD
        q 0)) := by
  set L1 := FM (List.range n) sK P with hL1
  set L2 := FM L1 eK P with hL2
  have hP1 : L1.Perm (List.range n) := FM_perm _ _ _ (fun x hx => hs x (by simpa using hx))
  have hP2 : L2.Perm (List.range n) :=
    (FM_perm _ _ _ (fun x hx => he x (by simpa using hP1.mem_iff.1 hx))).trans hP1
  have hl1 : L1.length = n := by simpa using hP1.length_eq
  have hl2 : L2.length = n := by simpa using hP2.length_eq
  have hmap : (List.range n).map (fun p => p) = List.range n := by simp
  refine Runs.seq' (csort_runs (E := E) 4 6 7 10 13 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) A c n P Bd (fun p => p) sK h13 h2 h6a
    h4a hs hnB hPB (fun p hp => by omega) hW) (fun B1 d1 hB1 => ?_) (k2 := 600 * n + 300 * P +
    300 * ell + 120) (by omega)
  obtain ⟨e1, e2, e3, e4, e5⟩ := hB1
  rw [hmap] at e5
  have f : ∀ x ∉ csS, B1.v x = A.v x := e3
  have fa : ∀ t ∉ [(7 : Fin NA), 10], B1.a t = A.a t := e4
  refine Runs.seq' (csort_runs (E := E) 3 7 8 10 13 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) B1 d1 n P Bd (fun p => L1.getD p 0) eK
    (by rw [f 13 (by decide), h13]) (by rw [f 2 (by decide), h2]) e5
    (fun p hp => by rw [fa 3 (by decide)]; exact h3a _ (getD_lt_of_perm L1 n p hP1 hp))
    (fun p hp => he _ (getD_lt_of_perm L1 n p hP1 hp)) hnB hPB
    (fun p hp => by have := getD_lt_of_perm L1 n p hP1 hp; omega) hW)
    (fun B2 d2 hB2 => ?_) (k2 := 300 * n + 300 * ell + 60) (by omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := hB2
  rw [← hl1, map_getD_range, hl1] at g5
  have g : ∀ x ∉ csS, B2.v x = B1.v x := g3
  have ga : ∀ t ∉ [(8 : Fin NA), 10], B2.a t = B1.a t := g4
  refine (csort_runs (E := E) 5 8 9 10 13 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) B2 d2 n ell Bd (fun p => L2.getD p 0)
    (fun x => x / m) (by rw [g 13 (by decide), f 13 (by decide), h13])
    (by rw [g 8 (by decide), f 8 (by decide), h8]) g5
    (fun p hp => by
      rw [ga 5 (by decide), fa 5 (by decide)]; exact h5a _ (getD_lt_of_perm L2 n p hP2 hp))
    (fun p hp => by
      have := getD_lt_of_perm L2 n p hP2 hp
      rw [hn] at this
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 this) hnB hellB
    (fun p hp => by have := getD_lt_of_perm L2 n p hP2 hp; omega) hW).mono (by omega) ?_
  rintro B d ⟨k1, k2, k3, k4, k5⟩
  rw [← hl2, map_getD_range, hl2] at k5
  refine ⟨k1.trans (g1.trans e1), k2.trans (g2.trans e2), e3.trans (g3.trans k3), ?_, k5⟩
  intro t ht
  have h1 : t ∉ [(7 : Fin NA), 10] := fun h => ht (by simp at h ⊢; omega)
  have h2 : t ∉ [(8 : Fin NA), 10] := fun h => ht (by simp at h ⊢; omega)
  have h3 : t ∉ [(9 : Fin NA), 10] := fun h => ht (by simp at h ⊢; omega)
  rw [k4 t h3, ga t h2, fa t h1]

end RS3_W4a

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

def rbPre : HS := .seq (.mul 14 8 6) (.seq (.setc 61 7) (.seq (.add 15 14 14) (.add 15 15 61)))

def rbLen : HS := .seq (.add 57 13 13) (.seq (.add 57 57 14) (.seq (.add 57 57 14)
  (.seq (.setc 58 6) (.add 57 57 58))))

def rbWrite (b : ℕ) : HS := .seq (.setc 40 1) (.seq hdrProg (.seq (.mul 14 8 6) (.seq (.setc 61 7)
  (.seq (.add 15 14 14) (.seq (.add 15 15 61) (.seq (forLoop 24 14 26 27 hashBody)
  (.seq (forLoop 24 13 26 27 pairsBody) (.seq (.add 57 13 13) (.seq (.add 57 57 14)
  (.seq (.add 57 57 14) (.seq (.setc 58 6) (.seq (.add 57 57 58) (lenProg b)))))))))))))

theorem rbWrite_runs (b : ℕ) (A : St w) (c N P t m ell lg blk ni Bd : ℕ) (dr pm eK sK : ℕ → ℕ)
    (hW : Win w Bd) (ht : 1 ≤ t) (hblk : m + 2 * t ≤ blk)
    (hB1 : ell * blk + 2 * (ell * t) + 9 ≤ Bd) (hB2 : ell * t + ell * t + 7 + 2 * ni + 2 ≤ Bd)
    (h0 : A.v 0 = nv w N) (h2 : A.v 2 = nv w P) (h6 : A.v 6 = nv w t) (h7 : A.v 7 = nv w m)
    (h8 : A.v 8 = nv w ell) (h9 : A.v 9 = nv w lg) (h11 : A.v 11 = nv w blk)
    (h13 : A.v 13 = nv w ni) (h50 : A.v 50 = nv w 1)
    (hcoin : ∀ q < ell * blk, A.a 2 q = nv w (dr q))
    (hpm : ∀ k < ni, A.a 9 k = nv w (pm k)) (hpm' : ∀ k < ni, pm k < ni)
    (he : ∀ x < ni, A.a 3 x = nv w (eK x)) (hs : ∀ x < ni, A.a 4 x = nv w (sK x)) :
    Runs E (rbWrite b) A c (ell * t * 79 + ni * 102 + 2 * Nat.log 2 b + 170) (fun B d => d = c ∧
      B.e 1 = nv w 1 ∧ B.e 2 = nv w N ∧ B.e 3 = nv w P ∧ B.e 4 = nv w ell ∧ B.e 5 = nv w m ∧
      B.e 6 = nv w t ∧
      (∀ k < ell * t, B.e (7 + 2 * k) = nv w (dr (k / t * blk + m + 2 * (k % t))) ∧
        B.e (7 + 2 * k + 1) = nv w (dr (k / t * blk + m + 2 * (k % t) + 1))) ∧
      (∀ q < ni, B.e (ell * t + ell * t + 7 + 2 * q) = nv w (eK (pm q)) ∧
        B.e (ell * t + ell * t + 7 + 2 * q + 1) = nv w (sK (pm q))) ∧
      B.e 0 = nv w ((ni + ni + ell * t + ell * t + 6) * (b * (lg + 1)))) := by
  have hsm := win_small hW
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hetB : ell * t ≤ Bd := by omega
  refine Runs.bind' (r_setn 40 1 A c) (Runs.seq' (hdrProg_runs (E := E) _ c Bd hW)
    (fun A2 c2 hA2 => ?_) (k2 := ell * t * 79 + ni * 102 + 2 * Nat.log 2 b + 79) le_rfl)
    (by norm_num [Nat.log]; omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hA2
  have fv : ∀ x ∉ [(40 : Fin NV), 41], A2.v x = A.v x := fun x hx => by
    rw [d3 x (fun h => hx (by simp at h ⊢; omega))]; simp only [hsv']
    rw [if_neg (fun h => hx (by simp [h]))]

  refine Runs.bind' (r_mul 14 8 6 A2 c2) (Runs.bind' (r_setn 61 7 _ c2) (Runs.bind'
    (r_add 15 14 14 _ c2) (Runs.bind' (r_add 15 15 61 _ c2) (Runs.seq' (wloop2_runs (E := E) 14
    hashBody (ell * t) 7 72 Bd hashS hW hetB (by decide) (by decide) (by decide) (by decide)
    (fun k => nv w (dr (k / t * blk + m + 2 * (k % t))))
    (fun k => nv w (dr (k / t * blk + m + 2 * (k % t) + 1))) _ c2 ?h14
    (hashBody_runs (E := E) _ c2 t m blk ell Bd dr hW ht hblk hB1 ?h6 ?h7 ?h11 ?h61 ?hco))
    (fun A3 c3 hA3 => ?rest) (k2 := ni * 102 + 2 * Nat.log 2 b + 45) le_rfl) le_rfl) le_rfl) le_rfl)
    (by norm_num [Nat.log]; omega)
  case h14 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, fv 8 (by decide),
    fv 6 (by decide), h8, h6, nv_mul]
  case h6 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, fv 6 (by decide), h6]
  case h7 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, fv 7 (by decide), h7]
  case h11 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false, fv 11 (by decide),
    h11]
  case h61 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false]
  case hco => intro q hq; simp only [St.setv_a, d2]; exact hcoin q hq
  case rest =>
    obtain ⟨k1, k2, k3, k4, k5⟩ := hA3
    have kv : ∀ x ∉ hashS, A3.v x = _ := k3
    set base := ell * t + ell * t + 7 with hbase
    have a13 : A3.v 13 = nv w ni := by
      rw [kv 13 (by decide)]; simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]
      rw [fv 13 (by decide), h13]
    have a15 : A3.v 15 = nv w base := by
      rw [kv 15 (by decide)]
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, fv 8 (by decide),
        fv 6 (by decide), h8, h6, nv_mul, nv_add]
      rfl
    have a3a : A3.a = A.a := by rw [k2]; simp [d2]
    refine Runs.seq' (wloop2_runs (E := E) 13 pairsBody ni base 95 Bd pairsS hW (by omega)
      (by decide) (by decide) (by decide) (by decide) (fun k => nv w (eK (pm k)))
      (fun k => nv w (sK (pm k))) A3 c3 a13
      (pairsBody_runs (E := E) A3 c3 ni base Bd pm eK sK hW (by omega) a15
        (fun k hk => by rw [a3a]; exact hpm k hk) hpm' (fun x hx => by rw [a3a]; exact he x hx)
        (fun x hx => by rw [a3a]; exact hs x hx))) (fun A4 c4 hA4 => ?_)
      (k2 := 2 * Nat.log 2 b + 33) (by omega)
    obtain ⟨m1, m2, m3, m4, m5⟩ := hA4
    have mv : ∀ x ∉ pairsS, A4.v x = A3.v x := m3
    have a9 : A4.v 9 = nv w lg := by
      rw [mv 9 (by decide), kv 9 (by decide)]
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]; rw [fv 9 (by decide), h9]
    have a14 : A4.v 14 = nv w (ell * t) := by
      rw [mv 14 (by decide), kv 14 (by decide)]
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, fv 8 (by decide),
        fv 6 (by decide), h8, h6, nv_mul]
    have a13' : A4.v 13 = nv w ni := by rw [mv 13 (by decide), a13]
    have a50 : A4.v 50 = nv w 1 := by
      rw [mv 50 (by decide), kv 50 (by decide)]
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]; rw [fv 50 (by decide), h50]
    refine Runs.bind' (r_add 57 13 13 A4 c4) (Runs.bind' (r_add 57 57 14 _ c4) (Runs.bind'
      (r_add 57 57 14 _ c4) (Runs.bind' (r_setn 58 6 _ c4) (Runs.bind' (r_add 57 57 58 _ c4)
      ((lenProg_runs (E := E) b _ c4 (ni + ni + ell * t + ell * t + 6) lg Bd hW ?l57 ?l9 ?l50).mono
        le_rfl ?post) le_rfl) le_rfl) le_rfl) le_rfl) (by norm_num [Nat.log] <;> omega)
    case l57 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, a13', a14, nv_add]
    case l9 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, a9]
    case l50 => simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, if_true, a50]
    case post =>
      rintro B d ⟨n1, -, -, n4, n5⟩
      have ee : ∀ a, a ≠ 0 → B.e a = A4.e a := fun a ha => by rw [n5 a ha]; rfl
      have e3 : ∀ a, (a < 7 ∨ 7 + 2 * (ell * t) ≤ a) → A3.e a = A2.e a := fun a ha => by
        rw [k4 a ha]; rfl
      refine ⟨by rw [n1, m1, k1, d1], ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ?_, fun q hq => ?_, n4⟩
      · rw [ee 1 (by omega), m4 1 (by omega), e3 1 (by omega), d4]; simp [hsv']
      · rw [ee 2 (by omega), m4 2 (by omega), e3 2 (by omega), d5]; simp [hsv', h0]
      · rw [ee 3 (by omega), m4 3 (by omega), e3 3 (by omega), d6]; simp [hsv', h2]
      · rw [ee 4 (by omega), m4 4 (by omega), e3 4 (by omega), d7]; simp [hsv', h8]
      · rw [ee 5 (by omega), m4 5 (by omega), e3 5 (by omega), d8]; simp [hsv', h7]
      · rw [ee 6 (by omega), m4 6 (by omega), e3 6 (by omega), d9]; simp [hsv', h6]
      · rw [ee _ (by omega), ee _ (by omega), m4 _ (by omega), m4 _ (by omega)]
        exact k5 k hk
      · rw [ee _ (by omega), ee _ (by omega)]
        exact m5 q hq

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow

theorem flatMap_length_uniform {α β : Type} (L : List α) (F : α → List β) (k : ℕ)
    (hF : ∀ x ∈ L, (F x).length = k) : (L.flatMap F).length = L.length * k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, hF x (by simp),
      ih (fun y hy => hF y (by simp [hy]))]
    simp; ring

theorem flatMap_getElem?_uniform {α β : Type} (L : List α) (F : α → List β) (k : ℕ)
    (hF : ∀ x ∈ L, (F x).length = k) (i r : ℕ) (hi : i < L.length) (hr : r < k) :
    (L.flatMap F)[i * k + r]? = (F L[i])[r]? := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    rw [List.flatMap_cons]
    rcases i with _ | i
    · simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hF x (by simp)]; exact hr)]
    · have hlen := hF x (by simp)
      rw [List.getElem?_append_right (by rw [hlen]; nlinarith), hlen]
      rw [show (i + 1) * k + r - k = i * k + r by rw [Nat.succ_mul]; omega]
      rw [ih (fun y hy => hF y (by simp [hy])) i (by simpa using hi)]
      simp

theorem getD_eq_of_getElem? {l : List ℤ} {a : ℕ} {z : ℤ} (h : l[a]? = some z) :
    l.getD a 0 = z := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem tablePairs_length (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) :
    (tablePairs N f pr dr i).length = pr.m := by
  unfold tablePairs; rw [List.length_mergeSort]; simp

def hashList (pr : Params) (dr : ℕ → ℕ) : List ℤ :=
  (List.range pr.ell).flatMap fun i => (List.finRange pr.t).flatMap fun j =>
    [((hashes pr dr i j).1 : ℤ), ((hashes pr dr i j).2 : ℤ)]

def pairList (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) : List ℤ :=
  (List.range pr.ell).flatMap fun i => (tablePairs N f pr dr i).flatMap fun x => [x.1, x.2]

theorem hashList_length (pr : Params) (dr : ℕ → ℕ) :
    (hashList pr dr).length = pr.ell * (pr.t * 2) := by
  unfold hashList
  rw [flatMap_length_uniform _ _ (pr.t * 2)]
  · simp
  · intro i _
    rw [flatMap_length_uniform _ _ 2 (fun _ _ => rfl)]; simp

theorem pairList_length (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) :
    (pairList N f pr dr).length = pr.ell * (pr.m * 2) := by
  unfold pairList
  rw [flatMap_length_uniform _ _ (pr.m * 2)]
  · simp
  · intro i _
    rw [flatMap_length_uniform _ _ 2 (fun _ _ => rfl), tablePairs_length]

theorem hashList_get (pr : Params) (dr : ℕ → ℕ) (k : ℕ) (hk : k < pr.ell * pr.t) (r : ℕ)
    (hr : r < 2) :
    (hashList pr dr)[2 * k + r]? = some (if r = 0 then
      ((dr (k / pr.t * blockLen pr + pr.m + 2 * (k % pr.t)) : ℕ) : ℤ)
      else ((dr (k / pr.t * blockLen pr + pr.m + 2 * (k % pr.t) + 1) : ℕ) : ℤ)) := by
  have ht : 0 < pr.t := by
    rcases Nat.eq_zero_or_pos pr.t with h | h
    · rw [h] at hk; simp at hk
    · exact h
  have hi : k / pr.t < pr.ell := (Nat.div_lt_iff_lt_mul ht).2 hk
  have hj : k % pr.t < pr.t := Nat.mod_lt _ ht
  have hidx : 2 * k + r = k / pr.t * (pr.t * 2) + (k % pr.t * 2 + r) := by
    have := Nat.div_add_mod k pr.t
    nlinarith
  unfold hashList
  rw [hidx, flatMap_getElem?_uniform _ _ (pr.t * 2) (fun i _ => by
    rw [flatMap_length_uniform _ _ 2 (fun _ _ => rfl)]; simp) _ _ (by simpa using hi) (by omega)]
  rw [List.getElem_range, flatMap_getElem?_uniform _ _ 2 (fun _ _ => rfl) _ _ (by simpa using hj) hr]
  rw [List.getElem_finRange]
  unfold hashes
  interval_cases r <;> simp

theorem pairList_get (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (q : ℕ)
    (hq : q < pr.ell * pr.m) (r : ℕ) (hr : r < 2) :
    ∃ x : ℤ × ℤ, (tablePairs N f pr dr (q / pr.m))[q % pr.m]? = some x ∧
      (pairList N f pr dr)[2 * q + r]? = some (if r = 0 then x.1 else x.2) := by
  have hm : 0 < pr.m := by
    rcases Nat.eq_zero_or_pos pr.m with h | h
    · rw [h] at hq; simp at hq
    · exact h
  have hi : q / pr.m < pr.ell := (Nat.div_lt_iff_lt_mul hm).2 hq
  have hj : q % pr.m < pr.m := Nat.mod_lt _ hm
  have hidx : 2 * q + r = q / pr.m * (pr.m * 2) + (q % pr.m * 2 + r) := by
    have := Nat.div_add_mod q pr.m
    nlinarith
  have hlen := tablePairs_length N f pr dr (q / pr.m)
  refine ⟨(tablePairs N f pr dr (q / pr.m))[q % pr.m]'(by omega), by simp, ?_⟩
  unfold pairList
  rw [hidx, flatMap_getElem?_uniform _ _ (pr.m * 2) (fun i _ => by
    rw [flatMap_length_uniform _ _ 2 (fun _ _ => rfl), tablePairs_length]) _ _ (by simpa using hi)
    (by omega)]
  rw [List.getElem_range, flatMap_getElem?_uniform _ _ 2 (fun _ _ => rfl) _ _ (by omega) hr]
  interval_cases r <;> simp

end RS3_W4a

namespace RS3_W4a

open RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow

theorem finRange_map_eq {β : Type} (m : ℕ) (G : Fin m → β) (H : ℕ → β)
    (h : ∀ u (hu : u < m), G ⟨u, hu⟩ = H u) : (List.finRange m).map G = (List.range m).map H := by
  apply List.ext_getElem (by simp)
  intro u h1 h2
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  exact h u (by simpa using h2)

def sKey (pr : Params) (dr : ℕ → ℕ) (x : ℕ) : ℕ := dr (x / pr.m * blockLen pr + x % pr.m)

def eKey (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (x : ℕ) : ℕ :=
  chainEnd pr.P (gExt N f) (hashes pr dr (x / pr.m)) (sKey pr dr x)

def L3 (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) : List ℕ :=
  FM (FM (FM (List.range (pr.ell * pr.m)) (sKey pr dr) pr.P) (eKey N f pr dr) pr.P)
    (fun x => x / pr.m) pr.ell

theorem tablePairs_get (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (hm : 1 ≤ pr.m)
    (hs : ∀ x < pr.ell * pr.m, sKey pr dr x < pr.P)
    (he : ∀ x < pr.ell * pr.m, eKey N f pr dr x < pr.P) (q : ℕ) (hq : q < pr.ell * pr.m) :
    (tablePairs N f pr dr (q / pr.m))[q % pr.m]? =
      some (((eKey N f pr dr ((L3 N f pr dr).getD q 0) : ℕ) : ℤ),
        ((sKey pr dr ((L3 N f pr dr).getD q 0) : ℕ) : ℤ)) := by
  set i := q / pr.m with hi
  set u := q % pr.m with hu
  have hil : i < pr.ell := (Nat.div_lt_iff_lt_mul (by omega)).2 hq
  have hum : u < pr.m := Nat.mod_lt _ (by omega)
  obtain ⟨hst, hlen, hmap⟩ := sort_bridge pr.m pr.ell pr.P hm (sKey pr dr) (eKey N f pr dr) hs he
    i hil
  set L2 := FM (FM (List.range (pr.ell * pr.m)) (sKey pr dr) pr.P) (eKey N f pr dr) pr.P
  have hlen' : (blk L2 (fun x => x / pr.m) i).length = pr.m := hlen
  have htp : tablePairs N f pr dr i = (blk L2 (fun x => x / pr.m) i).map
      (fun x => ((eKey N f pr dr x : ℤ), (sKey pr dr x : ℤ))) := by
    rw [hmap]
    unfold tablePairs
    congr 1
    apply finRange_map_eq
    intro v hv
    have h1 : (i * pr.m + v) / pr.m = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv]; simp
    have h2 : (i * pr.m + v) % pr.m = v := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    simp only [eKey, sKey, starts, h1, h2]
  have hq' : q = st L2 (fun x => x / pr.m) i + u := by
    rw [hst]; have := Nat.div_add_mod q pr.m; rw [← hi, ← hu] at this; linarith [mul_comm i pr.m]
  have hL3 : (L3 N f pr dr).getD q 0 = (blk L2 (fun x => x / pr.m) i).getD u 0 := by
    unfold L3
    rw [hq']
    exact FM_getD_block _ _ _ _ _ hil (show u < (blk L2 (fun x => x / pr.m) i).length by omega)
  rw [htp, List.getElem?_map, hL3, List.getElem?_eq_getElem (by omega)]
  simp [List.getElem?_eq_getElem (show u < (blk L2 (fun x => x / pr.m) i).length by omega)]

end RS3_W4a

namespace RS3_W4a

open RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow

def rbList (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) : List ℤ :=
  [1, (N : ℤ), (pr.P : ℤ), (pr.ell : ℤ), (pr.m : ℤ), (pr.t : ℤ)] ++ hashList pr dr ++
    pairList N f pr dr

theorem rbList_length (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) :
    (rbList N f pr dr).length = pr.ell * pr.m + pr.ell * pr.m + pr.ell * pr.t + pr.ell * pr.t + 6 := by
  unfold rbList
  rw [List.length_append, List.length_append, hashList_length, pairList_length]
  simp; ring

theorem rb_stored {w : ℕ} (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (e : ℕ → BitVec w)
    (hm : 1 ≤ pr.m) (hs : ∀ x < pr.ell * pr.m, sKey pr dr x < pr.P)
    (he : ∀ x < pr.ell * pr.m, eKey N f pr dr x < pr.P)
    (h1 : e 1 = BitVec.ofInt w 1) (h2 : e 2 = BitVec.ofInt w N) (h3 : e 3 = BitVec.ofInt w pr.P)
    (h4 : e 4 = BitVec.ofInt w pr.ell) (h5 : e 5 = BitVec.ofInt w pr.m)
    (h6 : e 6 = BitVec.ofInt w pr.t)
    (hh : ∀ k < pr.ell * pr.t,
      e (7 + 2 * k) = BitVec.ofInt w (dr (k / pr.t * blockLen pr + pr.m + 2 * (k % pr.t)) : ℕ) ∧
      e (7 + 2 * k + 1) =
        BitVec.ofInt w (dr (k / pr.t * blockLen pr + pr.m + 2 * (k % pr.t) + 1) : ℕ))
    (hp : ∀ q < pr.ell * pr.m,
      e (pr.ell * pr.t + pr.ell * pr.t + 7 + 2 * q) =
        BitVec.ofInt w (eKey N f pr dr ((L3 N f pr dr).getD q 0) : ℕ) ∧
      e (pr.ell * pr.t + pr.ell * pr.t + 7 + 2 * q + 1) =
        BitVec.ofInt w (sKey pr dr ((L3 N f pr dr).getD q 0) : ℕ)) :
    ∀ a < (rbList N f pr dr).length, e (a + 1) = BitVec.ofInt w ((rbList N f pr dr).getD a 0) := by
  intro a ha
  rw [rbList_length] at ha
  have hH := hashList_length pr dr
  rw [show pr.ell * (pr.t * 2) = 2 * (pr.ell * pr.t) by ring] at hH
  unfold rbList
  rw [List.getD_eq_getElem?_getD]
  by_cases h6' : a < 6
  · rw [List.getElem?_append_left (by simp [hH]; omega), List.getElem?_append_left (by simp; omega)]
    interval_cases a <;> simp [h1, h2, h3, h4, h5, h6]
  by_cases hH' : a < 6 + 2 * (pr.ell * pr.t)
  · rw [List.getElem?_append_left (by simp [hH]; omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    obtain ⟨k, r, hr, hk⟩ : ∃ k r, r < 2 ∧ a - (0 + 1 + 1 + 1 + 1 + 1 + 1) = 2 * k + r :=
      ⟨(a - 6) / 2, (a - 6) % 2, Nat.mod_lt _ (by omega), by omega⟩
    have hkl : k < pr.ell * pr.t := by omega
    rw [hk, hashList_get pr dr k hkl r hr]
    have ha1 : a + 1 = 7 + 2 * k + r := by omega
    rw [ha1]
    interval_cases r
    · simpa using (hh k hkl).1
    · simpa using (hh k hkl).2
  · rw [List.getElem?_append_right (by simp [hH]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, hH]
    obtain ⟨q, r, hr, hq⟩ : ∃ q r, r < 2 ∧
        a - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 2 * (pr.ell * pr.t)) = 2 * q + r :=
      ⟨(a - 6 - 2 * (pr.ell * pr.t)) / 2, (a - 6 - 2 * (pr.ell * pr.t)) % 2,
        Nat.mod_lt _ (by omega), by omega⟩
    have hql : q < pr.ell * pr.m := by omega
    obtain ⟨x, hx1, hx2⟩ := pairList_get N f pr dr q hql r hr
    rw [hq, hx2]
    rw [tablePairs_get N f pr dr hm hs he q hql] at hx1
    have ha1 : a + 1 = pr.ell * pr.t + pr.ell * pr.t + 7 + 2 * q + r := by omega
    rw [ha1]
    obtain rfl := (Option.some.inj hx1).symm
    interval_cases r
    · simpa using (hp q hql).1
    · simpa using (hp q hql).2

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

def rbProg (b : ℕ) : HS := .seq coins (.seq chains (.seq sort3 (rbWrite b)))

def rbCost (b : ℕ) (pr : Params) : ℕ :=
  38 * (pr.ell * (pr.m + 2 * pr.t)) + pr.ell * pr.m * (81 * pr.t + 176) + 900 * (pr.ell * pr.m) +
    600 * pr.P + 300 * pr.ell + pr.ell * pr.t * 79 + pr.ell * pr.m * 102 + 2 * Nat.log 2 b + 400

theorem rbProg_runs (b : ℕ) (A : St w) (N lg Bd : ℕ) (f : ℕ → ℕ) (pr : Params)
    (hEN : E.N = N) (hEf : E.f = f) (hf : ∀ x < N, f x < N) (hW : Win w Bd)
    (hN : 1 ≤ N) (hNP : N ≤ pr.P) (hm : 1 ≤ pr.m) (ht : 1 ≤ pr.t)
    (hBd : pr.P * pr.P + 3 * (pr.ell * (pr.m + 2 * pr.t)) + 20 ≤ Bd)
    (h0 : A.v 0 = nv w N) (h2 : A.v 2 = nv w pr.P) (h6 : A.v 6 = nv w pr.t)
    (h7 : A.v 7 = nv w pr.m) (h8 : A.v 8 = nv w pr.ell) (h9 : A.v 9 = nv w lg)
    (h11 : A.v 11 = nv w (pr.m + 2 * pr.t)) (h12 : A.v 12 = nv w (pr.ell * (pr.m + 2 * pr.t)))
    (h13 : A.v 13 = nv w (pr.ell * pr.m)) (h50 : A.v 50 = nv w 1) :
    Runs E (rbProg b) A 0 (rbCost b pr) (fun B _ =>
      B.e 0 = nv w ((rbList N f pr (fun i => draw (E.ω i) pr.P)).length * (b * (lg + 1))) ∧
      ∀ a < (rbList N f pr (fun i => draw (E.ω i) pr.P)).length,
        B.e (a + 1) = iv w ((rbList N f pr (fun i => draw (E.ω i) pr.P)).getD a 0)) := by
  set dr : ℕ → ℕ := fun i => draw (E.ω i) pr.P with hdr
  have hblk : blockLen pr = pr.m + 2 * pr.t := rfl
  have hP0 : 0 < pr.P := by omega
  have hPP : pr.P ≤ pr.P * pr.P := Nat.le_mul_self pr.P
  have hnb : pr.ell * pr.m ≤ pr.ell * (pr.m + 2 * pr.t) := Nat.mul_le_mul_left _ (by omega)
  have htb : pr.ell * pr.t ≤ pr.ell * (pr.m + 2 * pr.t) := Nat.mul_le_mul_left _ (by omega)
  have helb : pr.ell ≤ pr.ell * pr.m := Nat.le_mul_of_pos_right _ (by omega)
  have hdrP : ∀ q, dr q < pr.P := fun q => draw_lt _ hP0
  have hdist : pr.ell * pr.m + 2 * (pr.ell * pr.t) = pr.ell * (pr.m + 2 * pr.t) := by ring

  refine Runs.seq' (coins_runs (E := E) A 0 pr.P (pr.ell * (pr.m + 2 * pr.t)) Bd hW (by omega) (by omega) h2 h12)
    (fun A1 c1 hA1 => ?_) (k2 := rbCost b pr - (38 * (pr.ell * (pr.m + 2 * pr.t)) + 12))
    (by unfold rbCost; omega)
  obtain ⟨c1e, e1, e2, e3, e4⟩ := hA1
  have fv1 : ∀ x ∉ [(24 : Fin NV), 26, 27, 46], A1.v x = A.v x := e2
  simp only [Nat.zero_add] at c1e e4

  refine Runs.seq' (chains_runs (E := E) A1 c1 N Bd f pr dr hEN hEf hf hW (by omega) hN hNP hm
    (by rw [hblk]; omega) (fun q _ => hdrP q) (by rw [fv1 0 (by decide), h0])
    (by rw [fv1 2 (by decide), h2]) (by rw [fv1 6 (by decide), h6]) (by rw [fv1 7 (by decide), h7])
    (by rw [fv1 11 (by decide), h11]; rfl) (by rw [fv1 13 (by decide), h13])
    (fun q hq => e4 q (by rw [hblk] at hq; exact hq))) (fun A2 c2 hA2 => ?_)
    (k2 := rbCost b pr - (38 * (pr.ell * (pr.m + 2 * pr.t)) + 12) - (pr.ell * pr.m * (81 * pr.t + 176) + 12))
    (by unfold rbCost; omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := hA2
  have fv2 : ∀ x ∉ chainS, A2.v x = A1.v x := g3
  have hsK : ∀ x < pr.ell * pr.m, sKey pr dr x < pr.P := fun x _ => hdrP _
  have heK : ∀ x < pr.ell * pr.m, eKey N f pr dr x < pr.P := fun x _ =>
    chainPt_lt pr.P (gExt N f) _ _ (hdrP _) _

  refine Runs.seq' (sort3_runs (E := E) A2 c2 (pr.ell * pr.m) pr.P pr.ell pr.m Bd (sKey pr dr) (eKey N f pr dr)
    hm hW (by omega) (by omega) (by omega) rfl
    (by rw [fv2 13 (by decide), fv1 13 (by decide), h13]) (by rw [fv2 2 (by decide),
      fv1 2 (by decide), h2]) (by rw [fv2 8 (by decide), fv1 8 (by decide), h8])
    (fun p hp => (g5 p hp).2.2.2) (fun x hx => (g5 x hx).2.1) (fun x hx => (g5 x hx).1)
    (fun x hx => (g5 x hx).2.2.1) hsK heK) (fun A3 c3 hA3 => ?_)
    (k2 := pr.ell * pr.t * 79 + pr.ell * pr.m * 102 + 2 * Nat.log 2 b + 170) (by unfold rbCost; omega)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hA3
  have fv3 : ∀ x ∉ csS, A3.v x = A2.v x := k3
  have fa3 : ∀ t' ∉ [(7 : Fin NA), 8, 9, 10], A3.a t' = A2.a t' := k4
  have fa2 : ∀ t' ∉ [(3 : Fin NA), 4, 5, 6], A2.a t' = A1.a t' := g4
  have hL3 : (L3 N f pr dr).Perm (List.range (pr.ell * pr.m)) := by
    have hP1 := FM_perm (List.range (pr.ell * pr.m)) (sKey pr dr) pr.P (fun x hx => hsK x (by simpa using hx))
    have hP2 := (FM_perm _ (eKey N f pr dr) pr.P
      (fun x hx => heK x (by simpa using hP1.mem_iff.1 hx))).trans hP1
    exact (FM_perm _ (fun x => x / pr.m) pr.ell (fun x hx => (Nat.div_lt_iff_lt_mul (by omega)).2
      (by simpa using hP2.mem_iff.1 hx))).trans hP2
  have gv : ∀ x, x ∉ chainS → x ∉ csS → x ∉ [(24 : Fin NV), 26, 27, 46] → A3.v x = A.v x :=
    fun x h1 h2 h3 => by rw [fv3 x h2, fv2 x h1, fv1 x h3]

  refine (rbWrite_runs (E := E) b A3 c3 N pr.P pr.t pr.m pr.ell lg (pr.m + 2 * pr.t) (pr.ell * pr.m) Bd dr
    (fun q => (L3 N f pr dr).getD q 0) (eKey N f pr dr) (sKey pr dr) hW ht le_rfl (by omega)
    (by omega) (by rw [gv 0 (by decide) (by decide) (by decide), h0])
    (by rw [gv 2 (by decide) (by decide) (by decide), h2])
    (by rw [gv 6 (by decide) (by decide) (by decide), h6])
    (by rw [gv 7 (by decide) (by decide) (by decide), h7])
    (by rw [gv 8 (by decide) (by decide) (by decide), h8])
    (by rw [gv 9 (by decide) (by decide) (by decide), h9])
    (by rw [gv 11 (by decide) (by decide) (by decide), h11])
    (by rw [gv 13 (by decide) (by decide) (by decide), h13])
    (by rw [gv 50 (by decide) (by decide) (by decide), h50])
    (fun q hq => by rw [fa3 2 (by decide), fa2 2 (by decide)]; exact e4 q (by omega))
    (fun k hk => k5 k hk) (fun k hk => getD_lt_of_perm _ _ _ hL3 hk)
    (fun x hx => by rw [fa3 3 (by decide)]; exact (g5 x hx).1)
    (fun x hx => by rw [fa3 4 (by decide)]; exact (g5 x hx).2.1)).mono (by omega) ?_
  rintro B d ⟨-, b1, b2, b3, b4, b5, b6, bh, bp, b0⟩
  refine ⟨by rw [b0, rbList_length], rb_stored N f pr dr B.e hm hsK heK (by simpa using b1)
    b2 b3 b4 b5 b6 (fun k hk => bh k hk) (fun q hq => bp q hq)⟩

end RS3_W4a

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

def tbList (N : ℕ) (f : ℕ → ℕ) (P ell m t : ℕ) : List ℤ :=
  [0, (N : ℤ), (P : ℤ), (ell : ℤ), (m : ℤ), (t : ℤ)] ++ (List.range N).map fun y =>
    match tableQuery N f y with
    | some x => (x : ℤ)
    | none => -1

def tabProg (b : ℕ) : HS := .seq (.setc 40 0) (.seq hdrProg (.seq invInit (.seq invFill
  (.seq (.setc 61 7) (.seq (forLoop 24 0 26 27 tabOutBody) (.seq (.setc 58 6) (.seq (.add 57 0 58)
  (lenProg b))))))))

theorem tabProg_runs (b : ℕ) (A : St w) (c N P ell m t lg Bd : ℕ) (f : ℕ → ℕ)
    (hEN : E.N = N) (hEf : E.f = f) (hf : ∀ x < N, f x < N) (hW : Win w Bd) (hNB : N + 8 ≤ Bd)
    (h0 : A.v 0 = nv w N) (h2 : A.v 2 = nv w P) (h6 : A.v 6 = nv w t)
    (h7 : A.v 7 = nv w m) (h8 : A.v 8 = nv w ell) (h9 : A.v 9 = nv w lg) (h50 : A.v 50 = nv w 1) :
    Runs E (tabProg b) A c (122 * N + 2 * Nat.log 2 b + 170) (fun B _ =>
      B.e 0 = nv w ((tbList N f P ell m t).length * (b * (lg + 1))) ∧
      ∀ a < (tbList N f P ell m t).length,
        B.e (a + 1) = iv w ((tbList N f P ell m t).getD a 0)) := by
  have hsm := win_small hW
  refine Runs.bind' (r_setc 40 0 A c) (Runs.seq' (hdrProg_runs (E := E) _ c Bd hW)
    (fun A2 c2 hA2 => ?_) (k2 := 122 * N + 2 * Nat.log 2 b + 84) le_rfl) (by rw [cC_0]; omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hA2
  have fv : ∀ x ∉ [(40 : Fin NV), 41], A2.v x = A.v x := fun x hx => by
    rw [d3 x (fun h => hx (by simp at h ⊢; omega))]; simp only [hsv']
    rw [if_neg (fun h => hx (by simp [h]))]
  refine Runs.seq' (invInit_runs (E := E) A2 c2 N Bd hW (by omega) (by rw [fv 0 (by decide), h0]))
    (fun A3 c3 hA3 => ?_) (k2 := 79 * N + 2 * Nat.log 2 b + 72) (by omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := hA3
  have gv : ∀ x ∉ [(24 : Fin NV), 26, 27, 56], A3.v x = A2.v x := g3
  refine Runs.seq' (invFill_runs (E := E) A3 c3 N Bd f hEN hEf hf hW (by omega)
    (by rw [gv 0 (by decide), fv 0 (by decide), h0]) g5) (fun A4 c4 hA4 => ?_)
    (k2 := 39 * N + 2 * Nat.log 2 b + 60) (by omega)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hA4
  have kv : ∀ x ∉ [(24 : Fin NV), 26, 27, 56, 57], A4.v x = A3.v x := k3
  have a0 : A4.v 0 = nv w N := by rw [kv 0 (by decide), gv 0 (by decide), fv 0 (by decide), h0]
  refine Runs.bind' (r_setn 61 7 A4 c4) (Runs.seq' (wloop1_runs (E := E) 0 tabOutBody N 7 32 Bd
    [24, 26, 27, 56, 57] hW (by omega) (by decide) (by decide) (by decide) (by decide)
    (fun k => iv w (encA (tableQuery N f k))) _ c4 (by simp [hsv', a0]) ?body)
    (fun A5 c5 hA5 => ?rest) (k2 := 2 * Nat.log 2 b + 30) le_rfl) (by norm_num [Nat.log]; omega)
  case body =>
    intro k hk B d e1 e2 e3 e4 e5
    refine (tabOutBody_runs (E := E) _ c4 N Bd hW hNB (by simp [hsv']) k hk B d e1 e2 e3 e4
      e5).mono le_rfl ?_
    rintro B' d' ⟨n1, n2, n3, n4, n5, n6⟩
    refine ⟨n1, n2, n3, n4, n5, ?_⟩
    rw [n6]; funext a
    simp only [St.setv_a]
    rw [k5 k hk]
  case rest =>
    obtain ⟨m1, m2, m3, m4, m5⟩ := hA5
    have mv : ∀ x ∉ [(24 : Fin NV), 26, 27, 56, 57], A5.v x = _ := m3
    refine Runs.bind' (r_setn 58 6 A5 c5) (Runs.bind' (r_add 57 0 58 _ c5)
      ((lenProg_runs (E := E) b _ c5 (N + 6) lg Bd hW ?l57 ?l9 ?l50).mono le_rfl ?post) le_rfl)
      (by norm_num [Nat.log] <;> omega)
    case l57 =>
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false]
      rw [mv 0 (by decide)]; simp only [hsv', Fin.isValue, Fin.reduceEq, if_false, a0, nv_add]
    case l9 =>
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false]
      rw [mv 9 (by decide)]
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]
      rw [kv 9 (by decide), gv 9 (by decide), fv 9 (by decide), h9]
    case l50 =>
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_true, if_false]
      rw [mv 50 (by decide)]
      simp only [hsv', Fin.isValue, Fin.reduceEq, if_false]
      rw [kv 50 (by decide), gv 50 (by decide), fv 50 (by decide), h50]
    case post =>
      rintro B d ⟨-, -, -, n4, n5⟩
      have hlen : (tbList N f P ell m t).length = N + 6 := by simp [tbList]; try ring
      have ee : ∀ a, a ≠ 0 → B.e a = A5.e a := fun a ha => by rw [n5 a ha]; rfl
      have e4 : ∀ a, (a < 7 ∨ 7 + N ≤ a) → A5.e a = A2.e a := fun a ha => by
        rw [m4 a ha]; simp [k2, g2]
      refine ⟨by rw [n4, hlen], fun a ha => ?_⟩
      rw [hlen] at ha
      rw [ee _ (by omega)]
      unfold tbList
      rw [List.getD_eq_getElem?_getD]
      by_cases hlt6 : a < 6
      · rw [List.getElem?_append_left (by simp; omega), e4 _ (by omega)]
        interval_cases a
        · rw [d4]; simp [hsv']
        · rw [d5]; simp [hsv', fv 0 (by decide), h0]
        · rw [d6]; simp [hsv', fv 2 (by decide), h2]
        · rw [d7]; simp [hsv', fv 8 (by decide), h8]
        · rw [d8]; simp [hsv', fv 7 (by decide), h7]
        · rw [d9]; simp [hsv', fv 6 (by decide), ‹A.v 6 = nv w t›]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil]
        have hy : a - (0 + 1 + 1 + 1 + 1 + 1 + 1) < N := by omega
        rw [List.getElem?_map, List.getElem?_range hy]
        have ha1 : a + 1 = 7 + (a - (0 + 1 + 1 + 1 + 1 + 1 + 1)) := by omega
        rw [ha1, m5 _ hy]
        simp only [Option.map_some, Option.getD_some]
        cases tableQuery N f (a - (0 + 1 + 1 + 1 + 1 + 1 + 1)) <;> rfl

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

variable {w : ℕ} {E : Env}

def readProg : HS := .seq (.setc 40 0) (.seq (.eget 0 40) (.seq (.setc 40 1) (.eget 1 40)))

def frontProg (D : ℕ) : HS := .seq readProg (.seq sieve (.seq pscan (.seq hist (.seq qsum
  (parProg D)))))

def frontCost (N D : ℕ) : ℕ :=
  37 * (2 * N) * (Nat.log 2 (2 * N) + 2) + 25 * (2 * N) + 74 * N + 76 * (2 * N) + 39 * (2 * N) +
    22 * N + 2 * Nat.log 2 D + 500

theorem read_runs (A : St w) (c N T : ℕ) (he0 : A.e 0 = nv w N) (he1 : A.e 1 = nv w T)
    (h1 : ((1 : ℕ) : ℤ) < 2 ^ (w - 1)) :
    Runs E readProg A c 20 (fun B d => d = c ∧ B.a = A.a ∧ B.v 0 = nv w N ∧ B.v 1 = nv w T) := by
  have h0 : ((0 : ℕ) : ℤ) < 2 ^ (w - 1) := by have := h1; omega
  refine Runs.bind' (r_setn 40 0 A c) (Runs.bind' (r_eget 0 40 (A.setv 40 (nv w 0)) c (k := 0)
    (by simp [hsv']) h0) (Runs.bind' (r_setn 40 1 _ c) (Runs.last (r_eget 1 40
    (((A.setv 40 (nv w 0)).setv 0 ((A.setv 40 (nv w 0)).e 0)).setv 40 (nv w 1)) c (k := 1)
    (by simp [hsv']) h1) ?_) le_rfl) le_rfl) (by norm_num [Nat.log])
  exact ⟨rfl, rfl, by simp [hsv', he0], by simp [hsv', he1]⟩

theorem front_runs (D : ℕ) (hD : 1 ≤ D) (A : St w) (N T Bd : ℕ) (f : ℕ → ℕ)
    (hEN : E.N = N) (hEf : E.f = f) (hf : ∀ x < N, f x < N) (hW : Win w Bd)
    (hN : 1 ≤ N) (hTN : T ≤ N) (hNP : N ≤ primeAbove N) (hP2 : primeAbove N ≤ 2 * N)
    (hPQ : primeAbove N ≤ collCount (primeAbove N) (gExt N f))
    (hQ : collCount (primeAbove N) (gExt N f) ≤ primeAbove N ^ 2)
    (hBd : 200 * D * (N + 3) ^ 3 ≤ Bd)
    (he0 : A.e 0 = nv w N) (he1 : A.e 1 = nv w T) (ha0 : ∀ y, A.a 0 y = 0)
    (ha1 : ∀ y, A.a 1 y = 0) :
    Runs E (frontProg D) A 0 (frontCost N D) (fun B d => d = 0 ∧
      B.v 0 = nv w N ∧ B.v 2 = nv w (params N T D f).P ∧
      B.v 9 = nv w (Nat.log 2 (N + 2)) ∧ B.v 50 = nv w 1 ∧
      B.v 5 = nv w (params N T D f).M0 ∧
      B.v 6 = nv w (params N T D f).t ∧ B.v 7 = nv w (params N T D f).m ∧
      B.v 8 = nv w (params N T D f).ell ∧
      B.v 11 = nv w ((params N T D f).m + 2 * (params N T D f).t) ∧
      B.v 12 = nv w ((params N T D f).ell * ((params N T D f).m + 2 * (params N T D f).t)) ∧
      B.v 13 = nv w ((params N T D f).ell * (params N T D f).m) ∧
      B.v 47 = nv w (params N T D f).M0 - nv w 1 ∧ B.v 48 = nv w (params N T D f).t - nv w 1 ∧
      B.v 49 = nv w (params N T D f).M0 - nv w (params N T D f).t) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hZ : N + 3 ≤ (N + 3) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hDZ : (N + 3) ^ 3 ≤ D * (N + 3) ^ 3 := Nat.le_mul_of_pos_left _ hD
  have hBd' : 200 * (D * (N + 3) ^ 3) ≤ Bd := by rw [← mul_assoc]; exact hBd
  have hNB : 4 * N + 2 ≤ Bd := by omega

  refine Runs.seq' (read_runs (E := E) A 0 N T he0 he1 (hlt 1 (by omega))) (fun A1 c1 hA1 => ?_)
    (k2 := 37 * (2 * N) * (Nat.log 2 (2 * N) + 2) + 25 * (2 * N) + 13 +
      (74 * N + 76 * (2 * N) + 39 * (2 * N) + 22 * N + 2 * Nat.log 2 D + 370))
    (by unfold frontCost; omega)
  obtain ⟨rfl, a1a, a10, a11⟩ := hA1

  refine Runs.seq' (sieve_runs (E := E) A1 0 N Bd hNB hW a10 (fun y _ => by
    rw [a1a, ha0]; simp)) (fun A2 c2 hA2 => ?_) (k2 := 74 * N + 76 * (2 * N) + 39 * (2 * N) + 22 * N + 2 * Nat.log 2 D + 370)
    le_rfl
  obtain ⟨rfl, -, s3, s4, -, s6⟩ := hA2
  have a20 : A2.v 0 = nv w N := by rw [s3 0 (by decide), a10]
  refine Runs.seq' (pscan_runs (E := E) A2 0 N Bd hN hP2 hNB hW a20 s6) (fun A3 c3 hA3 => ?_)
    (k2 := 76 * (2 * N) + 39 * (2 * N) + 22 * N + 2 * Nat.log 2 D + 300) (by omega)
  obtain ⟨rfl, -, p3, p4, p5⟩ := hA3
  have a30 : A3.v 0 = nv w N := by rw [p4 0 (by decide), a20]
  refine Runs.seq' (hist_runs (E := E) A3 0 N (primeAbove N) Bd f hEN hEf hNP (by omega) hW hf a30
    p5 (fun v _ => by rw [p3, s4 1 (by decide), a1a, ha1]; simp)) (fun A4 c4 hA4 => ?_)
    (k2 := 39 * (2 * N) + 22 * N + 2 * Nat.log 2 D + 200) (by omega)
  obtain ⟨rfl, -, h3, -, h5⟩ := hA4
  have a42 : A4.v 2 = nv w (primeAbove N) := by rw [h3 2 (by decide), p5]
  refine Runs.seq' (qsum_runs (E := E) A4 0 (primeAbove N) Bd _ (by omega) hW a42 h5)
    (fun A5 c5 hA5 => ?_) (k2 := 22 * N + 2 * Nat.log 2 D + 144) (by omega)
  obtain ⟨rfl, -, -, q4, q5⟩ := hA5
  have hQe : ∑ v ∈ Finset.range (primeAbove N), gcnt N f (primeAbove N) v *
      gcnt N f (primeAbove N) v = collCount (primeAbove N) (gExt N f) := by
    rw [collCount_eq _ _ (gExt_lt N _ f hf hNP)]; rfl
  rw [hQe] at q5
  have b0 : A5.v 0 = nv w N := by
    rw [q4 0 (by decide), h3 0 (by decide), a30]
  have b1 : A5.v 1 = nv w T := by
    rw [q4 1 (by decide), h3 1 (by decide), p4 1 (by decide), s3 1 (by decide), a11]
  have b2 : A5.v 2 = nv w (primeAbove N) := by rw [q4 2 (by decide), a42]
  refine (parProg_runs D hD A5 0 N T _ _ Bd hW hN hTN hNP hP2 hPQ hQ hBd b0 b1 b2 q5).mono le_rfl ?_
  rintro B d ⟨rfl, -, -, r4, r9, r50, -, r5, r6, r7, r8, r11, r12, r13, r47, r48, r49⟩
  exact ⟨rfl, by rw [r4 0 (by decide), b0], by rw [r4 2 (by decide), b2]; rfl, r9, r50, r5, r6,
    r7, r8, r11, r12, r13, r47, r48, r49⟩

theorem rb_bd (N D P l ell m t : ℕ) (hD : 1 ≤ D) (hP : P ≤ 2 * N) (hl : l ≤ D * (N + 3))
    (hmt : m * t ≤ P) (hm : 1 ≤ m) (ht : 1 ≤ t) (hell : ell ≤ 8 * P * l + m * t) :
    P * P + 3 * (ell * (m + 2 * t)) + 20 ≤ 400 * D * (N + 3) ^ 3 := by
  have hm' : m ≤ m * t := Nat.le_mul_of_pos_right _ ht
  have ht' : t ≤ m * t := Nat.le_mul_of_pos_left _ hm
  have h1 : m + 2 * t ≤ 6 * (N + 3) := by omega
  have hPl : P * l ≤ 2 * (D * (N + 3) ^ 2) := by
    calc P * l ≤ (2 * (N + 3)) * (D * (N + 3)) := Nat.mul_le_mul (by omega) hl
      _ = 2 * (D * (N + 3) ^ 2) := by ring
  have hq : N + 3 ≤ (N + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hq2 : (N + 3) ^ 2 ≤ D * (N + 3) ^ 2 := Nat.le_mul_of_pos_left _ hD
  have hq3 : 2 * (N + 3) ≤ (N + 3) ^ 2 := by
    calc 2 * (N + 3) ≤ (N + 3) * (N + 3) := Nat.mul_le_mul (by omega) le_rfl
      _ = (N + 3) ^ 2 := by ring
  have hell' : ell ≤ 17 * (D * (N + 3) ^ 2) := by
    have : 8 * P * l = 8 * (P * l) := by ring
    rw [this] at hell
    omega
  have hprod : ell * (m + 2 * t) ≤ 102 * (D * (N + 3) ^ 3) := by
    calc ell * (m + 2 * t) ≤ 17 * (D * (N + 3) ^ 2) * (6 * (N + 3)) := Nat.mul_le_mul hell' h1
      _ = 102 * (D * (N + 3) ^ 3) := by ring
  have hPP : P * P ≤ 4 * (N + 3) ^ 2 := by
    calc P * P ≤ (2 * (N + 3)) * (2 * (N + 3)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (N + 3) ^ 2 := by ring
  have hc : (N + 3) ^ 2 ≤ (N + 3) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hc2 : (N + 3) ^ 3 ≤ D * (N + 3) ^ 3 := Nat.le_mul_of_pos_left _ hD
  have hc3 : 1 ≤ (N + 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have e4 : 400 * D * (N + 3) ^ 3 = 400 * (D * (N + 3) ^ 3) := by ring
  omega

theorem storedList_tab (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (h : ¬ rainbowRegime (params N T D f)) :
    storedList N T D f dr = tbList N f (params N T D f).P (params N T D f).ell (params N T D f).m
      (params N T D f).t := by
  show (if rainbowRegime (params N T D f) then _ else _) = _
  rw [if_neg h]; rfl

theorem storedList_rb (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (h : rainbowRegime (params N T D f)) :
    storedList N T D f dr = rbList N f (params N T D f) dr := by
  show (if rainbowRegime (params N T D f) then _ else _) = _
  rw [if_pos h]; rfl

def fullProg (D b : ℕ) : HS := .seq (frontProg D) (.ite 47 (tabProg b) (.ite 48 (tabProg b)
  (.ite 49 (tabProg b) (rbProg b))))

def fullCost (D b N : ℕ) (pr : Params) : ℕ :=
  frontCost N D + (122 * N + 2 * Nat.log 2 b + 170) + rbCost b pr + 15

theorem fullProg_runs (D b : ℕ) (hD : 1 ≤ D) (A : St w) (N T : ℕ) (f : ℕ → ℕ)
    (hEN : E.N = N) (hEf : E.f = f) (hf : ∀ x < N, f x < N)
    (hW : Win w (400 * D * (N + 3) ^ 3))
    (hN : 1 ≤ N) (hTN : T ≤ N) (hNP : N ≤ (params N T D f).P) (hP2 : (params N T D f).P ≤ 2 * N)
    (hPQ : (params N T D f).P ≤ (params N T D f).Q)
    (hQ : (params N T D f).Q ≤ (params N T D f).P ^ 2)
    (hrb : rainbowRegime (params N T D f) → 1 ≤ (params N T D f).m ∧ 1 ≤ (params N T D f).t ∧
      (params N T D f).m * (params N T D f).t ≤ (params N T D f).P)
    (he0 : A.e 0 = nv w N) (he1 : A.e 1 = nv w T) (ha0 : ∀ y, A.a 0 y = 0)
    (ha1 : ∀ y, A.a 1 y = 0) :
    Runs E (fullProg D b) A 0 (fullCost D b N (params N T D f)) (fun B _ =>
      B.e 0 = nv w ((storedList N T D f (fun i => draw (E.ω i) (params N T D f).P)).length *
        (b * (Nat.log 2 (N + 2) + 1))) ∧
      ∀ a < (storedList N T D f (fun i => draw (E.ω i) (params N T D f).P)).length,
        B.e (a + 1) = iv w ((storedList N T D f (fun i => draw (E.ω i) (params N T D f).P)).getD
          a 0)) := by
  have hBd1 : 200 * D * (N + 3) ^ 3 ≤ 400 * D * (N + 3) ^ 3 := by
    have : 200 * D * (N + 3) ^ 3 = 200 * (D * (N + 3) ^ 3) := by ring
    have : 400 * D * (N + 3) ^ 3 = 400 * (D * (N + 3) ^ 3) := by ring
    omega
  have hZ : N + 3 ≤ (N + 3) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hDZ : (N + 3) ^ 3 ≤ D * (N + 3) ^ 3 := Nat.le_mul_of_pos_left _ hD
  have hBd2 : N + 8 ≤ 400 * D * (N + 3) ^ 3 := by
    have : 400 * D * (N + 3) ^ 3 = 400 * (D * (N + 3) ^ 3) := by ring
    omega
  have hlt : ∀ k ≤ 400 * D * (N + 3) ^ 3, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  set pr := params N T D f with hpr

  have hsq : 4 * (N + 3) ^ 2 ≤ 400 * D * (N + 3) ^ 3 := by
    have hc : (N + 3) ^ 2 ≤ (N + 3) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : 400 * D * (N + 3) ^ 3 = 400 * (D * (N + 3) ^ 3) := by ring
    omega
  have hP2' : pr.P ^ 2 ≤ 4 * (N + 3) ^ 2 := by
    calc pr.P ^ 2 ≤ (2 * (N + 3)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (N + 3) ^ 2 := by ring
  have hM0 : pr.M0 ≤ 400 * D * (N + 3) ^ 3 :=
    ((Nat.div_le_self _ _).trans hP2').trans hsq
  have ht0 : pr.t ≤ 400 * D * (N + 3) ^ 3 := by
    have h1 : pr.t ≤ T * pr.P / (pr.Q * pr.l) := Nat.sqrt_le_self _
    have h2 : T * pr.P / (pr.Q * pr.l) ≤ T * pr.P := Nat.div_le_self _ _
    have h3 : T * pr.P ≤ 4 * (N + 3) ^ 2 := by
      calc T * pr.P ≤ (2 * (N + 3)) * (2 * (N + 3)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (N + 3) ^ 2 := by ring
    omega
  refine Runs.seq' (front_runs (E := E) D hD A N T _ f hEN hEf hf hW hN hTN hNP hP2 hPQ hQ hBd1
    he0 he1 ha0 ha1) (fun A1 c1 hA1 => ?_) (k2 := (122 * N + 2 * Nat.log 2 b + 170) +
    rbCost b pr + 15) (by unfold fullCost; omega)
  obtain ⟨rfl, f0, f2, f9, f50, -, f6, f7, f8, f11, f12, f13, f47, f48, f49⟩ := hA1
  have hone : (1 : ℕ) ≤ 400 * D * (N + 3) ^ 3 := by omega
  have TAB : ¬ rainbowRegime pr → Runs E (tabProg b) A1 0 (122 * N + 2 * Nat.log 2 b + 170)
      (fun B _ =>
      B.e 0 = nv w ((storedList N T D f (fun i => draw (E.ω i) pr.P)).length *
        (b * (Nat.log 2 (N + 2) + 1))) ∧
      ∀ a < (storedList N T D f (fun i => draw (E.ω i) pr.P)).length,
        B.e (a + 1) = iv w ((storedList N T D f (fun i => draw (E.ω i) pr.P)).getD a 0)) := by
    intro hreg
    rw [storedList_tab N T D f _ hreg]
    exact tabProg_runs (E := E) b A1 0 N pr.P pr.ell pr.m pr.t _ _ f hEN hEf hf hW hBd2 f0 f2 f6
      f7 f8 f9 f50
  refine (Runs.ite (ka := 122 * N + 2 * Nat.log 2 b + 170)
    (kb := max (122 * N + 2 * Nat.log 2 b + 170) (max (122 * N + 2 * Nat.log 2 b + 170)
      (rbCost b pr) + 5) + 5) (fun h => ?_) (fun h => ?_)).mono (by omega) (fun _ _ h => h)
  · rw [f47, nv_lt_iff (hlt _ hM0) (hlt _ hone)] at h
    exact TAB (fun hr => by unfold rainbowRegime at hr; omega)
  · rw [f47, nv_lt_iff (hlt _ hM0) (hlt _ hone)] at h
    refine Runs.ite (ka := 122 * N + 2 * Nat.log 2 b + 170)
      (kb := max (122 * N + 2 * Nat.log 2 b + 170) (rbCost b pr) + 5) (fun h' => ?_) (fun h' => ?_)
    · rw [f48, nv_lt_iff (hlt _ ht0) (hlt _ hone)] at h'
      exact TAB (fun hr => by unfold rainbowRegime at hr; omega)
    · rw [f48, nv_lt_iff (hlt _ ht0) (hlt _ hone)] at h'
      refine Runs.ite (ka := 122 * N + 2 * Nat.log 2 b + 170) (kb := rbCost b pr)
        (fun h'' => ?_) (fun h'' => ?_)
      · rw [f49, nv_lt_iff (hlt _ hM0) (hlt _ ht0)] at h''
        exact TAB (fun hr => by unfold rainbowRegime at hr; omega)
      · rw [f49, nv_lt_iff (hlt _ hM0) (hlt _ ht0)] at h''
        have hreg : rainbowRegime pr := ⟨by omega, by omega, by omega⟩
        obtain ⟨hm, ht, hmt⟩ := hrb hreg
        rw [storedList_rb N T D f _ hreg]
        have hl : pr.l ≤ D * (N + 3) := by
          show D * (Nat.log 2 (N + 2) + 1) ≤ D * (N + 3)
          exact Nat.mul_le_mul_left _ (by have := Nat.log_le_self 2 (N + 2); omega)
        have hell : pr.ell ≤ 8 * pr.P * pr.l + pr.m * pr.t := by
          show (8 * pr.P * pr.l + pr.m * pr.t - 1) / (pr.m * pr.t) ≤ _
          exact (Nat.div_le_self _ _).trans (by omega)
        exact rbProg_runs (E := E) b A1 N _ _ f pr hEN hEf hf hW hN hNP hm ht
          (rb_bd N D pr.P pr.l pr.ell pr.m pr.t hD hP2 hl hmt hm ht hell) f0 f2 f6 f7 f8 f9 f11
          f12 f13 f50

end RS3_W4a


set_option autoImplicit false

namespace RS3_W4a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.FN
open RecoveryStorage3SUM.Rainbow

theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    omega

theorem width_ok (D b N : ℕ) (hD : 1 ≤ D) (hb : 8000 * D + 500 ≤ b) :
    (b * (Nat.log 2 (N + 2) + 1) + 100) * (400 * D * (N + 3) ^ 3) + 132 ≤
      2 ^ (b * (Nat.log 2 (N + 2) + 1) - 1) := by
  set L := Nat.log 2 (N + 2) + 1 with hL
  have hpow : N + 3 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (N + 2)
  have hL1 : 1 ≤ L := by omega
  have hLN : L ≤ N + 3 := by have := Nat.log_le_self 2 (N + 2); omega
  have hw1 : 1 * 1 ≤ b * L := Nat.mul_le_mul (by omega) hL1
  have h2w : 2 ^ (b * L) = 2 * 2 ^ (b * L - 1) := by
    rw [← pow_succ']; congr 1; omega

  have hA : (N + 3) ^ b ≤ 2 ^ (b * L) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hpow b

  have hB : (N + 3) ^ 4 * 2 ^ (b - 4) ≤ (N + 3) ^ b := by
    calc (N + 3) ^ 4 * 2 ^ (b - 4) ≤ (N + 3) ^ 4 * (N + 3) ^ (b - 4) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (N + 3) ^ b := by rw [← pow_add]; congr 1; omega

  have hC : 800 * D * (b + 100) + 264 ≤ 2 ^ (b - 4) := by
    have h1 := sq_le_two_pow (b - 4) (by omega)
    have h2 : (b - 4) * (8000 * D + 496) ≤ (b - 4) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : (b - 4) * (8000 * D + 496) = 8000 * (D * (b - 4)) + 496 * (b - 4) := by ring
    have h4 : 800 * D * (b + 100) = 800 * (D * (b - 4)) + 83200 * D := by
      have : b + 100 = (b - 4) + 104 := by omega
      rw [this]; ring
    have h5 : D * 12 ≤ D * (b - 4) := Nat.mul_le_mul_left D (by omega)
    omega

  have hD1 : (b * L + 100) ≤ (b + 100) * (N + 3) := by
    have : b * L ≤ b * (N + 3) := Nat.mul_le_mul_left _ hLN
    nlinarith
  have hE : (b * L + 100) * (400 * D * (N + 3) ^ 3) ≤ 400 * D * (b + 100) * (N + 3) ^ 4 := by
    calc (b * L + 100) * (400 * D * (N + 3) ^ 3) ≤ ((b + 100) * (N + 3)) * (400 * D * (N + 3) ^ 3) :=
          Nat.mul_le_mul_right _ hD1
      _ = 400 * D * (b + 100) * (N + 3) ^ 4 := by ring
  have hF : 1 ≤ (N + 3) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hG : 2 * (400 * D * (b + 100) * (N + 3) ^ 4) + 264 ≤ (800 * D * (b + 100) + 264) * (N + 3) ^ 4 := by
    have : (800 * D * (b + 100) + 264) * (N + 3) ^ 4 = 2 * (400 * D * (b + 100) * (N + 3) ^ 4) +
      264 * (N + 3) ^ 4 := by ring
    omega
  have hH : (800 * D * (b + 100) + 264) * (N + 3) ^ 4 ≤ 2 ^ (b - 4) * (N + 3) ^ 4 :=
    Nat.mul_le_mul_right _ hC
  rw [mul_comm (2 ^ (b - 4))] at hH
  omega

theorem tab_zero (pr : Params) (h : ¬ rainbowRegime pr) (hm : pr.m = pr.M0 / pr.t)
    (hell : pr.ell = (8 * pr.P * pr.l + pr.m * pr.t - 1) / (pr.m * pr.t)) :
    pr.m = 0 ∧ pr.ell = 0 := by
  have hm0 : pr.m = 0 := by
    rw [hm]
    unfold rainbowRegime at h
    rcases Nat.eq_zero_or_pos pr.t with ht | ht
    · rw [ht, Nat.div_zero]
    · apply Nat.div_eq_of_lt; omega
  refine ⟨hm0, ?_⟩
  rw [hell, hm0, zero_mul, Nat.div_zero]

theorem cost_le (D b N : ℕ) (pr : Params) (hP : pr.P ≤ 2 * N)
    (hreg : (1 ≤ pr.m) ∨ (pr.m = 0 ∧ pr.ell = 0)) :
    fullCost D b N pr + 1 ≤ 81 * (pr.ell * pr.m * pr.t) + 2000 * (pr.ell * (pr.m + pr.t)) +
      74 * N * (Nat.log 2 (N + 2) + 3) + 3000 * N + (4 * Nat.log 2 b + 2 * Nat.log 2 D + 1200) := by
  have hlog : Nat.log 2 (2 * N) ≤ Nat.log 2 (N + 2) + 1 := by
    have h1 : Nat.log 2 (2 * N) ≤ Nat.log 2 ((N + 2) * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega)] at h1
    exact h1
  have hs : 37 * (2 * N) * (Nat.log 2 (2 * N) + 2) ≤ 74 * N * (Nat.log 2 (N + 2) + 3) := by
    calc 37 * (2 * N) * (Nat.log 2 (2 * N) + 2) = 74 * N * (Nat.log 2 (2 * N) + 2) := by ring
      _ ≤ 74 * N * (Nat.log 2 (N + 2) + 3) := Nat.mul_le_mul_left _ (by omega)
  have e1 : pr.ell * pr.m * (81 * pr.t + 176) = 81 * (pr.ell * pr.m * pr.t) + 176 * (pr.ell * pr.m) := by
    ring
  have e2 : pr.ell * (pr.m + 2 * pr.t) = pr.ell * pr.m + 2 * (pr.ell * pr.t) := by ring
  have e3 : pr.ell * (pr.m + pr.t) = pr.ell * pr.m + pr.ell * pr.t := by ring
  have e4 : pr.ell * pr.t * 79 = 79 * (pr.ell * pr.t) := by ring
  have hl : pr.ell ≤ pr.ell * pr.m := by
    rcases hreg with h | ⟨h1, h2⟩
    · exact Nat.le_mul_of_pos_right _ h
    · rw [h2]; simp
  unfold fullCost frontCost rbCost
  omega

theorem real_L (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log ((N : ℝ) + 2) := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) + 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith)

theorem real_lg (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.log 2 (N + 2) : ℕ) : ℝ) + 1 ≤ 3 * Real.log ((N : ℝ) + 2) := by
  have hL := real_L N hN
  have hp : 2 ^ Nat.log 2 (N + 2) ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
  have hpr : (2 : ℝ) ^ Nat.log 2 (N + 2) ≤ (N : ℝ) + 2 := by exact_mod_cast hp
  have hlog : ((Nat.log 2 (N + 2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpr
  have h2 := Real.log_two_gt_d9
  have hlg0 : (0 : ℝ) ≤ ((Nat.log 2 (N + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem real_R (N T : ℕ) (f : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T) (hTN : T ≤ N) :
    1 ≤ Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) := by
  rw [Real.one_le_sqrt]
  have hcard : N ≤ ((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2).card := by
    have : ((Finset.range N).map ⟨fun x => (x, x), fun a b h => by simpa using h⟩) ⊆
        ((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2) := by
      intro p hp
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx,
        Finset.mem_range.mpr hx⟩, rfl⟩
    simpa using Finset.card_le_card this
  have hc : (N : ℝ) ≤ (((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2).card : ℝ) := by
    exact_mod_cast hcard
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTN' : (T : ℝ) ≤ N := by exact_mod_cast hTN
  unfold collisionProb
  rw [le_div_iff₀ (by linarith)]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have : (N : ℝ) ^ 3 * ((((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2).card : ℝ)
      / (N : ℝ) ^ 2) = N * (((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2).card : ℝ) := by
    field_simp
  rw [this]
  nlinarith

theorem time_real (K C L R N X Y lgv cbN : ℝ) (hK : 0 < K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hN : 1 ≤ N) (hX : X ≤ K * L * N) (hY : Y ≤ K * (L ^ 2 * R)) (hlg : lgv + 1 ≤ 3 * L)
    (hcb : 0 ≤ cbN) (hC : 2081 * K + 3370 + cbN ≤ C) :
    81 * X + 2000 * Y + 74 * N * (lgv + 3) + 3000 * N + cbN ≤
      C * L ^ 3 * (N + C * L ^ 3 * R) := by
  have h1 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hL2 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  have hL1 : L ≤ L ^ 2 := by nlinarith
  set M := L ^ 3 with hM
  have hC0 : 3370 ≤ C := by linarith
  have hCM : 1 ≤ C * M := by nlinarith
  have hR0 : 0 ≤ R := by linarith
  have hN0 : 0 ≤ N := by linarith
  have a1 : X ≤ K * M * N := by
    have : K * L * N ≤ K * M * N := by
      have := mul_le_mul_of_nonneg_left (hL1.trans hL2) hK.le
      exact mul_le_mul_of_nonneg_right this hN0
    linarith
  have hRR : R ≤ C * M * R := by nlinarith
  have a2 : Y ≤ K * (M * (C * M * R)) := by
    have : L ^ 2 * R ≤ M * (C * M * R) := by
      calc L ^ 2 * R ≤ M * R := mul_le_mul_of_nonneg_right hL2 hR0
        _ ≤ M * (C * M * R) := mul_le_mul_of_nonneg_left hRR (by linarith)
    have := mul_le_mul_of_nonneg_left this hK.le
    linarith
  have a3 : N * (lgv + 3) ≤ N * (5 * M) := by
    apply mul_le_mul_of_nonneg_left _ hN0
    nlinarith
  have a4 : N ≤ M * N := by nlinarith
  have a5 : cbN ≤ cbN * (M * N) := by
    have : 1 ≤ M * N := by nlinarith
    nlinarith
  have b1 : (81 * K + 3370 + cbN) * (M * N) ≤ C * (M * N) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b2 : 2000 * K * (M * (C * M * R)) ≤ C * (M * (C * M * R)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

theorem space_real (K C L R W len b : ℝ) (hK : 0 < K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hlen : len ≤ 6 + 2 * K * (L ^ 2 * R)) (hW : W ≤ b * (3 * L)) (hW0 : 0 ≤ W) (hb : 0 ≤ b)
    (hC : 3 * b * (6 + 2 * K) ≤ C) (hlen0 : 0 ≤ len) : len * W ≤ C * L ^ 3 * R := by
  have h1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hS : 1 ≤ L ^ 2 * R := by nlinarith
  have hlen' : len ≤ (6 + 2 * K) * (L ^ 2 * R) := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  calc len * W ≤ ((6 + 2 * K) * (L ^ 2 * R)) * (b * (3 * L)) :=
        mul_le_mul hlen' hW hW0 (by nlinarith)
    _ = (3 * b * (6 + 2 * K)) * (L ^ 3 * R) := by ring
    _ ≤ C * (L ^ 3 * R) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = C * L ^ 3 * R := by ring

theorem len_cases (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) :
    (rainbowRegime (params N T D f) ∧ (storedList N T D f dr).length =
      2 * ((params N T D f).ell * ((params N T D f).m + (params N T D f).t)) + 6) ∨
    (¬ rainbowRegime (params N T D f) ∧ (storedList N T D f dr).length = N + 6) := by
  by_cases h : rainbowRegime (params N T D f)
  · left
    refine ⟨h, ?_⟩
    rw [storedList_rb N T D f dr h, rbList_length]; ring
  · right
    refine ⟨h, ?_⟩
    rw [storedList_tab N T D f dr h]; simp [tbList]

theorem len_le (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (hD : 1 ≤ D)
    (hP2 : (params N T D f).P ≤ 2 * N)
    (hrb : rainbowRegime (params N T D f) → 1 ≤ (params N T D f).m ∧ 1 ≤ (params N T D f).t ∧
      (params N T D f).m * (params N T D f).t ≤ (params N T D f).P) :
    (storedList N T D f dr).length ≤ 400 * D * (N + 3) ^ 3 := by
  have hZ : N + 3 ≤ (N + 3) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hDZ : (N + 3) ^ 3 ≤ D * (N + 3) ^ 3 := Nat.le_mul_of_pos_left _ hD
  have e4 : 400 * D * (N + 3) ^ 3 = 400 * (D * (N + 3) ^ 3) := by ring
  rcases len_cases N T D f dr with ⟨hreg, hl⟩ | ⟨hreg, hl⟩
  · obtain ⟨hm, ht, hmt⟩ := hrb hreg
    have hl' : (params N T D f).l ≤ D * (N + 3) := by
      show D * (Nat.log 2 (N + 2) + 1) ≤ D * (N + 3)
      exact Nat.mul_le_mul_left _ (by have := Nat.log_le_self 2 (N + 2); omega)
    have hell : (params N T D f).ell ≤ 8 * (params N T D f).P * (params N T D f).l +
        (params N T D f).m * (params N T D f).t := by
      show (8 * (params N T D f).P * (params N T D f).l + (params N T D f).m * (params N T D f).t
        - 1) / ((params N T D f).m * (params N T D f).t) ≤ _
      exact (Nat.div_le_self _ _).trans (by omega)
    have := rb_bd N D _ _ _ _ _ hD hP2 hl' hmt hm ht hell
    have e1 : (params N T D f).ell * ((params N T D f).m + (params N T D f).t) ≤
        (params N T D f).ell * ((params N T D f).m + 2 * (params N T D f).t) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · omega

theorem time_nat (FC X0 Y0 lg0 cb0 N : ℕ) (K C L R : ℝ)
    (hc : FC + 1 ≤ 81 * X0 + 2000 * Y0 + 74 * N * (lg0 + 3) + 3000 * N + cb0) (hK : 0 < K)
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hN : (1 : ℝ) ≤ N) (hX : (X0 : ℝ) ≤ K * L * N)
    (hY : (Y0 : ℝ) ≤ K * (L ^ 2 * R)) (hlg : (lg0 : ℝ) + 1 ≤ 3 * L)
    (hC : 2081 * K + 3370 + (cb0 : ℝ) ≤ C) :
    FC + 1 ≤ ⌈C * L ^ 3 * ((N : ℝ) + C * L ^ 3 * R)⌉₊ := by
  have ht := time_real K C L R N X0 Y0 lg0 cb0 hK hL hR hN hX hY hlg (Nat.cast_nonneg _) hC
  have hcR : ((FC + 1 : ℕ) : ℝ) ≤ 81 * (X0 : ℝ) + 2000 * (Y0 : ℝ) + 74 * (N : ℝ) * ((lg0 : ℝ) + 3) +
      3000 * (N : ℝ) + (cb0 : ℝ) := by exact_mod_cast hc
  have := (hcR.trans ht).trans (Nat.le_ceil _)
  exact_mod_cast this

theorem fn_prep_main (D : ℕ) (hD : 1 ≤ D) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (P : List OInstr), 0 < C ∧
      ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        let w := wordWidth b N
        let S : ℝ := C * Real.log ((N : ℝ) + 2) ^ e *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
        let TP : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + S)⌉₊
        ∀ ω : Coins, ∃ mP, oexec N f P ω TP 0 0 (loadWords w [(N : ℤ), (T : ℤ)]) = some mP ∧
          (storedLength mP : ℝ) ≤ S ∧
          StoredAs (storedList N T D f (fun i => draw (ω i) (params N T D f).P)) mP := by
  obtain ⟨K, hK, hKb⟩ := fn_param_bounds D hD
  refine ⟨8000 * D + 500, fun b hb => ?_⟩
  refine ⟨3, 3 * b * (6 + 2 * K) + 2081 * K + 3370 +
    ((4 * Nat.log 2 b + 2 * Nat.log 2 D + 1200 : ℕ) : ℝ), (fullProg D b).prog, by positivity, ?_⟩
  intro N T f hN hT hTN hf w S TP ω
  have hB := hKb N T f hN hT hTN hf
  simp only at hB
  obtain ⟨hNP, hP2, -, hPQ, hQ, hrbB, htabB⟩ := hB
  have hw : w = b * (Nat.log 2 (N + 2) + 1) := rfl
  have hwid := width_ok D b N hD hb
  rw [← hw] at hwid
  have hW : Win w (400 * D * (N + 3) ^ 3) := by
    unfold Win
    have : 100 * (400 * D * (N + 3) ^ 3) ≤ (w + 100) * (400 * D * (N + 3) ^ 3) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hw0 : 0 < w := by rw [hw]; exact Nat.mul_pos (by omega) (by omega)
  have hrbs : rainbowRegime (params N T D f) → 1 ≤ (params N T D f).m ∧ 1 ≤ (params N T D f).t ∧
      (params N T D f).m * (params N T D f).t ≤ (params N T D f).P := fun h =>
    ⟨(hrbB h).1, (hrbB h).2.1, (hrbB h).2.2.2.1⟩
  have hrun := fullProg_runs (E := ⟨N, f, ω⟩) D b hD (St.init (loadWords w [(N : ℤ), (T : ℤ)]))
    N T f rfl rfl hf hW hN hTN hNP hP2 hPQ hQ hrbs (by simp [St.init, loadWords])
    (by simp [St.init, loadWords]) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨mP, A', c', ⟨hc0, hcells⟩, hRep, hex⟩ := hrun.run_le hw0 _ (Rep.loadWords w _)
  have hlenB := len_le N T D f (fun i => draw (ω i) (params N T D f).P) hD hP2 hrbs
  have hm0 : mP 0 = A'.e 0 := by simpa using hRep.2.2 0
  have hlw : (storedList N T D f (fun i => draw (ω i) (params N T D f).P)).length * w <
      2 ^ (w - 1) := by
    have : (storedList N T D f (fun i => draw (ω i) (params N T D f).P)).length * w ≤
        (400 * D * (N + 3) ^ 3) * (w + 100) := Nat.mul_le_mul hlenB (by omega)
    rw [mul_comm (400 * D * (N + 3) ^ 3)] at this
    omega
  have hst0 : (mP 0).toNat =
      (storedList N T D f (fun i => draw (ω i) (params N T D f).P)).length * w := by
    rw [hm0, hc0, ← hw, nv_toNat (by exact_mod_cast hlw)]

  have hL1 := real_L N hN
  have hR1 := real_R N T f hN hT hTN
  have hlg := real_lg N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hCge : 2081 * K + 3370 + ((4 * Nat.log 2 b + 2 * Nat.log 2 D + 1200 : ℕ) : ℝ) ≤
      3 * b * (6 + 2 * K) + 2081 * K + 3370 +
        ((4 * Nat.log 2 b + 2 * Nat.log 2 D + 1200 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ 3 * b * (6 + 2 * K) := by positivity
    linarith
  have hXY : ((params N T D f).ell * (params N T D f).m * (params N T D f).t : ℕ) ≤
        K * Real.log ((N : ℝ) + 2) * N ∧
      (((params N T D f).ell * ((params N T D f).m + (params N T D f).t) : ℕ) : ℝ) ≤
        K * (Real.log ((N : ℝ) + 2) ^ 2 * Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))) ∧
      ((storedList N T D f (fun i => draw (ω i) (params N T D f).P)).length : ℝ) ≤
        6 + 2 * K * (Real.log ((N : ℝ) + 2) ^ 2 *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))) ∧
      (1 ≤ (params N T D f).m ∨ ((params N T D f).m = 0 ∧ (params N T D f).ell = 0)) := by
    rcases len_cases N T D f (fun i => draw (ω i) (params N T D f).P) with ⟨hreg, hl⟩ | ⟨hreg, hl⟩
    · obtain ⟨hm, -, -, -, -, -, hY, -, hX⟩ := hrbB hreg
      refine ⟨by rw [mul_assoc K] at hX ⊢; linarith [hX], by linarith [hY], ?_, Or.inl hm⟩
      rw [hl]; push_cast
      have : (((params N T D f).ell : ℝ) * (((params N T D f).m : ℝ) + ((params N T D f).t : ℝ))) ≤
        K * (Real.log ((N : ℝ) + 2) ^ 2 * Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))) := by
        exact_mod_cast hY
      linarith
    · obtain ⟨hm, hell⟩ := tab_zero (params N T D f) hreg rfl rfl
      have hN' := htabB hreg
      have hS0 : 0 ≤ K * (Real.log ((N : ℝ) + 2) ^ 2 *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))) := by positivity
      refine ⟨?_, ?_, ?_, Or.inr ⟨hm, hell⟩⟩
      · rw [hell]; simp only [zero_mul, Nat.cast_zero]; positivity
      · rw [hell]; simp only [zero_mul, Nat.cast_zero]; exact hS0
      · rw [hl]; push_cast; linarith
  obtain ⟨hX, hY, hlen, hreg⟩ := hXY
  refine ⟨mP, hex TP ?_, ?_, hst0, fun a ha => ?_⟩
  ·
    have hc := cost_le D b N (params N T D f) hP2 hreg
    exact time_nat _ _ _ _ _ N K _ _ _ hc hK hL1 hR1 hN1 hX hY hlg hCge
  ·
    show ((mP 0).toNat : ℝ) ≤ _
    rw [hst0]; push_cast
    have hwR : (w : ℝ) ≤ (b : ℝ) * (3 * Real.log ((N : ℝ) + 2)) := by
      rw [hw]; push_cast
      exact mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)
    exact space_real K _ _ _ _ _ _ hK hL1 hR1 hlen hwR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by have : (0 : ℝ) ≤ 2081 * K + 3370 +
        ((4 * Nat.log 2 b + 2 * Nat.log 2 D + 1200 : ℕ) : ℝ) := by positivity
          linarith) (Nat.cast_nonneg _)
  ·
    have h1 := hRep.2.2 (a + 1)
    push_cast at h1
    rw [h1, hcells a ha]

end RS3_W4a


open RecoveryStorage3SUM.FN

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem solution (D : ℕ) (hD : 1 ≤ D) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (P : List OInstr), 0 < C ∧
      ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        let w := wordWidth b N
        let S : ℝ := C * Real.log ((N : ℝ) + 2) ^ e *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
        let TP : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + S)⌉₊
        ∀ ω : Coins, ∃ mP, oexec N f P ω TP 0 0 (loadWords w [(N : ℤ), (T : ℤ)]) = some mP ∧
          (storedLength mP : ℝ) ≤ S ∧
          StoredAs (storedList N T D f (fun i => draw (ω i) (params N T D f).P)) mP :=
  RS3_W4a.fn_prep_main D hD
