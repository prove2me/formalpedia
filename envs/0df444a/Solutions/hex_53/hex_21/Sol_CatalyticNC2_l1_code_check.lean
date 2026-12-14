-- Prove2me | solution 1 for CatalyticNC2.l1_code_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:24:08.478338+00:00
-- url     : https://prove2.me/submissions/3a24ce70-348a-4023-8ecb-dc3e92cfe1f5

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

namespace CatalyticNC2.SolCodeCheck

variable {x : List Bool} {w : ℕ}

/-! ### Pure layer: the fold over the digit list -/

/-- State of the digit scan: one more than the last accepted digit (`0` initially), the
accumulated length of the closed intervals, the "strictly increasing so far" flag, and the
number of digits read. -/
structure M where
  p1 : ℕ
  acc : ℕ
  ok : Bool
  cnt : ℕ

def step (m : M) (d : ℕ) : M :=
  if d < m.p1 then ⟨m.p1, m.acc, false, m.cnt + 1⟩
  else ⟨d + 1, m.acc + (if m.cnt % 2 = 1 then d + 1 - m.p1 else 0), m.ok, m.cnt + 1⟩

/-- The amount the scan adds to `acc` on a strictly increasing remainder `t`, when `c` digits
were read before and the last one was `p - 1`. -/
def altS : ℕ → ℕ → List ℕ → ℕ
  | _, _, [] => 0
  | c, p, d :: t => (if c % 2 = 1 then d + 1 - p else 0) + altS (c + 1) (d + 1) t

theorem step_cnt (m : M) (d : ℕ) : (step m d).cnt = m.cnt + 1 := by
  unfold step; split_ifs <;> rfl

theorem step_bound (m : M) (d B : ℕ) (h1 : m.acc ≤ m.p1) (h2 : m.p1 ≤ B) (hd : d < B) :
    (step m d).acc ≤ (step m d).p1 ∧ (step m d).p1 ≤ B := by
  unfold step
  by_cases h : d < m.p1
  · rw [if_pos h]; exact ⟨h1, h2⟩
  · rw [if_neg h]
    refine ⟨?_, hd⟩
    show m.acc + (if m.cnt % 2 = 1 then d + 1 - m.p1 else 0) ≤ d + 1
    split_ifs <;> omega

theorem go_spec : ∀ (t : List ℕ) (m : M),
    (t.foldl step m).cnt = m.cnt + t.length ∧
    ((t.foldl step m).ok = true ↔ m.ok = true ∧ t.Pairwise (· < ·) ∧ ∀ y ∈ t, m.p1 ≤ y) ∧
    ((t.foldl step m).ok = true → (t.foldl step m).acc = m.acc + altS m.cnt m.p1 t) := by
  intro t
  induction t with
  | nil => intro m; simp [altS]
  | cons d t ih =>
    intro m
    rw [List.foldl_cons]
    by_cases hd : d < m.p1
    · have e : step m d = ⟨m.p1, m.acc, false, m.cnt + 1⟩ := by unfold step; rw [if_pos hd]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih ⟨m.p1, m.acc, false, m.cnt + 1⟩
      dsimp only at h1 h2 h3
      have hno : ¬ ((List.foldl step ⟨m.p1, m.acc, false, m.cnt + 1⟩ t).ok = true) := by
        rw [h2]; simp
      refine ⟨by rw [h1, List.length_cons]; omega, ⟨fun h => absurd h hno, fun h => ?_⟩,
        fun h => absurd h hno⟩
      have := h.2.2 d (List.mem_cons_self ..)
      omega
    · have e : step m d = ⟨d + 1, m.acc + (if m.cnt % 2 = 1 then d + 1 - m.p1 else 0), m.ok,
          m.cnt + 1⟩ := by unfold step; rw [if_neg hd]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih ⟨d + 1, m.acc + (if m.cnt % 2 = 1 then d + 1 - m.p1 else 0), m.ok,
          m.cnt + 1⟩
      dsimp only at h1 h2 h3
      refine ⟨by rw [h1, List.length_cons]; omega, ?_, ?_⟩
      · rw [h2, List.pairwise_cons]
        constructor
        · rintro ⟨hok, hp, hall⟩
          refine ⟨hok, ⟨fun y hy => hall y hy, hp⟩, ?_⟩
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact Nat.le_of_not_lt hd
          · have := hall y hy; omega
        · rintro ⟨hok, ⟨hlt, hp⟩, -⟩
          exact ⟨hok, hp, fun y hy => hlt y hy⟩
      · intro hok
        rw [h3 hok]
        show _ = m.acc + ((if m.cnt % 2 = 1 then d + 1 - m.p1 else 0) + altS (m.cnt + 1) (d + 1) t)
        rw [Nat.add_assoc]

theorem count_Ico (a b N : ℕ) (hb : b ≤ N) :
    (∑ c ∈ Finset.range N, if a ≤ c ∧ c < b then 1 else 0) = b - a := by
  have h : (Finset.range N).filter (fun c => a ≤ c ∧ c < b) = Finset.Ico a b := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Finset.sum_boole, h]; simp

theorem ind_cons (a b : ℕ) (t : List ℕ) (M c : ℕ) (hab : a < b) (hbM : b ≤ M)
    (ht : ∀ y ∈ t, b < y) :
    (if ((a :: b :: t).filter (· ≤ c)).length % 2 = 1 ∧ c < M then 1 else 0) =
      (if a ≤ c ∧ c < b then 1 else 0) +
        (if (t.filter (· ≤ c)).length % 2 = 1 ∧ c < M then 1 else 0) := by
  have hF : c < b → (t.filter (· ≤ c)).length = 0 := by
    intro hc
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro y hy
    have := ht y hy
    simp only [decide_eq_true_eq]; omega
  have hlen : ((a :: b :: t).filter (· ≤ c)).length =
      (if a ≤ c then 1 else 0) + (if b ≤ c then 1 else 0) + (t.filter (· ≤ c)).length := by
    by_cases h1 : a ≤ c <;> by_cases h2 : b ≤ c <;> simp [List.filter_cons, h1, h2] <;> omega
  rw [hlen]
  generalize (t.filter (· ≤ c)).length = F at hF
  split_ifs <;> omega

theorem sum_eq (M : ℕ) : ∀ (l : List ℕ) (c0 p : ℕ), c0 % 2 = 0 → l.length % 2 = 0 →
    l.Pairwise (· < ·) → (∀ y ∈ l, y ≤ M) →
    (∑ c ∈ Finset.range (M + 1), if (l.filter (· ≤ c)).length % 2 = 1 ∧ c < M then 1 else 0) =
      altS c0 p l
  | [], c0, p, _, _, _, _ => by simp [altS]
  | [a], c0, p, _, h, _, _ => by simp at h
  | a :: b :: t, c0, p, hc, hlen, hpw, hM => by
    have hpw' := hpw
    rw [List.pairwise_cons, List.pairwise_cons] at hpw'
    obtain ⟨ha, hb, ht⟩ := hpw'
    have hab : a < b := ha b (List.mem_cons_self ..)
    have hbM : b ≤ M := hM b (by simp)
    have hl2 : (a :: b :: t).length = t.length + 2 := rfl
    have ih := sum_eq M t (c0 + 2) (b + 1) (by omega) (by omega) ht
      (fun y hy => hM y (by simp [hy]))
    have e : altS c0 p (a :: b :: t) = (b - a) + altS (c0 + 2) (b + 1) t := by
      show (if c0 % 2 = 1 then a + 1 - p else 0) +
        ((if (c0 + 1) % 2 = 1 then b + 1 - (a + 1) else 0) + altS (c0 + 2) (b + 1) t) = _
      rw [if_neg (by omega), if_pos (by omega)]; omega
    rw [e, ← ih, Finset.sum_congr rfl (fun c _ => ind_cons a b t M c hab hbM hb),
      Finset.sum_add_distrib, count_Ico a b (M + 1) (by omega)]

theorem flag_iff (l : List ℕ) (M T : ℕ) (hl : ∀ y ∈ l, y ≤ M) :
    (l.foldl step ⟨0, 0, true, 0⟩).cnt = l.length ∧
    (((l.foldl step ⟨0, 0, true, 0⟩).ok = true ∧ (l.foldl step ⟨0, 0, true, 0⟩).cnt % 2 = 0 ∧
        (l.foldl step ⟨0, 0, true, 0⟩).acc = T) ↔
      (l.length % 2 = 0 ∧ l.Pairwise (· < ·) ∧
        (∑ c ∈ Finset.range (M + 1),
          if ((l.filter (· ≤ c)).length % 2 = 1 ∧ c < M) then 1 else 0) = T)) := by
  obtain ⟨h1, h2, h3⟩ := go_spec l ⟨0, 0, true, 0⟩
  dsimp only at h1 h2 h3
  have h1' : (l.foldl step ⟨0, 0, true, 0⟩).cnt = l.length := by rw [h1]; omega
  refine ⟨h1', ?_⟩
  rw [h1']
  constructor
  · rintro ⟨hok, hev, hacc⟩
    have hpw := (h2.1 hok).2.1
    refine ⟨hev, hpw, ?_⟩
    rw [sum_eq M l 0 0 rfl hev hpw hl, ← hacc, h3 hok]; omega
  · rintro ⟨hev, hpw, hs⟩
    have hok := h2.2 ⟨rfl, hpw, fun y _ => Nat.zero_le y⟩
    refine ⟨hok, hev, ?_⟩
    rw [h3 hok, ← hs, sum_eq M l 0 0 rfl hev hpw hl]; omega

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

theorem term_frameOK {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop}
    {B : ℕ} (h : Terminates x w P s Q B) (hP : pInS S P) (hok : RegOK w s) :
    Terminates x w P s (fun s' => Q s' ∧ Frame S s s' ∧ RegOK w s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, frame_of_inS he hP, he.regOK hok⟩, ht⟩

/-! ### Register bookkeeping -/

theorem setReg_reg (s : St NR) (r q : Reg) (v : ℕ) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  by_cases h : q = r
  · subst h; simp
  · rw [if_neg h, setReg_reg_ne _ _ h]

theorem rg_inj (a b : ℕ) (ha : a < 512) (hb : b < 512) : (rg a = rg b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rwa [rg_val ha, rg_val hb] at this
  · rintro rfl; rfl

theorem rg_val' (k : ℕ) (hk : k < 512) : (rg k).val = k := rg_val hk

local notation "rR" => rg 96
local notation "rD" => rg 97
local notation "rP" => rg 98
local notation "rA" => rg 99
local notation "rK" => rg 100
local notation "rT" => rg 101
local notation "rW" => rg 102
local notation "rQ" => rg 103
local notation "rOK" => rg 69
local notation "rC" => rg 70

/-! ### Repeated shifts -/

/-- `r := r / 2 ^ k`, clearing `k`. -/
def shrN (r k : Reg) : Prog NR := .loop (.neg (.zero k)) (.seq (.op (.shr r)) (.op (.dec k)))

/-- `r := r * 2 ^ k`, clearing `k`. -/
def shlN (r k : Reg) : Prog NR := .loop (.neg (.zero k)) (.seq (.op (.shl r)) (.op (.dec k)))

theorem shrN_inS (r k : Reg) : pInS (fun q => q = r ∨ q = k) (shrN r k) := by
  simp [shrN, pInS, Op.inS]

theorem shlN_inS (r k : Reg) : pInS (fun q => q = r ∨ q = k) (shlN r k) := by
  simp [shlN, pInS, Op.inS]

theorem shrN_spec (r k : Reg) (hrk : r ≠ k) : ∀ (n : ℕ) (s : St NR), s.reg k = n →
    Terminates x w (shrN r k) s (fun s' => s'.reg r = s.reg r / 2 ^ n ∧ s'.reg k = 0)
      (3 * n + 1) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    exact ⟨s, 1, .loopF (by simp [Cond.eval, hs]), ⟨by simp, hs⟩, by omega⟩
  | succ n ih =>
    intro s hs
    have hk : (Op.sem x w (.dec k) (Op.sem x w (.shr r) s)).reg k = n := by
      simp [Op.sem, setReg_reg, hrk.symm, hs]
    have hr : (Op.sem x w (.dec k) (Op.sem x w (.shr r) s)).reg r = s.reg r / 2 := by
      simp [Op.sem, setReg_reg, hrk]
    obtain ⟨s2, t2, he2, ⟨h2r, h2k⟩, ht2⟩ := ih _ hk
    refine ⟨s2, (1 + 1) + t2 + 1,
      .loopT (by simp [Cond.eval, hs]) (.seq (.op _ _) (.op _ _)) he2, ⟨?_, h2k⟩, by omega⟩
    rw [h2r, hr, Nat.div_div_eq_div_mul, pow_succ']

theorem shlN_spec (r k : Reg) (hrk : r ≠ k) : ∀ (n : ℕ) (s : St NR), s.reg k = n →
    s.reg r * 2 ^ n < 2 ^ w →
    Terminates x w (shlN r k) s (fun s' => s'.reg r = s.reg r * 2 ^ n ∧ s'.reg k = 0)
      (3 * n + 1) := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    exact ⟨s, 1, .loopF (by simp [Cond.eval, hs]), ⟨by simp, hs⟩, by omega⟩
  | succ n ih =>
    intro s hs hv
    have e : s.reg r * 2 ^ (n + 1) = 2 * s.reg r * 2 ^ n := by rw [pow_succ']; ring
    have hle : 2 * s.reg r ≤ 2 * s.reg r * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
    have hlt : 2 * s.reg r < 2 ^ w := by rw [e] at hv; exact lt_of_le_of_lt hle hv
    have hmod : (2 * s.reg r) % 2 ^ w = 2 * s.reg r := Nat.mod_eq_of_lt hlt
    have hk : (Op.sem x w (.dec k) (Op.sem x w (.shl r) s)).reg k = n := by
      simp [Op.sem, setReg_reg, hrk.symm, hs]
    have hr : (Op.sem x w (.dec k) (Op.sem x w (.shl r) s)).reg r = 2 * s.reg r := by
      simp [Op.sem, setReg_reg, hrk, hmod]
    obtain ⟨s2, t2, he2, ⟨h2r, h2k⟩, ht2⟩ := ih _ hk (by rw [hr, ← e]; exact hv)
    refine ⟨s2, (1 + 1) + t2 + 1,
      .loopT (by simp [Cond.eval, hs]) (.seq (.op _ _) (.op _ _)) he2, ⟨?_, h2k⟩, by omega⟩
    rw [h2r, hr, e]

/-! ### Extracting one base-`2 ^ (b + 1)` digit -/

/-- `rT := rR / 2 ^ (b + 1)`. -/
def qPart : Prog NR :=
  .seq (.seq (.op (.mov rT rR)) (.seq (.op (.mov rK (rg 1))) (.op (.inc rK)))) (shrN rT rK)

/-- `rQ := rT`, `rT := rT * 2 ^ (b + 1)`. -/
def mPart : Prog NR :=
  .seq (.seq (.op (.mov rQ rT)) (.seq (.op (.mov rK (rg 1))) (.op (.inc rK)))) (shlN rT rK)

/-- `rD := rR - rT`, `rR := rQ`. -/
def dPart : Prog NR := .seq (.op (.mov rD rR)) (.seq (.op (.sub rD rT)) (.op (.mov rR rQ)))

/-- `rD := rR % 2 ^ (b + 1)`, `rR := rR / 2 ^ (b + 1)`. -/
def chunk : Prog NR := .seq qPart (.seq mPart dPart)

theorem qPart_spec (b : ℕ) (s : St NR) (h1 : s.reg (rg 1) = b) (hbw : b + 1 < 2 ^ w) :
    Terminates x w qPart s (fun s' => s'.reg rT = s.reg rR / 2 ^ (b + 1) ∧
      s'.reg rR = s.reg rR ∧ s'.reg (rg 1) = b) (3 * b + 7) := by
  have hm : (b + 1) % 2 ^ w = b + 1 := Nat.mod_eq_of_lt hbw
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = Op.sem x w (.inc rK) (Op.sem x w (.mov rK (rg 1))
      (Op.sem x w (.mov rT rR) s)) := ⟨_, rfl⟩
  have e3 : Exec x w (.seq (.op (.mov rT rR)) (.seq (.op (.mov rK (rg 1))) (.op (.inc rK))))
      s s3 (1 + (1 + 1)) := by
    rw [hs3]; exact .seq (.op _ _) (.seq (.op _ _) (.op _ _))
  have a1 : s3.reg rK = b + 1 := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, h1, hm]
  have a2 : s3.reg rT = s.reg rR := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj]
  have a3 : s3.reg rR = s.reg rR := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj]
  have a4 : s3.reg (rg 1) = b := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, h1]
  obtain ⟨s4, t4, he4, ⟨b1, -⟩, ht4⟩ :=
    shrN_spec (x := x) (w := w) rT rK (by simp [rg_inj]) (b + 1) s3 a1
  have f4 := frame_of_inS he4 (shrN_inS rT rK)
  refine ⟨s4, _, .seq e3 he4, ⟨by rw [b1, a2], ?_, ?_⟩, by omega⟩
  · rw [f4.1 rR (by simp [rg_inj]), a3]
  · rw [f4.1 (rg 1) (by simp [rg_inj]), a4]

theorem mPart_spec (b : ℕ) (s : St NR) (h1 : s.reg (rg 1) = b) (hbw : b + 1 < 2 ^ w)
    (hv : s.reg rT * 2 ^ (b + 1) < 2 ^ w) :
    Terminates x w mPart s (fun s' => s'.reg rQ = s.reg rT ∧
      s'.reg rT = s.reg rT * 2 ^ (b + 1) ∧ s'.reg rR = s.reg rR) (3 * b + 7) := by
  have hm : (b + 1) % 2 ^ w = b + 1 := Nat.mod_eq_of_lt hbw
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = Op.sem x w (.inc rK) (Op.sem x w (.mov rK (rg 1))
      (Op.sem x w (.mov rQ rT) s)) := ⟨_, rfl⟩
  have e3 : Exec x w (.seq (.op (.mov rQ rT)) (.seq (.op (.mov rK (rg 1))) (.op (.inc rK))))
      s s3 (1 + (1 + 1)) := by
    rw [hs3]; exact .seq (.op _ _) (.seq (.op _ _) (.op _ _))
  have a1 : s3.reg rK = b + 1 := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, h1, hm]
  have a2 : s3.reg rT = s.reg rT := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj]
  have a3 : s3.reg rR = s.reg rR := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj]
  have a4 : s3.reg rQ = s.reg rT := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj]
  obtain ⟨s4, t4, he4, ⟨b1, -⟩, ht4⟩ :=
    shlN_spec (x := x) (w := w) rT rK (by simp [rg_inj]) (b + 1) s3 a1 (by rw [a2]; exact hv)
  have f4 := frame_of_inS he4 (shlN_inS rT rK)
  refine ⟨s4, _, .seq e3 he4, ⟨?_, by rw [b1, a2], ?_⟩, by omega⟩
  · rw [f4.1 rQ (by simp [rg_inj]), a4]
  · rw [f4.1 rR (by simp [rg_inj]), a3]

theorem chunk_spec (b : ℕ) (s : St NR) (hok : RegOK w s) (h1 : s.reg (rg 1) = b)
    (hbw : b + 1 < 2 ^ w) :
    Terminates x w chunk s (fun s' => s'.reg rR = s.reg rR / 2 ^ (b + 1) ∧
      s'.reg rD = s.reg rR % 2 ^ (b + 1)) ((3 * b + 7) + ((3 * b + 7) + (1 + (1 + 1)))) := by
  refine Terminates.seq (qPart_spec b s h1 hbw) ?_
  rintro s1 ⟨q1, q2, q3⟩
  have hv : s1.reg rT * 2 ^ (b + 1) < 2 ^ w := by
    rw [q1]; exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (hok rR)
  refine Terminates.seq (mPart_spec b s1 q3 hbw hv) ?_
  rintro s2 ⟨m1, m2, m3⟩
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = Op.sem x w (.mov rR rQ) (Op.sem x w (.sub rD rT)
      (Op.sem x w (.mov rD rR) s2)) := ⟨_, rfl⟩
  have e3 : Exec x w dPart s2 s3 (1 + (1 + 1)) := by
    rw [hs3]; exact .seq (.op _ _) (.seq (.op _ _) (.op _ _))
  have a1 : s3.reg rR = s2.reg rQ := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj]
  have a2 : s3.reg rD = s2.reg rR - s2.reg rT := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj]
  refine ⟨s3, _, e3, ⟨?_, ?_⟩, le_rfl⟩
  · rw [a1, m1, q1]
  · rw [a2, m2, m3, q1, q2, Nat.mod_def, Nat.mul_comm]

theorem chunk_inS :
    pInS (fun q => q = rR ∨ q = rD ∨ q = rT ∨ q = rQ ∨ q = rK) chunk := by
  simp [chunk, qPart, mPart, dPart, shrN, shlN, pInS, Op.inS]

/-! ### Updating the scan state with one digit -/

def upd : Prog NR :=
  .seq (.ite (.lt rD rP) (.op (.clr rOK))
    (.seq (.ite (.odd rC)
        (.seq (.op (.mov rT rD)) (.seq (.op (.inc rT)) (.seq (.op (.sub rT rP))
          (.op (.add rA rT))))) .skip)
      (.seq (.op (.mov rP rD)) (.op (.inc rP)))))
    (.op (.inc rC))

theorem upd_inS : pInS (fun q => q = rP ∨ q = rA ∨ q = rOK ∨ q = rC ∨ q = rT) upd := by
  simp [upd, pInS, Op.inS]

theorem upd_spec (m : M) (d : ℕ) (s : St NR) (hD : s.reg rD = d) (hP : s.reg rP = m.p1)
    (hA : s.reg rA = m.acc) (hO : s.reg rOK = if m.ok then 1 else 0) (hC : s.reg rC = m.cnt)
    (hd : d + 1 < 2 ^ w) (hacc : m.acc ≤ m.p1) (hc : m.cnt + 1 < 2 ^ w) :
    Terminates x w upd s (fun s' => s'.reg rP = (step m d).p1 ∧ s'.reg rA = (step m d).acc ∧
      s'.reg rOK = (if (step m d).ok then 1 else 0) ∧ s'.reg rC = (step m d).cnt) 9 := by
  have hmc : (m.cnt + 1) % 2 ^ w = m.cnt + 1 := Nat.mod_eq_of_lt hc
  have hmd : (d + 1) % 2 ^ w = d + 1 := Nat.mod_eq_of_lt hd
  by_cases hlt : d < m.p1
  · have e : step m d = ⟨m.p1, m.acc, false, m.cnt + 1⟩ := by unfold step; rw [if_pos hlt]
    rw [e]
    refine ⟨_, _, .seq (.iteT (by simp [Cond.eval, hD, hP, hlt]) (.op _ _)) (.op _ _), ?_,
      by omega⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Op.sem, setReg_reg, rg_inj, hP, hA, hC, hmc]
  · have e : step m d = ⟨d + 1, m.acc + (if m.cnt % 2 = 1 then d + 1 - m.p1 else 0), m.ok,
        m.cnt + 1⟩ := by unfold step; rw [if_neg hlt]
    rw [e]
    by_cases hodd : m.cnt % 2 = 1
    · have hma : (m.acc + (d + 1 - m.p1)) % 2 ^ w = m.acc + (d + 1 - m.p1) :=
        Nat.mod_eq_of_lt (by omega)
      refine ⟨_, _, .seq (.iteF (by simp [Cond.eval, hD, hP, hlt])
        (.seq (.iteT (by simp [Cond.eval, hC, hodd])
          (.seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) (.op _ _)))))
          (.seq (.op _ _) (.op _ _)))) (.op _ _), ?_, by omega⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Op.sem, setReg_reg, rg_inj, hD, hP, hA, hO, hC, hmc, hmd, hma, hodd]
    · refine ⟨_, _, .seq (.iteF (by simp [Cond.eval, hD, hP, hlt])
        (.seq (.iteF (by simp [Cond.eval, hC, hodd]) (.skip _))
          (.seq (.op _ _) (.op _ _)))) (.op _ _), ?_, by omega⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Op.sem, setReg_reg, rg_inj, hD, hP, hA, hO, hC, hmc, hmd, hodd]

/-! ### The digit loop -/

def body : Prog NR := .seq chunk upd

/-- Loop invariant: the registers hold a scan state `m` from which scanning the digits of the
remaining number gives the same result as scanning all digits of `e` from the initial state. -/
def Inv (b j B e w : ℕ) (s : St NR) : Prop :=
  ∃ m : M, RegOK w s ∧ s.reg (rg 1) = b ∧ s.reg (rg 5) = j ∧
    s.reg rP = m.p1 ∧ s.reg rA = m.acc ∧ s.reg rOK = (if m.ok then 1 else 0) ∧
    s.reg rC = m.cnt ∧
    (Nat.digits B (s.reg rR)).foldl step m = (Nat.digits B e).foldl step ⟨0, 0, true, 0⟩ ∧
    m.cnt + (Nat.digits B (s.reg rR)).length = (Nat.digits B e).length ∧
    m.acc ≤ m.p1 ∧ m.p1 ≤ B

theorem body_spec {b j B e : ℕ} (hB : B = 2 ^ (b + 1)) (hbw : 2 ^ (b + 1) < 2 ^ w)
    (hL : (Nat.digits B e).length < 2 ^ w) (s : St NR) (hI : Inv b j B e w s)
    (hne : s.reg rR ≠ 0) :
    Terminates x w body s (fun s' => Inv b j B e w s' ∧
      (Nat.digits B (s'.reg rR)).length < (Nat.digits B (s.reg rR)).length)
      ((3 * b + 7) + ((3 * b + 7) + (1 + (1 + 1))) + 9) := by
  subst hB
  obtain ⟨m, hok, h1, h5, hP, hA, hO, hC, hfold, hcnt, hacc, hp1⟩ := hI
  have hB1 : 1 < 2 ^ (b + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hdig : Nat.digits (2 ^ (b + 1)) (s.reg rR) =
      (s.reg rR % 2 ^ (b + 1)) :: Nat.digits (2 ^ (b + 1)) (s.reg rR / 2 ^ (b + 1)) :=
    Nat.digits_def' hB1 (Nat.pos_of_ne_zero hne)
  have hbw' : b + 1 < 2 ^ w := lt_trans Nat.lt_two_pow_self hbw
  have hdlt : s.reg rR % 2 ^ (b + 1) < 2 ^ (b + 1) := Nat.mod_lt _ (by omega)
  have hlen1 : (Nat.digits (2 ^ (b + 1)) (s.reg rR)).length =
      (Nat.digits (2 ^ (b + 1)) (s.reg rR / 2 ^ (b + 1))).length + 1 := by
    rw [hdig, List.length_cons]
  refine Terminates.seq (term_frameOK (chunk_spec b s hok h1 hbw') chunk_inS hok) ?_
  rintro s1 ⟨⟨hR1, hD1⟩, f1, hok1⟩
  refine (term_frameOK (upd_spec m (s.reg rR % 2 ^ (b + 1)) s1 hD1
    (by rw [f1.1 rP (by simp [rg_inj]), hP]) (by rw [f1.1 rA (by simp [rg_inj]), hA])
    (by rw [f1.1 rOK (by simp [rg_inj]), hO]) (by rw [f1.1 rC (by simp [rg_inj]), hC])
    (by omega) hacc (by omega)) upd_inS hok1).mono ?_ le_rfl
  rintro s2 ⟨⟨hP2, hA2, hO2, hC2⟩, f2, hok2⟩
  have hR2 : s2.reg rR = s.reg rR / 2 ^ (b + 1) := by rw [f2.1 rR (by simp [rg_inj]), hR1]
  obtain ⟨hb1, hb2⟩ := step_bound m (s.reg rR % 2 ^ (b + 1)) (2 ^ (b + 1)) hacc hp1 hdlt
  refine ⟨⟨step m (s.reg rR % 2 ^ (b + 1)), hok2, ?_, ?_, hP2, hA2, hO2, hC2, ?_, ?_, hb1, hb2⟩,
    ?_⟩
  · rw [f2.1 (rg 1) (by simp [rg_inj]), f1.1 (rg 1) (by simp [rg_inj]), h1]
  · rw [f2.1 (rg 5) (by simp [rg_inj]), f1.1 (rg 5) (by simp [rg_inj]), h5]
  · rw [hR2, ← hfold, hdig, List.foldl_cons]
  · rw [hR2, step_cnt, ← hcnt, hlen1]; omega
  · rw [hR2, hlen1]; omega

/-! ### Initialisation and the final test -/

def initP : Prog NR :=
  .seq (.op (.mov rR (rg 65))) (.seq (.op (.clr rP)) (.seq (.op (.clr rA))
    (.seq (.op (.clr rOK)) (.seq (.op (.inc rOK)) (.op (.clr rC))))))

theorem init_spec (b j B e : ℕ) (s : St NR) (hok : RegOK w s) (h1 : s.reg (rg 1) = b)
    (h5 : s.reg (rg 5) = j) (h65 : s.reg (rg 65) = e) (hw : 1 < 2 ^ w) :
    Terminates x w initP s (Inv b j B e w) 6 := by
  have hm1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hw
  obtain ⟨s6, hs6⟩ : ∃ s6 : St NR, s6 = Op.sem x w (.clr rC) (Op.sem x w (.inc rOK)
      (Op.sem x w (.clr rOK) (Op.sem x w (.clr rA) (Op.sem x w (.clr rP)
        (Op.sem x w (.mov rR (rg 65)) s))))) := ⟨_, rfl⟩
  have e6 : Exec x w initP s s6 (1 + (1 + (1 + (1 + (1 + 1))))) := by
    rw [hs6]
    exact .seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _)
      (.op _ _)))))
  have a1 : s6.reg (rg 1) = b := by rw [hs6]; simp [Op.sem, setReg_reg, rg_inj, h1]
  have a2 : s6.reg (rg 5) = j := by rw [hs6]; simp [Op.sem, setReg_reg, rg_inj, h5]
  have a3 : s6.reg rP = 0 := by rw [hs6]; simp [Op.sem, setReg_reg, rg_inj]
  have a4 : s6.reg rA = 0 := by rw [hs6]; simp [Op.sem, setReg_reg, rg_inj]
  have a5 : s6.reg rOK = 1 := by rw [hs6]; simp [Op.sem, setReg_reg, rg_inj, hm1]
  have a6 : s6.reg rC = 0 := by rw [hs6]; simp [Op.sem]
  have a7 : s6.reg rR = e := by rw [hs6]; simp [Op.sem, setReg_reg, rg_inj, h65]
  refine ⟨s6, _, e6, ⟨⟨0, 0, true, 0⟩, e6.regOK hok, a1, a2, a3, a4, ?_, a6, ?_, ?_, le_rfl,
    Nat.zero_le _⟩, by omega⟩
  · rw [a5]; rfl
  · rw [a7]
  · rw [a7]; simp

def testP : Prog NR :=
  .ite (.odd rC) (.op (.clr rOK))
    (.ite (.lt rA rW) (.op (.clr rOK)) (.ite (.lt rW rA) (.op (.clr rOK)) .skip))

def finalP : Prog NR :=
  .seq (.seq (.op (.clr rW)) (.seq (.op (.inc rW)) (.op (.mov rK (rg 5)))))
    (.seq (shlN rW rK) (.seq (.op (.dec rW)) testP))

theorem final_spec (j : ℕ) (m : M) (s : St NR) (h5 : s.reg (rg 5) = j) (hA : s.reg rA = m.acc)
    (hO : s.reg rOK = if m.ok then 1 else 0) (hC : s.reg rC = m.cnt) (hj : 2 ^ j < 2 ^ w) :
    Terminates x w finalP s (fun s' =>
      s'.reg rOK = (if (m.ok = true ∧ m.cnt % 2 = 0 ∧ m.acc = 2 ^ j - 1) then 1 else 0) ∧
      s'.reg rC = m.cnt) (3 * j + 9) := by
  have hw1 : 1 < 2 ^ w := lt_of_le_of_lt Nat.one_le_two_pow hj
  have hm1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hw1
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = Op.sem x w (.mov rK (rg 5)) (Op.sem x w (.inc rW)
      (Op.sem x w (.clr rW) s)) := ⟨_, rfl⟩
  have e3 : Exec x w (.seq (.op (.clr rW)) (.seq (.op (.inc rW)) (.op (.mov rK (rg 5)))))
      s s3 (1 + (1 + 1)) := by
    rw [hs3]; exact .seq (.op _ _) (.seq (.op _ _) (.op _ _))
  have a1 : s3.reg rK = j := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, h5]
  have a2 : s3.reg rW = 1 := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, hm1]
  have a3 : s3.reg rA = m.acc := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, hA]
  have a4 : s3.reg rOK = if m.ok then 1 else 0 := by
    rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, hO]
  have a5 : s3.reg rC = m.cnt := by rw [hs3]; simp [Op.sem, setReg_reg, rg_inj, hC]
  obtain ⟨s4, t4, he4, ⟨b1, -⟩, ht4⟩ :=
    shlN_spec (x := x) (w := w) rW rK (by simp [rg_inj]) j s3 a1 (by rw [a2, one_mul]; exact hj)
  have f4 := frame_of_inS he4 (shlN_inS rW rK)
  obtain ⟨s5, hs5⟩ : ∃ s5 : St NR, s5 = Op.sem x w (.dec rW) s4 := ⟨_, rfl⟩
  have e5 : Exec x w (.op (.dec rW)) s4 s5 1 := by rw [hs5]; exact .op _ _
  have c1 : s5.reg rW = 2 ^ j - 1 := by rw [hs5]; simp [Op.sem, b1, a2]
  have c2 : s5.reg rA = m.acc := by
    have : s5.reg rA = s4.reg rA := by rw [hs5]; simp [Op.sem, setReg_reg, rg_inj]
    rw [this, f4.1 rA (by simp [rg_inj]), a3]
  have c3 : s5.reg rC = m.cnt := by
    have : s5.reg rC = s4.reg rC := by rw [hs5]; simp [Op.sem, setReg_reg, rg_inj]
    rw [this, f4.1 rC (by simp [rg_inj]), a5]
  have c4 : s5.reg rOK = if m.ok then 1 else 0 := by
    have : s5.reg rOK = s4.reg rOK := by rw [hs5]; simp [Op.sem, setReg_reg, rg_inj]
    rw [this, f4.1 rOK (by simp [rg_inj]), a4]
  have hite : Terminates x w testP s5 (fun s' =>
      s'.reg rOK = (if (m.ok = true ∧ m.cnt % 2 = 0 ∧ m.acc = 2 ^ j - 1) then 1 else 0) ∧
      s'.reg rC = m.cnt) (1 + 1 + 1 + 1) := by
    refine Terminates.ite (fun hc => Terminates.op ?_ (by omega))
      (fun hc => Terminates.ite (fun hc2 => Terminates.op ?_ (by omega))
        (fun hc2 => Terminates.ite (fun hc3 => Terminates.op ?_ (by omega))
          (fun hc3 => Terminates.skip ?_)))
    · simp only [Cond.eval, beq_iff_eq] at hc
      refine ⟨?_, ?_⟩
      · rw [if_neg (by rintro ⟨-, h, -⟩; omega)]; simp [Op.sem]
      · simp [Op.sem, setReg_reg, rg_inj, c3]
    · simp only [Cond.eval, decide_eq_true_eq] at hc2
      refine ⟨?_, ?_⟩
      · rw [if_neg (by rintro ⟨-, -, h⟩; omega)]; simp [Op.sem]
      · simp [Op.sem, setReg_reg, rg_inj, c3]
    · simp only [Cond.eval, decide_eq_true_eq] at hc3
      refine ⟨?_, ?_⟩
      · rw [if_neg (by rintro ⟨-, -, h⟩; omega)]; simp [Op.sem]
      · simp [Op.sem, setReg_reg, rg_inj, c3]
    · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not] at hc hc2 hc3
      refine ⟨?_, c3⟩
      have h1 : m.cnt % 2 = 0 := by omega
      have h2 : m.acc = 2 ^ j - 1 := by omega
      rw [c4, if_congr (and_iff_left ⟨h1, h2⟩) rfl rfl]
  obtain ⟨s6, t6, he6, hq6, ht6⟩ := hite
  exact ⟨s6, _, .seq e3 (.seq he4 (.seq e5 he6)), hq6, by omega⟩

/-! ### Assembly -/

def prog : Prog NR := .seq initP (.seq (.loop (.neg (.zero rR)) body) finalP)

theorem prog_inS : pInS (fun q => 96 ≤ q.val ∨ q = rg 69 ∨ q = rg 70) prog := by
  simp [prog, initP, body, chunk, qPart, mPart, dPart, shrN, shlN, upd, finalP, testP,
    pInS, Op.inS, rg_val']

theorem prog_noCat : pNoCat prog := by
  simp [prog, initP, body, chunk, qPart, mPart, dPart, shrN, shlN, upd, finalP, testP,
    pNoCat, opNoCat]

theorem notS (q : Reg) (hq : q.val < 96) (h1 : q.val ≠ 69) (h2 : q.val ≠ 70) :
    ¬ (96 ≤ q.val ∨ q = rg 69 ∨ q = rg 70) := by
  rintro (h | rfl | rfl)
  · omega
  · exact h1 (rg_val (by norm_num))
  · exact h2 (rg_val (by norm_num))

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

theorem time_bound (b j L n t : ℕ) (hb : 1 ≤ b) (hj : j ≤ b + 1) (hn : 5 ≤ n)
    (ht : t ≤ 6 + ((128 + 1) * ((3 * b + 7) + ((3 * b + 7) + (1 + (1 + 1))) + 9 + 1) +
      (3 * j + 9))) :
    t ≤ ((L + 1) * n * 2 ^ b) ^ 4 := by
  have hp : b < 2 ^ b := Nat.lt_two_pow_self
  generalize 2 ^ b = p at hp ⊢
  have h1 : t ≤ 5000 * p := by omega
  have h5 : 5 ≤ (L + 1) * n := le_trans hn (Nat.le_mul_of_pos_left n (by omega))
  have h2 : 5 * p ≤ (L + 1) * n * p := Nat.mul_le_mul_right p h5
  have h3 : (5 * p) ^ 4 ≤ ((L + 1) * n * p) ^ 4 := Nat.pow_le_pow_left h2 4
  have h4 : 5000 * p ≤ (5 * p) ^ 4 := by
    have e : (5 * p) ^ 4 = 625 * (p * p * p * p) := by ring
    have hp2 : 2 ≤ p := by omega
    have h8 : p * 2 * 2 * 2 ≤ p * p * p * p :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp2) hp2) hp2
    rw [e]; omega
  exact le_trans h1 (le_trans h4 h3)

theorem main (pre : List Bool) (I : Instance) (hV : I.Valid) (b L w : ℕ) (hb : 1 ≤ b) (M : ℕ)
    (hM : M + 1 = 2 ^ (b + 1)) (j e : ℕ) (hj : j ≤ b + 1) (he : e < (M + 1) ^ 128)
    (s : St NR) (hs : CoreState pre I b L w 2 s) (h5 : s.reg (rg 5) = j)
    (h65 : s.reg (rg 65) = e) :
    Terminates (pre ++ I.encode) w prog s
      (fun s' =>
        s'.reg (rg 69) =
          (if ((Nat.digits (M + 1) e).length % 2 = 0 ∧
              (Nat.digits (M + 1) e).length ≤ 128 ∧
              (Nat.digits (M + 1) e).Pairwise (· < ·) ∧
              (∑ c ∈ Finset.range (M + 1),
                if (((Nat.digits (M + 1) e).filter (· ≤ c)).length % 2 = 1 ∧
                  c < M) then 1 else 0) = 2 ^ j - 1) then 1 else 0) ∧
        s'.reg (rg 70) = (Nat.digits (M + 1) e).length ∧
        (∀ q : Reg, q.val < 96 → q.val ≠ 69 → q.val ≠ 70 → s'.reg q = s.reg q) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 2 s')
      (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ 4) := by
  obtain ⟨hok, h0, h1, h2, h3, hih, hch, hlay, hw⟩ := hs
  have hG1 : 1 ≤ I.gates.length := by have := hV.1; omega
  have hn5 : 5 ≤ (pre ++ I.encode).length := by
    rw [List.length_append, encode_len]; omega
  have hlb : 3 ≤ logBudget (pre ++ I.encode).length := by
    unfold logBudget
    have : 2 ≤ Nat.log 2 ((pre ++ I.encode).length + 2) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hw8 : b + 7 ≤ w := by omega
  have hbw : 2 ^ (b + 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h256 : 256 ≤ 2 ^ w := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB1 : 1 < M + 1 := by rw [hM]; exact Nat.one_lt_pow (by omega) (by norm_num)
  have hLen : (Nat.digits (M + 1) e).length ≤ 128 := (Nat.digits_length_le_iff hB1 e).2 he
  have hjw : 2 ^ j < 2 ^ w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hj) hbw
  have hl : ∀ y ∈ Nat.digits (M + 1) e, y ≤ M :=
    fun y hy => Nat.lt_succ_iff.1 (Nat.digits_lt_base hB1 hy)
  obtain ⟨hfi1, hfi2⟩ := flag_iff (Nat.digits (M + 1) e) M (2 ^ j - 1) hl
  have hloop := Terminates.loop (x := pre ++ I.encode) (w := w) (c := .neg (.zero rR))
    (p := body) (Inv b j (M + 1) e w) (fun s => (Nat.digits (M + 1) (s.reg rR)).length)
    ((3 * b + 7) + ((3 * b + 7) + (1 + (1 + 1))) + 9)
    (fun s hI hc => body_spec hM hbw (by omega) s hI (by simpa [Cond.eval] using hc))
  have key : Terminates (pre ++ I.encode) w prog s
      (fun s' =>
        s'.reg (rg 69) =
          (if ((Nat.digits (M + 1) e).length % 2 = 0 ∧
              (Nat.digits (M + 1) e).length ≤ 128 ∧
              (Nat.digits (M + 1) e).Pairwise (· < ·) ∧
              (∑ c ∈ Finset.range (M + 1),
                if (((Nat.digits (M + 1) e).filter (· ≤ c)).length % 2 = 1 ∧
                  c < M) then 1 else 0) = 2 ^ j - 1) then 1 else 0) ∧
        s'.reg (rg 70) = (Nat.digits (M + 1) e).length)
      (6 + ((128 + 1) * ((3 * b + 7) + ((3 * b + 7) + (1 + (1 + 1))) + 9 + 1) +
        (3 * j + 9))) := by
    refine Terminates.seq (init_spec b j (M + 1) e s hok h1 h5 h65 (by omega))
      (fun s1 hI1 => ?_)
    have hμ : (Nat.digits (M + 1) (s1.reg rR)).length ≤ 128 := by
      obtain ⟨m, -, -, -, -, -, -, -, -, hcnt, -, -⟩ := hI1
      omega
    refine Terminates.seq ((hloop s1 hI1).mono (fun s' h => h)
      (Nat.mul_le_mul_right _ (by omega))) ?_
    rintro s2 ⟨⟨m, hok2, h12, h52, hP2, hA2, hO2, hC2, hfold, hcnt, -, -⟩, hc2⟩
    have hR0 : s2.reg rR = 0 := by simpa [Cond.eval] using hc2
    rw [hR0, Nat.digits_zero, List.foldl_nil] at hfold
    rw [hR0, Nat.digits_zero, List.length_nil, Nat.add_zero] at hcnt
    subst hfold
    refine (final_spec j _ s2 h52 hA2 hO2 hC2 hjw).mono ?_ le_rfl
    rintro s3 ⟨hf1, hf2⟩
    refine ⟨?_, by rw [hf2, hcnt]⟩
    rw [hf1]
    exact if_congr (hfi2.trans ⟨fun ⟨a, b', c⟩ => ⟨a, hLen, b', c⟩,
      fun ⟨a, _, b', c⟩ => ⟨a, b', c⟩⟩) rfl rfl
  obtain ⟨s', t, hexec, ⟨hq1, hq2⟩, ht⟩ := key
  have hf := frame_of_inS hexec prog_inS
  have hheads := hexec.heads hih (hch.trans hlay)
  have hch' := ch_of_noCat hexec prog_noCat
  refine ⟨s', t, hexec, ⟨hq1, hq2, fun q hq h69 h70 => hf.1 q (notS q hq h69 h70), hf.2.1,
    hf.2.2, ?_⟩, time_bound b j L _ t hb hj hn5 ht⟩
  unfold CoreState
  refine ⟨hexec.regOK hok, ?_, ?_, ?_, ?_, hheads.1, ?_, ?_, hw⟩
  · rw [hf.1 (rg 0) (notS _ (by decide) (by decide) (by decide)), h0]
  · rw [hf.1 (rg 1) (notS _ (by decide) (by decide) (by decide)), h1]
  · rw [hf.1 (rg 2) (notS _ (by decide) (by decide) (by decide)), h2]
  · rw [hf.1 (rg 3) (notS _ (by decide) (by decide) (by decide)), h3]
  · rw [hch']; exact hch
  · rw [hf.2.1]; exact hlay

end CatalyticNC2.SolCodeCheck

theorem solution :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (j e : ℕ), j ≤ b + 1 → e < (2 ^ (b + 1) - 1 + 1) ^ 128 →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 5) = j →
              s.reg (CatalyticMatching.Impl.rg 65) = e →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 69) =
                    (if ((Nat.digits (2 ^ (b + 1) - 1 + 1) e).length % 2 = 0 ∧
                        (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ≤ 128 ∧
                        (Nat.digits (2 ^ (b + 1) - 1 + 1) e).Pairwise (· < ·) ∧
                        (∑ c ∈ Finset.range (2 ^ (b + 1) - 1 + 1),
                          if (((Nat.digits (2 ^ (b + 1) - 1 + 1) e).filter (· ≤ c)).length % 2 = 1 ∧
                            c < 2 ^ (b + 1) - 1) then 1 else 0) = 2 ^ j - 1) then 1 else 0) ∧
                  s'.reg (CatalyticMatching.Impl.rg 70) =
                    (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ∧
                  (∀ q : CatalyticMatching.Impl.Reg, q.val < 96 → q.val ≠ 69 → q.val ≠ 70 →
                    s'.reg q = s.reg q) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) :=
  ⟨CatalyticNC2.SolCodeCheck.prog, 2, 4, fun pre I hV b L w hb j e hj he s hs h5 h65 =>
    CatalyticNC2.SolCodeCheck.main pre I hV b L w hb (2 ^ (b + 1) - 1)
      (by have := Nat.one_le_two_pow (n := b + 1); omega) j e hj he s hs h5 h65⟩
