-- Prove2me | solution 1 for CatalyticNC2.l1_core_home
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:40:18.724469+00:00
-- url     : https://prove2.me/submissions/5d2f0b20-7d65-41e5-8415-9378565987c8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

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
import Theorems.hex_b0.hex_dd.Thm_CatalyticNC2_algorithm_trace_correct
import Theorems.hex_44.hex_66.Thm_CatalyticNC2_cat_eq_of_memOf_eq
import Theorems.hex_f2.hex_e9.Thm_CatalyticNC2_layout_size_le
import Theorems.hex_3c.hex_27.Thm_CatalyticNC2_memOf_livesOn
import Theorems.hex_f7.hex_12.Thm_CatalyticNC2_slabTrace_getElem
import Theorems.hex_53.hex_7a.Thm_CatalyticNC2_l1_header
import Theorems.hex_41.hex_d7.Thm_CatalyticNC2_l1_prim_base
import Theorems.hex_97.hex_e4.Thm_CatalyticNC2_l1_prim_add

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolCore

/-! ### Generic tools for register programs -/

section tools

variable {x : List Bool} {w : ℕ}

theorem rg_eq_iff (i j : ℕ) : rg i = rg j ↔ i % 512 = j % 512 := by
  simp [rg, Fin.ext_iff]

theorem rg_val' (k : ℕ) : (rg k).val = k % 512 := rfl

/-- Loop-free programs. -/
def SL : Prog NR → Prop
  | .skip => True
  | .op _ => True
  | .seq p q => SL p ∧ SL q
  | .ite _ p q => SL p ∧ SL q
  | .loop _ _ => False

/-- The final state of a loop-free program. -/
def ev (x : List Bool) (w : ℕ) : Prog NR → St NR → St NR
  | .skip, s => s
  | .op o, s => o.sem x w s
  | .seq p q, s => ev x w q (ev x w p s)
  | .ite c p q, s => if c.eval x s = true then ev x w p s else ev x w q s
  | .loop _ _, s => s

/-- A bound for the running time of a loop-free program. -/
def sz : Prog NR → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq p q => sz p + sz q
  | .ite _ p q => sz p + sz q + 1
  | .loop _ _ => 0

theorem SL.exec : ∀ (P : Prog NR) (s : St NR), SL P →
    ∃ t, t ≤ sz P ∧ Exec x w P s (ev x w P s) t := by
  intro P
  induction P with
  | skip => intro s _; exact ⟨0, le_rfl, .skip s⟩
  | op o => intro s _; exact ⟨1, le_rfl, .op o s⟩
  | seq p q ihp ihq =>
    intro s h
    obtain ⟨t₁, h₁, e₁⟩ := ihp s h.1
    obtain ⟨t₂, h₂, e₂⟩ := ihq (ev x w p s) h.2
    exact ⟨t₁ + t₂, by simp only [sz]; omega, .seq e₁ e₂⟩
  | ite c p q ihp ihq =>
    intro s h
    by_cases hc : c.eval x s = true
    · obtain ⟨t₁, h₁, e₁⟩ := ihp s h.1
      refine ⟨t₁ + 1, by simp only [sz]; omega, ?_⟩
      have : ev x w (.ite c p q) s = ev x w p s := by simp [ev, hc]
      rw [this]; exact .iteT hc e₁
    · obtain ⟨t₂, h₂, e₂⟩ := ihq s h.2
      refine ⟨t₂ + 1, by simp only [sz]; omega, ?_⟩
      have : ev x w (.ite c p q) s = ev x w q s := by simp [ev, hc]
      rw [this]; exact .iteF (by simpa using hc) e₂
  | loop c p _ => intro s h; exact h.elim

theorem SL.term {P : Prog NR} (h : SL P) (s : St NR) {Q : St NR → Prop} {B : ℕ}
    (hQ : Q (ev x w P s)) (hB : sz P ≤ B) : Terminates x w P s Q B := by
  obtain ⟨t, ht, e⟩ := SL.exec (x := x) (w := w) P s h
  exact ⟨_, t, e, hQ, ht.trans hB⟩

theorem ev_regOK {P : Prog NR} (h : SL P) (s : St NR) (hs : RegOK w s) :
    RegOK w (ev x w P s) := by
  obtain ⟨t, _, e⟩ := SL.exec (x := x) (w := w) P s h
  exact e.regOK hs

/-- Register operations that write only into registers satisfying `S`. -/
def RegOp (S : Reg → Prop) : Op NR → Prop
  | .inc r => S r
  | .dec r => S r
  | .clr r => S r
  | .mov r _ => S r
  | .add r _ => S r
  | .sub r _ => S r
  | .shl r => S r
  | .shr r => S r
  | _ => False

/-- Programs made of register operations writing only into `S`. -/
def Pure (S : Reg → Prop) : Prog NR → Prop
  | .skip => True
  | .op o => RegOp S o
  | .seq p q => Pure S p ∧ Pure S q
  | .ite _ p q => Pure S p ∧ Pure S q
  | .loop _ p => Pure S p

/-- Only registers in `S` change; tapes, heads and output are untouched. -/
def PFrame (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
    s'.ih = s.ih ∧ s'.ch = s.ch

theorem PFrame.refl (S : Reg → Prop) (s : St NR) : PFrame S s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem PFrame.trans {S : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : PFrame S s₁ s₂)
    (h₂ : PFrame S s₂ s₃) : PFrame S s₁ s₃ :=
  ⟨fun q hq => (h₂.1 q hq).trans (h₁.1 q hq), h₂.2.1.trans h₁.2.1,
    h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem PFrame.op {S : Reg → Prop} (o : Op NR) (ho : RegOp S o) (s : St NR) :
    PFrame S s (o.sem x w s) := by
  cases o <;> simp only [RegOp] at ho
  all_goals first
    | exact ho.elim
    | exact ⟨fun q hq => setReg_reg_ne _ _ (fun e => hq (e ▸ ho)), rfl, rfl, rfl, rfl⟩

theorem exec_pframe {S : Reg → Prop} {P : Prog NR} {s s' : St NR} {t : ℕ}
    (he : Exec x w P s s' t) (hP : Pure S P) : PFrame S s s' := by
  induction he with
  | skip => exact PFrame.refl _ _
  | op o s => exact PFrame.op o hP s
  | seq _ _ ih₁ ih₂ => exact (ih₁ hP.1).trans (ih₂ hP.2)
  | iteT _ _ ih => exact ih hP.1
  | iteF _ _ ih => exact ih hP.2
  | loopF _ => exact PFrame.refl _ _
  | loopT _ _ _ ih₁ ih₂ => exact (ih₁ hP).trans (ih₂ hP)

theorem ev_pframe {S : Reg → Prop} {P : Prog NR} (h : SL P) (hP : Pure S P) (s : St NR) :
    PFrame S s (ev x w P s) := by
  obtain ⟨t, _, e⟩ := SL.exec (x := x) (w := w) P s h
  exact exec_pframe e hP

theorem term_pure {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hP : Pure S P) (h : Terminates x w P s Q B) :
    Terminates x w P s (fun s' => Q s' ∧ PFrame S s s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, exec_pframe he hP⟩, ht⟩

theorem term_pg {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hP : Pure S P) (h : Terminates x w P s Q B) (hs : RegOK w s) :
    Terminates x w P s (fun s' => Q s' ∧ PFrame S s s' ∧ RegOK w s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, exec_pframe he hP, he.regOK hs⟩, ht⟩

theorem exec_ch_le {P : Prog NR} {s s' : St NR} {t : ℕ} (he : Exec x w P s s' t) :
    s'.ch ≤ s.ch + t := by
  induction he with
  | skip => exact Nat.le_add_right _ _
  | op o s =>
    cases o <;> simp only [Op.sem, setReg] <;> (try split_ifs) <;> omega
  | seq _ _ ih₁ ih₂ => omega
  | iteT _ _ ih => omega
  | iteF _ _ ih => omega
  | loopF _ => omega
  | loopT _ _ _ ih₁ ih₂ => omega

/-- Facts that hold for every execution. -/
theorem term_gen {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) :
    Terminates x w P s (fun s' => Q s' ∧ (RegOK w s → RegOK w s') ∧ s'.ch ≤ s.ch + B ∧
      s'.cat.length = s.cat.length) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, he.regOK, (exec_ch_le he).trans (by omega), he.catLen⟩, ht⟩

theorem home_term (s : St NR) {Q : St NR → Prop} {B : ℕ} (h : Q { s with ch := 0 })
    (hB : 2 * s.ch + 1 ≤ B) : Terminates x w catHome s Q B :=
  ⟨_, _, exec_catHome s.ch s rfl, h, hB⟩

end tools

/-! ### The schedule in closed form -/

/-- Entry `q` of the full schedule for top level `b + 1`. -/
def lev (b q : ℕ) : ℕ :=
  if q < b + 1 then b + 1 - q
  else if q < 2 * b + 1 then q - b + 1
  else if q - (2 * b + 1) < b then b - (q - (2 * b + 1))
  else q - (2 * b + 1) - b + 2

theorem lev_bounds (b q : ℕ) (hb : 1 ≤ b) (hq : q < 4 * b) : 1 ≤ lev b q ∧ lev b q ≤ b + 1 := by
  unfold lev
  split_ifs <;> omega

theorem sched_getD (b q : ℕ) (hb : 1 ≤ b) (hq : q < 4 * b) :
    (fullSchedule (b + 1)).getD q 0 = lev b q := by
  unfold fullSchedule passLevels lev
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  by_cases h1 : q < b + 1
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simpa using h1)]
    simp [h1]
  · by_cases h2 : q < 2 * b + 1
    · rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      have : q - (b + 1) < b := by omega
      simp [h1, h2, this]; omega
    · rw [List.getElem?_append_right (by simp; omega)]
      have e : q - (List.map (fun i => b + 1 - i) (List.range (b + 1)) ++
          List.map (fun i => i + 2) (List.range b)).length = q - (2 * b + 1) := by
        simp only [List.length_append, List.length_map, List.length_range]; omega
      rw [e]
      by_cases h3 : q - (2 * b + 1) < b
      · rw [List.getElem?_append_left (by simpa using h3)]
        simp [h1, h2, h3]
      · rw [List.getElem?_append_right (by simp; omega)]
        have : q - (2 * b + 1) - b < b - 1 := by omega
        simp [h1, h2, h3, this]

/-! ### Lengths of the traces -/

/-- Length of the trace of slab `ℓ` for slab depth `b`. -/
def tl (b ℓ : ℕ) : ℕ := (slabTrace (b + 1) ℓ).length

theorem tl_zero (b : ℕ) : tl b 0 = 1 := rfl

theorem tl_pos_succ (b : ℕ) (hb : 1 ≤ b) (ℓ : ℕ) :
    0 < tl b ℓ ∧ tl b (ℓ + 1) = 4 * b * (tl b ℓ + 2) := by
  induction ℓ with
  | zero =>
    refine ⟨by rw [tl_zero]; omega, ?_⟩
    have h := (slabTrace_getElem (b + 1) (by omega) 0 0 (by simp [slabTrace])).2
    unfold tl; rw [h]; congr 1
  | succ ℓ ih =>
    have hpos : 0 < tl b (ℓ + 1) := by
      rw [ih.2]; exact Nat.mul_pos (by omega) (by omega)
    refine ⟨hpos, ?_⟩
    have h := (slabTrace_getElem (b + 1) (by omega) (ℓ + 1) 0 hpos).2
    unfold tl; rw [h]; congr 1

theorem tl_succ (b : ℕ) (hb : 1 ≤ b) (ℓ : ℕ) : tl b (ℓ + 1) = 4 * b * (tl b ℓ + 2) :=
  (tl_pos_succ b hb ℓ).2

theorem tl_pos (b : ℕ) (hb : 1 ≤ b) (ℓ : ℕ) : 0 < tl b ℓ := (tl_pos_succ b hb ℓ).1

theorem tl_mono (b : ℕ) (hb : 1 ≤ b) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : tl b ℓ ≤ tl b ℓ' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [tl_succ b hb]
    calc tl b _ ≤ 1 * (tl b _ + 2) := by omega
      _ ≤ 4 * b * (tl b _ + 2) := Nat.mul_le_mul_right _ (by omega)

theorem tl_le_pow (b : ℕ) (hb : 1 ≤ b) (ℓ : ℕ) : tl b ℓ + 2 ≤ 3 * (4 * b + 1) ^ ℓ := by
  induction ℓ with
  | zero => rw [tl_zero]; simp
  | succ ℓ ih =>
    rw [tl_succ b hb, pow_succ]
    have h2 : 2 ≤ tl b ℓ + 2 := by omega
    calc 4 * b * (tl b ℓ + 2) + 2 ≤ 4 * b * (tl b ℓ + 2) + (tl b ℓ + 2) := by omega
      _ = (tl b ℓ + 2) * (4 * b + 1) := by ring
      _ ≤ 3 * (4 * b + 1) ^ ℓ * (4 * b + 1) := Nat.mul_le_mul_right _ ih
      _ = 3 * ((4 * b + 1) ^ ℓ * (4 * b + 1)) := by ring

/-- One step of the position decoding. -/
theorem nthPrim_step (b ℓ r : ℕ) (hb : 1 ≤ b) (hr : r < tl b (ℓ + 1)) :
    tl b (ℓ + 1) / (4 * b) = tl b ℓ + 2 ∧ r / (tl b ℓ + 2) < 4 * b ∧
    (r % (tl b ℓ + 2) = 0 → nthPrim (b + 1) (ℓ + 1) r =
      .pre (ℓ + 1) ((fullSchedule (b + 1)).getD (r / (tl b ℓ + 2)) 0)) ∧
    (r % (tl b ℓ + 2) ≠ 0 → ¬ r % (tl b ℓ + 2) < tl b ℓ + 2 - 1 → nthPrim (b + 1) (ℓ + 1) r =
      .post (ℓ + 1) ((fullSchedule (b + 1)).getD (r / (tl b ℓ + 2)) 0)) ∧
    (r % (tl b ℓ + 2) ≠ 0 → r % (tl b ℓ + 2) < tl b ℓ + 2 - 1 →
      nthPrim (b + 1) (ℓ + 1) r = nthPrim (b + 1) ℓ (r % (tl b ℓ + 2) - 1) ∧
      r % (tl b ℓ + 2) - 1 < tl b ℓ) := by
  have hs := tl_succ b hb ℓ
  have hlt : r % (tl b ℓ + 2) < tl b ℓ + 2 := Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact Nat.mul_div_cancel_left _ (by omega)
  · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hs] at hr; exact hr
  · intro h0
    simp only [nthPrim]
    change (if r % (tl b ℓ + 2) = 0 then _ else _) = _
    rw [if_pos h0]; rfl
  · intro h0 h1
    simp only [nthPrim]
    change (if r % (tl b ℓ + 2) = 0 then _
      else if r % (tl b ℓ + 2) = tl b ℓ + 1 then _ else _) = _
    rw [if_neg h0, if_pos (by omega)]; rfl
  · intro h0 h1
    refine ⟨?_, by omega⟩
    simp only [nthPrim]
    change (if r % (tl b ℓ + 2) = 0 then _
      else if r % (tl b ℓ + 2) = tl b ℓ + 1 then _ else _) = _
    rw [if_neg h0, if_neg (by omega)]; rfl

/-! ### Memory lemmas -/

section mem

variable {U : Type*} [AddCommGroup U]

theorem applyPrim_congr (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U) (p : SlabPrim)
    (m₁ m₂ : SlabMem U) (hbuf : m₁.buf = m₂.buf) (hbank : m₁.bank = m₂.bank) :
    (applyPrim d A h0 p m₁).buf = (applyPrim d A h0 p m₂).buf ∧
    (applyPrim d A h0 p m₁).bank = (applyPrim d A h0 p m₂).bank := by
  cases m₁; cases m₂
  simp only at hbuf hbank
  subst hbuf hbank
  cases p <;> simp only [applyPrim, SlabMem.addBank, SlabMem.readBank] <;>
    (try split_ifs) <;> simp

omit [AddCommGroup U] in
theorem foldl_take_succ (f : SlabMem U → SlabPrim → SlabMem U) (m : SlabMem U)
    (l : List SlabPrim) (i : ℕ) (p : SlabPrim) (hp : l[i]? = some p) :
    (l.take (i + 1)).foldl f m = f ((l.take i).foldl f m) p := by
  rw [List.take_add_one, hp]; simp [List.foldl_append]

end mem

theorem mem_read (G b L o : ℕ) (ho : o < G) (cat : List Bool) :
    ((memOf (Layout.mk G b L) cat).buf (L + 1)).1 ⟨o, ho⟩ =
      if cat.getD (L * G + o) false then 1 else 0 := by
  simp [memOf, Layout.bufAddr]

theorem zmod2_bit (c0 c1 v : Bool)
    (h : (if c1 then (1 : ZMod 2) else 0) = (if c0 then 1 else 0) + (if v then 1 else 0)) :
    v = decide ((if c0 then 1 else 0 : ℕ) ≠ (if c1 then 1 else 0)) := by
  revert h; cases c0 <;> cases c1 <;> cases v <;> decide

theorem cell_add_self (G b : ℕ) (v : Fin G → ZMod 2) :
    ((v, 0) : Cell G b) + (v, 0) = 0 := by
  ext g
  · simp [CharTwo.add_self_eq_zero]
  · simp

theorem update_twice {α : Type*} [AddCommGroup α] (f : ℕ → α) (a : ℕ) (u : α) (hu : u + u = 0) :
    Function.update (Function.update f a (f a + u)) a
      ((Function.update f a (f a + u)) a + u) = f := by
  funext k
  by_cases hk : k = a
  · subst hk; simp [add_assoc, hu]
  · simp [hk]

end CatalyticNC2.SolCore

namespace CatalyticNC2.SolCore

/-! ### Registers -/

abbrev rB : Reg := rg 1
abbrev rL : Reg := rg 2
abbrev r4 : Reg := rg 4
abbrev r5 : Reg := rg 5
abbrev r6 : Reg := rg 6
abbrev rG : Reg := rg 7
abbrev rO : Reg := rg 8
abbrev r4B : Reg := rg 9
abbrev rT : Reg := rg 10
abbrev rAd : Reg := rg 11
abbrev rBef : Reg := rg 12
abbrev rAft : Reg := rg 13
abbrev rI : Reg := rg 14
abbrev rR : Reg := rg 15
abbrev rTl : Reg := rg 16
abbrev rEl : Reg := rg 17
abbrev rBlk : Reg := rg 18
abbrev rQ : Reg := rg 19
abbrev rM : Reg := rg 20
abbrev rF : Reg := rg 21
abbrev rX : Reg := rg 22
abbrev rY : Reg := rg 23
abbrev rZ : Reg := rg 24

/-- The registers written by the position decoder. -/
def DS (q : Reg) : Prop := q.val = 4 ∨ q.val = 5 ∨ q.val = 6 ∨ (15 ≤ q.val ∧ q.val < 40)

section progs

variable {x : List Bool} {w : ℕ}

/-- `q := a / d` and `m := a % d`. -/
def divP (a d q m : Reg) : Prog NR :=
  .seq (.op (.mov m a)) (.seq (.op (.clr q))
    (.loop (.neg (.lt m d)) (.seq (.op (.sub m d)) (.op (.inc q)))))

theorem divP_spec (a d q m : Reg) (h1 : m ≠ q) (h2 : d ≠ q) (h3 : d ≠ m) (s : St NR)
    (hd : 0 < s.reg d) (hv : s.reg a < 2 ^ w) :
    Terminates x w (divP a d q m) s
      (fun s' => s'.reg q = s.reg a / s.reg d ∧ s'.reg m = s.reg a % s.reg d)
      (3 * (s.reg a / s.reg d) + 5) := by
  generalize hA : s.reg a = A at hv ⊢
  generalize hD : s.reg d = D at hd ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.lt m d))
    (p := .seq (.op (.sub m d)) (.op (.inc q)))
    (fun s' => s'.reg m + s'.reg q * D = A ∧ s'.reg d = D)
    (fun s' => s'.reg m / D) 2
    (by
      rintro s' ⟨hinv, hdd⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hdd] at hc
      have hq : s'.reg q + 1 ≤ (s'.reg q + 1) * D := Nat.le_mul_of_pos_right _ hd
      have hq2 : (s'.reg q + 1) * D = s'.reg q * D + D := by ring
      have hmod : (s'.reg q + 1) % 2 ^ w = s'.reg q + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hdd, hmod]
        omega
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hdd]
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hdd]
        have h := Nat.add_div_right (s'.reg m - D) hd
        rw [Nat.sub_add_cancel hc] at h
        omega)
  obtain ⟨s', t, he, ⟨⟨hinv, hdd⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr q) (Op.sem x w (.mov m a) s))
    ⟨by simp [Op.sem, setReg, Function.update_apply, h1, hA],
     by simp [Op.sem, setReg, Function.update_apply, h2, h3, hD]⟩
  simp only [Cond.eval, Bool.not_eq_false', decide_eq_true_eq, hdd] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) he), ⟨?_, ?_⟩, ?_⟩
  · show s'.reg q = A / D
    rw [← hinv, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hc]; simp
  · show s'.reg m = A % D
    rw [← hinv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · have h0 : (Op.sem x w (.clr q) (Op.sem x w (.mov m a) s)).reg m = A := by
      simp [Op.sem, setReg, Function.update_apply, h1, hA]
    rw [h0] at ht
    omega

/-- `dst := a * b`, clobbering `cnt`. -/
def mulP (a b dst cnt : Reg) : Prog NR :=
  .seq (.op (.mov cnt a)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero cnt)) (.seq (.op (.add dst b)) (.op (.dec cnt)))))

theorem mulP_spec (a b dst cnt : Reg) (h1 : dst ≠ cnt) (h2 : b ≠ dst) (h3 : b ≠ cnt)
    (s : St NR) (hv : s.reg a * s.reg b < 2 ^ w) :
    Terminates x w (mulP a b dst cnt) s (fun s' => s'.reg dst = s.reg a * s.reg b)
      (3 * s.reg a + 5) := by
  generalize hA : s.reg a = A at hv ⊢
  generalize hB : s.reg b = B at hv ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero cnt))
    (p := .seq (.op (.add dst b)) (.op (.dec cnt)))
    (fun s' => s'.reg cnt ≤ A ∧ s'.reg dst = (A - s'.reg cnt) * B ∧ s'.reg b = B)
    (fun s' => s'.reg cnt) 2
    (by
      rintro s' ⟨hc1, hd, hb⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hstep : (A - s'.reg cnt) * B + B = (A - (s'.reg cnt - 1)) * B := by
        have : A - (s'.reg cnt - 1) = (A - s'.reg cnt) + 1 := by omega
        rw [this]; ring
      have hle : (A - (s'.reg cnt - 1)) * B ≤ A * B := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hmod : ((A - s'.reg cnt) * B + B) % 2 ^ w = (A - (s'.reg cnt - 1)) * B := by
        rw [hstep]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hle hv)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, h2, hd, hb, hmod]
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hb]
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega)
  obtain ⟨s', t, he, ⟨⟨hc1, hd, hb⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s))
    ⟨by simp [Op.sem, setReg, Function.update_apply, h1.symm, hA],
     by simp [Op.sem, setReg, Function.update_apply, h1.symm, hA],
     by simp [Op.sem, setReg, Function.update_apply, h2, h3, hB]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) he), ?_, ?_⟩
  · show s'.reg dst = A * B
    rw [hd, hc]; simp
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s)).reg cnt = A := by
      simp [Op.sem, setReg, Function.update_apply, h1.symm, hA]
    rw [h0] at ht
    omega

/-- `r5 := lev b q` for `b` in `rB` and `q` in `rQ`. -/
def levelP3 : Prog NR :=
  .seq (.op (.mov rY rQ)) (.seq (.op (.sub rY rX))
    (.ite (.lt rY rB)
      (.seq (.op (.mov r5 rB)) (.op (.sub r5 rY)))
      (.seq (.op (.mov r5 rY)) (.seq (.op (.sub r5 rB)) (.seq (.op (.inc r5)) (.op (.inc r5)))))))

def levelP2 : Prog NR :=
  .seq (.op (.add rX rB))
    (.ite (.lt rQ rX)
      (.seq (.op (.mov r5 rQ)) (.seq (.op (.sub r5 rB)) (.op (.inc r5))))
      levelP3)

def levelP : Prog NR :=
  .seq (.op (.mov rX rB)) (.seq (.op (.inc rX))
    (.ite (.lt rQ rX)
      (.seq (.op (.mov r5 rX)) (.op (.sub r5 rQ)))
      levelP2))

theorem levelP_SL : SL levelP := by simp [SL, levelP, levelP2, levelP3]

theorem levelP_pure : Pure DS levelP := by simp [Pure, RegOp, levelP, levelP2, levelP3, DS, rg_val']

theorem levelP_sz : sz levelP ≤ 20 := by simp [sz, levelP, levelP2, levelP3]

theorem levelP_reg (s : St NR) (hw : s.reg rQ + 2 * s.reg rB + 4 < 2 ^ w) :
    (ev x w levelP s).reg r5 = lev (s.reg rB) (s.reg rQ) := by
  simp (disch := omega) [levelP, levelP2, levelP3, ev, Cond.eval, Op.sem, setReg,
    Function.update_apply, rg_eq_iff, Nat.mod_eq_of_lt, apply_ite St.reg, ite_apply]
  unfold lev
  split_ifs <;> omega

/-! ### The position decoder -/

def preBr : Prog NR :=
  .seq (.op (.mov r4 rEl)) (.seq (.op (.clr r6)) (.seq (.op (.clr rF)) (.seq (.op (.inc rF))
    (.op (.clr rEl)))))

def postBr : Prog NR :=
  .seq (.op (.mov r4 rEl)) (.seq (.op (.clr r6)) (.seq (.op (.inc r6)) (.seq (.op (.clr rF))
    (.seq (.op (.inc rF)) (.op (.clr rEl))))))

def recBr : Prog NR :=
  .seq (.op (.mov rR rM)) (.seq (.op (.dec rR)) (.seq (.op (.mov rTl rBlk))
    (.seq (.op (.dec rTl)) (.seq (.op (.dec rTl)) (.op (.dec rEl))))))

def decTail : Prog NR :=
  .ite (.zero rM) preBr
    (.seq (.op (.mov rX rBlk)) (.seq (.op (.dec rX)) (.ite (.lt rM rX) recBr postBr)))

theorem decTail_SL : SL decTail := by simp [SL, decTail, preBr, postBr, recBr]

theorem decTail_pure : Pure DS decTail := by
  simp [Pure, RegOp, decTail, preBr, postBr, recBr, DS, rg_val']

theorem decTail_sz : sz decTail ≤ 21 := by simp [sz, decTail, preBr, postBr, recBr]

theorem decTail_pre (s : St NR) (h1 : 1 < 2 ^ w) (hm : s.reg rM = 0) :
    (ev x w decTail s).reg rF = 1 ∧ (ev x w decTail s).reg rEl = 0 ∧
    (ev x w decTail s).reg r4 = s.reg rEl ∧ (ev x w decTail s).reg r6 = 0 ∧
    (ev x w decTail s).reg rQ = s.reg rQ := by
  simp [decTail, preBr, ev, Cond.eval, Op.sem, setReg, Function.update_apply, rg_eq_iff, hm,
    Nat.mod_eq_of_lt h1]

theorem decTail_post (s : St NR) (h1 : 1 < 2 ^ w) (hm : s.reg rM ≠ 0)
    (hm2 : ¬ s.reg rM < s.reg rBlk - 1) :
    (ev x w decTail s).reg rF = 1 ∧ (ev x w decTail s).reg rEl = 0 ∧
    (ev x w decTail s).reg r4 = s.reg rEl ∧ (ev x w decTail s).reg r6 = 1 ∧
    (ev x w decTail s).reg rQ = s.reg rQ := by
  simp [decTail, postBr, ev, Cond.eval, Op.sem, setReg, Function.update_apply, rg_eq_iff, hm,
    hm2, Nat.mod_eq_of_lt h1]

theorem decTail_rec (s : St NR) (hm : s.reg rM ≠ 0) (hm2 : s.reg rM < s.reg rBlk - 1) :
    (ev x w decTail s).reg rF = s.reg rF ∧ (ev x w decTail s).reg rEl = s.reg rEl - 1 ∧
    (ev x w decTail s).reg rR = s.reg rM - 1 ∧ (ev x w decTail s).reg rTl = s.reg rBlk - 2 := by
  simp [decTail, recBr, ev, Cond.eval, Op.sem, setReg, Function.update_apply, rg_eq_iff, hm,
    hm2]
  omega

end progs

end CatalyticNC2.SolCore

namespace CatalyticNC2.SolCore

section decode

variable {x : List Bool} {w : ℕ}

def decBody : Prog NR := .seq (divP rTl r4B rBlk rM) (.seq (divP rR rBlk rQ rM) decTail)

def decInit : Prog NR :=
  .seq (.op (.mov rR rI)) (.seq (.op (.mov rTl rT)) (.seq (.op (.mov rEl rL)) (.op (.clr rF))))

def decP : Prog NR := .seq decInit (.loop (.neg (.zero rEl)) decBody)

theorem decP_pure : Pure DS decP := by
  simp [Pure, RegOp, decP, decInit, decBody, divP, decTail, preBr, postBr, recBr, DS, rg_val']

/-- The decoder found a `pre` or `post` operation. -/
def Found (b L i : ℕ) (s : St NR) : Prop :=
  s.reg rF = 1 ∧ ∃ (sl : ℕ) (post : Bool), 1 ≤ sl ∧ sl ≤ L ∧ s.reg rQ < 4 * b ∧ s.reg r4 = sl ∧
    s.reg r6 = (if post then 1 else 0) ∧
    nthPrim (b + 1) L i =
      (if post then SlabPrim.post sl ((fullSchedule (b + 1)).getD (s.reg rQ) 0)
        else SlabPrim.pre sl ((fullSchedule (b + 1)).getD (s.reg rQ) 0))

def DecOut (b L i : ℕ) (s : St NR) : Prop :=
  (s.reg rF = 0 ∧ nthPrim (b + 1) L i = .base) ∨ Found b L i s

def DecInv (w b L i : ℕ) (s : St NR) : Prop :=
  RegOK w s ∧ s.reg r4B = 4 * b ∧
  ((s.reg rF = 0 ∧ s.reg rEl ≤ L ∧ s.reg rTl = tl b (s.reg rEl) ∧ s.reg rR < tl b (s.reg rEl) ∧
      nthPrim (b + 1) (s.reg rEl) (s.reg rR) = nthPrim (b + 1) L i) ∨
    (s.reg rEl = 0 ∧ Found b L i s))

theorem decBody_spec (b L i : ℕ) (hb : 1 ≤ b) (h1 : 1 < 2 ^ w) (s : St NR)
    (hI : DecInv w b L i s) (hc : s.reg rEl ≠ 0) :
    Terminates x w decBody s (fun s' => DecInv w b L i s' ∧ s'.reg rEl < s.reg rEl)
      (3 * tl b L + 12 * b + 31) := by
  obtain ⟨hok, h4b, hdis⟩ := hI
  rcases hdis with ⟨hF, hle, hTl, hR, hnth⟩ | ⟨h0, _⟩
  swap
  · exact absurd h0 hc
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, s.reg rEl = ℓ + 1 := ⟨s.reg rEl - 1, by omega⟩
  rw [hℓ] at hle hTl hR hnth
  obtain ⟨e1, e2, e3, e4, e5⟩ := nthPrim_step b ℓ (s.reg rR) hb hR
  have hmono : tl b (ℓ + 1) ≤ tl b L := tl_mono b hb hle
  have ht2 : tl b ℓ + 2 ≤ tl b L := by
    have h := tl_succ b hb ℓ
    calc tl b ℓ + 2 ≤ 4 * b * (tl b ℓ + 2) := Nat.le_mul_of_pos_left _ (by omega)
      _ = tl b (ℓ + 1) := h.symm
      _ ≤ _ := hmono
  have d1 := term_pg (S := fun q => q = rBlk ∨ q = rM) (by simp [Pure, RegOp, divP])
    (divP_spec (x := x) (w := w) rTl r4B rBlk rM (by decide) (by decide) (by decide) s
      (by rw [h4b]; omega) (hok _)) hok
  refine (Terminates.seq d1 (B₂ := (3 * (4 * b) + 5) + 21) (fun s1 hs1 => ?_)).mono
    (fun _ h => h) (by rw [hTl, h4b, e1]; omega)
  obtain ⟨⟨hq1, -⟩, hf1, ok1⟩ := hs1
  have b1 : s1.reg rBlk = tl b ℓ + 2 := by rw [hq1, hTl, h4b, e1]
  have r1 : s1.reg rR = s.reg rR := hf1.1 _ (by decide)
  have d2 := term_pg (S := fun q => q = rQ ∨ q = rM) (by simp [Pure, RegOp, divP])
    (divP_spec (x := x) (w := w) rR rBlk rQ rM (by decide) (by decide) (by decide) s1
      (by rw [b1]; omega) (ok1 _)) ok1
  refine Terminates.seq (d2.mono (fun _ h => h) (by rw [r1, b1]; omega)) (fun s2 hs2 => ?_)
  obtain ⟨⟨hq2, hm2⟩, hf2, ok2⟩ := hs2
  rw [r1, b1] at hq2 hm2
  have b2 : s2.reg rBlk = tl b ℓ + 2 := by rw [hf2.1 _ (by decide), b1]
  have l2 : s2.reg rEl = ℓ + 1 := by rw [hf2.1 _ (by decide), hf1.1 _ (by decide), hℓ]
  have f2 : s2.reg rF = 0 := by rw [hf2.1 _ (by decide), hf1.1 _ (by decide), hF]
  have g2 : s2.reg r4B = 4 * b := by rw [hf2.1 _ (by decide), hf1.1 _ (by decide), h4b]
  refine SL.term decTail_SL s2 ?_ decTail_sz
  have ok3 : RegOK w (ev x w decTail s2) := ev_regOK decTail_SL s2 ok2
  have f3 : PFrame DS s2 (ev x w decTail s2) := ev_pframe decTail_SL decTail_pure s2
  have g3 : (ev x w decTail s2).reg r4B = 4 * b := by
    rw [f3.1 _ (by simp [DS, rg_val']), g2]
  by_cases hm0 : s2.reg rM = 0
  · obtain ⟨p1, p2, p3, p4, p5⟩ := decTail_pre (x := x) s2 h1 hm0
    refine ⟨⟨ok3, g3, Or.inr ⟨p2, p1, ℓ + 1, false, by omega, hle, ?_, ?_, ?_, ?_⟩⟩,
      by rw [p2]; omega⟩
    · rw [p5, hq2]; exact e2
    · rw [p3, l2]
    · rw [p4]; rfl
    · rw [p5, hq2, ← hnth]; exact e3 (by rw [← hm2]; exact hm0)
  · by_cases hm1 : s2.reg rM < s2.reg rBlk - 1
    · obtain ⟨p1, p2, p3, p4⟩ := decTail_rec (x := x) (w := w) s2 hm0 hm1
      rw [hm2] at hm0
      rw [hm2, b2] at hm1
      obtain ⟨e5a, e5b⟩ := e5 hm0 hm1
      refine ⟨⟨ok3, g3, Or.inl ⟨by rw [p1, f2], ?_, ?_, ?_, ?_⟩⟩, by rw [p2, l2]; omega⟩
      · rw [p2, l2]; omega
      · rw [p4, p2, l2, b2]; rfl
      · rw [p3, p2, l2, hm2]; exact e5b
      · rw [p3, p2, l2, hm2, ← hnth]; exact e5a.symm
    · obtain ⟨p1, p2, p3, p4, p5⟩ := decTail_post (x := x) s2 h1 hm0 hm1
      rw [hm2] at hm0
      rw [hm2, b2] at hm1
      refine ⟨⟨ok3, g3, Or.inr ⟨p2, p1, ℓ + 1, true, by omega, hle, ?_, ?_, ?_, ?_⟩⟩,
        by rw [p2]; omega⟩
      · rw [p5, hq2]; exact e2
      · rw [p3, l2]
      · rw [p4]; rfl
      · rw [p5, hq2, ← hnth]; exact e4 hm0 hm1

theorem decP_spec (b L i : ℕ) (hb : 1 ≤ b) (h1 : 1 < 2 ^ w) (s : St NR) (hok : RegOK w s)
    (hL : s.reg rL = L) (h4b : s.reg r4B = 4 * b) (hT : s.reg rT = tl b L)
    (hi : s.reg rI = i) (hlt : i < tl b L) :
    Terminates x w decP s (fun s' => DecOut b L i s' ∧ PFrame DS s s' ∧ RegOK w s')
      (4 + (L + 1) * (3 * tl b L + 12 * b + 32)) := by
  refine term_pg decP_pure ?_ hok
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero rEl)) (p := decBody)
    (DecInv w b L i) (fun s => s.reg rEl) (3 * tl b L + 12 * b + 31)
    (by
      intro s' hI hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact decBody_spec b L i hb h1 s' hI hc)
  have hinit : Terminates x w decInit s (fun s' => DecInv w b L i s' ∧ s'.reg rEl = L) 4 := by
    refine SL.term (by simp [SL, decInit]) s ?_ (by simp [sz, decInit])
    refine ⟨⟨ev_regOK (by simp [SL, decInit]) s hok, ?_, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩ <;>
      simp [decInit, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hL, h4b, hT, hi, hlt]
  refine Terminates.seq hinit (fun s' hs' => (hloop s' hs'.1).mono ?_ ?_)
  · rintro s'' ⟨⟨-, -, hdis⟩, hc⟩
    simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
    rcases hdis with ⟨hF, -, -, -, hnth⟩ | ⟨-, hfound⟩
    · rw [hc] at hnth
      exact Or.inl ⟨hF, hnth.symm⟩
    · exact Or.inr hfound
  · rw [hs'.2]

end decode

end CatalyticNC2.SolCore

namespace CatalyticNC2.SolCore

section run

variable {pre : List Bool} {I : Instance} {b L w : ℕ}

theorem cs_weaken {c : ℕ} {s : St NR} (h : CoreState pre I b L w c s) :
    CoreState pre I b L w 0 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp⟩

theorem cs_strengthen {c : ℕ} {s : St NR} (h : CoreState pre I b L w 0 s)
    (hc : c * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w) :
    CoreState pre I b L w c s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hc⟩

theorem cs_of_eq {c : ℕ} {s s' : St NR} (h : CoreState pre I b L w c s) (ok : RegOK w s')
    (hr : ∀ k < 4, s'.reg (rg k) = s.reg (rg k)) (hih : s'.ih = s.ih)
    (hch : s'.ch ≤ (Layout.mk I.gates.length b L).size)
    (hcat : s'.cat = s.cat) : CoreState pre I b L w c s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨ok, ?_, ?_, ?_, ?_, ?_, hch, ?_, h9⟩
  · rw [hr 0 (by norm_num), h2]
  · rw [hr 1 (by norm_num), h3]
  · rw [hr 2 (by norm_num), h4]
  · rw [hr 3 (by norm_num), h5]
  · rw [hih]; exact h6
  · rw [hcat]; exact h8

theorem cs_pframe {c : ℕ} {s s' : St NR} (h : CoreState pre I b L w c s)
    (hf : PFrame DS s s') (ok : RegOK w s') : CoreState pre I b L w c s' :=
  cs_of_eq h ok (fun k hk => hf.1 _ (by simp only [DS, rg_val']; omega)) hf.2.2.2.1
    (by rw [hf.2.2.2.2]; exact h.2.2.2.2.2.2.1) hf.2.1

variable (I b L) in
/-- The memory on the tape of `s` is the memory on the tape of `s₀` after the
operations `l`. -/
def MemRel (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (l : List SlabPrim) (s₀ s : St NR) : Prop :=
  (memOf (Layout.mk I.gates.length b L) s.cat).buf =
    (l.foldl (fun m p => applyPrim (b + 1) (fun _ => algOp I.gates I.input b ord)
      (roundVec I.gates I.input 0, 0) p m) (memOf (Layout.mk I.gates.length b L) s₀.cat)).buf ∧
  (memOf (Layout.mk I.gates.length b L) s.cat).bank =
    (l.foldl (fun m p => applyPrim (b + 1) (fun _ => algOp I.gates I.input b ord)
      (roundVec I.gates I.input 0, 0) p m) (memOf (Layout.mk I.gates.length b L) s₀.cat)).bank ∧
  (∀ a, ¬ (Layout.mk I.gates.length b L).Used a → s.cat.getD a false = s₀.cat.getD a false) ∧
  s.cat.length = s₀.cat.length ∧ s.out = s₀.out

theorem memRel_step {ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)}
    (full : List SlabPrim) (i : ℕ) (p : SlabPrim) (hp : full[i]? = some p)
    {s₀ s s₁ s' : St NR} (h : MemRel I b L ord (full.take i) s₀ s)
    (hpp : PrimPost I b L ord p s₁ s') (hcat : s₁.cat = s.cat) (hout : s₁.out = s.out) :
    MemRel I b L ord (full.take (i + 1)) s₀ s' := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := hpp
  rw [hcat] at p1 p2 p3 p4
  rw [hout] at p5
  have hc := applyPrim_congr (b + 1) (fun _ => algOp I.gates I.input b ord)
    (roundVec I.gates I.input 0, 0) p _ _ m1 m2
  refine ⟨?_, ?_, fun a ha => (p3 a ha).trans (m3 a ha), p4.trans m4, p5.trans m5⟩
  · rw [foldl_take_succ _ _ _ _ _ hp, p1]; exact hc.1
  · rw [foldl_take_succ _ _ _ _ _ hp, p2]; exact hc.2

theorem memRel_congr {ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)}
    {l : List SlabPrim} {s₀ s s' : St NR} (h : MemRel I b L ord l s₀ s)
    (hc : s'.cat = s.cat) (ho : s'.out = s.out) : MemRel I b L ord l s₀ s' := by
  unfold MemRel at *
  rw [hc, ho]; exact h

/-- One step of the run: decode the position and perform the operation. -/
def stepP (Pb Pa : Prog NR) : Prog NR := .seq decP (.ite (.zero rF) Pb (.seq levelP Pa))

/-- Perform the whole trace of slab `L`. -/
def runP (Pb Pa : Prog NR) : Prog NR :=
  .seq (.op (.clr rI)) (.loop (.lt rI rT) (.seq (stepP Pb Pa) (.op (.inc rI))))

theorem levelP_pure' : Pure (fun q => q = r5 ∨ q = rX ∨ q = rY) levelP := by
  simp [Pure, RegOp, levelP, levelP2, levelP3]

variable (pre I b L w) in
/-- The contract of the base primitive, for fixed parameters. -/
def BaseOK (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (Pb : Prog NR) (cb Pc : ℕ) : Prop :=
  ∀ s : St NR, CoreState pre I b L w cb s →
    Terminates (pre ++ I.encode) w Pb s
      (fun s' => PrimPost I b L ord .base s s' ∧ CoreState pre I b L w cb s') Pc

variable (pre I b L w) in
/-- The contract of the addition primitive, for fixed parameters. -/
def AddOK (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (Pa : Prog NR) (ca Pc : ℕ) : Prop :=
  ∀ (sl j : ℕ) (post : Bool), 1 ≤ sl → sl ≤ L → 1 ≤ j → j ≤ b + 1 →
    ∀ s : St NR, CoreState pre I b L w ca s →
      s.reg (rg 4) = sl → s.reg (rg 5) = j → s.reg (rg 6) = (if post then 1 else 0) →
      Terminates (pre ++ I.encode) w Pa s
        (fun s' => PrimPost I b L ord (if post then .post sl j else .pre sl j) s s' ∧
          CoreState pre I b L w ca s') Pc

theorem stepP_spec {ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)}
    {Pb Pa : Prog NR} {cb ca Pc : ℕ} (hb : 1 ≤ b) (hw6 : 6 * b + 4 < 2 ^ w)
    (hPb : BaseOK pre I b L w ord Pb cb Pc) (hPa : AddOK pre I b L w ord Pa ca Pc)
    (hcb : cb * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hca : ca * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (h4b : s.reg r4B = 4 * b)
    (hT : s.reg rT = tl b L) (i : ℕ) (hi : s.reg rI = i) (hlt : i < tl b L) :
    Terminates (pre ++ I.encode) w (stepP Pb Pa) s
      (fun s' => CoreState pre I b L w 0 s' ∧
        (∀ q : Reg, q.val < 64 → ¬ DS q → s'.reg q = s.reg q) ∧
        ∃ s₁ : St NR, s₁.cat = s.cat ∧ s₁.out = s.out ∧
          PrimPost I b L ord (nthPrim (b + 1) L i) s₁ s')
      ((4 + (L + 1) * (3 * tl b L + 12 * b + 32)) + (20 + Pc + 1)) := by
  have hd := decP_spec (x := pre ++ I.encode) b L i hb (by omega) s hcs.1 hcs.2.2.2.1 h4b hT hi hlt
  refine Terminates.seq hd (fun s1 hs1 => ?_)
  obtain ⟨hout, hf, ok1⟩ := hs1
  have cs1 : CoreState pre I b L w 0 s1 := cs_pframe hcs hf ok1
  refine Terminates.ite (fun hc => ?_) (fun hc => ?_)
  · simp only [Cond.eval, beq_iff_eq] at hc
    rcases hout with ⟨-, hbase⟩ | ⟨hF1, -⟩
    · refine (hPb s1 (cs_strengthen cs1 hcb)).mono (fun s' hs' => ?_) (by omega)
      obtain ⟨hpp, hcs'⟩ := hs'
      refine ⟨cs_weaken hcs', fun q hq hds => ?_, s1, hf.2.1, hf.2.2.1, by rw [hbase]; exact hpp⟩
      rw [hpp.2.2.2.2.2 q hq, hf.1 q hds]
    · omega
  · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at hc
    rcases hout with ⟨hF0, -⟩ | ⟨-, sl, post, hsl1, hsl2, hq, h4, h6, hnth⟩
    · exact absurd hF0 hc
    · have hB1 : s1.reg rB = b := cs1.2.2.1
      have f2 : PFrame (fun q => q = r5 ∨ q = rX ∨ q = rY) s1 (ev (pre ++ I.encode) w levelP s1) :=
        ev_pframe levelP_SL levelP_pure' s1
      have f2' : PFrame DS s1 (ev (pre ++ I.encode) w levelP s1) :=
        ev_pframe levelP_SL levelP_pure s1
      have ok2 : RegOK w (ev (pre ++ I.encode) w levelP s1) := ev_regOK levelP_SL s1 ok1
      have cs2 := cs_pframe cs1 f2' ok2
      have h5 : (ev (pre ++ I.encode) w levelP s1).reg r5 = lev b (s1.reg rQ) := by
        rw [levelP_reg s1 (by rw [hB1]; omega), hB1]
      obtain ⟨hj1, hj2⟩ := lev_bounds b (s1.reg rQ) hb hq
      rw [sched_getD b _ hb hq] at hnth
      refine Terminates.seq (SL.term levelP_SL s1
        (Q := fun s2 => s2 = ev (pre ++ I.encode) w levelP s1) rfl levelP_sz) (fun s2 hs2 => ?_)
      subst hs2
      refine (hPa sl (lev b (s1.reg rQ)) post hsl1 hsl2 hj1 hj2 _ (cs_strengthen cs2 hca)
        (by rw [f2.1 _ (by decide)]; exact h4) h5
        (by rw [f2.1 _ (by decide)]; exact h6)).mono (fun s' hs' => ?_) le_rfl
      obtain ⟨hpp, hcs'⟩ := hs'
      refine ⟨cs_weaken hcs', fun q hq hds => ?_, _, f2.2.1.trans hf.2.1, f2.2.2.1.trans hf.2.2.1,
        by rw [hnth]; exact hpp⟩
      rw [hpp.2.2.2.2.2 q hq, f2'.1 q hds, hf.1 q hds]

theorem cs_setReg {c : ℕ} {s : St NR} (h : CoreState pre I b L w c s) (r : Reg) (v : ℕ)
    (hr : 4 ≤ r.val) (hv : v < 2 ^ w) : CoreState pre I b L w c (setReg s r v) :=
  cs_of_eq h (h.1.setReg hv)
    (fun k hk => setReg_reg_ne _ _ (by
      intro e
      have := congrArg Fin.val e
      rw [rg_val'] at this
      omega)) rfl h.2.2.2.2.2.2.1 rfl

theorem runP_spec {ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)}
    {Pb Pa : Prog NR} {cb ca Pc : ℕ} (hb : 1 ≤ b) (hw6 : 6 * b + 4 < 2 ^ w)
    (hTw : tl b L < 2 ^ w)
    (hPb : BaseOK pre I b L w ord Pb cb Pc) (hPa : AddOK pre I b L w ord Pa ca Pc)
    (hcb : cb * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hca : ca * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (s₀ : St NR) (hcs : CoreState pre I b L w 0 s₀) (h4b : s₀.reg r4B = 4 * b)
    (hT : s₀.reg rT = tl b L) :
    Terminates (pre ++ I.encode) w (runP Pb Pa) s₀
      (fun s' => CoreState pre I b L w 0 s' ∧
        (∀ q : Reg, q.val < 64 → ¬ DS q → q ≠ rI → s'.reg q = s₀.reg q) ∧
        MemRel I b L ord (slabTrace (b + 1) L) s₀ s')
      (1 + (tl b L + 1) *
        ((4 + (L + 1) * (3 * tl b L + 12 * b + 32)) + (20 + Pc + 1) + 1 + 1)) := by
  have hloop := Terminates.loop (x := pre ++ I.encode) (w := w) (c := .lt rI rT)
    (p := .seq (stepP Pb Pa) (.op (.inc rI)))
    (fun s => CoreState pre I b L w 0 s ∧ s.reg rI ≤ tl b L ∧
      (∀ q : Reg, q.val < 64 → ¬ DS q → q ≠ rI → s.reg q = s₀.reg q) ∧
      MemRel I b L ord ((slabTrace (b + 1) L).take (s.reg rI)) s₀ s)
    (fun s => tl b L - s.reg rI)
    ((4 + (L + 1) * (3 * tl b L + 12 * b + 32)) + (20 + Pc + 1) + 1)
    (by
      rintro s ⟨hcs1, hile, hfr, hmem⟩ hc
      have h4b1 : s.reg r4B = 4 * b := by
        rw [hfr _ (by decide) (by simp [DS, rg_val']) (by decide), h4b]
      have hT1 : s.reg rT = tl b L := by
        rw [hfr _ (by decide) (by simp [DS, rg_val']) (by decide), hT]
      simp only [Cond.eval, decide_eq_true_eq, hT1] at hc
      have hst := stepP_spec hb hw6 hPb hPa hcb hca s hcs1 h4b1 hT1 (s.reg rI) rfl hc
      refine Terminates.seq hst (fun s1 hs1 => Terminates.op' ?_)
      obtain ⟨cs1, fr1, s₁, hcat, hout, hpp⟩ := hs1
      have hI1 : s1.reg rI = s.reg rI := fr1 _ (by decide) (by simp [DS, rg_val'])
      have hmod : (s.reg rI + 1) % 2 ^ w = s.reg rI + 1 := Nat.mod_eq_of_lt (by omega)
      have hnew : (Op.sem (pre ++ I.encode) w (.inc rI) s1).reg rI = s.reg rI + 1 := by
        simp [Op.sem, setReg, hI1, hmod]
      have hget := (slabTrace_getElem (b + 1) (by omega) L (s.reg rI) hc).1
      refine ⟨⟨cs_setReg cs1 rI _ (by decide) (Nat.mod_lt _ (by positivity)), ?_, ?_, ?_⟩, ?_⟩
      · rw [hnew]; exact hc
      · intro q hq hds hne
        show (setReg s1 rI _).reg q = _
        rw [setReg_reg_ne _ _ hne, fr1 q hq hds, hfr q hq hds hne]
      · rw [hnew]
        exact memRel_congr (memRel_step _ _ _ hget hmem hpp hcat hout) rfl rfl
      · rw [hnew]; omega)
  refine Terminates.seq (Terminates.op' (o := .clr rI)
    (Q := fun s => (CoreState pre I b L w 0 s ∧ s.reg rI ≤ tl b L ∧
      (∀ q : Reg, q.val < 64 → ¬ DS q → q ≠ rI → s.reg q = s₀.reg q) ∧
      MemRel I b L ord ((slabTrace (b + 1) L).take (s.reg rI)) s₀ s) ∧ s.reg rI = 0) ?_)
    (fun s hs => (hloop s hs.1).mono ?_ ?_)
  · have h0 : (Op.sem (pre ++ I.encode) w (.clr rI) s₀).reg rI = 0 := by simp [Op.sem, setReg]
    refine ⟨⟨cs_setReg hcs rI 0 (by decide) (by positivity), by rw [h0]; omega, ?_, ?_⟩, h0⟩
    · intro q _ _ hne
      exact setReg_reg_ne _ _ hne
    · rw [h0]
      exact ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  · rintro s' ⟨⟨cs', hile, hfr, hmem⟩, hc⟩
    have hT1 : s'.reg rT = tl b L := by
      rw [hfr _ (by decide) (by simp [DS, rg_val']) (by decide), hT]
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hT1] at hc
    have he : s'.reg rI = tl b L := le_antisymm hile hc
    rw [he] at hmem
    have htake : (slabTrace (b + 1) L).take (tl b L) = slabTrace (b + 1) L :=
      List.take_of_length_le le_rfl
    rw [htake] at hmem
    exact ⟨cs', hfr, hmem⟩
  · rw [hs.2]; simp

end run

end CatalyticNC2.SolCore

namespace CatalyticNC2.SolCore

section init

variable {x : List Bool} {w : ℕ}

/-- Registers written by the initialisation. -/
def IS (q : Reg) : Prop := q.val = 9 ∨ q.val = 10 ∨ q.val = 11 ∨ (22 ≤ q.val ∧ q.val < 25)

def init4B : Prog NR := .seq (.op (.mov r4B rB)) (.seq (.op (.shl r4B)) (.op (.shl r4B)))

def initAd : Prog NR := .seq (mulP rL rG rAd rX) (.op (.add rAd rO))

def preT : Prog NR := .seq (.op (.inc rT)) (.op (.inc rT))

def postT : Prog NR := .seq (.op (.mov rT rZ)) (.op (.dec rY))

def bodyT : Prog NR := .seq preT (.seq (mulP r4B rT rZ rX) postT)

def initT : Prog NR :=
  .seq (.seq (.op (.clr rT)) (.seq (.op (.inc rT)) (.op (.mov rY rL))))
    (.loop (.neg (.zero rY)) bodyT)

def initP : Prog NR := .seq init4B (.seq initAd initT)

theorem initP_pure : Pure IS initP := by
  simp [Pure, RegOp, initP, init4B, initAd, initT, bodyT, preT, postT, mulP, IS, rg_val']

theorem bodyT_spec (b L : ℕ) (hb : 1 ≤ b) (hTw : tl b L + 2 < 2 ^ w) (s : St NR)
    (hY : s.reg rY ≤ L) (hT : s.reg rT = tl b (L - s.reg rY)) (h4b : s.reg r4B = 4 * b)
    (hc : s.reg rY ≠ 0) :
    Terminates x w bodyT s
      (fun s' => (s'.reg rY ≤ L ∧ s'.reg rT = tl b (L - s'.reg rY) ∧ s'.reg r4B = 4 * b) ∧
        s'.reg rY < s.reg rY) (12 * b + 9) := by
  have hmono : tl b (L - s.reg rY) ≤ tl b L := tl_mono b hb (by omega)
  have hsucc : tl b (L - (s.reg rY - 1)) = 4 * b * (tl b (L - s.reg rY) + 2) := by
    have : L - (s.reg rY - 1) = (L - s.reg rY) + 1 := by omega
    rw [this, tl_succ b hb]
  have hmono2 : tl b (L - (s.reg rY - 1)) ≤ tl b L := tl_mono b hb (by omega)
  refine (Terminates.seq (SL.term (by simp [SL, preT]) s (Q := fun s1 => s1 = ev x w preT s) rfl
    (by simp [sz, preT] : sz preT ≤ 2)) (fun s1 hs1 => ?_)).mono (fun _ h => h)
    (show 2 + ((3 * (4 * b) + 5) + 2) ≤ 12 * b + 9 by omega)
  subst hs1
  have a1 : (ev x w preT s).reg rT = tl b (L - s.reg rY) + 2 := by
    simp (disch := omega) [preT, ev, Op.sem, setReg, hT, Nat.mod_eq_of_lt]
  have a2 : (ev x w preT s).reg r4B = 4 * b := by
    simp [preT, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, h4b]
  have a3 : (ev x w preT s).reg rY = s.reg rY := by
    simp [preT, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff]
  have hm := term_pure (S := fun q => q = rZ ∨ q = rX) (by simp [Pure, RegOp, mulP])
    (mulP_spec (x := x) (w := w) r4B rT rZ rX (by decide) (by decide) (by decide) (ev x w preT s)
      (by rw [a1, a2, ← hsucc]; omega))
  refine Terminates.seq (hm.mono (fun _ h => h) (by rw [a2])) (fun s2 hs2 => ?_)
  obtain ⟨hz, f2⟩ := hs2
  rw [a1, a2, ← hsucc] at hz
  have c2 : s2.reg r4B = 4 * b := by rw [f2.1 _ (by decide), a2]
  have c3 : s2.reg rY = s.reg rY := by rw [f2.1 _ (by decide), a3]
  refine SL.term (by simp [SL, postT]) s2 ?_ (by simp [sz, postT])
  have d1 : (ev x w postT s2).reg rY = s.reg rY - 1 := by
    simp [postT, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, c3]
  have d2 : (ev x w postT s2).reg rT = tl b (L - (s.reg rY - 1)) := by
    simp [postT, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hz]
  have d3 : (ev x w postT s2).reg r4B = 4 * b := by
    simp [postT, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, c2]
  refine ⟨⟨by rw [d1]; omega, by rw [d2, d1], d3⟩, by rw [d1]; omega⟩

theorem initP_spec (b L G o : ℕ) (hb : 1 ≤ b) (s : St NR) (hok : RegOK w s)
    (hB : s.reg rB = b) (hL : s.reg rL = L) (hG : s.reg rG = G) (hO : s.reg rO = o)
    (h4w : 4 * b < 2 ^ w) (hAw : L * G + o < 2 ^ w) (hTw : tl b L + 2 < 2 ^ w) :
    Terminates x w initP s
      (fun s' => (s'.reg r4B = 4 * b ∧ s'.reg rAd = L * G + o ∧ s'.reg rT = tl b L) ∧
        PFrame IS s s' ∧ RegOK w s')
      (3 + ((3 * L + 5 + 1) + (3 + (L + 1) * (12 * b + 10)))) := by
  refine term_pg initP_pure ?_ hok
  -- 4b
  refine Terminates.seq (SL.term (by simp [SL, init4B]) s (Q := fun s1 => s1 = ev x w init4B s) rfl
    (by simp [sz, init4B] : sz init4B ≤ 3)) (fun s1 hs1 => ?_)
  subst hs1
  have a1 : (ev x w init4B s).reg r4B = 4 * b := by
    simp (disch := omega) [init4B, ev, Op.sem, setReg, hB, Nat.mod_eq_of_lt]
    omega
  have a2 : (ev x w init4B s).reg rL = L := by
    simp [init4B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hL]
  have a3 : (ev x w init4B s).reg rG = G := by
    simp [init4B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hG]
  have a4 : (ev x w init4B s).reg rO = o := by
    simp [init4B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hO]
  -- address
  have hm := term_pure (S := fun q => q = rAd ∨ q = rX) (by simp [Pure, RegOp, mulP])
    (mulP_spec (x := x) (w := w) rL rG rAd rX (by decide) (by decide) (by decide)
      (ev x w init4B s) (by rw [a2, a3]; omega))
  have hAd : Terminates x w initAd (ev x w init4B s)
      (fun s2 => s2.reg rAd = L * G + o ∧ s2.reg r4B = 4 * b ∧ s2.reg rL = L) (3 * L + 5 + 1) := by
    refine Terminates.seq (hm.mono (fun _ h => h) (by rw [a2])) (fun s2 hs2 => Terminates.op' ?_)
    obtain ⟨hz, f2⟩ := hs2
    rw [a2, a3] at hz
    have c1 : s2.reg rO = o := by rw [f2.1 _ (by decide), a4]
    have c2 : s2.reg r4B = 4 * b := by rw [f2.1 _ (by decide), a1]
    have c3 : s2.reg rL = L := by rw [f2.1 _ (by decide), a2]
    refine ⟨?_, ?_, ?_⟩
    · simp [Op.sem, setReg, hz, c1, Nat.mod_eq_of_lt hAw]
    · simp [Op.sem, setReg, Function.update_apply, rg_eq_iff, c2]
    · simp [Op.sem, setReg, Function.update_apply, rg_eq_iff, c3]
  refine Terminates.seq hAd (fun s2 hs2 => ?_)
  obtain ⟨hAd2, h4b2, hL2⟩ := hs2
  -- trace length
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero rY)) (p := bodyT)
    (fun s' => (s'.reg rY ≤ L ∧ s'.reg rT = tl b (L - s'.reg rY) ∧ s'.reg r4B = 4 * b) ∧
      s'.reg rAd = L * G + o)
    (fun s' => s'.reg rY) (12 * b + 9)
    (by
      rintro s' ⟨⟨hY, hT, h4⟩, hA⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hb1 := term_pure (S := fun q => q = rT ∨ q = rZ ∨ q = rX ∨ q = rY)
        (by simp [Pure, RegOp, bodyT, preT, postT, mulP])
        (bodyT_spec (x := x) b L hb hTw s' hY hT h4 hc)
      refine hb1.mono (fun s'' hs'' => ?_) le_rfl
      obtain ⟨⟨hi, hlt⟩, f⟩ := hs''
      exact ⟨⟨hi, by rw [f.1 _ (by decide), hA]⟩, hlt⟩)
  have h1w : 1 < 2 ^ w := by omega
  refine Terminates.seq (B₁ := 3) (SL.term (by simp [SL]) s2
    (Q := fun s3 => ((s3.reg rY ≤ L ∧ s3.reg rT = tl b (L - s3.reg rY) ∧ s3.reg r4B = 4 * b) ∧
      s3.reg rAd = L * G + o) ∧ s3.reg rY = L) ?_ (by simp [sz]))
    (fun s3 hs3 => (hloop s3 hs3.1).mono ?_ ?_)
  · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;>
      simp [ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hL2, h4b2, hAd2, tl_zero,
        Nat.mod_eq_of_lt h1w]
  · rintro s4 ⟨⟨⟨-, hT, h4⟩, hA⟩, hc⟩
    simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
    rw [hc] at hT
    exact ⟨h4, hA, hT⟩
  · rw [hs3.2]

/-- Read the tape cell at the address held in `rAd` into `dst` (as 0 or 1). -/
def readTail (dst : Reg) : Prog NR :=
  .ite (.catSym (some true)) (.seq (.op (.clr dst)) (.op (.inc dst))) (.op (.clr dst))

def readP (dst : Reg) : Prog NR :=
  .seq catHome (.seq (.op (.mov rX rAd)) (.seq (catFwd rX) (readTail dst)))

theorem readP_spec (dst : Reg) (hd : dst ≠ rX) (s : St NR) (a : ℕ) (ha : s.reg rAd = a)
    (hlt : a < s.cat.length) (h1 : 1 < 2 ^ w) :
    Terminates x w (readP dst) s
      (fun s' => s'.reg dst = (if s.cat.getD a false then 1 else 0) ∧
        (∀ q, q ≠ dst → q ≠ rX → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
        s'.ih = s.ih ∧ s'.ch = a ∧ (RegOK w s → RegOK w s'))
      (2 * s.ch + 3 * a + 8) := by
  have e1 := exec_catHome (x := x) (w := w) s.ch s rfl
  have e2 : Exec x w (.op (.mov rX rAd)) { s with ch := 0 }
      (Op.sem x w (.mov rX rAd) { s with ch := 0 }) 1 := .op _ _
  generalize hs1 : Op.sem x w (.mov rX rAd) { s with ch := 0 } = s1 at e2
  have b1 : s1.reg rX = a := by rw [← hs1]; simp [Op.sem, setReg, ha]
  have b2 : s1.ch = 0 := by rw [← hs1]; rfl
  have b3 : s1.cat = s.cat := by rw [← hs1]; rfl
  have b4 : s1.out = s.out := by rw [← hs1]; rfl
  have b5 : s1.ih = s.ih := by rw [← hs1]; rfl
  have b6 : ∀ q, q ≠ rX → s1.reg q = s.reg q := by
    intro q hq; rw [← hs1]; simp [Op.sem, setReg, hq]
  have e3 := exec_catFwd (x := x) (w := w) rX a s1 b1 (by rw [b2, b3]; omega)
  generalize hs2 : ({ setReg s1 rX 0 with ch := s1.ch + a } : St NR) = s2 at e3
  have c1 : s2.ch = a := by rw [← hs2]; simp [b2]
  have c3 : s2.cat = s.cat := by rw [← hs2]; exact b3
  have c4 : s2.out = s.out := by rw [← hs2]; exact b4
  have c5 : s2.ih = s.ih := by rw [← hs2]; exact b5
  have c6 : ∀ q, q ≠ rX → s2.reg q = s.reg q := by
    intro q hq; rw [← hs2]; simp [setReg, hq, b6 q hq]
  obtain ⟨t4, ht4, e4⟩ := SL.exec (x := x) (w := w) (readTail dst) s2 (by simp [SL, readTail])
  have hsz : sz (readTail dst) = 4 := by simp [sz, readTail]
  have hall := Exec.seq e1 (.seq e2 (.seq e3 e4))
  have hcond : Cond.eval x (.catSym (some true)) s2 = s.cat.getD a false := by
    simp [Cond.eval, c1, c3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  refine ⟨_, _, hall, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => hall.regOK h⟩, by omega⟩
  · simp only [readTail, ev, hcond]
    cases s.cat.getD a false <;>
      simp [Op.sem, setReg, Nat.mod_eq_of_lt h1]
  · intro q hq1 hq2
    simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, hq1, c6 q hq2]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c3]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c4]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c5]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c1]

/-- Emit whether the two readings differ. -/
def emitP : Prog NR :=
  .ite (.lt rBef rAft) (.op (.emit true))
    (.ite (.lt rAft rBef) (.op (.emit true)) (.op (.emit false)))

theorem emitP_ev (s : St NR) :
    ev x w emitP s = { s with out := s.out ++ [decide (s.reg rBef ≠ s.reg rAft)] } := by
  simp only [emitP, ev, Cond.eval, decide_eq_true_eq, Op.sem]
  split_ifs with h1 h2
  · have : decide (s.reg rBef ≠ s.reg rAft) = true := by simp; omega
    rw [this]
  · have : decide (s.reg rBef ≠ s.reg rAft) = true := by simp; omega
    rw [this]
  · have : decide (s.reg rBef ≠ s.reg rAft) = false := by simp; omega
    rw [this]

end init

end CatalyticNC2.SolCore

namespace CatalyticNC2.SolCore

section sem

variable {pre : List Bool} {I : Instance} {b L w : ℕ}

/-- The values of the gates, as a vector over `𝔽₂`. -/
def vals (I : Instance) : Fin I.gates.length → ZMod 2 :=
  fun g => if (I.gates.valueWithin I.input I.depthBound g.val).getD false then 1 else 0

theorem run_mem {ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)}
    (hI : I.Valid) (hb : 1 ≤ b) (hL : I.depthBound ≤ L * b) (hord : IsBalancedSystem ord)
    {s₀ s' : St NR} (h : MemRel I b L ord (slabTrace (b + 1) L) s₀ s') :
    (memOf (Layout.mk I.gates.length b L) s'.cat).buf =
      Function.update (memOf (Layout.mk I.gates.length b L) s₀.cat).buf (L + 1)
        ((memOf (Layout.mk I.gates.length b L) s₀.cat).buf (L + 1) +
          ((vals I, 0) : Cell I.gates.length b)) ∧
    (memOf (Layout.mk I.gates.length b L) s'.cat).bank =
      (memOf (Layout.mk I.gates.length b L) s₀.cat).bank := by
  have key := algorithm_trace_correct I hI b L hb hL ord hord
    (memOf (Layout.mk I.gates.length b L) s₀.cat)
    (fun ℓ j g B => memOf_livesOn (Layout.mk I.gates.length b L) s₀.cat ℓ j g B)
  have k1 := congrArg SlabMem.buf key
  have k2 := congrArg SlabMem.bank key
  exact ⟨h.1.trans k1, h.2.1.trans k2⟩

theorem bit_rel (ho : I.output < I.gates.length) {c0 c1 : List Bool}
    (h : (memOf (Layout.mk I.gates.length b L) c1).buf =
      Function.update (memOf (Layout.mk I.gates.length b L) c0).buf (L + 1)
        ((memOf (Layout.mk I.gates.length b L) c0).buf (L + 1) +
          ((vals I, 0) : Cell I.gates.length b))) :
    I.value = decide ((if c0.getD (L * I.gates.length + I.output) false then 1 else 0 : ℕ) ≠
      (if c1.getD (L * I.gates.length + I.output) false then 1 else 0)) := by
  apply zmod2_bit
  have h1 := congrArg (fun f => (f (L + 1)).1 ⟨I.output, ho⟩) h
  simp only [Function.update_self, Prod.fst_add, Pi.add_apply] at h1
  rw [mem_read, mem_read] at h1
  exact h1

theorem addr_lt_size (G b L o : ℕ) (ho : o < G) : L * G + o < (Layout.mk G b L).size := by
  unfold Layout.size
  simp only
  have : (L + 1) * G = L * G + G := by ring
  omega

variable (pre I b L w) in
/-- The contract of the header, for fixed parameters. -/
def HeadOK (Ph : Prog NR) (chh Hc : ℕ) : Prop :=
  ∀ s : St NR, CoreState pre I b L w chh s →
    Terminates (pre ++ I.encode) w Ph s
      (fun s' => s'.reg (rg 7) = I.gates.length ∧ s'.reg (rg 8) = I.output ∧
        (∀ q : Reg, q.val < 64 → q.val ≠ 7 → q.val ≠ 8 → s'.reg q = s.reg q) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w chh s') Hc

/-- The whole program. -/
def coreP (Ph Pb Pa : Prog NR) : Prog NR :=
  .seq Ph (.seq initP (.seq (readP rBef) (.seq (runP Pb Pa) (.seq (readP rAft)
    (.seq emitP (runP Pb Pa))))))

def initCost (b L : ℕ) : ℕ := 3 + ((3 * L + 5 + 1) + (3 + (L + 1) * (12 * b + 10)))

def runCost (b L Pc : ℕ) : ℕ :=
  1 + (tl b L + 1) * ((4 + (L + 1) * (3 * tl b L + 12 * b + 32)) + (20 + Pc + 1) + 1 + 1)

theorem rg_ne_low (k j : ℕ) (hk : k < 4) (hj : 4 ≤ j) (hj' : j < 512) : rg k ≠ rg j := by
  intro e
  rw [rg_eq_iff] at e
  omega

theorem core_sem {ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)}
    {Ph Pb Pa : Prog NR} {chh cb ca Hc Pc : ℕ}
    (hI : I.Valid) (hb : 1 ≤ b) (hL : I.depthBound ≤ L * b) (hord : IsBalancedSystem ord)
    (hw6 : 6 * b + 4 < 2 ^ w) (hTw : tl b L + 2 < 2 ^ w)
    (hAw : L * I.gates.length + I.output < 2 ^ w)
    (hPh : HeadOK pre I b L w Ph chh Hc)
    (hPb : BaseOK pre I b L w ord Pb cb Pc) (hPa : AddOK pre I b L w ord Pa ca Pc)
    (hch : chh * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hcb : cb * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hca : ca * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) :
    Terminates (pre ++ I.encode) w (coreP Ph Pb Pa) s
      (fun s' => s'.cat = s.cat ∧ s'.out = s.out ++ [I.value])
      (Hc + (initCost b L + ((5 * (Layout.mk I.gates.length b L).size + 8) +
        (runCost b L Pc + ((5 * (Layout.mk I.gates.length b L).size + 8) +
          (5 + runCost b L Pc)))))) := by
  have hasz := addr_lt_size I.gates.length b L I.output hI.1
  -- header
  refine Terminates.seq (hPh s (cs_strengthen hcs hch)) (fun s1 hs1 => ?_)
  obtain ⟨g7, g8, fr1, cat1, out1, cs1'⟩ := hs1
  have cs1 := cs_weaken cs1'
  -- initialisation
  refine Terminates.seq (initP_spec b L I.gates.length I.output hb s1 cs1.1 cs1.2.2.1
    cs1.2.2.2.1 g7 g8 (by omega) hAw hTw) (fun s2 hs2 => ?_)
  obtain ⟨⟨h4b2, hAd2, hT2⟩, f2, ok2⟩ := hs2
  have cs2 : CoreState pre I b L w 0 s2 :=
    cs_of_eq cs1 ok2 (fun k hk => f2.1 _ (by simp only [IS, rg_val']; omega)) f2.2.2.2.1
      (by rw [f2.2.2.2.2]; exact cs1.2.2.2.2.2.2.1) f2.2.1
  -- first reading
  have ha2 : L * I.gates.length + I.output < s2.cat.length :=
    lt_of_lt_of_le hasz cs2.2.2.2.2.2.2.2.1
  refine Terminates.seq ((readP_spec rBef (by decide) s2 _ hAd2 ha2 (by omega)).mono
    (fun _ h => h) (by have := cs2.2.2.2.2.2.2.1; omega)) (fun s3 hs3 => ?_)
  obtain ⟨hbef3, fr3, cat3, out3, ih3, ch3, ok3⟩ := hs3
  have cs3 : CoreState pre I b L w 0 s3 :=
    cs_of_eq cs2 (ok3 cs2.1)
      (fun k hk => fr3 _ (rg_ne_low k 12 hk (by norm_num) (by norm_num))
        (rg_ne_low k 22 hk (by norm_num) (by norm_num))) ih3 (by rw [ch3]; omega) cat3
  -- first run
  refine Terminates.seq (runP_spec hb hw6 (by omega) hPb hPa hcb hca s3 cs3
    (by rw [fr3 _ (by decide) (by decide), h4b2]) (by rw [fr3 _ (by decide) (by decide), hT2]))
    (fun s4 hs4 => ?_)
  obtain ⟨cs4, fr4, mem4⟩ := hs4
  obtain ⟨buf4, bank4⟩ := run_mem hI hb hL hord mem4
  have h4b4 : s4.reg r4B = 4 * b := by
    rw [fr4 _ (by decide) (by simp [DS, rg_val']) (by decide), fr3 _ (by decide) (by decide), h4b2]
  have hT4 : s4.reg rT = tl b L := by
    rw [fr4 _ (by decide) (by simp [DS, rg_val']) (by decide), fr3 _ (by decide) (by decide), hT2]
  have hAd4 : s4.reg rAd = L * I.gates.length + I.output := by
    rw [fr4 _ (by decide) (by simp [DS, rg_val']) (by decide), fr3 _ (by decide) (by decide), hAd2]
  have hbef4 : s4.reg rBef = (if s3.cat.getD (L * I.gates.length + I.output) false then 1 else 0) := by
    rw [fr4 _ (by decide) (by simp [DS, rg_val']) (by decide), hbef3, cat3]
  have ha4 : L * I.gates.length + I.output < s4.cat.length := by
    rw [mem4.2.2.2.1, cat3]; exact ha2
  -- second reading
  refine Terminates.seq ((readP_spec rAft (by decide) s4 _ hAd4 ha4 (by omega)).mono
    (fun _ h => h) (by have := cs4.2.2.2.2.2.2.1; omega)) (fun s5 hs5 => ?_)
  obtain ⟨haft5, fr5, cat5, out5, ih5, ch5, ok5⟩ := hs5
  have hbef5 : s5.reg rBef = (if s3.cat.getD (L * I.gates.length + I.output) false then 1 else 0) := by
    rw [fr5 _ (by decide) (by decide), hbef4]
  have hval : I.value = decide (s5.reg rBef ≠ s5.reg rAft) := by
    rw [hbef5, haft5]; exact bit_rel hI.1 buf4
  -- output
  refine Terminates.seq (SL.term (by simp [SL, emitP]) s5
    (Q := fun s6 => s6 = ev (pre ++ I.encode) w emitP s5) rfl
    (by simp [sz, emitP] : sz emitP ≤ 5)) (fun s6 hs6 => ?_)
  rw [emitP_ev, ← hval] at hs6
  have cat6 : s6.cat = s4.cat := by rw [hs6]; exact cat5
  have out6 : s6.out = s.out ++ [I.value] := by
    rw [hs6]
    show s5.out ++ [I.value] = _
    rw [out5, mem4.2.2.2.2, out3, f2.2.2.1, out1]
  have reg6 : ∀ q, s6.reg q = s5.reg q := by intro q; rw [hs6]
  have cs6 : CoreState pre I b L w 0 s6 :=
    cs_of_eq cs4 (by intro q; rw [reg6]; exact ok5 cs4.1 q)
      (fun k hk => by
        rw [reg6]
        exact fr5 _ (rg_ne_low k 13 hk (by norm_num) (by norm_num))
          (rg_ne_low k 22 hk (by norm_num) (by norm_num)))
      (by rw [hs6]; exact ih5) (by rw [hs6]; show s5.ch ≤ _; rw [ch5]; omega) cat6
  -- second run
  refine (runP_spec hb hw6 (by omega) hPb hPa hcb hca s6 cs6
    (by rw [reg6, fr5 _ (by decide) (by decide), h4b4])
    (by rw [reg6, fr5 _ (by decide) (by decide), hT4])).mono (fun s7 hs7 => ?_) le_rfl
  obtain ⟨-, -, mem7⟩ := hs7
  obtain ⟨buf7, bank7⟩ := run_mem hI hb hL hord mem7
  rw [cat6] at buf7 bank7
  have e3 : s3.cat = s.cat := by rw [cat3, f2.2.1, cat1]
  rw [e3] at buf4 bank4
  refine ⟨?_, by rw [mem7.2.2.2.2, out6]⟩
  symm
  apply cat_eq_of_memOf_eq (Layout.mk I.gates.length b L) s.cat s7.cat
  · rw [buf7, buf4]
    exact (update_twice _ _ _ (cell_add_self _ _ _)).symm
  · rw [bank7, bank4]
  · intro a ha
    rw [mem7.2.2.1 a ha, cat6, mem4.2.2.1 a ha, e3]
  · rw [mem7.2.2.2.1, cat6, mem4.2.2.2.1, e3]

end sem

end CatalyticNC2.SolCore

namespace CatalyticNC2.SolCore

theorem encode_len (pre : List Bool) (I : Instance) :
    I.gates.length + 4 ≤ (pre ++ I.encode).length := by
  simp only [Instance.encode, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem log_facts (b : ℕ) : 1 ≤ Nat.log 2 (b + 2) ∧ b + 2 < 2 ^ (Nat.log 2 (b + 2) + 1) :=
  ⟨Nat.log_pos (by norm_num) (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩

theorem four_b_le (b lg : ℕ) (hlg1 : 1 ≤ lg) (hlg : b + 2 < 2 ^ (lg + 1)) :
    4 * b + 1 ≤ 2 ^ (4 * lg) := by
  have h1 : 4 * b + 1 ≤ (b + 2) * (b + 2) := by nlinarith
  have h2 : 2 ^ (lg + 1) ≤ 2 ^ (2 * lg) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : b + 2 ≤ 2 ^ (2 * lg) := by omega
  calc 4 * b + 1 ≤ (b + 2) * (b + 2) := h1
    _ ≤ 2 ^ (2 * lg) * 2 ^ (2 * lg) := Nat.mul_le_mul h3 h3
    _ = 2 ^ (4 * lg) := by rw [← pow_add]; congr 1; omega

theorem trace_le (b L lg T : ℕ) (hlg1 : 1 ≤ lg) (hlg : b + 2 < 2 ^ (lg + 1))
    (hT : T + 2 ≤ 3 * (4 * b + 1) ^ L) : T + 2 ≤ 3 * (2 ^ (L * lg)) ^ 4 := by
  have h := Nat.pow_le_pow_left (four_b_le b lg hlg1 hlg) L
  have e : (2 ^ (4 * lg)) ^ L = (2 ^ (L * lg)) ^ 4 := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [e] at h
  omega

theorem width_bounds (n b L lg lb w G o T : ℕ) (hlg1 : 1 ≤ lg)
    (hlg : b + 2 < 2 ^ (lg + 1)) (hlb : n + 2 < 2 ^ lb) (hw : 8 * (lb + b + L * lg) ≤ w)
    (hG : G + 4 ≤ n) (ho : o < G) (hT : T + 2 ≤ 3 * (4 * b + 1) ^ L) :
    6 * b + 4 < 2 ^ w ∧ T + 2 < 2 ^ w ∧ L * G + o < 2 ^ w := by
  have hlb1 : 1 ≤ lb := by
    by_contra h
    have : lb = 0 := by omega
    subst this
    simp at hlb
  refine ⟨?_, ?_, ?_⟩
  · have h1 : b < 2 ^ b := Nat.lt_two_pow_self
    have h2 : 2 ^ (b + 3) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (b + 3) = 8 * 2 ^ b := by rw [pow_add]; ring
    omega
  · have h1 := trace_le b L lg T hlg1 hlg hT
    have h2 : (2 ^ (L * lg)) ^ 4 = 2 ^ (4 * (L * lg)) := by rw [← pow_mul]; congr 1; ring
    have h3 : 2 ^ (4 * (L * lg) + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (4 * (L * lg) + 2) = 4 * 2 ^ (4 * (L * lg)) := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ (4 * (L * lg)) := by positivity
    omega
  · have h1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ 2 ^ (L * lg) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hlg1)
    have h3 : (L + 1) * n ≤ 2 ^ (L * lg) * 2 ^ lb := Nat.mul_le_mul (h1.trans h2) (by omega)
    have h4 : 2 ^ (L * lg) * 2 ^ lb ≤ 2 ^ w := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : L * G + o < (L + 1) * n := by
      have : L * G ≤ L * n := Nat.mul_le_mul_left _ (by omega)
      have : (L + 1) * n = L * n + n := by ring
      omega
    omega

theorem z_bounds (n b L lg kh kb ka kl T S : ℕ) (hn : 4 ≤ n) (hb : 1 ≤ b) (hlg1 : 1 ≤ lg)
    (hlg : b + 2 < 2 ^ (lg + 1)) (hT : T + 2 ≤ 3 * (4 * b + 1) ^ L)
    (hS : S ≤ (L + 1) * n ^ kl * 2 ^ (kl * b)) :
    8 ≤ n * 2 ^ (b + L * lg) ∧
    n ^ kh ≤ (n * 2 ^ (b + L * lg)) ^ (kh + kb + ka + kl + 5) ∧
    ((L + 1) * n * 2 ^ b) ^ (kb + ka) ≤ (n * 2 ^ (b + L * lg)) ^ (kh + kb + ka + kl + 5) ∧
    S ≤ (n * 2 ^ (b + L * lg)) ^ (kh + kb + ka + kl + 5) ∧
    T + 2 ≤ (n * 2 ^ (b + L * lg)) ^ (kh + kb + ka + kl + 5) ∧
    b ≤ (n * 2 ^ (b + L * lg)) ^ (kh + kb + ka + kl + 5) ∧
    L + 1 ≤ (n * 2 ^ (b + L * lg)) ^ (kh + kb + ka + kl + 5) := by
  have hE2 : 2 ^ 1 ≤ 2 ^ (b + L * lg) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hEb : 2 ^ b ≤ 2 ^ (b + L * lg) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hEL : 2 ^ (L * lg) ≤ 2 ^ (b + L * lg) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsplit : 2 ^ (b + L * lg) = 2 ^ b * 2 ^ (L * lg) := pow_add _ _ _
  generalize 2 ^ (b + L * lg) = E at *
  have hZ8 : 8 ≤ n * E := by
    calc 8 = 4 * 2 := rfl
      _ ≤ n * E := Nat.mul_le_mul hn (by simpa using hE2)
  have hE1 : 1 ≤ E := by omega
  have hnZ : n ≤ n * E := Nat.le_mul_of_pos_right _ hE1
  have hEZ : E ≤ n * E := Nat.le_mul_of_pos_left _ (by omega)
  have hL1 : L + 1 ≤ 2 ^ (L * lg) :=
    (Nat.lt_two_pow_self (n := L)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hlg1))
  have hb2 : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  generalize hZ : n * E = Z at *
  have hZ1 : 1 ≤ Z := by omega
  have hmono : ∀ a, a ≤ kh + kb + ka + kl + 5 → Z ^ a ≤ Z ^ (kh + kb + ka + kl + 5) :=
    fun a ha => Nat.pow_le_pow_right hZ1 ha
  have hZself : Z ≤ Z ^ (kh + kb + ka + kl + 5) := by
    simpa using hmono 1 (by omega)
  refine ⟨hZ8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hnZ kh).trans (hmono _ (by omega))
  · have h1 : (L + 1) * n * 2 ^ b ≤ Z := by
      calc (L + 1) * n * 2 ^ b ≤ 2 ^ (L * lg) * n * 2 ^ b :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL1)
        _ = n * (2 ^ b * 2 ^ (L * lg)) := by ring
        _ = Z := by rw [← hsplit, hZ]
    exact (Nat.pow_le_pow_left h1 _).trans (hmono _ (by omega))
  · have h1 : n ^ kl * 2 ^ (kl * b) ≤ Z ^ kl := by
      have e : n ^ kl * 2 ^ (kl * b) = (n * 2 ^ b) ^ kl := by
        rw [mul_pow, ← pow_mul]; congr 2; ring
      rw [e, ← hZ]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hEb) _
    have h2 : L + 1 ≤ Z := (hL1.trans hEL).trans hEZ
    calc S ≤ (L + 1) * n ^ kl * 2 ^ (kl * b) := hS
      _ = (L + 1) * (n ^ kl * 2 ^ (kl * b)) := by ring
      _ ≤ Z * Z ^ kl := Nat.mul_le_mul h2 h1
      _ = Z ^ (kl + 1) := by ring
      _ ≤ _ := hmono _ (by omega)
  · have h1 := trace_le b L lg T hlg1 hlg hT
    have h2 : (2 ^ (L * lg)) ^ 4 ≤ Z ^ 4 := Nat.pow_le_pow_left (hEL.trans hEZ) 4
    calc T + 2 ≤ 3 * (2 ^ (L * lg)) ^ 4 := h1
      _ ≤ Z * Z ^ 4 := Nat.mul_le_mul (by omega) h2
      _ = Z ^ 5 := by ring
      _ ≤ _ := hmono _ (by omega)
  · exact ((hb2.trans hEb).trans hEZ).trans hZself
  · exact ((hL1.trans hEL).trans hEZ).trans hZself

theorem time_arith (M Hc Pc S T b L : ℕ) (hM : 8 ≤ M) (h1 : Hc ≤ M) (h2 : Pc ≤ M)
    (h3 : S ≤ M) (h4 : T + 2 ≤ M) (h5 : b ≤ M) (h6 : L + 1 ≤ M) :
    Hc + ((3 + ((3 * L + 5 + 1) + (3 + (L + 1) * (12 * b + 10)))) + ((5 * S + 8) +
      ((1 + (T + 1) * ((4 + (L + 1) * (3 * T + 12 * b + 32)) + (20 + Pc + 1) + 1 + 1)) +
        ((5 * S + 8) +
          (5 + (1 + (T + 1) * ((4 + (L + 1) * (3 * T + 12 * b + 32)) + (20 + Pc + 1) + 1 + 1)))))))
      ≤ 64 * M ^ 3 := by
  have hM2 : 8 * M ≤ M * M := Nat.mul_le_mul_right M hM
  have hM3 : M * M * 8 ≤ M * M * M := Nat.mul_le_mul_left _ hM
  have hinit : (L + 1) * (12 * b + 10) ≤ M * (12 * M + 10) :=
    Nat.mul_le_mul h6 (by omega)
  have hinner : (L + 1) * (3 * T + 12 * b + 32) ≤ M * (15 * M + 32) :=
    Nat.mul_le_mul h6 (by omega)
  have hrun : (T + 1) * ((4 + (L + 1) * (3 * T + 12 * b + 32)) + (20 + Pc + 1) + 1 + 1) ≤
      M * ((4 + M * (15 * M + 32)) + (20 + M + 1) + 1 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : M * (12 * M + 10) = 12 * (M * M) + 10 * M := by ring
  have e2 : M * ((4 + M * (15 * M + 32)) + (20 + M + 1) + 1 + 1) =
      15 * (M * M * M) + 33 * (M * M) + 27 * M := by ring
  have e3 : 64 * M ^ 3 = 64 * (M * M * M) := by ring
  rw [e1] at hinit
  rw [e2] at hrun
  rw [e3]
  generalize (L + 1) * (12 * b + 10) = A at *
  generalize (T + 1) * ((4 + (L + 1) * (3 * T + 12 * b + 32)) + (20 + Pc + 1) + 1 + 1) = B at *
  generalize M * M * M = M3 at *
  generalize M * M = M2 at *
  omega

end CatalyticNC2.SolCore

open CatalyticNC2.SolCore in
theorem solution :
    ∃ (core : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c₀ k₀ : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b → I.depthBound ≤ L * b →
          c₀ * (CatalyticMatching.General.logBudget (pre ++ I.encode).length + b +
            L * Nat.log 2 (b + 2)) ≤ w →
          ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
            CatalyticMatching.Impl.RegOK w s →
            s.reg (CatalyticMatching.Impl.rg 0) = (pre ++ I.encode).length + 2 →
            s.reg (CatalyticMatching.Impl.rg 1) = b →
            s.reg (CatalyticMatching.Impl.rg 2) = L →
            s.reg (CatalyticMatching.Impl.rg 3) = pre.length →
            s.ih ≤ (pre ++ I.encode).length + 1 → s.ch = 0 →
            (L + 1) * (pre ++ I.encode).length ^ k₀ * 2 ^ (k₀ * b) ≤ s.cat.length →
            CatalyticMatching.Impl.Terminates (pre ++ I.encode) w core s
              (fun s' => s'.cat = s.cat ∧ s'.out = s.out ++ [I.value])
              ((pre ++ I.encode).length ^ k₀ * 2 ^ (k₀ * (b + L * Nat.log 2 (b + 2)))) := by
  obtain ⟨Ph, chh, kh, hPh⟩ := l1_header
  obtain ⟨Pb, cb, kb, hPb⟩ := l1_prim_base
  obtain ⟨ord, Pa, ca, ka, hord, hPa⟩ := l1_prim_add
  obtain ⟨kl, hkl⟩ := layout_size_le
  refine ⟨coreP Ph Pb Pa, chh + cb + ca + 8, 3 * (kh + kb + ka + kl + 5) + 2, ?_⟩
  intro pre I hI b L w hb hL hw s hok h0 h1 h2 h3 hih hch hcat
  have hlen := encode_len pre I
  obtain ⟨hlg1, hlg⟩ := log_facts b
  have hlb : (pre ++ I.encode).length + 2 < 2 ^ logBudget (pre ++ I.encode).length :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hT := tl_le_pow b hb L
  generalize hn : (pre ++ I.encode).length = n at *
  generalize hlgv : Nat.log 2 (b + 2) = lg at *
  generalize hlbv : logBudget n = lb at *
  -- widths
  have hX : (chh + cb + ca + 8) * (lb + b + L * lg) =
      chh * (lb + b + L * lg) + cb * (lb + b + L * lg) + ca * (lb + b + L * lg) +
        8 * (lb + b + L * lg) := by ring
  have hwch : chh * (lb + b + L * lg) ≤ w := by omega
  have hwcb : cb * (lb + b + L * lg) ≤ w := by omega
  have hwca : ca * (lb + b + L * lg) ≤ w := by omega
  have hw8 : 8 * (lb + b + L * lg) ≤ w := by omega
  obtain ⟨hw6, hTw, hAw⟩ := width_bounds n b L lg lb w I.gates.length I.output (tl b L) hlg1 hlg
    hlb hw8 hlen hI.1 hT
  -- tape
  have hsize := hkl (Layout.mk I.gates.length b L) n (by omega) (by show I.gates.length ≤ n; omega)
  change (Layout.mk I.gates.length b L).size ≤ (L + 1) * n ^ kl * 2 ^ (kl * b) at hsize
  have hszcat : (Layout.mk I.gates.length b L).size ≤ s.cat.length := by
    refine hsize.trans (le_trans ?_ hcat)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  have hcs : CoreState pre I b L w 0 s :=
    ⟨hok, by rw [hn]; exact h0, h1, h2, h3, by rw [hn]; exact hih, by rw [hch]; exact Nat.zero_le _,
      hszcat, by simp⟩
  -- contracts
  have hHead : HeadOK pre I b L w Ph chh (n ^ kh) := by
    intro s' hs'
    have := hPh pre I hI b L w s' hs'
    rw [hn] at this
    exact this
  have hbase1 : 1 ≤ (L + 1) * n * 2 ^ b :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
  have hBase : BaseOK pre I b L w (ord b) Pb cb (((L + 1) * n * 2 ^ b) ^ (kb + ka)) := by
    intro s' hs'
    have := hPb pre I hI b L w hb (ord b) s' hs'
    rw [hn] at this
    exact this.mono (fun _ h => h) (Nat.pow_le_pow_right hbase1 (by omega))
  have hAdd : AddOK pre I b L w (ord b) Pa ca (((L + 1) * n * 2 ^ b) ^ (kb + ka)) := by
    intro sl j post hs1 hs2 hj1 hj2 s' hs' e4 e5 e6
    have := hPa pre I hI b L w hb sl j post hs1 hs2 hj1 hj2 s' hs' e4 e5 e6
    rw [hn] at this
    exact this.mono (fun _ h => h) (Nat.pow_le_pow_right hbase1 (by omega))
  have hsem := core_sem hI hb hL (hord b) hw6 hTw hAw hHead hBase hAdd
    (by rw [hn, hlgv, hlbv]; exact hwch) (by rw [hn, hlgv, hlbv]; exact hwcb)
    (by rw [hn, hlgv, hlbv]; exact hwca) s hcs
  refine hsem.mono (fun _ h => h) ?_
  -- time
  obtain ⟨z8, z1, z2, z3, z4, z5, z6⟩ := z_bounds n b L lg kh kb ka kl (tl b L)
    (Layout.mk I.gates.length b L).size (by omega) hb hlg1 hlg hT hsize
  have hta := time_arith _ _ _ _ _ _ _ (le_trans z8 (by
      simpa using Nat.pow_le_pow_right (show 1 ≤ n * 2 ^ (b + L * lg) by omega)
        (show 1 ≤ kh + kb + ka + kl + 5 by omega))) z1 z2 z3 z4 z5 z6
  refine le_trans hta ?_
  have e : n ^ (3 * (kh + kb + ka + kl + 5) + 2) *
      2 ^ ((3 * (kh + kb + ka + kl + 5) + 2) * (b + L * lg)) =
      (n * 2 ^ (b + L * lg)) ^ 2 * ((n * 2 ^ (b + L * lg)) ^ (kh + kb + ka + kl + 5)) ^ 3 := by
    rw [← pow_mul, ← pow_add, mul_pow, ← pow_mul]
    congr 2 <;> ring
  rw [e]
  refine Nat.mul_le_mul_right _ ?_
  calc 64 = 8 ^ 2 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_left z8 2

