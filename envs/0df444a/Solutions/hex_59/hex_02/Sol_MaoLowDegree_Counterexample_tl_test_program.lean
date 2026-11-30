-- Prove2me | solution 1 for MaoLowDegree.Counterexample.tl_test_program
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:42:15.197671+00:00
-- url     : https://prove2.me/submissions/fda6490b-cb76-4f47-8053-414be947be62

import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL
import Mathlib
import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Theorems.hex_73.hex_25.Thm_MaoLowDegree_Counterexample_tl_dsl_top
import Theorems.hex_d5.hex_46.Thm_MaoLowDegree_Counterexample_tl_coinfree_outputMass

open Classical
set_option autoImplicit false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

def wr : BitInstr → Option ℕ
  | .constant dst _ => some dst
  | .copy dst _ => some dst
  | .add dst _ _ => some dst
  | .sub dst _ _ => some dst
  | .inc dst => some dst
  | .dec dst => some dst
  | .band dst _ _ => some dst
  | .bxor dst _ _ => some dst
  | .load dst _ => some dst
  | .input dst _ => some dst
  | .advice dst _ => some dst
  | .coin dst => some dst
  | _ => none

def isEmit : BitInstr → Bool
  | .emit _ => true
  | _ => false

def isCoin : BitInstr → Bool
  | .coin _ => true
  | _ => false

def NW (r : ℕ) : Stmt → Prop
  | .ins i => wr i ≠ some r
  | .seq p q => NW r p ∧ NW r q
  | .ite _ p q => NW r p ∧ NW r q
  | .loop _ b => NW r b
  | .skip => True

def NoEmit : Stmt → Prop
  | .ins i => isEmit i = false
  | .seq p q => NoEmit p ∧ NoEmit q
  | .ite _ p q => NoEmit p ∧ NoEmit q
  | .loop _ b => NoEmit b
  | .skip => True

def NoCoin : Stmt → Prop
  | .ins i => isCoin i = false
  | .seq p q => NoCoin p ∧ NoCoin q
  | .ite _ p q => NoCoin p ∧ NoCoin q
  | .loop _ b => NoCoin b
  | .skip => True

inductive CT : Stmt → Prop
  | ins (i : BitInstr) (h : isBasic i = true) : CT (.ins i)
  | skip : CT .skip
  | seq {p q : Stmt} : CT p → CT q → CT (.seq p q)
  | ite {r : ℕ} {p q : Stmt} : CT p → CT q → CT (.ite r p q)
  | cloop {r : ℕ} {b : Stmt} : CT b → NW r b → CT (.loop r (.seq b (.ins (.dec r))))

section
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}

theorem basicEff_reg_of_wr (coin : Bool) (d : DState) (i : BitInstr) (r : ℕ) (h : wr i ≠ some r) :
    (basicEff M inp adv coin d i).reg r = d.reg r := by
  cases i <;> simp_all [basicEff, wr, Function.update_apply] <;> intro h' <;> simp_all

theorem basicEff_output (coin : Bool) (d : DState) (i : BitInstr) (h : isEmit i = false) :
    (basicEff M inp adv coin d i).output = d.output := by
  cases i <;> simp_all [basicEff, isEmit]

theorem _root_.MaoLowDegree.Counterexample.DSL.Exec.reg_nw {p : Stmt} {t t' : ℕ} {d d' : DState} (h : Exec M inp adv coins p t d t' d')
    (r : ℕ) (hp : NW r p) : d'.reg r = d.reg r := by
  induction h with
  | ins i t d => exact basicEff_reg_of_wr _ _ _ _ hp
  | skip => rfl
  | seq _ _ ih1 ih2 => rw [ih2 hp.2, ih1 hp.1]
  | iteZ _ _ ih => exact ih hp.1
  | iteNZ _ _ ih => exact ih hp.2
  | loopExit _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2 hp, ih1 hp]

theorem _root_.MaoLowDegree.Counterexample.DSL.Exec.output_noemit {p : Stmt} {t t' : ℕ} {d d' : DState} (h : Exec M inp adv coins p t d t' d')
    (hp : NoEmit p) : d'.output = d.output := by
  induction h with
  | ins i t d => exact basicEff_output _ _ _ hp
  | skip => rfl
  | seq _ _ ih1 ih2 => rw [ih2 hp.2, ih1 hp.1]
  | iteZ _ _ ih => exact ih hp.1
  | iteNZ _ _ ih => exact ih hp.2
  | loopExit _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2 hp, ih1 hp]

theorem _root_.MaoLowDegree.Counterexample.DSL.Exec.time_le {p : Stmt} {t t' : ℕ} {d d' : DState} (h : Exec M inp adv coins p t d t' d') :
    t ≤ t' := by
  induction h <;> omega

def RegsLt (M : ℕ) (d : DState) : Prop := ∀ i, d.reg i < M

theorem basicEff_regsLt (hM : 0 < M) (coin : Bool) (d : DState) (i : BitInstr) (h : RegsLt M d) :
    RegsLt M (basicEff M inp adv coin d i) := by
  intro j
  cases i <;> simp only [basicEff, Function.update_apply] <;> (try split_ifs) <;>
    first | exact Nat.mod_lt _ hM | exact h j

theorem _root_.MaoLowDegree.Counterexample.DSL.Exec.regsLt (hM : 0 < M) {p : Stmt} {t t' : ℕ} {d d' : DState}
    (h : Exec M inp adv coins p t d t' d') (hd : RegsLt M d) : RegsLt M d' := by
  induction h with
  | ins i t d => exact basicEff_regsLt hM _ _ _ hd
  | skip => exact hd
  | seq _ _ ih1 ih2 => exact ih2 (ih1 hd)
  | iteZ _ _ ih => exact ih hd
  | iteNZ _ _ ih => exact ih hd
  | loopExit _ => exact hd
  | loopStep _ _ _ ih1 ih2 => exact ih2 (ih1 hd)

theorem dec_val (hM : 0 < M) (x : ℕ) (hx : x < M) (h1 : 1 ≤ x) : (x + M - 1) % M % M = x - 1 := by
  rw [Nat.mod_mod]
  have : x + M - 1 = (x - 1) + M := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem CT.total (hM : 0 < M) {p : Stmt} (hp : CT p) :
    ∀ t d, RegsLt M d → ∃ t' d', Exec M inp adv coins p t d t' d' := by
  induction hp with
  | ins i _ => intro t d _; exact ⟨_, _, Exec.ins i t d⟩
  | skip => intro t d _; exact ⟨_, _, Exec.skip t d⟩
  | seq _ _ ih1 ih2 =>
    intro t d hd
    obtain ⟨t1, d1, h1⟩ := ih1 t d hd
    obtain ⟨t2, d2, h2⟩ := ih2 t1 d1 (h1.regsLt hM hd)
    exact ⟨_, _, Exec.seq h1 h2⟩
  | @ite r p q _ _ ih1 ih2 =>
    intro t d hd
    by_cases hr : d.reg r = 0
    · obtain ⟨t1, d1, h1⟩ := ih1 (t+1) d hd
      exact ⟨_, _, Exec.iteZ hr h1⟩
    · obtain ⟨t1, d1, h1⟩ := ih2 (t+1) d hd
      exact ⟨_, _, Exec.iteNZ hr h1⟩
  | @cloop r b _ hnw ih =>

    suffices H : ∀ k t d, RegsLt M d → d.reg r = k →
        ∃ t' d', Exec M inp adv coins (.loop r (.seq b (.ins (.dec r)))) t d t' d' by
      intro t d hd; exact H _ t d hd rfl
    intro k
    induction k with
    | zero => intro t d _ hr; exact ⟨_, _, Exec.loopExit hr⟩
    | succ k ihk =>
      intro t d hd hr
      obtain ⟨t1, d1, h1⟩ := ih (t+1) d hd
      have hd1 := h1.regsLt hM hd
      have hr1 : d1.reg r = k + 1 := by rw [h1.reg_nw r hnw, hr]
      have hdec := Exec.ins (M := M) (input := inp) (advice := adv) (coins := coins) (.dec r) t1 d1
      set d2 := basicEff M inp adv (coins t1) d1 (.dec r)
      have hd2 : RegsLt M d2 := basicEff_regsLt hM _ _ _ hd1
      have hr2 : d2.reg r = k := by
        simp only [d2, basicEff, Function.update_self]
        rw [hr1, dec_val hM _ (by rw [← hr1]; exact hd1 r) (by omega)]; rfl
      obtain ⟨t3, d3, h3⟩ := ihk (t1 + 1 + 1) d2 hd2 hr2
      exact ⟨_, _, Exec.loopStep (by omega) (Exec.seq h1 hdec) h3⟩

theorem loop_pot (r : ℕ) (b : Stmt) (I : ℕ → DState → Prop) (Φ : DState → ℕ) (c : ℕ)
    (hI : ∀ k d, I k d → d.reg r = k)
    (hstep : ∀ k t d, I (k+1) d → ∃ t' d', Exec M inp adv coins b (t+1) d t' d' ∧ I k d' ∧
      t' + Φ d' ≤ t + 1 + c + Φ d) :
    ∀ k t d, I k d → ∃ t' d', Exec M inp adv coins (.loop r b) t d t' d' ∧ I 0 d' ∧
      t' + Φ d' ≤ t + k * (c + 2) + 1 + Φ d := by
  intro k
  induction k with
  | zero => intro t d hd; exact ⟨_, _, Exec.loopExit (hI 0 d hd), hd, by omega⟩
  | succ k ih =>
    intro t d hd
    obtain ⟨t1, d1, h1, hd1, ht1⟩ := hstep k t d hd
    obtain ⟨t2, d2, h2, hd2, ht2⟩ := ih (t1 + 1) d1 hd1
    refine ⟨t2, d2, Exec.loopStep (by rw [hI _ _ hd]; omega) h1 h2, hd2, ?_⟩
    have := Nat.succ_mul k (c+2)
    nlinarith

theorem loop_inv (r : ℕ) (b : Stmt) (I : ℕ → DState → Prop) (c : ℕ)
    (hI : ∀ k d, I k d → d.reg r = k)
    (hstep : ∀ k t d, I (k+1) d → ∃ t' d', Exec M inp adv coins b (t+1) d t' d' ∧ I k d' ∧
      t' ≤ t + 1 + c) :
    ∀ k t d, I k d → ∃ t' d', Exec M inp adv coins (.loop r b) t d t' d' ∧ I 0 d' ∧
      t' ≤ t + k * (c + 2) + 1 := by
  intro k t d hd
  obtain ⟨t', d', h, h0, ht⟩ := loop_pot (Φ := fun _ => 0) r b I c hI
    (fun k t d hd => by
      obtain ⟨t', d', h, h1, h2⟩ := hstep k t d hd
      exact ⟨t', d', h, h1, by simpa using h2⟩) k t d hd
  exact ⟨t', d', h, h0, by simpa using ht⟩

def seqs : List Stmt → Stmt
  | [] => .skip
  | p :: ps => .seq p (seqs ps)

def runIns (M : ℕ) (inp adv : List Bool) (l : List BitInstr) (d : DState) : DState :=
  l.foldl (basicEff M inp adv false) d

theorem basicEff_coin_irrel (c c' : Bool) (d : DState) (i : BitInstr) (h : isCoin i = false) :
    basicEff M inp adv c d i = basicEff M inp adv c' d i := by
  cases i <;> simp_all [basicEff, isCoin]

theorem exec_ins_list (l : List BitInstr) (hl : ∀ i ∈ l, isCoin i = false) :
    ∀ t d, Exec M inp adv coins (seqs (l.map .ins)) t d (t + l.length) (runIns M inp adv l d) := by
  induction l with
  | nil => intro t d; simpa [seqs, runIns] using Exec.skip (M := M) (input := inp) (advice := adv) (coins := coins) t d
  | cons i l ih =>
    intro t d
    have h1 := Exec.ins (M := M) (input := inp) (advice := adv) (coins := coins) i t d
    rw [basicEff_coin_irrel (coins t) false d i (hl i (by simp))] at h1
    have h2 := ih (fun j hj => hl j (by simp [hj])) (t+1) (basicEff M inp adv false d i)
    have : t + 1 + l.length = t + (i :: l).length := by simp; omega
    rw [this] at h2
    exact Exec.seq h1 h2

end

theorem mem_compile_coin (p : Stmt) (hp : NoCoin p) (o dst : ℕ) :
    BitInstr.coin dst ∉ p.compile o := by
  induction p generalizing o with
  | ins i => simp only [Stmt.compile, List.mem_singleton]; rintro rfl; simp [NoCoin, isCoin] at hp
  | seq p q ih1 ih2 => simp only [Stmt.compile, List.mem_append, not_or]; exact ⟨ih1 hp.1 _, ih2 hp.2 _⟩
  | ite r p q ih1 ih2 =>
    simp only [Stmt.compile, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨⟨by simp, ih2 hp.2 _⟩, by simp⟩, ih1 hp.1 _⟩
  | loop r b ih =>
    simp only [Stmt.compile, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨by simp, ih hp _⟩, by simp⟩
  | skip => simp [Stmt.compile]

theorem mkProgram_noCoins (q : ℕ) (p : Stmt) (hp : NoCoin p) : HasNoCoins (mkProgram q p) := by
  intro dst h
  simp only [mkProgram, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact mem_compile_coin p hp 0 dst h
  · cases h

end TST

open Classical
set_option autoImplicit false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

def I := Stmt.ins

def scanInit (B : ℕ) : Stmt :=
  seqs [I (.constant 0 1), I (.constant 1 0), I (.constant 2 0), I (.constant 4 0), I (.constant 5 2),
    I (.constant 6 0), I (.constant 7 B), I (.constant 9 5), I (.constant 10 1), I (.constant 11 1),
    I (.constant 13 (2 ^ B - 1)), I (.input 3 2)]

def dblR0 : Stmt := .loop 8 (.seq (I (.add 11 11 11)) (I (.dec 8)))

def lgInc (B : ℕ) : Stmt :=
  seqs [I (.inc 4), I (.copy 5 1), I (.dec 7),
    .ite 7 (seqs [I (.inc 6), I (.constant 7 B), I (.constant 8 B), dblR0]) .skip,
    I (.dec 9),
    .ite 9 (seqs [I (.constant 9 5), I (.add 10 10 10)]) .skip]

def scanBody (B : ℕ) : Stmt :=
  seqs [I (.inc 1), I (.inc 2), I (.dec 5), .ite 5 (lgInc B) .skip, I (.input 3 2)]

def scan (B : ℕ) : Stmt := .seq (scanInit B) (.loop 3 (scanBody B))

def tcomp : Stmt :=
  seqs [I (.constant 14 0), I (.copy 15 6), .loop 15 (.seq (I (.add 14 14 13)) (I (.dec 15)))]

def liftK : Stmt := seqs [I (.load 27 22), I (.band 27 27 26), I (.store 21 27), I (.inc 22), I (.inc 21)]

def liftC : Stmt :=
  seqs [I (.input 26 18), I (.add 18 18 19), I (.dec 19), I (.copy 22 11), I (.copy 25 20),
    .loop 25 (.seq liftK (I (.dec 25)))]

def liftBlock : Stmt := seqs [I (.copy 24 13), .loop 24 (.seq liftC (I (.dec 24))), I (.sub 20 21 11)]

def lift : Stmt :=
  seqs [I (.copy 27 11), I (.store 27 0), I (.constant 20 1), I (.copy 21 11), I (.inc 21), I (.copy 23 6),
    .loop 23 (.seq liftBlock (I (.dec 23)))]

def xorK : Stmt :=
  seqs [I (.load 27 22), I (.load 34 21), I (.bxor 27 27 34), I (.store 21 27), I (.inc 22), I (.inc 21)]

def xorRow : Stmt := seqs [I (.copy 22 31), I (.copy 21 11), I (.copy 25 11), .loop 25 (.seq xorK (I (.dec 25)))]

def redP : Stmt :=
  seqs [I (.load 27 29), I (.load 34 30), I (.band 27 27 34), .ite 27 .skip xorRow,
    I (.inc 29), I (.inc 30), I (.add 31 31 11)]

def reduce : Stmt :=
  seqs [I (.copy 28 11), I (.constant 29 0), I (.copy 30 11), I (.add 31 11 11), .loop 28 (.seq redP (I (.dec 28)))]

def cpK : Stmt := seqs [I (.load 27 22), I (.store 21 27), I (.inc 22), I (.inc 21)]

def insRow : Stmt :=
  seqs [I (.constant 32 1), I (.store 29 0), I (.copy 22 11), I (.copy 21 31), I (.copy 25 11),
    .loop 25 (.seq cpK (I (.dec 25)))]

def leadP : Stmt :=
  seqs [I (.load 34 30), I (.bxor 35 32 0), I (.band 36 35 34), .ite 36 .skip insRow,
    I (.inc 29), I (.inc 30), I (.add 31 31 11)]

def lead : Stmt :=
  seqs [I (.constant 32 0), I (.copy 28 11), I (.constant 29 0), I (.copy 30 11), I (.add 31 11 11),
    .loop 28 (.seq leadP (I (.dec 28))), .ite 32 (I (.constant 33 1)) .skip]

def col : Stmt :=
  seqs [I (.copy 18 17), I (.copy 19 1), I (.dec 19), I (.dec 19), lift, reduce, lead, I (.inc 17)]

def mainLoop : Stmt :=
  seqs [I (.constant 33 0), I (.copy 16 10), I (.add 17 1 14), .loop 16 (.seq col (I (.dec 16)))]

def prog (B : ℕ) : Stmt := seqs [scan B, tcomp, mainLoop, I (.emit 33)]

def testProg (B : ℕ) : BitProgram := mkProgram 4 (prog B)

end TST

open Classical
set_option autoImplicit false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

section
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}

theorem exec_skip_inv {t t' : ℕ} {d d' : DState} (h : Exec M inp adv coins .skip t d t' d') :
    t' = t ∧ d' = d := by
  cases h; exact ⟨rfl, rfl⟩

theorem exec_seqs_append (L R : List Stmt) {t t₁ t₂ : ℕ} {d d₁ d₂ : DState}
    (h1 : Exec M inp adv coins (seqs L) t d t₁ d₁) (h2 : Exec M inp adv coins (seqs R) t₁ d₁ t₂ d₂) :
    Exec M inp adv coins (seqs (L ++ R)) t d t₂ d₂ := by
  induction L generalizing t d with
  | nil => obtain ⟨rfl, rfl⟩ := exec_skip_inv h1; simpa using h2
  | cons p L ih =>
    cases h1 with
    | seq hp hL => exact Exec.seq hp (ih hL)

theorem exec_seqs_single {p : Stmt} {t t' : ℕ} {d d' : DState} (h : Exec M inp adv coins p t d t' d') :
    Exec M inp adv coins (seqs [p]) t d t' d' := Exec.seq h (Exec.skip _ _)

theorem exec_pre (l : List BitInstr) (hl : ∀ i ∈ l, isCoin i = false) (R : List Stmt) {t t₂ : ℕ}
    {d d₂ : DState} (h2 : Exec M inp adv coins (seqs R) (t + l.length) (runIns M inp adv l d) t₂ d₂) :
    Exec M inp adv coins (seqs (l.map Stmt.ins ++ R)) t d t₂ d₂ :=
  exec_seqs_append _ _ (exec_ins_list l hl t d) h2

end

theorem bit_mod (M : ℕ) (hM : 2 ≤ M) (b : Bool) : (if b = true then 1 else 0) % M = if b = true then 1 else 0 := by
  cases b <;> simp; exact Nat.mod_eq_of_lt (by omega)

theorem bit_mod2 (b : Bool) : (if b = true then 1 else 0) % 2 = 1 ↔ b = true := by
  cases b <;> simp

theorem bit_mod2' (b : Bool) : ((if b = true then 1 else 0) % 2 == 1) = b := by
  cases b <;> rfl

theorem and_bit (M : ℕ) (hM : 2 ≤ M) (a b : Bool) :
    (if (if a = true then 1 else 0) % 2 = 1 ∧ (if b = true then 1 else 0) % 2 = 1 then 1 else 0) % M =
      if (a && b) = true then 1 else 0 := by
  cases a <;> cases b <;> simp <;> exact Nat.mod_eq_of_lt (by omega)

theorem xor_bit (M : ℕ) (hM : 2 ≤ M) (a b : Bool) :
    (if ¬((if a = true then 1 else 0) % 2 = 1 ↔ (if b = true then 1 else 0) % 2 = 1) then 1 else 0) % M =
      if (xor a b) = true then 1 else 0 := by
  cases a <;> cases b <;> simp <;> exact Nat.mod_eq_of_lt (by omega)

theorem bit_ne_zero (b : Bool) : ((if b = true then 1 else 0) = 0) ↔ b = false := by
  cases b <;> simp

end TST

open Classical
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

theorem ite_mod2_beq (p : Prop) [Decidable p] : ((if p then 1 else 0) % 2 == 1) = decide p := by
  by_cases h : p <;> simp [h]

theorem ite_modM (M : ℕ) (hM : 2 ≤ M) (p : Prop) [Decidable p] : (if p then 1 else 0) % M = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]; exact Nat.mod_eq_of_lt (by omega)

theorem dec_val1 (M x : ℕ) (hx : x < M) (h1 : 1 ≤ x) : (x + M - 1) % M = x - 1 := by
  have : x + M - 1 = (x - 1) + M := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def bt (b : Bool) : ℕ := if b then 1 else 0

section
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}

theorem exec_seq_ins (l : List BitInstr) (i : BitInstr) (hl : ∀ j ∈ l ++ [i], isCoin j = false)
    (t : ℕ) (d : DState) :
    Exec M inp adv coins (.seq (seqs (l.map I)) (I i)) t d (t + l.length + 1) (runIns M inp adv (l ++ [i]) d) := by
  have h1 := exec_ins_list (M := M) (inp := inp) (adv := adv) (coins := coins) l
    (fun j hj => hl j (List.mem_append_left _ hj)) t d
  have h2 := Exec.ins (M := M) (input := inp) (advice := adv) (coins := coins) i (t + l.length)
    (runIns M inp adv l d)
  rw [basicEff_coin_irrel _ false _ _ (hl i (by simp))] at h2
  have : runIns M inp adv (l ++ [i]) d = basicEff M inp adv false (runIns M inp adv l d) i := by
    simp [runIns, List.foldl_append]
  rw [this]; exact Exec.seq h1 h2

theorem liftK_loop (hM : 2 ≤ M) (yb : Bool) (src0 dst0 L : ℕ) (mem0 : ℕ → Bool)
    (hsd : src0 + L ≤ dst0) (hdM : dst0 + L < M) :
    ∀ k t d, k ≤ L → d.reg 25 = k → d.reg 22 = src0 + (L - k) → d.reg 21 = dst0 + (L - k) →
      d.reg 26 = bt yb →
      (∀ a, d.mem a = if dst0 ≤ a ∧ a < dst0 + (L - k) then (mem0 (src0 + (a - dst0)) && yb) else mem0 a) →
      ∃ t' d', Exec M inp adv coins (.loop 25 (.seq liftK (I (.dec 25)))) t d t' d' ∧
        d'.reg 22 = src0 + L ∧ d'.reg 21 = dst0 + L ∧ d'.reg 25 = 0 ∧
        (∀ a, d'.mem a = if dst0 ≤ a ∧ a < dst0 + L then (mem0 (src0 + (a - dst0)) && yb) else mem0 a) ∧
        t' ≤ t + k * 8 + 1 := by
  intro k t d hk h25 h22 h21 h26 hmem
  obtain ⟨t', d', hE, ⟨hk', h25', h22', h21', h26', hmem'⟩, ht⟩ := loop_inv (M := M) (inp := inp) (adv := adv)
    (coins := coins) 25 _
    (fun k d => k ≤ L ∧ d.reg 25 = k ∧ d.reg 22 = src0 + (L - k) ∧ d.reg 21 = dst0 + (L - k) ∧
      d.reg 26 = bt yb ∧
      (∀ a, d.mem a = if dst0 ≤ a ∧ a < dst0 + (L - k) then (mem0 (src0 + (a - dst0)) && yb) else mem0 a))
    6 (fun k d h => h.2.1)
    (by
      rintro k t d ⟨hk, h25, h22, h21, h26, hmem⟩
      refine ⟨_, _, exec_seq_ins [.load 27 22, .band 27 27 26, .store 21 27, .inc 22, .inc 21] (.dec 25)
        (by decide) (t+1) d, ?_, by simp⟩
      have hrd : d.mem (src0 + (L - (k+1))) = mem0 (src0 + (L - (k+1))) := by
        rw [hmem]; rw [if_neg (by omega)]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp [runIns, basicEff, Function.update_apply, h25]
        exact Nat.mod_eq_of_lt (by omega)
      · simp [runIns, basicEff, Function.update_apply, h22]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [runIns, basicEff, Function.update_apply, h21]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [runIns, basicEff, Function.update_apply, h26]
      · intro a
        simp [runIns, basicEff, Function.update_apply, h21, h22, h26, bt, bit_mod M hM, ite_modM M hM, ite_mod2_beq]
        rw [hrd, hmem a]
        by_cases ha : a = dst0 + (L - (k + 1))
        · subst ha; rw [if_pos (by omega)]; simp; omega
        · rw [if_neg ha]; split_ifs <;> first | rfl | omega)
    k t d ⟨hk, h25, h22, h21, h26, hmem⟩
  refine ⟨t', d', hE, by rw [h22']; simp, by rw [h21']; simp, h25', fun a => by rw [hmem' a]; simp, by omega⟩
def lbF (w : ℕ) (y : ℕ → Bool) (b q : ℕ) : Bool :=
  decide (∀ b' < b, q / (w + 1) ^ b' % (w + 1) = 0 ∨ y (b' * w + q / (w + 1) ^ b' % (w + 1) - 1) = true)

theorem digit_mod (m b b' q : ℕ) (hm : 0 < m) (h : b' < b) : q % m ^ b / m ^ b' % m = q / m ^ b' % m := by
  have hpow : m ^ b = m ^ b' * (m * m ^ (b - b' - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hq : q / m ^ b' = q % m ^ b / m ^ b' + m * (m ^ (b - b' - 1) * (q / m ^ b)) := by
    conv_lhs => rw [← Nat.mod_add_div q (m ^ b), hpow]
    rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), ← hpow]; ring_nf
  rw [hq, Nat.add_mul_mod_self_left]

theorem lbF_step (w : ℕ) (y : ℕ → Bool) (b q : ℕ) (hq : q < (w + 1) * (w + 1) ^ b) :
    lbF w y (b + 1) q = (lbF w y b (q % (w + 1) ^ b) && (q / (w + 1) ^ b == 0 || y (b * w + q / (w + 1) ^ b - 1))) := by
  have hlt : q / (w + 1) ^ b < w + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; linarith
  have hd : q / (w + 1) ^ b % (w + 1) = q / (w + 1) ^ b := Nat.mod_eq_of_lt hlt
  unfold lbF
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun b' hb' => ?_, ?_⟩
    · rw [digit_mod _ _ _ _ (by omega) hb']; exact h b' (by omega)
    · have := h b (by omega); rw [hd] at this; exact this
  · rintro ⟨h1, h2⟩ b' hb'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
    · have := h1 b' hb'; rw [digit_mod _ _ _ _ (by omega) hb'] at this; exact this
    · rw [hd]; exact h2

theorem lbF_zero (w : ℕ) (y : ℕ → Bool) (q : ℕ) : lbF w y 0 q = true := by simp [lbF]

def adr (a0 e0 : ℕ) : ℕ → ℕ
  | 0 => a0
  | i + 1 => adr a0 e0 i + (e0 - i)

theorem adr_mono (a0 e0 : ℕ) {i j : ℕ} (h : i ≤ j) : adr a0 e0 i ≤ adr a0 e0 j := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (by simp [adr])

theorem mod_div_seg (R0 L c o : ℕ) (hL : 0 < L) (ho : o < L) :
    (R0 + c * L + o - R0) % L = o ∧ (R0 + c * L + o - R0) / L = c := by
  have : R0 + c * L + o - R0 = o + L * c := by rw [Nat.mul_comm]; omega
  rw [this]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]
  · rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt ho]; simp

theorem liftC_loop (hM : 2 ≤ M) (R0 L b w a0 e0 : ℕ) (memB : ℕ → Bool) (hL : 0 < L)
    (hRM : R0 + (w + 1) * L < M) (he : b * w + w ≤ e0) (he0 : e0 < M) (haM : adr a0 e0 (b * w + w) < M) :
    ∀ k t d, k ≤ w → d.reg 24 = k → d.reg 18 = adr a0 e0 (b * w + (w - k)) →
      d.reg 19 = e0 - (b * w + (w - k)) → d.reg 20 = L → d.reg 11 = R0 →
      d.reg 21 = R0 + (w - k + 1) * L →
      (∀ a, d.mem a = if R0 + L ≤ a ∧ a < R0 + (w - k + 1) * L then
          (memB (R0 + (a - R0) % L) && inp.getD (adr a0 e0 (b * w + (a - R0) / L - 1)) false) else memB a) →
      ∃ t' d', Exec M inp adv coins (.loop 24 (.seq liftC (I (.dec 24)))) t d t' d' ∧
        d'.reg 18 = adr a0 e0 (b * w + w) ∧ d'.reg 19 = e0 - (b * w + w) ∧ d'.reg 21 = R0 + (w + 1) * L ∧
        (∀ a, d'.mem a = if R0 + L ≤ a ∧ a < R0 + (w + 1) * L then
          (memB (R0 + (a - R0) % L) && inp.getD (adr a0 e0 (b * w + (a - R0) / L - 1)) false) else memB a) ∧
        t' ≤ t + k * (8 * L + 9) + 1 := by
  intro k t d hk h24 h18 h19 h20 h11 h21 hmem
  obtain ⟨t', d', hE, ⟨hk', h24', h18', h19', h20', h11', h21', hmem'⟩, ht⟩ := loop_inv (M := M) (inp := inp)
    (adv := adv) (coins := coins) 24 (.seq liftC (I (.dec 24)))
    (fun k d => k ≤ w ∧ d.reg 24 = k ∧ d.reg 18 = adr a0 e0 (b * w + (w - k)) ∧
      d.reg 19 = e0 - (b * w + (w - k)) ∧ d.reg 20 = L ∧ d.reg 11 = R0 ∧
      d.reg 21 = R0 + (w - k + 1) * L ∧
      (∀ a, d.mem a = if R0 + L ≤ a ∧ a < R0 + (w - k + 1) * L then
          (memB (R0 + (a - R0) % L) && inp.getD (adr a0 e0 (b * w + (a - R0) / L - 1)) false) else memB a))
    (8 * L + 7) (fun k d h => h.2.1)
    (by
      rintro k t d ⟨hk, h24, h18, h19, h20, h11, h21, hmem⟩
      set c := w - (k + 1) with hc
      have hcw : c + 1 ≤ w := by omega
      have hcL : (c + 1) * L + L ≤ (w + 1) * L := by
        calc (c + 1) * L + L = (c + 2) * L := by ring
          _ ≤ (w + 1) * L := Nat.mul_le_mul_right _ (by omega)
      have hL1 : L ≤ (c + 1) * L := Nat.le_mul_of_pos_left _ (by omega)
      have hadr : adr a0 e0 (b * w + c + 1) < M :=
        lt_of_le_of_lt (adr_mono a0 e0 (by omega)) haM
      have hR0M : R0 < M := by omega
      have hLM : L < M := by omega
      have h21M : R0 + (c + 1) * L < M := by omega
      set l : List BitInstr := [.input 26 18, .add 18 18 19, .dec 19, .copy 22 11, .copy 25 20]
      set d1 := runIns M inp adv l d with hd1
      have e18 : d1.reg 18 = adr a0 e0 (b * w + c + 1) := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h18, h19]
        rw [Nat.mod_eq_of_lt]; · simp [adr]
        simpa [adr] using hadr
      have e19 : d1.reg 19 = e0 - (b * w + c + 1) := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h19]
        rw [dec_val1 _ _ (by omega) (by omega)]; omega
      have e26 : d1.reg 26 = bt (inp.getD (adr a0 e0 (b * w + c)) false) := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h18, bt, ite_modM M hM]
      have e22 : d1.reg 22 = R0 := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega)
      have e25 : d1.reg 25 = L := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h20]; exact Nat.mod_eq_of_lt (by omega)
      have e21 : d1.reg 21 = R0 + (c + 1) * L := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h21]
      have e20 : d1.reg 20 = L := by simp [d1, l, runIns, basicEff, Function.update_apply, h20]
      have e11 : d1.reg 11 = R0 := by simp [d1, l, runIns, basicEff, Function.update_apply, h11]
      have e24 : d1.reg 24 = k + 1 := by simp [d1, l, runIns, basicEff, Function.update_apply, h24]
      have emem : d1.mem = d.mem := by simp [d1, l, runIns, basicEff]
      obtain ⟨t2, d2, hE2, f22, f21, f25, fmem, ft2⟩ := liftK_loop (M := M) (inp := inp) (adv := adv)
        (coins := coins) hM (inp.getD (adr a0 e0 (b * w + c)) false) R0 (R0 + (c + 1) * L) L d1.mem
        (by omega) (by omega) L (t + 1 + l.length) d1 le_rfl e25 (by simp [e22]) (by simp [e21]) e26
        (fun a => by simp)
      have n18 := hE2.reg_nw 18 (by simp [NW, liftK, seqs, I, wr])
      have n19 := hE2.reg_nw 19 (by simp [NW, liftK, seqs, I, wr])
      have n20 := hE2.reg_nw 20 (by simp [NW, liftK, seqs, I, wr])
      have n11 := hE2.reg_nw 11 (by simp [NW, liftK, seqs, I, wr])
      have n24 := hE2.reg_nw 24 (by simp [NW, liftK, seqs, I, wr])
      have hEc : Exec M inp adv coins liftC (t + 1) d t2 d2 :=
        exec_pre l (by decide) [_] (exec_seqs_single hE2)
      refine ⟨_, _, Exec.seq hEc (Exec.ins (.dec 24) _ _), ?_, ?_⟩
      swap
      · simp only [l, List.length] at ft2
        omega
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [basicEff, n24, e24]; exact Nat.mod_eq_of_lt (by omega)
      · simp [basicEff, n18, e18]; congr 1; omega
      · simp [basicEff, n19, e19]; omega
      · simp [basicEff, n20, e20]
      · simp [basicEff, n11, e11]
      · simp [basicEff, f21]; rw [show w - k = c + 1 by omega]; ring
      · intro a
        simp only [basicEff]
        rw [fmem a, emem]
        rw [show w - k = c + 1 by omega]
        clear * - hmem hL hcL hL1
        have hc2 : (c + 1 + 1) * L = (c + 1) * L + L := by ring
        by_cases ha1 : R0 + (c + 1) * L ≤ a ∧ a < R0 + (c + 1) * L + L
        · rw [if_pos ha1, hmem, if_neg (by omega), if_pos (by constructor <;> omega)]
          obtain ⟨o, ho, rfl⟩ : ∃ o, o < L ∧ a = R0 + (c + 1) * L + o := ⟨a - (R0 + (c + 1) * L), by omega, by omega⟩
          obtain ⟨m1, m2⟩ := mod_div_seg R0 L (c + 1) o hL ho
          rw [m1, m2, show R0 + (c + 1) * L + o - (R0 + (c + 1) * L) = o by omega]
          congr 3
        · rw [if_neg ha1, hmem]
          split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega))
    k t d ⟨hk, h24, h18, h19, h20, h11, h21, hmem⟩
  refine ⟨t', d', hE, by simpa using h18', by simpa using h19', by simpa using h21', fun a => by simpa using hmem' a, ht⟩

theorem seg_iff (R0 L X a : ℕ) (h : ¬(R0 + X ≤ a ∧ a < R0 + X + L)) :
    (R0 + L ≤ a ∧ a < R0 + X) ↔ (R0 + L ≤ a ∧ a < R0 + X + L) := by omega

theorem liftB_loop (hM : 2 ≤ M) (R0 s w a0 e0 : ℕ) (mem0 : ℕ → Bool) (hR0 : R0 = (w + 1) ^ s)
    (hRM : R0 + R0 < M) (hw : w < M) (hs : s < M) (he : s * w ≤ e0) (he0 : e0 < M) (haM : adr a0 e0 (s * w) < M) :
    ∀ k t d, k ≤ s → d.reg 23 = k → d.reg 20 = (w + 1) ^ (s - k) → d.reg 21 = R0 + (w + 1) ^ (s - k) →
      d.reg 18 = adr a0 e0 ((s - k) * w) → d.reg 19 = e0 - (s - k) * w → d.reg 11 = R0 → d.reg 13 = w →
      (∀ a, d.mem a = if R0 ≤ a ∧ a < R0 + (w + 1) ^ (s - k) then
          lbF w (fun i => inp.getD (adr a0 e0 i) false) (s - k) (a - R0) else mem0 a) →
      ∃ t' d', Exec M inp adv coins (.loop 23 (.seq liftBlock (I (.dec 23)))) t d t' d' ∧
        (∀ a, d'.mem a = if R0 ≤ a ∧ a < R0 + R0 then
          lbF w (fun i => inp.getD (adr a0 e0 i) false) s (a - R0) else mem0 a) ∧
        t' ≤ t + k * (w * (8 * R0 + 9) + 6) + 1 := by
  intro k t d hk h23 h20 h21 h18 h19 h11 h13 hmem
  have hR0pos : 0 < R0 := by rw [hR0]; positivity
  obtain ⟨t', d', hE, ⟨hk', h23', h20', h21', h18', h19', h11', h13', hmem'⟩, ht⟩ := loop_inv (M := M)
    (inp := inp) (adv := adv) (coins := coins) 23 (.seq liftBlock (I (.dec 23)))
    (fun k d => k ≤ s ∧ d.reg 23 = k ∧ d.reg 20 = (w + 1) ^ (s - k) ∧ d.reg 21 = R0 + (w + 1) ^ (s - k) ∧
      d.reg 18 = adr a0 e0 ((s - k) * w) ∧ d.reg 19 = e0 - (s - k) * w ∧ d.reg 11 = R0 ∧ d.reg 13 = w ∧
      (∀ a, d.mem a = if R0 ≤ a ∧ a < R0 + (w + 1) ^ (s - k) then
          lbF w (fun i => inp.getD (adr a0 e0 i) false) (s - k) (a - R0) else mem0 a))
    (w * (8 * R0 + 9) + 4) (fun k d h => h.2.1)
    (by
      rintro k t d ⟨hk, h23, h20, h21, h18, h19, h11, h13, hmem⟩
      set b := s - (k + 1) with hb
      set L := (w + 1) ^ b with hLdef
      have hL : 0 < L := by positivity
      have hLR : (w + 1) * L ≤ R0 := by
        rw [hR0, hLdef, ← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hsk : s - k = b + 1 := by omega
      set d1 := runIns M inp adv [.copy 24 13] d with hd1
      have hbw : b * w + w ≤ s * w := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨t2, d2, hE2, f18, f19, f21, fmem, ft2⟩ := liftC_loop (M := M) (inp := inp) (adv := adv)
        (coins := coins) hM R0 L b w a0 e0 d.mem hL (by omega) (by omega) he0
        (lt_of_le_of_lt (adr_mono a0 e0 hbw) haM) w (t + 1 + 1) d1 le_rfl
        (by simp [d1, runIns, basicEff, h13]; exact Nat.mod_eq_of_lt hw)
        (by simp [d1, runIns, basicEff, Function.update_apply, h18])
        (by simp [d1, runIns, basicEff, Function.update_apply, h19])
        (by simp [d1, runIns, basicEff, Function.update_apply, h20, L, b])
        (by simp [d1, runIns, basicEff, Function.update_apply, h11])
        (by simp [d1, runIns, basicEff, Function.update_apply, h21, L, b])
        (by intro a; simp [d1, runIns, basicEff])
      have nw : ∀ r, r ≠ 18 → r ≠ 19 → r ≠ 21 → r ≠ 22 → r ≠ 24 → r ≠ 25 → r ≠ 26 → r ≠ 27 → d2.reg r = d1.reg r := by
        intro r h1 h2 h3 h4 h5 h6 h7 h8
        exact hE2.reg_nw r (by simp [NW, liftC, liftK, seqs, I, wr]; omega)
      have hsub := Exec.ins (M := M) (input := inp) (advice := adv) (coins := coins) (.sub 20 21 11) t2 d2
      have hEb : Exec M inp adv coins liftBlock (t + 1) d (t2 + 1) _ :=
        exec_pre [.copy 24 13] (by decide) [_, _] (Exec.seq hE2 (exec_seqs_single hsub))
      have hLR' : L ≤ R0 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hLR
      have hwL : w * (8 * L + 9) ≤ w * (8 * R0 + 9) := Nat.mul_le_mul_left _ (by omega)
      refine ⟨_, _, Exec.seq hEb (Exec.ins (.dec 23) _ _), ?_, by omega⟩
      have g11 : d2.reg 11 = R0 := by rw [nw 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [d1, runIns, basicEff, Function.update_apply, h11]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [basicEff, Function.update_apply]
        rw [nw 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        simp [d1, runIns, basicEff, Function.update_apply, h23]; exact Nat.mod_eq_of_lt (by omega)
      · simp [basicEff, Function.update_apply, f21, g11]
        rw [hsk, pow_succ', ← hLdef]
        rw [show R0 + (w + 1) * L + M - R0 = (w + 1) * L + M by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · simp [basicEff, Function.update_apply, f21]; rw [hsk, pow_succ']
      · simp [basicEff, Function.update_apply, f18]; rw [hsk, Nat.succ_mul]
      · simp [basicEff, Function.update_apply, f19]; rw [hsk, Nat.succ_mul]
      · simp [basicEff, Function.update_apply, g11]
      · simp [basicEff, Function.update_apply]
        rw [nw 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        simp [d1, runIns, basicEff, Function.update_apply, h13]
      · intro a
        simp only [basicEff]
        rw [fmem a, hsk, pow_succ', ← hLdef]
        have hL1 : L ≤ (w + 1) * L := Nat.le_mul_of_pos_left _ (by omega)
        clear * - hmem hL hL1 hLdef
        by_cases h1 : R0 + L ≤ a ∧ a < R0 + (w + 1) * L
        · have hm : (a - R0) % L < L := Nat.mod_lt _ hL
          have hdv : 1 ≤ (a - R0) / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
          rw [if_pos h1, if_pos ⟨by omega, h1.2⟩, hmem, if_pos ⟨by omega, by omega⟩,
            lbF_step w _ b (a - R0) (by rw [← hLdef]; omega), ← hLdef, show R0 + (a - R0) % L - R0 = (a - R0) % L by omega]
          have : ((a - R0) / L == 0) = false := by simp; omega
          rw [this]; simp
        · rw [if_neg h1]
          by_cases h2 : R0 ≤ a ∧ a < R0 + L
          · rw [hmem, if_pos h2, if_pos ⟨h2.1, by omega⟩, lbF_step w _ b (a - R0) (by rw [← hLdef]; omega), ← hLdef,
              Nat.mod_eq_of_lt (by omega : a - R0 < L), Nat.div_eq_of_lt (by omega : a - R0 < L)]
            simp
          · rw [hmem, if_neg h2, if_neg (by omega)])
    k t d ⟨hk, h23, h20, h21, h18, h19, h11, h13, hmem⟩
  refine ⟨t', d', hE, fun a => ?_, ht⟩
  rw [hmem' a, Nat.sub_zero, ← hR0]

theorem lift_exec (hM : 2 ≤ M) (R0 s w a0 e0 : ℕ) (hR0 : R0 = (w + 1) ^ s)
    (hRM : R0 + R0 < M) (hw : w < M) (hs : s < M) (he : s * w ≤ e0) (he0 : e0 < M)
    (haM : adr a0 e0 (s * w) < M) (t : ℕ) (d : DState) (h0 : d.reg 0 = 1) (h11 : d.reg 11 = R0)
    (h13 : d.reg 13 = w) (h6 : d.reg 6 = s) (h18 : d.reg 18 = a0) (h19 : d.reg 19 = e0) :
    ∃ t' d', Exec M inp adv coins lift t d t' d' ∧
      (∀ a, d'.mem a = if R0 ≤ a ∧ a < R0 + R0 then
          lbF w (fun i => inp.getD (adr a0 e0 i) false) s (a - R0) else d.mem a) ∧
      t' ≤ t + s * (w * (8 * R0 + 9) + 6) + 7 := by
  have hR0pos : 0 < R0 := by rw [hR0]; positivity
  set l : List BitInstr := [.copy 27 11, .store 27 0, .constant 20 1, .copy 21 11, .inc 21, .copy 23 6]
  set d1 := runIns M inp adv l d with hd1
  obtain ⟨t2, d2, hE2, f, ft⟩ := liftB_loop (M := M) (inp := inp) (adv := adv) (coins := coins) hM R0 s w a0 e0
    d.mem hR0 hRM hw hs he he0 haM s (t + l.length) d1 le_rfl
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h6]; exact Nat.mod_eq_of_lt hs)
    (by simp [d1, l, runIns, basicEff, Function.update_apply]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; rw [Nat.mod_eq_of_lt (by omega)])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h18, adr])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h19])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h13])
    (by
      intro a
      simp [d1, l, runIns, basicEff, Function.update_apply, h11, h0, Nat.mod_eq_of_lt (show R0 < M by omega),
        Nat.mod_eq_of_lt (show 1 < M by omega), lbF_zero]
      by_cases ha : a = R0
      · subst ha; simp
      · simp [ha]; intro h1 h2; omega)
  refine ⟨t2, d2, exec_pre l (by decide) [_] (exec_seqs_single hE2), f, ?_⟩
  simp only [l, List.length] at ft; omega
end
end TST

open Classical
set_option autoImplicit false

namespace TST

def redStep (R0 : ℕ) (m : ℕ → Bool) (p : ℕ) : ℕ → Bool :=
  if m p && m (R0 + p) then
    (fun a => if R0 ≤ a ∧ a < R0 + R0 then xor (m a) (m ((p + 2) * R0 + (a - R0))) else m a)
  else m

def redF (R0 : ℕ) (m : ℕ → Bool) : ℕ → (ℕ → Bool)
  | 0 => m
  | p + 1 => redStep R0 (redF R0 m p) p

def insAt (R0 : ℕ) (m : ℕ → Bool) (p : ℕ) : ℕ → Bool :=
  fun a => if a = p then true
    else if (p + 2) * R0 ≤ a ∧ a < (p + 2) * R0 + R0 then m (R0 + (a - (p + 2) * R0)) else m a

def leadStep (R0 : ℕ) (st : Bool × (ℕ → Bool)) (p : ℕ) : Bool × (ℕ → Bool) :=
  if !st.1 && st.2 (R0 + p) then (true, insAt R0 st.2 p) else st

def leadF (R0 : ℕ) (st : Bool × (ℕ → Bool)) : ℕ → Bool × (ℕ → Bool)
  | 0 => st
  | p + 1 => leadStep R0 (leadF R0 st p) p

def vec (R0 : ℕ) (f : ℕ → Bool) : Fin R0 → ZMod 2 := fun k => if f k.val then 1 else 0

def rowOf (R0 : ℕ) (m : ℕ → Bool) (p : ℕ) : ℕ → Bool := fun k => m ((p + 2) * R0 + k)
def vOf (R0 : ℕ) (m : ℕ → Bool) : ℕ → Bool := fun k => m (R0 + k)

def pivSet (R0 : ℕ) (m : ℕ → Bool) : Finset ℕ := (Finset.range R0).filter (fun p => m p = true)

def rowSpan (R0 : ℕ) (m : ℕ → Bool) : Submodule (ZMod 2) (Fin R0 → ZMod 2) :=
  Submodule.span (ZMod 2) ((fun p => vec R0 (rowOf R0 m p)) '' (pivSet R0 m : Set ℕ))

def colSpan (R0 j : ℕ) (w : ℕ → ℕ → Bool) : Submodule (ZMod 2) (Fin R0 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun i : Fin j => vec R0 (w i.val)))

structure TabInv (R0 j : ℕ) (w : ℕ → ℕ → Bool) (m : ℕ → Bool) (dep : Bool) : Prop where
  lead : ∀ p ∈ pivSet R0 m, rowOf R0 m p p = true ∧ ∀ q < p, rowOf R0 m p q = false
  span : rowSpan R0 m = colSpan R0 j w
  card : (pivSet R0 m).card ≤ j
  dep : dep = !decide (LinearIndependent (ZMod 2) (fun i : Fin j => vec R0 (w i.val)))

theorem tabInv_zero (R0 : ℕ) (w : ℕ → ℕ → Bool) (m : ℕ → Bool) (hm : ∀ p < R0, m p = false) :
    TabInv R0 0 w m false := by
  have hP : pivSet R0 m = ∅ := by
    ext p; simp only [pivSet, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    intro ⟨h1, h2⟩; rw [hm p h1] at h2; exact absurd h2 (by simp)
  refine ⟨by simp [hP], ?_, by simp [hP], ?_⟩
  · simp only [rowSpan, colSpan, hP, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
    rw [Set.range_eq_empty, Submodule.span_empty]
  · simp [linearIndependent_empty_type]

theorem redF_outside (R0 : ℕ) (m : ℕ → Bool) (p a : ℕ) (ha : ¬ (R0 ≤ a ∧ a < R0 + R0)) :
    redF R0 m p a = m a := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [redF, redStep]
    split_ifs <;> simp_all

theorem vec_xor (R0 : ℕ) (f g : ℕ → Bool) :
    vec R0 (fun k => xor (f k) (g k)) = vec R0 f + vec R0 g := by
  funext k; simp only [vec, Pi.add_apply]
  rcases Bool.eq_false_or_eq_true (f k.val) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (g k.val) with h2 | h2 <;> simp [h1, h2] <;> decide

theorem redF_spec (R0 : ℕ) (m : ℕ → Bool) (hlead : ∀ p ∈ pivSet R0 m, ∀ q < p, rowOf R0 m p q = false)
    (hlead' : ∀ p ∈ pivSet R0 m, rowOf R0 m p p = true) (P : ℕ) (hP : P ≤ R0) :
    vec R0 (vOf R0 (redF R0 m P)) - vec R0 (vOf R0 m) ∈ rowSpan R0 m ∧
    ∀ q < P, q ∈ pivSet R0 m → vOf R0 (redF R0 m P) q = false := by
  induction P with
  | zero => simp [redF]
  | succ P ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hpiv : redF R0 m P P = m P := redF_outside R0 m P P (by omega)
    have hrow : ∀ k, k < R0 → redF R0 m P ((P + 2) * R0 + k) = m ((P + 2) * R0 + k) := by
      intro k hk; apply redF_outside; intro h; nlinarith
    simp only [redF, redStep]
    by_cases hc : (redF R0 m P P && redF R0 m P (R0 + P)) = true
    · rw [if_pos hc]
      have hPp : P ∈ pivSet R0 m := by
        simp only [pivSet, Finset.mem_filter, Finset.mem_range]
        simp only [Bool.and_eq_true] at hc; rw [hpiv] at hc; exact ⟨by omega, hc.1⟩
      have hv : vOf R0 (fun a => if R0 ≤ a ∧ a < R0 + R0 then
            xor (redF R0 m P a) (redF R0 m P ((P + 2) * R0 + (a - R0))) else redF R0 m P a) =
          fun k => if k < R0 then xor (vOf R0 (redF R0 m P) k) (rowOf R0 m P k) else vOf R0 (redF R0 m P) k := by
        funext k; simp only [vOf, rowOf]
        by_cases hk : k < R0
        · rw [if_pos ⟨by omega, by omega⟩, if_pos hk, Nat.add_sub_cancel_left, hrow k hk]
        · rw [if_neg (by omega), if_neg hk]
      rw [hv]
      constructor
      · have : vec R0 (fun k => if k < R0 then xor (vOf R0 (redF R0 m P) k) (rowOf R0 m P k)
              else vOf R0 (redF R0 m P) k) = vec R0 (vOf R0 (redF R0 m P)) + vec R0 (rowOf R0 m P) := by
          rw [← vec_xor]; funext k; simp [vec, k.isLt]
        rw [this, add_sub_right_comm]
        exact Submodule.add_mem _ ih1 (Submodule.subset_span ⟨P, hPp, rfl⟩)
      · intro q hq hqP
        by_cases hqlt : q < P
        · dsimp only; rw [if_pos (by omega), ih2 q hqlt hqP, hlead P hPp q hqlt]; rfl
        · have : q = P := by omega
          subst this
          dsimp only; rw [if_pos (by omega)]
          simp only [Bool.and_eq_true] at hc
          rw [show vOf R0 (redF R0 m q) q = redF R0 m q (R0 + q) from rfl, hc.2, hlead' q hPp]; rfl
    · rw [if_neg hc]
      refine ⟨ih1, ?_⟩
      intro q hq hqP
      by_cases hqlt : q < P
      · exact ih2 q hqlt hqP
      · have : q = P := by omega
        subst this
        simp only [Bool.and_eq_true, not_and] at hc
        have hm : m q = true := by simp [pivSet] at hqP; exact hqP.2
        rw [hpiv] at hc
        simpa [vOf] using hc hm

theorem span_vanish_zero (R0 : ℕ) (m : ℕ → Bool)
    (hlead : ∀ p ∈ pivSet R0 m, rowOf R0 m p p = true ∧ ∀ q < p, rowOf R0 m p q = false)
    (u : Fin R0 → ZMod 2) (hu : u ∈ rowSpan R0 m)
    (hz : ∀ q : Fin R0, q.val ∈ pivSet R0 m → u q = 0) : u = 0 := by
  have hu' : u ∈ Submodule.span (ZMod 2)
      (Set.range (fun p : (pivSet R0 m) => vec R0 (rowOf R0 m p.val))) := by
    have : ((fun p => vec R0 (rowOf R0 m p)) '' (pivSet R0 m : Set ℕ)) =
        Set.range (fun p : (pivSet R0 m) => vec R0 (rowOf R0 m p.val)) := by
      ext x; simp
    rw [rowSpan, this] at hu; exact hu
  rw [Submodule.mem_span_range_iff_exists_fun] at hu'
  obtain ⟨c, hc⟩ := hu'
  have hR : ∀ p ∈ pivSet R0 m, p < R0 := by intro p hp; simp [pivSet] at hp; exact hp.1

  have hc0 : ∀ N, ∀ p : (pivSet R0 m), p.val < N → c p = 0 := by
    intro N
    induction N with
    | zero => intro p hp; omega
    | succ N ih =>
      intro p hp
      by_cases hpN : p.val < N
      · exact ih p hpN
      have hpv : p.val = N := by omega
      have := hz ⟨p.val, hR _ p.2⟩ p.2
      rw [← hc] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [Finset.sum_eq_single p] at this
      · simpa [vec, (hlead p.val p.2).1] using this
      · intro b _ hbp
        by_cases hb : b.val < N
        · rw [ih b hb]; simp
        · have hlt : p.val < b.val := by
            have : b.val ≠ p.val := fun h => hbp (Subtype.ext h)
            omega
          simp [vec, (hlead b.val b.2).2 p.val hlt]
      · simp
  rw [← hc]
  have : ∀ p, c p = 0 := fun p => hc0 (p.val + 1) p (by omega)
  simp [this]

theorem leadF_spec (R0 : ℕ) (m : ℕ → Bool) (P : ℕ) (hP : P ≤ R0) :
    (leadF R0 (false, m) P).1 = false ∧ (∀ q < P, m (R0 + q) = false) ∧ (leadF R0 (false, m) P).2 = m ∨
    (leadF R0 (false, m) P).1 = true ∧ ∃ p < P, m (R0 + p) = true ∧ (∀ q < p, m (R0 + q) = false) ∧
      (leadF R0 (false, m) P).2 = insAt R0 m p := by
  induction P with
  | zero => left; simp [leadF]
  | succ P ih =>
    have hS : leadF R0 (false, m) (P + 1) = leadStep R0 (leadF R0 (false, m) P) P := rfl
    rcases ih (by omega) with ⟨h1, h2, h3⟩ | ⟨h1, p, hp, h2, h3, h4⟩
    · have hst : leadF R0 (false, m) P = (false, m) := Prod.ext h1 h3
      rw [hS, hst]
      by_cases hm : m (R0 + P) = true
      · right; simp only [leadStep, hm, Bool.not_false, Bool.and_self, if_true]
        exact ⟨by simp, P, by omega, hm, h2, by simp⟩
      · left; simp only [leadStep, Bool.not_false, Bool.true_and, hm, if_false, Bool.false_eq_true]
        refine ⟨by simp, ?_, by simp⟩
        intro q hq; by_cases hqP : q < P
        · exact h2 q hqP
        · have : q = P := by omega
          subst this; simpa using hm
    · have hst : leadF R0 (false, m) P = (true, insAt R0 m p) := Prod.ext h1 h4
      right; rw [hS, hst]
      simp only [leadStep, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
      exact ⟨by simp, p, by omega, h2, h3, by simp⟩

theorem insAt_lt (R0 : ℕ) (m : ℕ → Bool) (p a : ℕ) (hp : p < R0) (ha : a < (p + 2) * R0) (hap : a ≠ p) :
    insAt R0 m p a = m a := by
  simp only [insAt, if_neg hap]; rw [if_neg (by omega)]

theorem column_step (R0 j : ℕ) (w : ℕ → ℕ → Bool) (m : ℕ → Bool) (dep : Bool)
    (hT : TabInv R0 j w m dep) (hV : ∀ k < R0, m (R0 + k) = w j k) :
    TabInv R0 (j + 1) w (leadF R0 (false, redF R0 m R0) R0).2
      (dep || !(leadF R0 (false, redF R0 m R0) R0).1) := by
  set m1 := redF R0 m R0 with hm1

  have hpiv1 : pivSet R0 m1 = pivSet R0 m := by
    ext p; simp only [pivSet, Finset.mem_filter, Finset.mem_range, m1]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;>
      [rwa [redF_outside R0 m R0 p (by omega)] at h2; rwa [redF_outside R0 m R0 p (by omega)]]
  have hrow1 : ∀ p < R0, ∀ k < R0, rowOf R0 m1 p k = rowOf R0 m p k := by
    intro p hp k hk; simp only [rowOf, m1]; apply redF_outside; intro h; nlinarith
  have hvec_row : ∀ p < R0, vec R0 (rowOf R0 m1 p) = vec R0 (rowOf R0 m p) := by
    intro p hp; funext k; simp [vec, hrow1 p hp k k.isLt]
  have hrs1 : rowSpan R0 m1 = rowSpan R0 m := by
    simp only [rowSpan, hpiv1]
    congr 1
    apply Set.image_congr
    intro p hp; exact hvec_row p (by simp [pivSet] at hp; exact hp.1)
  have hR : ∀ p ∈ pivSet R0 m, p < R0 := by intro p hp; simp [pivSet] at hp; exact hp.1
  obtain ⟨hdiff, hvan⟩ := redF_spec R0 m (fun p hp => (hT.lead p hp).2) (fun p hp => (hT.lead p hp).1) R0 le_rfl
  have hwj : vec R0 (vOf R0 m) = vec R0 (w j) := by funext k; simp [vec, vOf, hV k k.isLt]
  rw [hwj] at hdiff

  have hcs : colSpan R0 (j + 1) w = colSpan R0 j w ⊔ Submodule.span (ZMod 2) {vec R0 (w j)} := by
    simp only [colSpan]
    rw [← Submodule.span_union]
    congr 1
    ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < j
      · left; exact ⟨⟨i.val, hi⟩, rfl⟩
      · right; have : i.val = j := by omega
        rw [this]
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨⟨i.val, by omega⟩, rfl⟩
      · exact ⟨⟨j, by omega⟩, rfl⟩
  have hsnoc : (fun i : Fin (j + 1) => vec R0 (w i.val)) =
      Fin.snoc (fun i : Fin j => vec R0 (w i.val)) (vec R0 (w j)) := by
    funext i
    by_cases hi : i.val < j
    · have : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
      rw [this, Fin.snoc_castSucc]; rfl
    · have : i = Fin.last j := Fin.ext (by simp; omega)
      rw [this, Fin.snoc_last]; simp
  set V' := vOf R0 m1
  rcases leadF_spec R0 m1 R0 le_rfl with ⟨hf, hz, hm2⟩ | ⟨hf, p, hp, hVp, hVlt, hm2⟩
  · 
    rw [hf, hm2]
    have hV0 : vec R0 V' = 0 := by funext k; simp [vec, V', vOf, hz k.val k.isLt]
    have hwin : vec R0 (w j) ∈ colSpan R0 j w := by
      rw [← hT.span]
      have : vec R0 (w j) = -(vec R0 V' - vec R0 (w j)) := by rw [hV0]; ring
      rw [this]; exact Submodule.neg_mem _ hdiff
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpiv1]; intro p hp; rw [hrow1 p (hR p hp) p (hR p hp)]
      exact ⟨(hT.lead p hp).1, fun q hq => by rw [hrow1 p (hR p hp) q (lt_trans hq (hR p hp))]; exact (hT.lead p hp).2 q hq⟩
    · rw [hrs1, hT.span, hcs]; symm; rw [sup_eq_left, Submodule.span_le, Set.singleton_subset_iff]; exact hwin
    · rw [hpiv1]; exact le_trans hT.card (Nat.le_succ j)
    · simp only [Bool.not_false, Bool.or_true]
      rw [hsnoc, linearIndependent_finSnoc]
      simp [colSpan] at hwin; simp [hwin]
  · 
    rw [hf, hm2]
    have hpnot : p ∉ pivSet R0 m := by
      intro hpm
      have := hvan p hp hpm
      have h' : m1 (R0 + p) = false := this
      rw [h'] at hVp; exact absurd hVp (by simp)
    have hpivN : pivSet R0 (insAt R0 m1 p) = insert p (pivSet R0 m) := by
      apply Finset.ext; intro q
      simp only [pivSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      by_cases hqp : q = p
      · subst hqp; simp [insAt, hp]
      · have hq1 : ∀ hq : q < R0, insAt R0 m1 p q = m q := by
          intro hq
          have h2 : R0 ≤ (p + 2) * R0 := Nat.le_mul_of_pos_left _ (by omega)
          simp only [insAt, if_neg hqp]; rw [if_neg (by omega)]
          exact redF_outside R0 m R0 q (by omega)
        constructor
        · rintro ⟨hq, h⟩; right; exact ⟨hq, by rw [← hq1 hq]; exact h⟩
        · rintro (h | ⟨hq, h⟩)
          · exact absurd h hqp
          · exact ⟨hq, by rw [hq1 hq]; exact h⟩

    have hrowN_old : ∀ q ∈ pivSet R0 m, ∀ k < R0, rowOf R0 (insAt R0 m1 p) q k = rowOf R0 m q k := by
      intro q hq k hk
      have hqR := hR q hq
      have hqp : q ≠ p := fun h => hpnot (h ▸ hq)
      have h2 : R0 ≤ (q + 2) * R0 := Nat.le_mul_of_pos_left _ (by omega)
      simp only [rowOf, insAt]
      rw [if_neg (by omega)]
      rw [if_neg]
      · exact hrow1 q hqR k hk
      · intro ⟨h1, h2⟩
        rcases Nat.lt_or_gt_of_ne hqp with h | h
        · have : (q + 2) * R0 + R0 ≤ (p + 2) * R0 := by nlinarith
          omega
        · have : (p + 2) * R0 + R0 ≤ (q + 2) * R0 := by nlinarith
          omega
    have hrowN_new : ∀ k < R0, rowOf R0 (insAt R0 m1 p) p k = V' k := by
      intro k hk; simp only [rowOf, insAt, V', vOf]
      rw [if_neg (by nlinarith), if_pos ⟨by omega, by omega⟩]; congr 2; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpivN]; intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · rw [hrowN_new q hp]; refine ⟨hVp, fun r hr => ?_⟩; rw [hrowN_new r (by omega)]; exact hVlt r hr
      · rw [hrowN_old q hq q (hR q hq)]
        exact ⟨(hT.lead q hq).1, fun r hr => by rw [hrowN_old q hq r (by have := hR q hq; omega)]; exact (hT.lead q hq).2 r hr⟩
    · 
      have hvN : vec R0 (rowOf R0 (insAt R0 m1 p) p) = vec R0 V' := by
        funext k; simp [vec, hrowN_new k.val k.isLt]
      have hrsN : rowSpan R0 (insAt R0 m1 p) = rowSpan R0 m ⊔ Submodule.span (ZMod 2) {vec R0 V'} := by
        simp only [rowSpan, hpivN, Finset.coe_insert, Set.image_insert_eq]
        rw [Set.insert_eq, Submodule.span_union, sup_comm, hvN]
        congr 2
        apply Set.image_congr
        intro q hq; funext k; simp [vec, hrowN_old q hq k.val k.isLt]
      rw [hrsN, hcs, ← hT.span]
      apply le_antisymm
      · apply sup_le le_sup_left
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have : vec R0 V' = (vec R0 V' - vec R0 (w j)) + vec R0 (w j) := by ring
        rw [this]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
      · apply sup_le le_sup_left
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have : vec R0 (w j) = vec R0 V' - (vec R0 V' - vec R0 (w j)) := by ring
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
          (Submodule.mem_sup_left hdiff)
    · rw [hpivN, Finset.card_insert_of_notMem hpnot]; exact Nat.succ_le_succ hT.card
    · simp only [Bool.not_true, Bool.or_false]
      rw [hT.dep, hsnoc, linearIndependent_finSnoc]
      by_cases hli : LinearIndependent (ZMod 2) (fun i : Fin j => vec R0 (w i.val))
      · have hnot : vec R0 (w j) ∉ Submodule.span (ZMod 2) (Set.range (fun i : Fin j => vec R0 (w i.val))) := by
          intro hin
          have hin' : vec R0 V' ∈ rowSpan R0 m := by
            have : vec R0 V' = (vec R0 V' - vec R0 (w j)) + vec R0 (w j) := by ring
            rw [this]; refine Submodule.add_mem _ hdiff ?_
            rw [hT.span]; exact hin
          have h0 := span_vanish_zero R0 m hT.lead _ hin' (by
            intro q hq; simp only [vec]; rw [hvan q.val q.isLt hq]; rfl)
          have : vec R0 V' ⟨p, hp⟩ = 1 := by
            simp only [vec]; rw [if_pos (show V' p = true from hVp)]
          rw [h0] at this; simp at this
        simp only [eq_true hli, eq_true hnot, and_self]
      · simp [hli]

end TST

open Classical
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

section
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}

theorem xorK_loop (hM : 2 ≤ M) (src0 dst0 L : ℕ) (mem0 : ℕ → Bool)
    (hsd : dst0 + L ≤ src0) (hdM : src0 + L < M) :
    ∀ k t d, k ≤ L → d.reg 25 = k → d.reg 22 = src0 + (L - k) → d.reg 21 = dst0 + (L - k) →
      (∀ a, d.mem a = if dst0 ≤ a ∧ a < dst0 + (L - k) then xor (mem0 a) (mem0 (src0 + (a - dst0))) else mem0 a) →
      ∃ t' d', Exec M inp adv coins (.loop 25 (.seq xorK (I (.dec 25)))) t d t' d' ∧
        (∀ a, d'.mem a = if dst0 ≤ a ∧ a < dst0 + L then xor (mem0 a) (mem0 (src0 + (a - dst0))) else mem0 a) ∧
        t' ≤ t + k * 9 + 1 := by
  intro k t d hk h25 h22 h21 hmem
  obtain ⟨t', d', hE, ⟨hk', h25', h22', h21', hmem'⟩, ht⟩ := loop_inv (M := M) (inp := inp) (adv := adv)
    (coins := coins) 25 (.seq xorK (I (.dec 25)))
    (fun k d => k ≤ L ∧ d.reg 25 = k ∧ d.reg 22 = src0 + (L - k) ∧ d.reg 21 = dst0 + (L - k) ∧
      (∀ a, d.mem a = if dst0 ≤ a ∧ a < dst0 + (L - k) then xor (mem0 a) (mem0 (src0 + (a - dst0))) else mem0 a))
    7 (fun k d h => h.2.1)
    (by
      rintro k t d ⟨hk, h25, h22, h21, hmem⟩
      refine ⟨_, _, exec_seq_ins [.load 27 22, .load 34 21, .bxor 27 27 34, .store 21 27, .inc 22, .inc 21]
        (.dec 25) (by decide) (t+1) d, ?_, by simp⟩
      have hrs : d.mem (src0 + (L - (k+1))) = mem0 (src0 + (L - (k+1))) := by
        rw [hmem]; rw [if_neg (by omega)]
      have hrd : d.mem (dst0 + (L - (k+1))) = mem0 (dst0 + (L - (k+1))) := by
        rw [hmem]; rw [if_neg (by omega)]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · simp [runIns, basicEff, Function.update_apply, h25]
        exact Nat.mod_eq_of_lt (by omega)
      · simp [runIns, basicEff, Function.update_apply, h22]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [runIns, basicEff, Function.update_apply, h21]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · intro a
        simp [runIns, basicEff, Function.update_apply, h21, h22, bt, bit_mod M hM, ite_modM M hM, ite_mod2_beq]
        rw [hrs, hrd, hmem a]
        by_cases ha : a = dst0 + (L - (k + 1))
        · subst ha; rw [if_pos (by omega)]
          rw [show dst0 + (L - (k + 1)) - dst0 = L - (k + 1) by omega]
          cases mem0 (src0 + (L - (k + 1))) <;> cases mem0 (dst0 + (L - (k + 1))) <;>
            simp [Nat.mod_eq_of_lt (show 1 < M by omega)] <;> omega
        · rw [if_neg ha]; split_ifs <;> first | rfl | omega)
    k t d ⟨hk, h25, h22, h21, hmem⟩
  refine ⟨t', d', hE, fun a => by rw [hmem' a]; simp, by omega⟩

theorem xorRow_exec (hM : 2 ≤ M) (R0 p : ℕ) (hp : p < R0) (hRM : (R0 + 2) * R0 < M) (t : ℕ) (d : DState)
    (h31 : d.reg 31 = (p + 2) * R0) (h11 : d.reg 11 = R0) :
    ∃ t' d', Exec M inp adv coins xorRow t d t' d' ∧
      d'.mem = (fun a => if R0 ≤ a ∧ a < R0 + R0 then xor (d.mem a) (d.mem ((p + 2) * R0 + (a - R0))) else d.mem a) ∧
      t' ≤ t + R0 * 9 + 4 := by
  have h2 : 2 * R0 ≤ (p + 2) * R0 := Nat.mul_le_mul_right _ (by omega)
  have h3 : (p + 2) * R0 + R0 ≤ (R0 + 2) * R0 := by
    calc (p + 2) * R0 + R0 = (p + 3) * R0 := by ring
      _ ≤ (R0 + 2) * R0 := Nat.mul_le_mul_right _ (by omega)
  set l : List BitInstr := [.copy 22 31, .copy 21 11, .copy 25 11]
  set d1 := runIns M inp adv l d
  obtain ⟨t2, d2, hE2, f, ft⟩ := xorK_loop (M := M) (inp := inp) (adv := adv) (coins := coins) hM
    ((p + 2) * R0) R0 R0 d.mem (by omega) (by omega) R0 (t + l.length) d1 le_rfl
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h31]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by intro a; simp [d1, l, runIns, basicEff])
  refine ⟨t2, d2, exec_pre l (by decide) [_] (exec_seqs_single hE2), ?_, ?_⟩
  · funext a; rw [f a]
  · simp only [l, List.length] at ft; omega

def pc (R0 : ℕ) (m0 : ℕ → Bool) (p : ℕ) : ℕ := ((Finset.range R0).filter (fun q => p ≤ q ∧ m0 q = true)).card

theorem pc_succ (R0 : ℕ) (m0 : ℕ → Bool) (p : ℕ) (hp : p < R0) :
    pc R0 m0 p = pc R0 m0 (p + 1) + (if m0 p = true then 1 else 0) := by
  unfold pc
  have : (Finset.range R0).filter (fun q => p ≤ q ∧ m0 q = true) =
      (Finset.range R0).filter (fun q => p + 1 ≤ q ∧ m0 q = true) ∪
        (if m0 p = true then {p} else ∅) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    split_ifs with h
    · simp only [Finset.mem_singleton]; constructor
      · rintro ⟨h1, h2, h3⟩; by_cases hq : q = p
        · right; exact hq
        · left; exact ⟨h1, by omega, h3⟩
      · rintro (⟨h1, h2, h3⟩ | rfl)
        · exact ⟨h1, by omega, h3⟩
        · exact ⟨hp, le_rfl, h⟩
    · simp only [Finset.notMem_empty, or_false]; constructor
      · rintro ⟨h1, h2, h3⟩; refine ⟨h1, ?_, h3⟩
        rcases Nat.eq_or_lt_of_le h2 with rfl | h2
        · exact absurd h3 h
        · omega
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
  rw [this, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · simp
    · simp

theorem pc_zero (R0 : ℕ) (m0 : ℕ → Bool) : pc R0 m0 0 = (pivSet R0 m0).card := by
  simp [pc, pivSet]

theorem reduce_loop (hM : 2 ≤ M) (R0 : ℕ) (hRM : (R0 + 2) * R0 < M) (m0 : ℕ → Bool) :
    ∀ k t d, k ≤ R0 → d.reg 28 = k → d.reg 29 = R0 - k → d.reg 30 = R0 + (R0 - k) →
      d.reg 31 = (R0 - k + 2) * R0 → d.reg 11 = R0 → d.mem = redF R0 m0 (R0 - k) →
      ∃ t' d', Exec M inp adv coins (.loop 28 (.seq redP (I (.dec 28)))) t d t' d' ∧
        d'.mem = redF R0 m0 R0 ∧
        t' + (9 * R0 + 5) * pc R0 m0 R0 ≤ t + k * 10 + 1 + (9 * R0 + 5) * pc R0 m0 (R0 - k) := by
  intro k t d hk h28 h29 h30 h31 h11 hmem
  obtain ⟨t', d', hE, ⟨hk', h28', h29', h30', h31', h11', hmem'⟩, ht⟩ := loop_pot (M := M) (inp := inp)
    (adv := adv) (coins := coins) 28 (.seq redP (I (.dec 28)))
    (fun k d => k ≤ R0 ∧ d.reg 28 = k ∧ d.reg 29 = R0 - k ∧ d.reg 30 = R0 + (R0 - k) ∧
      d.reg 31 = (R0 - k + 2) * R0 ∧ d.reg 11 = R0 ∧ d.mem = redF R0 m0 (R0 - k))
    (fun d => (9 * R0 + 5) * pc R0 m0 (d.reg 29)) 8 (fun k d h => h.2.1)
    (by
      rintro k t d ⟨hk, h28, h29, h30, h31, h11, hmem⟩
      set p := R0 - (k + 1) with hp
      have hpR : p < R0 := by omega
      have hR2 : R0 + R0 < M := by nlinarith
      have hsk : R0 - k = p + 1 := by omega
      have hp3 : (p + 3) * R0 ≤ (R0 + 2) * R0 := Nat.mul_le_mul_right _ (by omega)
      have hmp : d.mem p = m0 p := by rw [hmem]; exact redF_outside R0 m0 p p (by omega)
      set l : List BitInstr := [.load 27 29, .load 34 30, .band 27 27 34]
      set d1 := runIns M inp adv l d
      have e27 : d1.reg 27 = bt (d.mem p && d.mem (R0 + p)) := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h29, h30, bt, ite_modM M hM, ite_mod2_beq]
      have e31 : d1.reg 31 = (p + 2) * R0 := by simp [d1, l, runIns, basicEff, Function.update_apply, h31]
      have e11 : d1.reg 11 = R0 := by simp [d1, l, runIns, basicEff, Function.update_apply, h11]
      have e29 : d1.reg 29 = p := by simp [d1, l, runIns, basicEff, Function.update_apply, h29]
      have e30 : d1.reg 30 = R0 + p := by simp [d1, l, runIns, basicEff, Function.update_apply, h30]
      have e28 : d1.reg 28 = k + 1 := by simp [d1, l, runIns, basicEff, Function.update_apply, h28]
      have emem : d1.mem = d.mem := by simp [d1, l, runIns, basicEff]

      have hite : ∃ t2 d2, Exec M inp adv coins (.ite 27 .skip xorRow) (t + 1 + 3) d1 t2 d2 ∧
          d2.mem = redStep R0 d.mem p ∧ d2.reg 29 = p ∧ d2.reg 30 = R0 + p ∧ d2.reg 31 = (p + 2) * R0 ∧
          d2.reg 11 = R0 ∧ d2.reg 28 = k + 1 ∧
          t2 ≤ t + 1 + 3 + 1 + (if m0 p = true then 9 * R0 + 5 else 0) := by
        by_cases hc : (d.mem p && d.mem (R0 + p)) = true
        · obtain ⟨t2, d2, hE2, f, ft⟩ := xorRow_exec (M := M) (inp := inp) (adv := adv) (coins := coins)
            hM R0 p hpR hRM (t + 1 + 3 + 1) d1 e31 e11
          have hnw : ∀ r, r ≠ 21 → r ≠ 22 → r ≠ 25 → r ≠ 27 → r ≠ 34 → d2.reg r = d1.reg r := by
            intro r h1 h2 h3 h4 h5
            exact hE2.reg_nw r (by simp [NW, xorRow, xorK, seqs, I, wr]; omega)
          refine ⟨_, _, Exec.iteNZ (by rw [e27, hc]; simp [bt]) hE2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [f, emem]; simp only [redStep, if_pos hc]
          · rw [hnw 29 (by omega) (by omega) (by omega) (by omega) (by omega), e29]
          · rw [hnw 30 (by omega) (by omega) (by omega) (by omega) (by omega), e30]
          · rw [hnw 31 (by omega) (by omega) (by omega) (by omega) (by omega), e31]
          · rw [hnw 11 (by omega) (by omega) (by omega) (by omega) (by omega), e11]
          · rw [hnw 28 (by omega) (by omega) (by omega) (by omega) (by omega), e28]
          · have : m0 p = true := by rw [← hmp]; simp at hc; exact hc.1
            rw [if_pos this]; omega
        · refine ⟨_, _, Exec.iteZ (by rw [e27]; simp [bt] at hc ⊢; exact hc) (Exec.skip _ _), ?_, e29, e30, e31,
            e11, e28, by omega⟩
          rw [emem]; simp only [redStep]; rw [if_neg hc]
      obtain ⟨t2, d2, hE2, g, g29, g30, g31, g11, g28, gt⟩ := hite
      set l2 : List BitInstr := [.inc 29, .inc 30, .add 31 31 11, .dec 28]
      have hE3 := exec_ins_list (M := M) (inp := inp) (adv := adv) (coins := coins) l2 (by decide) t2 d2
      have hEb : Exec M inp adv coins (.seq redP (I (.dec 28))) (t + 1) d (t2 + 3 + 1) (runIns M inp adv l2 d2) := by
        have hr : Exec M inp adv coins redP (t + 1) d (t2 + 3) (runIns M inp adv [.inc 29, .inc 30, .add 31 31 11] d2) :=
          exec_pre l (by decide) [_, _, _, _] (Exec.seq hE2
            (exec_ins_list (M := M) (inp := inp) (adv := adv) (coins := coins) [.inc 29, .inc 30, .add 31 31 11] (by decide) t2 d2))
        have := Exec.seq hr (Exec.ins (M := M) (input := inp) (advice := adv) (coins := coins) (.dec 28) _ _)
        rw [basicEff_coin_irrel _ false _ _ (by decide)] at this
        exact this
      refine ⟨_, _, hEb, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [l2, runIns, basicEff, Function.update_apply, g28]; exact Nat.mod_eq_of_lt (by omega)
      · simp [l2, runIns, basicEff, Function.update_apply, g29]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [l2, runIns, basicEff, Function.update_apply, g30]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [l2, runIns, basicEff, Function.update_apply, g31, g11]; rw [Nat.mod_eq_of_lt (by rw [show (p + 2) * R0 + R0 = (p + 3) * R0 by ring]; omega)]; rw [hsk]; ring
      · simp [l2, runIns, basicEff, Function.update_apply, g11]
      · simp [l2, runIns, basicEff, Function.update_apply, g, hmem, hsk, redF]
      · have e : (runIns M inp adv l2 d2).reg 29 = p + 1 := by
          simp [l2, runIns, basicEff, Function.update_apply, g29]; exact Nat.mod_eq_of_lt (by omega)
        rw [e, h29, pc_succ R0 m0 p hpR]
        clear * - gt
        split_ifs at gt ⊢ <;> simp only [mul_add, mul_one, mul_zero, add_zero] <;> omega)
    k t d ⟨hk, h28, h29, h30, h31, h11, hmem⟩
  refine ⟨t', d', hE, by rw [hmem']; simp, ?_⟩
  rw [h29', h29] at ht; simpa using ht

theorem reduce_exec (hM : 2 ≤ M) (R0 : ℕ) (hRM : (R0 + 2) * R0 < M) (t : ℕ) (d : DState)
    (h11 : d.reg 11 = R0) :
    ∃ t' d', Exec M inp adv coins reduce t d t' d' ∧ d'.mem = redF R0 d.mem R0 ∧
      t' ≤ t + R0 * 10 + 5 + (9 * R0 + 5) * (pivSet R0 d.mem).card := by
  have hR2 : R0 + R0 < M := by nlinarith
  set l : List BitInstr := [.copy 28 11, .constant 29 0, .copy 30 11, .add 31 11 11]
  set d1 := runIns M inp adv l d
  obtain ⟨t2, d2, hE2, f, ft⟩ := reduce_loop (M := M) (inp := inp) (adv := adv) (coins := coins) hM R0 hRM
    d.mem R0 (t + l.length) d1 le_rfl
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]
        rw [Nat.mod_eq_of_lt (by omega)]; ring)
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11])
    (by simp [d1, l, runIns, basicEff, redF])
  refine ⟨t2, d2, exec_pre l (by decide) [_] (exec_seqs_single hE2), f, ?_⟩
  simp only [l, List.length, Nat.sub_self, pc_zero] at ft
  omega

theorem cpK_loop (src0 dst0 L : ℕ) (mem0 : ℕ → Bool)
    (hsd : src0 + L ≤ dst0) (hdM : dst0 + L < M) :
    ∀ k t d, k ≤ L → d.reg 25 = k → d.reg 22 = src0 + (L - k) → d.reg 21 = dst0 + (L - k) →
      (∀ a, d.mem a = if dst0 ≤ a ∧ a < dst0 + (L - k) then mem0 (src0 + (a - dst0)) else mem0 a) →
      ∃ t' d', Exec M inp adv coins (.loop 25 (.seq cpK (I (.dec 25)))) t d t' d' ∧
        (∀ a, d'.mem a = if dst0 ≤ a ∧ a < dst0 + L then mem0 (src0 + (a - dst0)) else mem0 a) ∧
        t' ≤ t + k * 7 + 1 := by
  intro k t d hk h25 h22 h21 hmem
  obtain ⟨t', d', hE, ⟨hk', h25', h22', h21', hmem'⟩, ht⟩ := loop_inv (M := M) (inp := inp) (adv := adv)
    (coins := coins) 25 (.seq cpK (I (.dec 25)))
    (fun k d => k ≤ L ∧ d.reg 25 = k ∧ d.reg 22 = src0 + (L - k) ∧ d.reg 21 = dst0 + (L - k) ∧
      (∀ a, d.mem a = if dst0 ≤ a ∧ a < dst0 + (L - k) then mem0 (src0 + (a - dst0)) else mem0 a))
    5 (fun k d h => h.2.1)
    (by
      rintro k t d ⟨hk, h25, h22, h21, hmem⟩
      refine ⟨_, _, exec_seq_ins [.load 27 22, .store 21 27, .inc 22, .inc 21]
        (.dec 25) (by decide) (t+1) d, ?_, by simp⟩
      have hrs : d.mem (src0 + (L - (k+1))) = mem0 (src0 + (L - (k+1))) := by
        rw [hmem]; rw [if_neg (by omega)]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · simp [runIns, basicEff, Function.update_apply, h25]
        exact Nat.mod_eq_of_lt (by omega)
      · simp [runIns, basicEff, Function.update_apply, h22]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [runIns, basicEff, Function.update_apply, h21]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · intro a
        have hM : 2 ≤ M := by omega
        simp [runIns, basicEff, Function.update_apply, h21, h22, bt, bit_mod M hM, ite_modM M hM, ite_mod2_beq]
        rw [hrs, hmem a]
        by_cases ha : a = dst0 + (L - (k + 1))
        · subst ha; rw [if_pos (by omega)]
          rw [show dst0 + (L - (k + 1)) - dst0 = L - (k + 1) by omega]
          cases mem0 (src0 + (L - (k + 1))) <;> simp [Nat.mod_eq_of_lt (show 1 < M by omega)] <;> omega
        · rw [if_neg ha]; split_ifs <;> first | rfl | omega)
    k t d ⟨hk, h25, h22, h21, hmem⟩
  refine ⟨t', d', hE, fun a => by rw [hmem' a]; simp, by omega⟩

theorem insRow_exec (hM : 2 ≤ M) (R0 p : ℕ) (hp : p < R0) (hRM : (R0 + 2) * R0 < M) (t : ℕ) (d : DState)
    (h29 : d.reg 29 = p) (h31 : d.reg 31 = (p + 2) * R0) (h11 : d.reg 11 = R0) (h0 : d.reg 0 = 1) :
    ∃ t' d', Exec M inp adv coins insRow t d t' d' ∧ d'.mem = insAt R0 d.mem p ∧ d'.reg 32 = 1 ∧
      t' ≤ t + R0 * 7 + 6 := by
  have h2 : 2 * R0 ≤ (p + 2) * R0 := Nat.mul_le_mul_right _ (by omega)
  have h3 : (p + 2) * R0 + R0 ≤ (R0 + 2) * R0 := by
    calc (p + 2) * R0 + R0 = (p + 3) * R0 := by ring
      _ ≤ (R0 + 2) * R0 := Nat.mul_le_mul_right _ (by omega)
  set l : List BitInstr := [.constant 32 1, .store 29 0, .copy 22 11, .copy 21 31, .copy 25 11]
  set d1 := runIns M inp adv l d
  obtain ⟨t2, d2, hE2, f, ft⟩ := cpK_loop (M := M) (inp := inp) (adv := adv) (coins := coins)
    R0 ((p + 2) * R0) R0 d1.mem (by omega) (by omega) R0 (t + l.length) d1 le_rfl
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h31]; exact Nat.mod_eq_of_lt (by omega))
    (by intro a; simp)
  have n32 := hE2.reg_nw 32 (by simp [NW, cpK, seqs, I, wr])
  refine ⟨t2, d2, exec_pre l (by decide) [_] (exec_seqs_single hE2), ?_, ?_, ?_⟩
  · funext a; rw [f a]
    simp [d1, l, runIns, basicEff, Function.update_apply, h29, h0, insAt, Nat.mod_eq_of_lt (show 1 < M by omega)]
    by_cases ha : a = p
    · subst ha; simp; left; left; omega
    · simp only [ha, if_false, decide_false, Bool.false_or]
      split_ifs with h
      · rw [decide_eq_false (by omega), Bool.false_or]
      · rfl
  · rw [n32]; simp [d1, l, runIns, basicEff, Function.update_apply]; exact Nat.mod_eq_of_lt (by omega)
  · simp only [l, List.length] at ft; omega

theorem lead_loop (hM : 2 ≤ M) (R0 : ℕ) (hRM : (R0 + 2) * R0 < M) (m1 : ℕ → Bool) :
    ∀ k t d, k ≤ R0 → d.reg 28 = k → d.reg 29 = R0 - k → d.reg 30 = R0 + (R0 - k) →
      d.reg 31 = (R0 - k + 2) * R0 → d.reg 11 = R0 → d.reg 0 = 1 →
      d.reg 32 = bt (leadF R0 (false, m1) (R0 - k)).1 → d.mem = (leadF R0 (false, m1) (R0 - k)).2 →
      ∃ t' d', Exec M inp adv coins (.loop 28 (.seq leadP (I (.dec 28)))) t d t' d' ∧
        d'.reg 32 = bt (leadF R0 (false, m1) R0).1 ∧ d'.mem = (leadF R0 (false, m1) R0).2 ∧
        d'.reg 0 = 1 ∧
        t' + (if d'.reg 32 = 0 then 7 * R0 + 7 else 0) ≤ t + k * 10 + 1 + (if d.reg 32 = 0 then 7 * R0 + 7 else 0) := by
  intro k t d hk h28 h29 h30 h31 h11 h0 h32 hmem
  obtain ⟨t', d', hE, ⟨hk', h28', h29', h30', h31', h11', h0', h32', hmem'⟩, ht⟩ := loop_pot (M := M) (inp := inp)
    (adv := adv) (coins := coins) 28 (.seq leadP (I (.dec 28)))
    (fun k d => k ≤ R0 ∧ d.reg 28 = k ∧ d.reg 29 = R0 - k ∧ d.reg 30 = R0 + (R0 - k) ∧
      d.reg 31 = (R0 - k + 2) * R0 ∧ d.reg 11 = R0 ∧ d.reg 0 = 1 ∧
      d.reg 32 = bt (leadF R0 (false, m1) (R0 - k)).1 ∧ d.mem = (leadF R0 (false, m1) (R0 - k)).2)
    (fun d => if d.reg 32 = 0 then 7 * R0 + 7 else 0) 8 (fun k d h => h.2.1)
    (by
      rintro k t d ⟨hk, h28, h29, h30, h31, h11, h0, h32, hmem⟩
      set p := R0 - (k + 1) with hp
      have hpR : p < R0 := by omega
      have hR2 : R0 + R0 < M := by nlinarith
      have hsk : R0 - k = p + 1 := by omega
      have hp3 : (p + 3) * R0 ≤ (R0 + 2) * R0 := Nat.mul_le_mul_right _ (by omega)
      set st := leadF R0 (false, m1) p with hst
      set l : List BitInstr := [.load 34 30, .bxor 35 32 0, .band 36 35 34]
      set d1 := runIns M inp adv l d
      have e36 : d1.reg 36 = bt (!st.1 && d.mem (R0 + p)) := by
        simp [d1, l, runIns, basicEff, Function.update_apply, h30, h32, h0, bt, ite_modM M hM, ite_mod2_beq,
          Nat.mod_eq_of_lt (show 1 < M by omega)]
      have e31 : d1.reg 31 = (p + 2) * R0 := by simp [d1, l, runIns, basicEff, Function.update_apply, h31]
      have e11 : d1.reg 11 = R0 := by simp [d1, l, runIns, basicEff, Function.update_apply, h11]
      have e29 : d1.reg 29 = p := by simp [d1, l, runIns, basicEff, Function.update_apply, h29]
      have e30 : d1.reg 30 = R0 + p := by simp [d1, l, runIns, basicEff, Function.update_apply, h30]
      have e28 : d1.reg 28 = k + 1 := by simp [d1, l, runIns, basicEff, Function.update_apply, h28]
      have e0 : d1.reg 0 = 1 := by simp [d1, l, runIns, basicEff, Function.update_apply, h0]
      have e32 : d1.reg 32 = bt st.1 := by simp [d1, l, runIns, basicEff, Function.update_apply, h32]
      have emem : d1.mem = d.mem := by simp [d1, l, runIns, basicEff]
      have hite : ∃ t2 d2, Exec M inp adv coins (.ite 36 .skip insRow) (t + 1 + 3) d1 t2 d2 ∧
          d2.mem = (leadStep R0 st p).2 ∧ d2.reg 32 = bt (leadStep R0 st p).1 ∧
          d2.reg 29 = p ∧ d2.reg 30 = R0 + p ∧ d2.reg 31 = (p + 2) * R0 ∧
          d2.reg 11 = R0 ∧ d2.reg 28 = k + 1 ∧ d2.reg 0 = 1 ∧
          t2 + (if d2.reg 32 = 0 then 7 * R0 + 7 else 0) ≤ t + 1 + 3 + 1 + (if d.reg 32 = 0 then 7 * R0 + 7 else 0) := by
        by_cases hc : (!st.1 && d.mem (R0 + p)) = true
        · obtain ⟨t2, d2, hE2, f, f32, ft⟩ := insRow_exec (M := M) (inp := inp) (adv := adv) (coins := coins)
            hM R0 p hpR hRM (t + 1 + 3 + 1) d1 e29 e31 e11 e0
          have hnw : ∀ r, r ≠ 21 → r ≠ 22 → r ≠ 25 → r ≠ 27 → r ≠ 32 → d2.reg r = d1.reg r := by
            intro r h1 h2 h3 h4 h5
            exact hE2.reg_nw r (by simp [NW, insRow, cpK, seqs, I, wr]; omega)
          have hst1 : st.1 = false := by simp at hc; exact hc.1
          have hls : leadStep R0 st p = (true, insAt R0 st.2 p) := by
            simp only [leadStep]; rw [if_pos (by rw [← hmem]; exact hc)]
          refine ⟨_, _, Exec.iteNZ (by rw [e36, hc]; simp [bt]) hE2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [f, emem, hls, hmem]
          · rw [f32, hls]; rfl
          · rw [hnw 29 (by omega) (by omega) (by omega) (by omega) (by omega), e29]
          · rw [hnw 30 (by omega) (by omega) (by omega) (by omega) (by omega), e30]
          · rw [hnw 31 (by omega) (by omega) (by omega) (by omega) (by omega), e31]
          · rw [hnw 11 (by omega) (by omega) (by omega) (by omega) (by omega), e11]
          · rw [hnw 28 (by omega) (by omega) (by omega) (by omega) (by omega), e28]
          · rw [hnw 0 (by omega) (by omega) (by omega) (by omega) (by omega), e0]
          · rw [f32, h32, hst1]; simp [bt]; omega
        · have hls : leadStep R0 st p = st := by
            simp only [leadStep]; rw [if_neg (by rw [← hmem]; exact hc)]
          refine ⟨_, _, Exec.iteZ (by rw [e36]; simp [bt] at hc ⊢; exact hc) (Exec.skip _ _), ?_, ?_, e29, e30, e31,
            e11, e28, e0, ?_⟩
          · rw [emem, hls, hmem]
          · rw [e32, hls]
          · rw [e32, h32]
      obtain ⟨t2, d2, hE2, g, g32, g29, g30, g31, g11, g28, g0, gt⟩ := hite
      set l2 : List BitInstr := [.inc 29, .inc 30, .add 31 31 11, .dec 28]
      have hEb : Exec M inp adv coins (.seq leadP (I (.dec 28))) (t + 1) d (t2 + 3 + 1) (runIns M inp adv l2 d2) := by
        have hr : Exec M inp adv coins leadP (t + 1) d (t2 + 3) (runIns M inp adv [.inc 29, .inc 30, .add 31 31 11] d2) :=
          exec_pre l (by decide) [_, _, _, _] (Exec.seq hE2
            (exec_ins_list (M := M) (inp := inp) (adv := adv) (coins := coins) [.inc 29, .inc 30, .add 31 31 11] (by decide) t2 d2))
        have := Exec.seq hr (Exec.ins (M := M) (input := inp) (advice := adv) (coins := coins) (.dec 28) _ _)
        rw [basicEff_coin_irrel _ false _ _ (by decide)] at this
        exact this
      have e32' : (runIns M inp adv l2 d2).reg 32 = d2.reg 32 := by simp [l2, runIns, basicEff, Function.update_apply]
      refine ⟨_, _, hEb, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [l2, runIns, basicEff, Function.update_apply, g28]; exact Nat.mod_eq_of_lt (by omega)
      · simp [l2, runIns, basicEff, Function.update_apply, g29]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [l2, runIns, basicEff, Function.update_apply, g30]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [l2, runIns, basicEff, Function.update_apply, g31, g11]
        rw [Nat.mod_eq_of_lt (by rw [show (p + 2) * R0 + R0 = (p + 3) * R0 by ring]; omega)]; rw [hsk]; ring
      · simp [l2, runIns, basicEff, Function.update_apply, g11]
      · simp [l2, runIns, basicEff, Function.update_apply, g0]
      · rw [e32', g32, hsk]; rfl
      · simp [l2, runIns, basicEff, Function.update_apply, g, hsk, leadF]; rfl
      · rw [e32']; clear * - gt; omega)
    k t d ⟨hk, h28, h29, h30, h31, h11, h0, h32, hmem⟩
  refine ⟨t', d', hE, by rw [h32']; simp, by rw [hmem']; simp, h0', ?_⟩
  simpa using ht

theorem lead_exec (hM : 2 ≤ M) (R0 : ℕ) (hRM : (R0 + 2) * R0 < M) (t : ℕ) (d : DState)
    (h11 : d.reg 11 = R0) (h0 : d.reg 0 = 1) (dep : Bool) (h33 : d.reg 33 = bt dep) :
    ∃ t' d', Exec M inp adv coins lead t d t' d' ∧ d'.mem = (leadF R0 (false, d.mem) R0).2 ∧
      d'.reg 33 = bt (dep || !(leadF R0 (false, d.mem) R0).1) ∧ t' ≤ t + R0 * 10 + 7 * R0 + 15 := by
  have hR2 : R0 + R0 < M := by nlinarith
  set l : List BitInstr := [.constant 32 0, .copy 28 11, .constant 29 0, .copy 30 11, .add 31 11 11]
  set d1 := runIns M inp adv l d
  obtain ⟨t2, d2, hE2, f32, fmem, f0, ft⟩ := lead_loop (M := M) (inp := inp) (adv := adv) (coins := coins)
    hM R0 hRM d.mem R0 (t + l.length) d1 le_rfl
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11]
        rw [Nat.mod_eq_of_lt (by omega)]; ring)
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h11])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h0])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, leadF, bt])
    (by simp [d1, l, runIns, basicEff, leadF])
  have n33 := hE2.reg_nw 33 (by simp [NW, leadP, insRow, cpK, seqs, I, wr])
  have e33 : d1.reg 33 = bt dep := by simp [d1, l, runIns, basicEff, Function.update_apply, h33]
  have hd132 : d1.reg 32 = 0 := by simp [d1, l, runIns, basicEff, Function.update_apply]
  rw [hd132] at ft
  set found := (leadF R0 (false, d.mem) R0).1
  by_cases hf : found = true
  · have hz : d2.reg 32 ≠ 0 := by rw [f32, hf]; simp [bt]
    refine ⟨_, _, exec_pre l (by decide) [_, _] (Exec.seq hE2 (exec_seqs_single
      (Exec.iteNZ hz (Exec.skip _ _)))), fmem, ?_, ?_⟩
    · rw [n33, e33, hf]; simp
    · simp only [l, List.length] at ft; simp at ft; omega
  · have hz : d2.reg 32 = 0 := by rw [f32]; simp [bt] at hf ⊢; exact hf
    refine ⟨_, _, exec_pre l (by decide) [_, _] (Exec.seq hE2 (exec_seqs_single
      (Exec.iteZ hz (Exec.ins (.constant 33 1) _ _)))), fmem, ?_, ?_⟩
    · simp [basicEff, bt]; simp at hf; rw [hf]; simp; exact Nat.mod_eq_of_lt (by omega)
    · simp only [l, List.length] at ft; rw [if_pos hz] at ft; simp only [if_true] at ft; omega

end
end TST

open Classical
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

theorem log2_succ_lt (i : ℕ) (h : i + 1 < 2 ^ (Nat.log2 i + 1)) : Nat.log2 (i + 1) = Nat.log2 i := by
  apply le_antisymm
  · have := (Nat.log2_lt (n := i + 1) (k := Nat.log2 i + 1) (by omega)).mpr h; omega
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le (by omega)) (by omega))

theorem log2_succ_eq (i : ℕ) (h : i + 1 = 2 ^ (Nat.log2 i + 1)) : Nat.log2 (i + 1) = Nat.log2 i + 1 := by
  rw [h]; exact Nat.log2_two_pow

theorem divmod_succ_wrap (B lg : ℕ) (hB : 1 ≤ B) (h : lg % B + 1 = B) :
    (lg + 1) / B = lg / B + 1 ∧ (lg + 1) % B = 0 := by
  rw [Nat.div_mod_unique (by omega)]
  have := Nat.mod_add_div lg B
  constructor
  · rw [Nat.mul_add, Nat.mul_one]; omega
  · omega

theorem divmod_succ_nowrap (B lg : ℕ) (hB : 1 ≤ B) (h : lg % B + 1 < B) :
    (lg + 1) / B = lg / B ∧ (lg + 1) % B = lg % B + 1 := by
  rw [Nat.div_mod_unique (by omega)]
  have := Nat.mod_add_div lg B
  constructor
  · omega
  · exact h

section
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}

theorem loop_gen (r : ℕ) (b : Stmt) (I : ℕ → DState → Prop) (c : ℕ)
    (hI0 : ∀ d, I 0 d → d.reg r = 0) (hIs : ∀ k d, I (k + 1) d → d.reg r ≠ 0)
    (hstep : ∀ k t d, I (k+1) d → ∃ t' d', Exec M inp adv coins b (t+1) d t' d' ∧ I k d' ∧
      t' ≤ t + 1 + c) :
    ∀ k t d, I k d → ∃ t' d', Exec M inp adv coins (.loop r b) t d t' d' ∧ I 0 d' ∧
      t' ≤ t + k * (c + 2) + 1 := by
  intro k
  induction k with
  | zero => intro t d hd; exact ⟨_, _, Exec.loopExit (hI0 d hd), hd, by omega⟩
  | succ k ih =>
    intro t d hd
    obtain ⟨t1, d1, h1, hd1, ht1⟩ := hstep k t d hd
    obtain ⟨t2, d2, h2, hd2, ht2⟩ := ih (t1 + 1) d1 hd1
    refine ⟨t2, d2, Exec.loopStep (hIs k d hd) h1 h2, hd2, ?_⟩
    have : (k + 1) * (c + 2) = k * (c + 2) + (c + 2) := by ring
    omega

theorem dblR0_exec (x c0 : ℕ) (hx : x * 2 ^ c0 < M) (hc0 : c0 < M) :
    ∀ k t d, k ≤ c0 → d.reg 8 = k → d.reg 11 = x * 2 ^ (c0 - k) →
      ∃ t' d', Exec M inp adv coins dblR0 t d t' d' ∧ d'.reg 11 = x * 2 ^ c0 ∧ d'.reg 8 = 0 ∧
        (∀ r, r ≠ 8 → r ≠ 11 → d'.reg r = d.reg r) ∧ d'.mem = d.mem ∧ d'.output = d.output ∧
        t' ≤ t + k * 4 + 1 := by
  intro k t d hk h8 h11
  obtain ⟨t', d', hE, ⟨hk', h8', h11', hfr, hm, ho⟩, ht⟩ := loop_inv (M := M) (inp := inp) (adv := adv)
    (coins := coins) 8 (.seq (I (.add 11 11 11)) (I (.dec 8)))
    (fun k d' => k ≤ c0 ∧ d'.reg 8 = k ∧ d'.reg 11 = x * 2 ^ (c0 - k) ∧
      (∀ r, r ≠ 8 → r ≠ 11 → d'.reg r = d.reg r) ∧ d'.mem = d.mem ∧ d'.output = d.output)
    2 (fun k d h => h.2.1)
    (by
      rintro k t d1 ⟨hk, h8, h11, hfr, hm, ho⟩
      have hpow : x * 2 ^ (c0 - k) = x * 2 ^ (c0 - (k + 1)) + x * 2 ^ (c0 - (k + 1)) := by
        rw [show c0 - k = c0 - (k + 1) + 1 by omega, pow_succ]; ring
      have hle : x * 2 ^ (c0 - k) ≤ x * 2 ^ c0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      refine ⟨_, _, Exec.seq (Exec.ins (.add 11 11 11) _ _) (Exec.ins (.dec 8) _ _), ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [runIns, basicEff, Function.update_apply, h8]; exact Nat.mod_eq_of_lt (by omega)
      · simp [runIns, basicEff, Function.update_apply, h11]; rw [← hpow]; exact Nat.mod_eq_of_lt (by omega)
      · intro r hr1 hr2; simp [runIns, basicEff, Function.update_apply, hr1, hr2, hfr r hr1 hr2]
      · simp [runIns, basicEff, hm]
      · simp [runIns, basicEff, ho])
    k t d ⟨hk, h8, h11, fun r _ _ => rfl, rfl, rfl⟩
  exact ⟨t', d', hE, by simpa using h11', h8', hfr, hm, ho, ht⟩

theorem lgInc_exec (B lg : ℕ) (hB : 1 ≤ B) (hBM : B < M) (h5 : 5 < M) (hlg : 2 ^ (lg + 1) < M)
    (t : ℕ) (d : DState) (h4 : d.reg 4 = lg) (h6 : d.reg 6 = lg / B) (h7 : d.reg 7 = B - lg % B)
    (h9 : d.reg 9 = 5 - lg % 5) (h10 : d.reg 10 = 2 ^ (lg / 5)) (h11 : d.reg 11 = 2 ^ (B * (lg / B))) :
    ∃ t' d', Exec M inp adv coins (lgInc B) t d t' d' ∧
      d'.reg 4 = lg + 1 ∧ d'.reg 5 = d.reg 1 % M ∧ d'.reg 6 = (lg + 1) / B ∧ d'.reg 7 = B - (lg + 1) % B ∧
      d'.reg 9 = 5 - (lg + 1) % 5 ∧ d'.reg 10 = 2 ^ ((lg + 1) / 5) ∧ d'.reg 11 = 2 ^ (B * ((lg + 1) / B)) ∧
      (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → d'.reg r = d.reg r) ∧
      d'.mem = d.mem ∧ d'.output = d.output ∧ t' ≤ t + 4 * B + 20 := by
  have hlgM : lg + 1 < M := lt_of_lt_of_le (Nat.lt_two_pow_self) (le_of_lt hlg)
  have hBm : lg % B < B := Nat.mod_lt _ (by omega)
  have hpowB : 2 ^ (B * ((lg + 1) / B)) ≤ 2 ^ (lg + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _)
  have hpow5 : 2 ^ ((lg + 1) / 5) ≤ 2 ^ (lg + 1) := Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
  set l : List BitInstr := [.inc 4, .copy 5 1, .dec 7]
  set d1 := runIns M inp adv l d
  have e7 : d1.reg 7 = B - lg % B - 1 := by
    simp [d1, l, runIns, basicEff, Function.update_apply, h7]; rw [dec_val1 _ _ (by omega) (by omega)]

  have hA : ∃ t2 d2, Exec M inp adv coins (.ite 7 (seqs [I (.inc 6), I (.constant 7 B), I (.constant 8 B), dblR0]) .skip)
      (t + l.length) d1 t2 d2 ∧ d2.reg 6 = (lg + 1) / B ∧ d2.reg 7 = B - (lg + 1) % B ∧
      d2.reg 11 = 2 ^ (B * ((lg + 1) / B)) ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 11 → d2.reg r = d1.reg r) ∧ d2.mem = d1.mem ∧ d2.output = d1.output ∧
      t2 ≤ t + l.length + 4 * B + 6 := by
    by_cases hw : lg % B + 1 = B
    · obtain ⟨hq, hr⟩ := divmod_succ_wrap B lg hB hw
      set l3 : List BitInstr := [.inc 6, .constant 7 B, .constant 8 B]
      set d3 := runIns M inp adv l3 d1
      have hx : 2 ^ (B * (lg / B)) * 2 ^ B < M := by
        rw [← pow_add, show B * (lg / B) + B = B * ((lg + 1) / B) by rw [hq]; ring]; omega
      obtain ⟨t4, d4, hE4, f11, f8, ffr, fm, fo, ft⟩ := dblR0_exec (M := M) (inp := inp) (adv := adv) (coins := coins)
        (2 ^ (B * (lg / B))) B hx hBM B (t + l.length + 1 + l3.length) d3 le_rfl
        (by simp [d3, l3, runIns, basicEff, Function.update_apply]; exact Nat.mod_eq_of_lt hBM)
        (by simp [d3, l3, runIns, basicEff, Function.update_apply, d1, l, h11])
      refine ⟨t4, d4, Exec.iteZ (by rw [e7]; omega) (exec_pre l3 (by simp [l3, isCoin]) [_] (exec_seqs_single hE4)),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ffr 6 (by omega) (by omega)]; simp [d3, l3, runIns, basicEff, Function.update_apply, d1, l, h6]
        rw [Nat.mod_eq_of_lt (by have := Nat.div_le_self lg B; omega)]; omega
      · rw [ffr 7 (by omega) (by omega)]; simp [d3, l3, runIns, basicEff, Function.update_apply, hr]
        exact Nat.mod_eq_of_lt hBM
      · rw [f11, ← pow_add, show B * (lg / B) + B = B * ((lg + 1) / B) by rw [hq]; ring]
      · intro r h1 h2 h3 h4; rw [ffr r h3 h4]; simp [d3, l3, runIns, basicEff, Function.update_apply, h1, h2, h3]
      · rw [fm]; simp [d3, l3, runIns, basicEff]
      · rw [fo]; simp [d3, l3, runIns, basicEff]
      · simp only [l3, List.length] at ft; omega
    · obtain ⟨hq, hr⟩ := divmod_succ_nowrap B lg hB (by omega)
      refine ⟨_, _, Exec.iteNZ (by rw [e7]; omega) (Exec.skip _ _), ?_, ?_, ?_, fun r _ _ _ _ => rfl, rfl, rfl, by omega⟩
      · simp [d1, l, runIns, basicEff, Function.update_apply, h6, hq]
      · rw [e7, hr]; omega
      · simp [d1, l, runIns, basicEff, Function.update_apply, h11, hq]
  obtain ⟨t2, d2, hE2, g6, g7, g11, gfr, gm, go, gt⟩ := hA

  set d5 := basicEff M inp adv (coins t2) d2 (.dec 9)
  have e9 : d5.reg 9 = 5 - lg % 5 - 1 := by
    simp [d5, basicEff, Function.update_apply]
    rw [gfr 9 (by omega) (by omega) (by omega) (by omega)]
    simp [d1, l, runIns, basicEff, Function.update_apply, h9]
    rw [dec_val1 _ _ (by omega) (by omega)]
  have hB5 : ∃ t6 d6, Exec M inp adv coins (.ite 9 (seqs [I (.constant 9 5), I (.add 10 10 10)]) .skip)
      (t2 + 1) d5 t6 d6 ∧ d6.reg 9 = 5 - (lg + 1) % 5 ∧ d6.reg 10 = 2 ^ ((lg + 1) / 5) ∧
      (∀ r, r ≠ 9 → r ≠ 10 → d6.reg r = d5.reg r) ∧ d6.mem = d5.mem ∧ d6.output = d5.output ∧
      t6 ≤ t2 + 1 + 4 := by
    have e10 : d5.reg 10 = 2 ^ (lg / 5) := by
      simp [d5, basicEff, Function.update_apply]
      rw [gfr 10 (by omega) (by omega) (by omega) (by omega)]
      simp [d1, l, runIns, basicEff, Function.update_apply, h10]
    by_cases hw : lg % 5 = 4
    · have hq : (lg + 1) / 5 = lg / 5 + 1 := by omega
      refine ⟨_, _, Exec.iteZ (by rw [e9]; omega) (exec_ins_list (M := M) (inp := inp) (adv := adv)
        (coins := coins) [.constant 9 5, .add 10 10 10] (by decide) _ _), ?_, ?_, ?_, ?_, ?_, by simp⟩
      · simp [runIns, basicEff, Function.update_apply]; rw [Nat.mod_eq_of_lt h5]; omega
      · simp [runIns, basicEff, Function.update_apply, e10, hq, pow_succ]
        rw [show 2 ^ (lg / 5) + 2 ^ (lg / 5) = 2 ^ (lg / 5) * 2 by ring]
        exact Nat.mod_eq_of_lt (by rw [← pow_succ, ← hq]; omega)
      · intro r h1 h2; simp [runIns, basicEff, Function.update_apply, h1, h2]
      · simp [runIns, basicEff]
      · simp [runIns, basicEff]
    · have hq : (lg + 1) / 5 = lg / 5 := by omega
      refine ⟨_, _, Exec.iteNZ (by rw [e9]; omega) (Exec.skip _ _), ?_, ?_, fun r _ _ => rfl, rfl, rfl, by omega⟩
      · rw [e9]; omega
      · rw [e10, hq]
  obtain ⟨t6, d6, hE6, k9, k10, kfr, km, ko, kt⟩ := hB5
  refine ⟨t6, d6, exec_pre l (by decide) [_, _, _] (Exec.seq hE2 (Exec.seq (Exec.ins (.dec 9) _ _)
    (exec_seqs_single hE6))), ?_, ?_, ?_, ?_, k9, k10, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kfr 4 (by omega) (by omega)]; simp [d5, basicEff, Function.update_apply]
    rw [gfr 4 (by omega) (by omega) (by omega) (by omega)]
    simp [d1, l, runIns, basicEff, Function.update_apply, h4]; exact Nat.mod_eq_of_lt hlgM
  · rw [kfr 5 (by omega) (by omega)]; simp [d5, basicEff, Function.update_apply]
    rw [gfr 5 (by omega) (by omega) (by omega) (by omega)]
    simp [d1, l, runIns, basicEff, Function.update_apply]
  · rw [kfr 6 (by omega) (by omega)]; simp [d5, basicEff, Function.update_apply, g6]
  · rw [kfr 7 (by omega) (by omega)]; simp [d5, basicEff, Function.update_apply, g7]
  · rw [kfr 11 (by omega) (by omega)]; simp [d5, basicEff, Function.update_apply, g11]
  · intro r h1 h2 h3 h4 h5 h6 h7 h8
    rw [kfr r h6 h7]; simp [d5, basicEff, Function.update_apply, h6]
    rw [gfr r h3 h4 h5 h8]; simp [d1, l, runIns, basicEff, Function.update_apply, h1, h2, h4]
  · rw [km]; simp [d5, basicEff, gm, d1, l, runIns]
  · rw [ko]; simp [d5, basicEff, go, d1, l, runIns]
  · simp only [l, List.length] at gt; omega

structure ScanInv (B w i : ℕ) (inp : List Bool) (mem0 : ℕ → Bool) (d : DState) : Prop where
  r0 : d.reg 0 = 1
  r1 : d.reg 1 = i
  r2 : d.reg 2 = i
  r3 : d.reg 3 = bt (inp.getD i false)
  r4 : d.reg 4 = Nat.log2 i
  r5 : d.reg 5 = 2 ^ (Nat.log2 i + 1) - i
  r6 : d.reg 6 = Nat.log2 i / B
  r7 : d.reg 7 = B - Nat.log2 i % B
  r9 : d.reg 9 = 5 - Nat.log2 i % 5
  r10 : d.reg 10 = 2 ^ (Nat.log2 i / 5)
  r11 : d.reg 11 = 2 ^ (B * (Nat.log2 i / B))
  r13 : d.reg 13 = w
  mem : d.mem = mem0
  out : d.output = []

theorem scanBody_exec (B w n i : ℕ) (mem0 : ℕ → Bool) (hB : 1 ≤ B) (hBM : B < M) (h5 : 5 < M)
    (hnM : 2 * n + 2 < M) (hi : i < n) (hin : inp.getD i false = true)
    (t : ℕ) (d : DState) (hd : ScanInv B w i inp mem0 d) :
    ∃ t' d', Exec M inp adv coins (scanBody B) t d t' d' ∧ ScanInv B w (i + 1) inp mem0 d' ∧
      t' ≤ t + 4 * B + 26 := by
  have hlt := Nat.lt_log2_self (n := i)
  have hp : 2 ^ (Nat.log2 i + 1) = 2 ^ Nat.log2 i * 2 := pow_succ _ _
  have hle : 2 ^ Nat.log2 i ≤ i + 1 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · have := Nat.log2_self_le (n := i) (by omega); omega
  set l : List BitInstr := [.inc 1, .inc 2, .dec 5]
  set d1 := runIns M inp adv l d
  have e5 : d1.reg 5 = 2 ^ (Nat.log2 i + 1) - (i + 1) := by
    simp [d1, l, runIns, basicEff, Function.update_apply, hd.r5]; rw [dec_val1 _ _ (by omega) (by omega)]; omega
  have e1 : d1.reg 1 = i + 1 := by
    simp [d1, l, runIns, basicEff, Function.update_apply, hd.r1]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : d1.reg 2 = i + 1 := by
    simp [d1, l, runIns, basicEff, Function.update_apply, hd.r2]; exact Nat.mod_eq_of_lt (by omega)
  have efr : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 5 → d1.reg r = d.reg r := by
    intro r h1 h2 h3; simp [d1, l, runIns, basicEff, Function.update_apply, h1, h2, h3]
  have hA : ∃ t2 d2, Exec M inp adv coins (.ite 5 (lgInc B) .skip) (t + l.length) d1 t2 d2 ∧
      d2.reg 1 = i + 1 ∧ d2.reg 2 = i + 1 ∧ d2.reg 0 = 1 ∧ d2.reg 13 = w ∧
      d2.reg 4 = Nat.log2 (i + 1) ∧ d2.reg 5 = 2 ^ (Nat.log2 (i + 1) + 1) - (i + 1) ∧
      d2.reg 6 = Nat.log2 (i + 1) / B ∧ d2.reg 7 = B - Nat.log2 (i + 1) % B ∧
      d2.reg 9 = 5 - Nat.log2 (i + 1) % 5 ∧ d2.reg 10 = 2 ^ (Nat.log2 (i + 1) / 5) ∧
      d2.reg 11 = 2 ^ (B * (Nat.log2 (i + 1) / B)) ∧ d2.mem = mem0 ∧ d2.output = [] ∧
      t2 ≤ t + l.length + 4 * B + 21 := by
    by_cases hw : i + 1 = 2 ^ (Nat.log2 i + 1)
    · have hl1 : Nat.log2 (i + 1) = Nat.log2 i + 1 := log2_succ_eq i hw
      obtain ⟨t2, d2, hE2, f4, f5, f6, f7, f9, f10, f11, ffr, fm, fo, ft⟩ := lgInc_exec (M := M) (inp := inp)
        (adv := adv) (coins := coins) B (Nat.log2 i) hB hBM h5 (by omega) (t + l.length + 1) d1
        (by rw [efr 4 (by omega) (by omega) (by omega)]; exact hd.r4)
        (by rw [efr 6 (by omega) (by omega) (by omega)]; exact hd.r6)
        (by rw [efr 7 (by omega) (by omega) (by omega)]; exact hd.r7)
        (by rw [efr 9 (by omega) (by omega) (by omega)]; exact hd.r9)
        (by rw [efr 10 (by omega) (by omega) (by omega)]; exact hd.r10)
        (by rw [efr 11 (by omega) (by omega) (by omega)]; exact hd.r11)
      have hpow : 2 ^ (Nat.log2 i + 1 + 1) = 2 * 2 ^ (Nat.log2 i + 1) := by rw [pow_succ]; ring
      refine ⟨t2, d2, Exec.iteZ (by rw [e5]; omega) hE2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · rw [ffr 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), e1]
      · rw [ffr 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), e2]
      · rw [ffr 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          efr 0 (by omega) (by omega) (by omega)]; exact hd.r0
      · rw [ffr 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          efr 13 (by omega) (by omega) (by omega)]; exact hd.r13
      · rw [f4, hl1]
      · rw [f5, e1, hl1, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [f6, hl1]
      · rw [f7, hl1]
      · rw [f9, hl1]
      · rw [f10, hl1]
      · rw [f11, hl1]
      · rw [fm]; simp [d1, l, runIns, basicEff, hd.mem]
      · rw [fo]; simp [d1, l, runIns, basicEff, hd.out]
    · have hl1 : Nat.log2 (i + 1) = Nat.log2 i := log2_succ_lt i (by omega)
      refine ⟨_, _, Exec.iteNZ (by rw [e5]; omega) (Exec.skip _ _), e1, e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by omega⟩
      · rw [efr 0 (by omega) (by omega) (by omega)]; exact hd.r0
      · rw [efr 13 (by omega) (by omega) (by omega)]; exact hd.r13
      · rw [efr 4 (by omega) (by omega) (by omega), hl1]; exact hd.r4
      · rw [e5, hl1]
      · rw [efr 6 (by omega) (by omega) (by omega), hl1]; exact hd.r6
      · rw [efr 7 (by omega) (by omega) (by omega), hl1]; exact hd.r7
      · rw [efr 9 (by omega) (by omega) (by omega), hl1]; exact hd.r9
      · rw [efr 10 (by omega) (by omega) (by omega), hl1]; exact hd.r10
      · rw [efr 11 (by omega) (by omega) (by omega), hl1]; exact hd.r11
      · simp [d1, l, runIns, basicEff, hd.mem]
      · simp [d1, l, runIns, basicEff, hd.out]
  obtain ⟨t2, d2, hE2, g1, g2, g0, g13, g4, g5, g6, g7, g9, g10, g11, gm, go, gt⟩ := hA
  refine ⟨_, _, exec_pre l (by decide) [_, _] (Exec.seq hE2 (exec_seqs_single (Exec.ins (.input 3 2) _ _))),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [basicEff, Function.update_apply, *]
  · simp [bt, ite_modM M (by omega)]
  · simp only [l, List.length] at gt; omega

theorem scan_loop (B w n : ℕ) (mem0 : ℕ → Bool) (hB : 1 ≤ B) (hBM : B < M) (h5 : 5 < M)
    (hnM : 2 * n + 2 < M) (hin : ∀ x < n, inp.getD x false = true) (hn : inp.getD n false = false) :
    ∀ k t d, k ≤ n → ScanInv B w (n - k) inp mem0 d →
      ∃ t' d', Exec M inp adv coins (.loop 3 (scanBody B)) t d t' d' ∧ ScanInv B w n inp mem0 d' ∧
        t' ≤ t + k * (4 * B + 28) + 1 := by
  intro k t d hk hd
  obtain ⟨t', d', hE, ⟨_, h'⟩, ht⟩ := loop_gen (M := M) (inp := inp) (adv := adv) (coins := coins) 3 (scanBody B)
    (fun k d => k ≤ n ∧ ScanInv B w (n - k) inp mem0 d) (4 * B + 26)
    (by rintro d ⟨_, hd⟩; rw [hd.r3, Nat.sub_zero, hn]; rfl)
    (by rintro k d ⟨hk, hd⟩; rw [hd.r3, hin _ (by omega)]; simp [bt])
    (by
      rintro k t d ⟨hk, hd⟩
      obtain ⟨t', d', hE, hd', ht⟩ := scanBody_exec (M := M) (inp := inp) (adv := adv) (coins := coins)
        B w n (n - (k + 1)) mem0 hB hBM h5 hnM (by omega) (hin _ (by omega)) (t + 1) d hd
      refine ⟨t', d', hE, ⟨by omega, ?_⟩, by omega⟩
      rwa [show n - (k + 1) + 1 = n - k by omega] at hd')
    k t d ⟨hk, hd⟩
  exact ⟨t', d', hE, by simpa using h', ht⟩

theorem scan_exec (B w n : ℕ) (hB : 1 ≤ B) (hBM : B < M) (h5 : 5 < M) (hw : w = 2 ^ B - 1) (hwM : w < M)
    (hnM : 2 * n + 2 < M) (hin : ∀ x < n, inp.getD x false = true) (hn : inp.getD n false = false)
    (t : ℕ) (d : DState) (hout : d.output = []) :
    ∃ t' d', Exec M inp adv coins (scan B) t d t' d' ∧ ScanInv B w n inp d.mem d' ∧
      t' ≤ t + n * (4 * B + 28) + 13 := by
  set l : List BitInstr := [.constant 0 1, .constant 1 0, .constant 2 0, .constant 4 0, .constant 5 2,
    .constant 6 0, .constant 7 B, .constant 9 5, .constant 10 1, .constant 11 1,
    .constant 13 (2 ^ B - 1), .input 3 2]
  have hE1 := exec_ins_list (M := M) (inp := inp) (adv := adv) (coins := coins) l (by simp [l, isCoin]) t d
  have h0 : ScanInv B w (n - n) inp d.mem (runIns M inp adv l d) := by
    rw [Nat.sub_self]
    constructor <;> simp [l, runIns, basicEff, Function.update_apply, hout, bt, ite_modM M (by omega)]
    all_goals first | exact Nat.mod_eq_of_lt (by omega) | (rw [← hw]; exact Nat.mod_eq_of_lt hwM)
  obtain ⟨t', d', hE, hd', ht⟩ := scan_loop (M := M) (inp := inp) (adv := adv) (coins := coins) B w n d.mem hB hBM h5
    hnM hin hn n _ _ le_rfl h0
  exact ⟨t', d', Exec.seq hE1 hE, hd', by simp only [l, List.length] at ht; omega⟩

theorem tcomp_exec (s w : ℕ) (hsw : s * w < M) (hs : s < M) (t : ℕ) (d : DState) (h6 : d.reg 6 = s)
    (h13 : d.reg 13 = w) :
    ∃ t' d', Exec M inp adv coins tcomp t d t' d' ∧ d'.reg 14 = s * w ∧
      (∀ r, r ≠ 14 → r ≠ 15 → d'.reg r = d.reg r) ∧ d'.mem = d.mem ∧ d'.output = d.output ∧
      t' ≤ t + s * 4 + 3 := by
  set l : List BitInstr := [.constant 14 0, .copy 15 6]
  set d1 := runIns M inp adv l d
  obtain ⟨t', d', hE, ⟨_, h15', h14', h13', hfr, hm, ho⟩, ht⟩ := loop_inv (M := M) (inp := inp) (adv := adv)
    (coins := coins) 15 (.seq (I (.add 14 14 13)) (I (.dec 15)))
    (fun k d' => k ≤ s ∧ d'.reg 15 = k ∧ d'.reg 14 = (s - k) * w ∧ d'.reg 13 = w ∧
      (∀ r, r ≠ 14 → r ≠ 15 → d'.reg r = d1.reg r) ∧ d'.mem = d1.mem ∧ d'.output = d1.output)
    2 (fun k d h => h.2.1)
    (by
      rintro k t d2 ⟨hk, h15, h14, h13, hfr, hm, ho⟩
      have hle : (s - k) * w ≤ s * w := Nat.mul_le_mul_right _ (by omega)
      have hsk : (s - (k + 1)) * w + w = (s - k) * w := by
        rw [show s - k = s - (k + 1) + 1 by omega, Nat.succ_mul]
      refine ⟨_, _, Exec.seq (Exec.ins (.add 14 14 13) _ _) (Exec.ins (.dec 15) _ _), ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [basicEff, Function.update_apply, h15]; exact Nat.mod_eq_of_lt (by omega)
      · simp [basicEff, Function.update_apply, h14, h13]; rw [hsk]; exact Nat.mod_eq_of_lt (by omega)
      · simp [basicEff, Function.update_apply, h13]
      · intro r hr1 hr2; simp [basicEff, Function.update_apply, hr1, hr2, hfr r hr1 hr2]
      · simp [basicEff, hm]
      · simp [basicEff, ho])
    s (t + l.length) d1
    ⟨le_rfl, by simp [d1, l, runIns, basicEff, Function.update_apply, h6]; exact Nat.mod_eq_of_lt hs,
      by simp [d1, l, runIns, basicEff, Function.update_apply],
      by simp [d1, l, runIns, basicEff, Function.update_apply, h13], fun r _ _ => rfl, rfl, rfl⟩
  refine ⟨t', d', exec_pre l (by decide) [_] (exec_seqs_single hE), by simpa using h14', ?_, ?_, ?_, ?_⟩
  · intro r hr1 hr2; rw [hfr r hr1 hr2]; simp [d1, l, runIns, basicEff, Function.update_apply, hr1, hr2]
  · rw [hm]; simp [d1, l, runIns, basicEff]
  · rw [ho]; simp [d1, l, runIns, basicEff]
  · simp only [l, List.length] at ht; omega

theorem ct_seqs (L : List Stmt) (h : ∀ p ∈ L, CT p) : CT (seqs L) := by
  induction L with
  | nil => exact CT.skip
  | cons p L ih => exact CT.seq (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem ct_lgInc (B : ℕ) : CT (lgInc B) := by
  unfold lgInc dblR0 seqs I
  repeat (any_goals (first | exact CT.skip | apply CT.seq | apply CT.ite | apply CT.cloop | exact CT.ins _ rfl))
  all_goals simp [NW, wr]

theorem runIns_regsLt (hM : 0 < M) (l : List BitInstr) : ∀ d, RegsLt M d → RegsLt M (runIns M inp adv l d) := by
  induction l with
  | nil => intro d hd; simpa [runIns] using hd
  | cons i l ih =>
    intro d hd
    have := ih (basicEff M inp adv false d i) (basicEff_regsLt hM _ _ _ hd)
    simpa [runIns] using this

theorem loop_gen_nt (r : ℕ) (b : Stmt) (I : ℕ → DState → Prop)
    (hI0 : ∀ d, I 0 d → d.reg r = 0) (hIs : ∀ k d, I (k + 1) d → d.reg r ≠ 0)
    (hstep : ∀ k t d, I (k+1) d → ∃ t' d', Exec M inp adv coins b (t+1) d t' d' ∧ I k d') :
    ∀ k t d, I k d → ∃ t' d', Exec M inp adv coins (.loop r b) t d t' d' := by
  intro k
  induction k with
  | zero => intro t d hd; exact ⟨_, _, Exec.loopExit (hI0 d hd)⟩
  | succ k ih =>
    intro t d hd
    obtain ⟨t1, d1, h1, hd1⟩ := hstep k t d hd
    obtain ⟨t2, d2, h2⟩ := ih (t1 + 1) d1 hd1
    exact ⟨t2, d2, Exec.loopStep (hIs k d hd) h1 h2⟩

theorem scan_weak (B n : ℕ) (hM : 2 ≤ M) (hnM : n < M)
    (hin : ∀ x < n, inp.getD x false = true) (hn : inp.getD n false = false) (t : ℕ) (d : DState)
    (hd : RegsLt M d) :
    ∃ t' d', Exec M inp adv coins (scan B) t d t' d' := by
  have hM0 : 0 < M := by omega
  set l : List BitInstr := [.constant 0 1, .constant 1 0, .constant 2 0, .constant 4 0, .constant 5 2,
    .constant 6 0, .constant 7 B, .constant 9 5, .constant 10 1, .constant 11 1,
    .constant 13 (2 ^ B - 1), .input 3 2]
  have hE1 := exec_ins_list (M := M) (inp := inp) (adv := adv) (coins := coins) l (by simp [l, isCoin]) t d
  have hM2 : ∀ b : Bool, bt b % M = bt b := by
    intro b; cases b <;> simp [bt]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t', d', hE⟩ := loop_gen_nt (M := M) (inp := inp) (adv := adv) (coins := coins) 3 (scanBody B)
    (fun k d => k ≤ n ∧ d.reg 2 = n - k ∧ d.reg 3 = bt (inp.getD (n - k) false) ∧ RegsLt M d)
    (by rintro d ⟨_, _, h3, _⟩; rw [h3, Nat.sub_zero, hn]; rfl)
    (by rintro k d ⟨hk, _, h3, _⟩; rw [h3, hin _ (by omega)]; simp [bt])
    (by
      rintro k t d1 ⟨hk, h2, h3, hd1⟩
      set l2 : List BitInstr := [.inc 1, .inc 2, .dec 5]
      set d2 := runIns M inp adv l2 d1
      have hd2 : RegsLt M d2 := runIns_regsLt hM0 l2 d1 hd1
      have e2 : d2.reg 2 = n - (k + 1) + 1 := by
        simp [d2, l2, runIns, basicEff, Function.update_apply, h2]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨t3, d3, hE3⟩ := CT.total (M := M) (inp := inp) (adv := adv) (coins := coins) hM0
        (CT.ite (r := 5) (ct_lgInc B) CT.skip) (t + 1 + l2.length) d2 hd2
      have n2 : d3.reg 2 = d2.reg 2 := hE3.reg_nw 2 (by simp [NW, lgInc, dblR0, seqs, I, wr])
      have hd3 := hE3.regsLt hM0 hd2
      refine ⟨_, _, exec_pre l2 (by decide) [_, _] (Exec.seq hE3 (exec_seqs_single (Exec.ins (.input 3 2) _ _))),
        by omega, ?_, ?_, basicEff_regsLt hM0 _ _ _ hd3⟩
      · simp [basicEff, Function.update_apply, n2, e2]; omega
      · simp [basicEff, Function.update_apply, n2, e2]
        rw [show n - (k + 1) + 1 = n - k by omega]
        exact hM2 _)
    n (t + l.length) _ ⟨le_rfl, by simp [l, runIns, basicEff, Function.update_apply],
      by simp [l, runIns, basicEff, Function.update_apply]; exact hM2 _, runIns_regsLt hM0 l d hd⟩
  exact ⟨t', d', Exec.seq hE1 hE⟩

end
end TST

open Classical
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

theorem tabInv_congr (R0 j : ℕ) (w : ℕ → ℕ → Bool) (m m' : ℕ → Bool) (dep : Bool)
    (h : ∀ a, (a < R0 ∨ R0 + R0 ≤ a) → m a = m' a) (hT : TabInv R0 j w m dep) : TabInv R0 j w m' dep := by
  have hp : pivSet R0 m = pivSet R0 m' := by
    ext p; simp only [pivSet, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
    · rwa [← h p (Or.inl h1)]
    · rwa [h p (Or.inl h1)]
  have hr : ∀ p, rowOf R0 m p = rowOf R0 m' p := by
    intro p; funext k; simp only [rowOf]; apply h; right
    have : 2 * R0 ≤ (p + 2) * R0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hs : rowSpan R0 m = rowSpan R0 m' := by simp only [rowSpan, hp, hr]
  exact ⟨fun p hp' => by rw [← hr]; exact hT.lead p (hp ▸ hp'), by rw [← hs]; exact hT.span,
    by rw [← hp]; exact hT.card, hT.dep⟩

theorem adr_le (a0 e0 : ℕ) : ∀ i, adr a0 e0 i ≤ a0 + i * e0 := by
  intro i
  induction i with
  | zero => simp [adr]
  | succ i ih => simp only [adr]; rw [Nat.succ_mul]; omega

section
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}

def wcol (inp : List Bool) (n T s w : ℕ) (j : ℕ) : ℕ → Bool :=
  fun k => lbF w (fun i => inp.getD (adr (n + T + j) (n - 2) i) false) s k

theorem col_exec (hM : 2 ≤ M) (n s w R0 T N0 j : ℕ) (dep : Bool) (hR0 : R0 = (w + 1) ^ s) (hT : T = s * w)
    (hRM : (R0 + 2) * R0 < M) (hw : w < M) (hs : s < M) (hn2 : 2 + T ≤ n)
    (hjN : j ≤ N0) (hadr : n + T + j + 1 + T * n < M) (t : ℕ) (d : DState)
    (h17 : d.reg 17 = n + T + j) (h0 : d.reg 0 = 1) (h1 : d.reg 1 = n) (h6 : d.reg 6 = s) (h11 : d.reg 11 = R0)
    (h13 : d.reg 13 = w) (h33 : d.reg 33 = bt dep) (hTab : TabInv R0 j (wcol inp n T s w) d.mem dep) :
    ∃ t' d', Exec M inp adv coins col t d t' d' ∧ d'.reg 17 = n + T + (j + 1) ∧
      (∃ dep', d'.reg 33 = bt dep' ∧ TabInv R0 (j + 1) (wcol inp n T s w) d'.mem dep') ∧
      (∀ r, r ≠ 17 → r ≠ 33 → r < 17 → d'.reg r = d.reg r) ∧ d'.output = d.output ∧
      t' ≤ t + s * (w * (8 * R0 + 9) + 6) + 27 * R0 + (9 * R0 + 5) * N0 + 32 := by
  have hR2 : R0 + R0 < M := by nlinarith
  have hR0pos : 0 < R0 := by rw [hR0]; positivity
  set l : List BitInstr := [.copy 18 17, .copy 19 1, .dec 19, .dec 19]
  set d1 := runIns M inp adv l d
  have hnM : n < M := by nlinarith
  have hfr1 : ∀ r, r ≠ 18 → r ≠ 19 → d1.reg r = d.reg r := by
    intro r h1 h2; simp [d1, l, runIns, basicEff, Function.update_apply, h1, h2]
  obtain ⟨t2, d2, hE2, f2, ft2⟩ := lift_exec (M := M) (inp := inp) (adv := adv) (coins := coins) hM R0 s w
    (n + T + j) (n - 2) hR0 hR2 hw hs (by rw [← hT]; omega) (by omega)
    (lt_of_le_of_lt (adr_le _ _ _) (by
      have : s * w * (n - 2) ≤ T * n := by rw [hT]; exact Nat.mul_le_mul_left _ (by omega)
      omega))
    (t + l.length) d1
    (by rw [hfr1 0 (by omega) (by omega), h0]) (by rw [hfr1 11 (by omega) (by omega), h11])
    (by rw [hfr1 13 (by omega) (by omega), h13]) (by rw [hfr1 6 (by omega) (by omega), h6])
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h17]; exact Nat.mod_eq_of_lt (by omega))
    (by simp [d1, l, runIns, basicEff, Function.update_apply, h1]
        rw [Nat.mod_eq_of_lt hnM, dec_val1 _ _ hnM (by omega), dec_val1 _ _ (by omega) (by omega)]; omega)
  have nw2 : ∀ r, (r < 18 ∨ r = 33) → d2.reg r = d1.reg r := by
    intro r hr; exact hE2.reg_nw r (by simp [NW, lift, liftBlock, liftC, liftK, seqs, I, wr]; omega)
  obtain ⟨t3, d3, hE3, f3, ft3⟩ := reduce_exec (M := M) (inp := inp) (adv := adv) (coins := coins) hM R0 hRM t2 d2
    (by rw [nw2 11 (by omega), hfr1 11 (by omega) (by omega), h11])
  have nw3 : ∀ r, (r < 21 ∨ r = 33) → d3.reg r = d2.reg r := by
    intro r hr; exact hE3.reg_nw r (by simp [NW, reduce, redP, xorRow, xorK, seqs, I, wr]; omega)
  have back : ∀ r, (r < 18 ∨ r = 33) → d3.reg r = d.reg r := by
    intro r hr; rw [nw3 r (by omega), nw2 r hr, hfr1 r (by omega) (by omega)]
  obtain ⟨t4, d4, hE4, f4, g4, ft4⟩ := lead_exec (M := M) (inp := inp) (adv := adv) (coins := coins) hM R0 hRM t3 d3
    (by rw [back 11 (by omega), h11]) (by rw [back 0 (by omega), h0]) dep (by rw [back 33 (by omega), h33])
  have nw4 : ∀ r, r < 21 → d4.reg r = d3.reg r := by
    intro r hr; exact hE4.reg_nw r (by simp [NW, lead, leadP, insRow, cpK, seqs, I, wr]; omega)

  have hm1 : d1.mem = d.mem := by simp [d1, l, runIns, basicEff]
  have hT2 : TabInv R0 j (wcol inp n T s w) d2.mem dep := by
    apply tabInv_congr R0 j _ d.mem d2.mem dep _ hTab
    intro a ha; rw [f2 a, if_neg (by omega), hm1]
  have hV : ∀ k < R0, d2.mem (R0 + k) = wcol inp n T s w j k := by
    intro k hk; rw [f2, if_pos (by omega)]; simp [wcol]
  have hstep := column_step R0 j (wcol inp n T s w) d2.mem dep hT2 hV
  have hcard := hT2.card
  have hcardN : (9 * R0 + 5) * (pivSet R0 d2.mem).card ≤ (9 * R0 + 5) * N0 :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨_, _, exec_pre l (by decide) [_, _, _, _] (Exec.seq hE2 (Exec.seq hE3 (Exec.seq hE4
    (exec_seqs_single (Exec.ins (.inc 17) _ _))))), ?_, ⟨dep || !(leadF R0 (false, d3.mem) R0).1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [basicEff, Function.update_apply]
    rw [nw4 17 (by omega), back 17 (by omega), h17]; exact Nat.mod_eq_of_lt (by omega)
  · simp [basicEff, Function.update_apply, g4]
  · simp only [basicEff]; rw [f4, f3]; exact hstep
  · intro r h1 h2 h3; simp [basicEff, Function.update_apply, h1]
    rw [nw4 r (by omega), back r (by omega)]
  · simp only [basicEff]
    rw [hE4.output_noemit (by simp [NoEmit, lead, leadP, insRow, cpK, seqs, I, isEmit]),
      hE3.output_noemit (by simp [NoEmit, reduce, redP, xorRow, xorK, seqs, I, isEmit]),
      hE2.output_noemit (by simp [NoEmit, lift, liftBlock, liftC, liftK, seqs, I, isEmit])]
    simp [d1, l, runIns, basicEff]
  · simp only [l, List.length] at ft2; omega

theorem mainLoop_exec (hM : 2 ≤ M) (n s w R0 T N0 : ℕ) (hR0 : R0 = (w + 1) ^ s) (hT : T = s * w)
    (hRM : (R0 + 2) * R0 < M) (hw : w < M) (hs : s < M) (hn2 : 2 + T ≤ n) (hN0 : N0 < M)
    (hadr : n + T + N0 + 1 + T * n < M) (t : ℕ) (d : DState)
    (h10 : d.reg 10 = N0) (h14 : d.reg 14 = T) (h0 : d.reg 0 = 1) (h1 : d.reg 1 = n) (h6 : d.reg 6 = s)
    (h11 : d.reg 11 = R0) (h13 : d.reg 13 = w) (hmem : ∀ p < R0, d.mem p = false) :
    ∃ t' d', Exec M inp adv coins mainLoop t d t' d' ∧
      (∃ dep, d'.reg 33 = bt dep ∧ TabInv R0 N0 (wcol inp n T s w) d'.mem dep) ∧ d'.output = d.output ∧
      t' ≤ t + N0 * (s * (w * (8 * R0 + 9) + 6) + 27 * R0 + (9 * R0 + 5) * N0 + 35) + 4 := by
  set C := s * (w * (8 * R0 + 9) + 6) + 27 * R0 + (9 * R0 + 5) * N0 + 32 with hC
  set l : List BitInstr := [.constant 33 0, .copy 16 10, .add 17 1 14]
  set d1 := runIns M inp adv l d
  have hfr1 : ∀ r, r ≠ 33 → r ≠ 16 → r ≠ 17 → d1.reg r = d.reg r := by
    intro r h1 h2 h3; simp [d1, l, runIns, basicEff, Function.update_apply, h1, h2, h3]
  obtain ⟨t', d', hE, ⟨_, h16', h17', h0', h1', h6', h11', h13', ⟨dep, hd33, hdT⟩, ho'⟩, ht⟩ := loop_inv (M := M)
    (inp := inp) (adv := adv) (coins := coins) 16 (.seq col (I (.dec 16)))
    (fun k d' => k ≤ N0 ∧ d'.reg 16 = k ∧ d'.reg 17 = n + T + (N0 - k) ∧ d'.reg 0 = 1 ∧ d'.reg 1 = n ∧
      d'.reg 6 = s ∧ d'.reg 11 = R0 ∧ d'.reg 13 = w ∧
      (∃ dep, d'.reg 33 = bt dep ∧ TabInv R0 (N0 - k) (wcol inp n T s w) d'.mem dep) ∧ d'.output = d.output)
    (C + 1) (fun k d h => h.2.1)
    (by
      rintro k t d2 ⟨hk, h16, h17, h0, h1, h6, h11, h13, ⟨dep, h33, hTab⟩, ho⟩
      obtain ⟨t3, d3, hE3, g17, ⟨dep', g33, gT⟩, gfr, go, gt⟩ := col_exec (M := M) (inp := inp) (adv := adv)
        (coins := coins) hM n s w R0 T N0 (N0 - (k + 1)) dep hR0 hT hRM hw hs hn2 (by omega) (by omega)
        (t + 1) d2 h17 h0 h1 h6 h11 h13 h33 hTab
      refine ⟨_, _, Exec.seq hE3 (Exec.ins (.dec 16) _ _), ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨dep', ?_, ?_⟩, ?_⟩, ?_⟩
      · simp [basicEff, Function.update_apply]; rw [gfr 16 (by omega) (by omega) (by omega), h16]
        rw [dec_val1 _ _ (by omega) (by omega)]; omega
      · simp [basicEff, Function.update_apply, g17]; congr 1; omega
      · simp [basicEff, Function.update_apply]; rw [gfr 0 (by omega) (by omega) (by omega), h0]
      · simp [basicEff, Function.update_apply]; rw [gfr 1 (by omega) (by omega) (by omega), h1]
      · simp [basicEff, Function.update_apply]; rw [gfr 6 (by omega) (by omega) (by omega), h6]
      · simp [basicEff, Function.update_apply]; rw [gfr 11 (by omega) (by omega) (by omega), h11]
      · simp [basicEff, Function.update_apply]; rw [gfr 13 (by omega) (by omega) (by omega), h13]
      · simp [basicEff, Function.update_apply, g33]
      · simp only [basicEff]; rwa [show N0 - k = N0 - (k + 1) + 1 by omega]
      · simp [basicEff, go, ho]
      · omega)
    N0 (t + l.length) d1
    ⟨le_rfl, by simp [d1, l, runIns, basicEff, Function.update_apply, h10]; exact Nat.mod_eq_of_lt hN0,
      by simp [d1, l, runIns, basicEff, Function.update_apply, h1, h14]; exact Nat.mod_eq_of_lt (by omega),
      by rw [hfr1 0 (by omega) (by omega) (by omega), h0], by rw [hfr1 1 (by omega) (by omega) (by omega), h1],
      by rw [hfr1 6 (by omega) (by omega) (by omega), h6], by rw [hfr1 11 (by omega) (by omega) (by omega), h11],
      by rw [hfr1 13 (by omega) (by omega) (by omega), h13],
      ⟨false, by simp [d1, l, runIns, basicEff, Function.update_apply, bt],
        by rw [Nat.sub_self]; apply tabInv_zero; intro p hp; simp [d1, l, runIns, basicEff, hmem p hp]⟩,
      by simp [d1, l, runIns, basicEff]⟩
  refine ⟨t', d', exec_pre l (by decide) [_] (exec_seqs_single hE), ⟨dep, hd33, by simpa using hdT⟩, ho', ?_⟩
  simp only [l, List.length] at ht
  have : N0 * (C + 1 + 2) = N0 * (s * (w * (8 * R0 + 9) + 6) + 27 * R0 + (9 * R0 + 5) * N0 + 35) := by
    rw [hC]
  omega

end
end TST

open Classical
set_option autoImplicit false

open MaoLowDegree.Counterexample

namespace TST

theorem flatMap_getD {α β : Type} (f : α → List β) (d : β) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length) (x : ℕ), x < (f l[k]).length →
      (l.flatMap f).getD (((l.take k).map (fun a => (f a).length)).sum + x) d = (f l[k]).getD x d := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons a l ih =>
    intro k hk x hx
    cases k with
    | zero => simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons]
              simp only [List.getElem_cons_zero] at hx ⊢
              exact List.getD_append _ _ _ _ hx
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show (f a).length + ((List.take k l).map (fun a => (f a).length)).sum + x - (f a).length =
        ((List.take k l).map (fun a => (f a).length)).sum + x by omega]
      exact ih k (by simp at hk; omega) x hx

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

def eoff (n i : ℕ) : ℕ := ((List.range i).map (fun i' => n - 1 - i')).sum

theorem row_eq {n : ℕ} (Y : Graph n) (i : Fin n) :
    (List.finRange n).filterMap (fun j => if h : i < j then some (Y ⟨(i, j), h⟩) else none) =
      (List.range' (i.val + 1) (n - 1 - i.val)).map (fun j => edgeAt Y i.val j) := by
  have h1 : ∀ l : List (Fin n), l.filterMap (fun j => if h : i < j then some (Y ⟨(i, j), h⟩) else none) =
      (l.filter (fun j => decide (i.val < j.val))).map (fun j => edgeAt Y i.val j.val) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : i < a
      · have ha' : i.val < a.val := ha
        rw [List.filterMap_cons, dif_pos ha, List.filter_cons, if_pos (by simpa using ha'), List.map_cons, ih]
        simp only [edgeAt, dif_pos i.isLt, dif_pos a.isLt]
        rw [dif_pos (by omega)]
        simp only [orderedEdge]
        rw [dif_pos ha]
      · have ha' : ¬ i.val < a.val := ha
        rw [List.filterMap_cons, dif_neg ha, List.filter_cons, if_neg (by simpa using ha'), ih]
  rw [h1]
  have h2 : (List.filter (fun j : Fin n => decide (i.val < j.val)) (List.finRange n)).map (fun j => edgeAt Y i.val j.val) =
      ((List.filter (fun j : ℕ => decide (i.val < j)) (List.range n))).map (fun j => edgeAt Y i.val j) := by
    rw [← map_val_finRange, List.filter_map, List.map_map]
    rfl
  rw [h2]
  congr 1
  have hsplit : List.range n = List.range' 0 (i.val + 1) ++ List.range' (i.val + 1) (n - 1 - i.val) := by
    rw [List.range_eq_range']
    have := @List.range'_append 0 (i.val + 1) (n - 1 - i.val) 1
    simp only [one_mul, zero_add] at this
    rw [this]; congr 1; omega
  rw [hsplit, List.filter_append]
  rw [(List.filter_eq_nil_iff).mpr (by intro a ha; simp [List.mem_range'] at ha; simp; omega), List.nil_append]
  rw [List.filter_eq_self.mpr (by intro a ha; simp [List.mem_range'] at ha; simp; omega)]

theorem graphBits_getD {n : ℕ} (Y : Graph n) (i j : ℕ) (hij : i < j) (hj : j < n) :
    (graphBits Y).getD (eoff n i + (j - i - 1)) false = edgeAt Y i j := by
  have hi : i < n := by omega
  unfold graphBits
  set f : Fin n → List Bool := fun i => (List.finRange n).filterMap fun j =>
    if h : i < j then some (Y ⟨(i, j), h⟩) else none with hf
  have hlen : ∀ a : Fin n, (f a).length = n - 1 - a.val := by
    intro a; simp only [f]; rw [row_eq]; simp
  have hsum : ((List.take i (List.finRange n)).map (fun a => (f a).length)).sum = eoff n i := by
    unfold eoff
    rw [show (List.take i (List.finRange n)).map (fun a => (f a).length) =
      ((List.take i (List.finRange n)).map Fin.val).map (fun i' => n - 1 - i') by
        rw [List.map_map]; congr 1; funext a; simp [hlen]]
    rw [List.map_take, map_val_finRange, List.take_range, min_eq_left (by omega)]
  have key := flatMap_getD f false (List.finRange n) i (by simp; omega) (j - i - 1)
    (by simp [hlen]; omega)
  rw [hsum] at key
  rw [key]
  simp only [f, List.getElem_finRange]
  rw [row_eq]
  simp only [Fin.cast_mk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]
  simp; congr 1; omega

theorem eoff_succ (n i : ℕ) : eoff n (i + 1) = eoff n i + (n - 1 - i) := by
  simp [eoff, List.range_succ]

theorem graphInput_getD_bits {n : ℕ} (Y : Graph n) (x : ℕ) :
    (graphInput Y).getD (n + 1 + x) false = (graphBits Y).getD x false := by
  unfold graphInput
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem graphInput_getD_lt {n : ℕ} (Y : Graph n) (x : ℕ) (hx : x < n) :
    (graphInput Y).getD x false = true := by
  unfold graphInput
  rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa using hx)]
  simp [hx]

theorem graphInput_getD_n {n : ℕ} (Y : Graph n) : (graphInput Y).getD n false = false := by
  unfold graphInput
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp

end TST

open Classical
set_option autoImplicit false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

theorem adr_formula (n V : ℕ) (hV : V < n) :
    ∀ i, i < V → adr (n + V) (n - 2) i = n + 1 + (eoff n i + (V - i - 1)) := by
  intro i
  induction i with
  | zero => intro h; simp [adr, eoff]; omega
  | succ i ih =>
    intro h
    simp only [adr]
    rw [ih (by omega), eoff_succ]
    omega

theorem input_bit {n : ℕ} (Y : Graph n) (V i : ℕ) (hV : V < n) (hi : i < V) :
    (graphInput Y).getD (adr (n + V) (n - 2) i) false = edgeAt Y i V := by
  rw [adr_formula n V hV i hi, graphInput_getD_bits, graphBits_getD Y i V hi hV]

theorem wcol_eq_tlLift {n : ℕ} (Y : Graph n) (B : ℕ) (hB : 1 ≤ B) (j : ℕ) (hj : tlAnchors B n + j < n)
    (c : Fin (tlS B n) → Fin (2 ^ B)) :
    vec ((2 ^ B - 1 + 1) ^ tlS B n) (wcol (graphInput Y) n (tlAnchors B n) (tlS B n) (2 ^ B - 1) j)
        (finCongr (by rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]) (finFunctionFinEquiv c)) =
      tlLift B (tlS B n) (tlColumn B Y j) c := by
  have hw1 : 2 ^ B - 1 + 1 = 2 ^ B := Nat.sub_add_cancel Nat.one_le_two_pow
  have hdig : ∀ b : Fin (tlS B n), ((finFunctionFinEquiv c : Fin ((2 ^ B) ^ tlS B n)) : ℕ) / (2 ^ B - 1 + 1) ^ (b : ℕ) % (2 ^ B - 1 + 1) = (c b : ℕ) := by
    intro b
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv c) b
    rw [Equiv.symm_apply_apply] at this
    rw [hw1]; exact this.symm
  simp only [vec, wcol, finCongr_apply, Fin.val_cast, tlLift, tlColumn]
  have hfac : ∀ b : Fin (tlS B n), (if ((c b : ℕ) = 0) then (1 : ZMod 2) else
      (if edgeAt Y (b.val * (2 ^ B - 1) + (c b : ℕ) - 1) (tlAnchors B n + j) then 1 else 0)) =
      if ((c b : ℕ) = 0 ∨ edgeAt Y (b.val * (2 ^ B - 1) + (c b : ℕ) - 1) (tlAnchors B n + j) = true) then 1 else 0 := by
    intro b; by_cases h : (c b : ℕ) = 0 <;> simp [h]
  rw [Finset.prod_congr rfl (fun b _ => hfac b), Finset.prod_boole]
  congr 1
  simp only [lbF, decide_eq_true_eq, Finset.mem_univ, true_implies, Nat.add_assoc n]
  apply propext
  constructor
  · intro h b
    have := h b.val b.isLt
    rw [hdig b] at this
    by_cases hc0 : (c b : ℕ) = 0
    · left; exact hc0
    rcases this with h0 | h1
    · left; exact h0
    · right
      have hcb : (c b : ℕ) ≤ 2 ^ B - 1 := by have := (c b).isLt; omega
      have hidx : b.val * (2 ^ B - 1) + (c b : ℕ) - 1 < tlAnchors B n := by
        have : b.val * (2 ^ B - 1) + (2 ^ B - 1) ≤ tlS B n * (2 ^ B - 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ b.isLt
        simp only [tlAnchors]; omega
      rw [← input_bit Y _ _ hj (by omega)]; exact h1
  · intro h b hb
    have := h ⟨b, hb⟩
    rw [hdig ⟨b, hb⟩]
    by_cases hc0 : (c ⟨b, hb⟩ : ℕ) = 0
    · left; exact hc0
    rcases this with h0 | h1
    · left; exact h0
    · right
      have hcb : (c ⟨b, hb⟩ : ℕ) ≤ 2 ^ B - 1 := by have := (c ⟨b, hb⟩).isLt; omega
      have hidx : b * (2 ^ B - 1) + (c ⟨b, hb⟩ : ℕ) - 1 < tlAnchors B n := by
        have : b * (2 ^ B - 1) + (2 ^ B - 1) ≤ tlS B n * (2 ^ B - 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
        simp only [tlAnchors]; omega
      rw [input_bit Y _ _ hj (by omega)]; exact h1

theorem linIndep_iff {n : ℕ} (Y : Graph n) (B : ℕ) (hB : 1 ≤ B) (hg : tlAnchors B n + tlCols n ≤ n) :
    LinearIndependent (ZMod 2) (fun j : Fin (tlCols n) =>
        vec ((2 ^ B - 1 + 1) ^ tlS B n) (wcol (graphInput Y) n (tlAnchors B n) (tlS B n) (2 ^ B - 1) j.val)) ↔
      LinearIndependent F₂ (fun j : Fin (tlCols n) => tlLift B (tlS B n) (tlColumn B Y j.val)) := by
  have h : (2 ^ B) ^ tlS B n = (2 ^ B - 1 + 1) ^ tlS B n := by rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
  set e : (Fin (tlS B n) → Fin (2 ^ B)) ≃ Fin ((2 ^ B - 1 + 1) ^ tlS B n) :=
    finFunctionFinEquiv.trans (finCongr h) with he
  set f := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e with hf
  have hcomp : (fun j : Fin (tlCols n) => tlLift B (tlS B n) (tlColumn B Y j.val)) =
      (f.toLinearMap) ∘ (fun j : Fin (tlCols n) =>
        vec ((2 ^ B - 1 + 1) ^ tlS B n) (wcol (graphInput Y) n (tlAnchors B n) (tlS B n) (2 ^ B - 1) j.val)) := by
    funext j c
    simp only [Function.comp_apply, LinearEquiv.coe_coe, hf, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]
    rw [← wcol_eq_tlLift Y B hB j.val (by have := j.isLt; omega) c]
    rfl
  rw [hcomp, LinearMap.linearIndependent_iff _ (LinearEquiv.ker f)]

end TST

open Classical
set_option autoImplicit false

namespace TST

theorem two_mul_le_two_pow (z : ℕ) : 2 * z ≤ 2 ^ z := by
  induction z with
  | zero => simp
  | succ z ih =>
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp
    · have : 2 ≤ 2 ^ z := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hz
      rw [pow_succ]; omega

theorem L_mul_le (B L : ℕ) (hL : 2 * B + 6 ≤ L) : L * 2 ^ B ≤ 2 ^ (L - 2) := by
  have h1 : L ≤ 2 * (L - 2 - B) := by omega
  have h2 := two_mul_le_two_pow (L - 2 - B)
  calc L * 2 ^ B ≤ 2 ^ (L - 2 - B) * 2 ^ B := Nat.mul_le_mul_right _ (le_trans h1 h2)
    _ = 2 ^ (L - 2) := by rw [← pow_add]; congr 1; omega

theorem guard_large (B n : ℕ) (hn : 2 ^ (2 * B + 6) ≤ n) :
    Nat.log2 n / B * (2 ^ B - 1) + 2 ^ (Nat.log2 n / 5) + 2 ≤ n := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 2 * B + 6); omega
  set L := Nat.log2 n with hLdef
  have hL : 2 * B + 6 ≤ L := (Nat.le_log2 hn0).mpr hn
  have hLn : 2 ^ L ≤ n := Nat.log2_self_le hn0
  have h1 : L / B * (2 ^ B - 1) ≤ L * 2 ^ B :=
    Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have h2 := L_mul_le B L hL
  have h3 : 2 ^ (L / 5) ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ≤ 2 ^ (L - 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 2 ^ L = 4 * 2 ^ (L - 2) := by
    rw [show L = (L - 2) + 2 by omega, pow_add]; norm_num; ring_nf
  omega

theorem size_facts (n : ℕ) (hn : 1 ≤ n) (B : ℕ) :
    2 ^ (B * (Nat.log2 n / B)) ≤ n ∧ 2 ^ (Nat.log2 n / 5) ≤ n ∧
    2 ^ (Nat.log2 n / 5) * 2 ^ (Nat.log2 n / 5) ≤ n ∧ Nat.log2 n ≤ n ∧
    2 ^ (Nat.log2 n / 5) * (Nat.log2 n / B) ≤ 9 * n := by
  have hn0 : n ≠ 0 := by omega
  set L := Nat.log2 n with hLdef
  have hLn : 2 ^ L ≤ n := Nat.log2_self_le hn0
  have hLL : L < 2 ^ L := Nat.lt_two_pow_self
  refine ⟨le_trans (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _)) hLn,
    le_trans (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)) hLn, ?_, by omega, ?_⟩
  · rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hLn
  · have hN : L / 5 < 2 ^ (L / 5) := Nat.lt_two_pow_self
    have hsq : 2 ^ (L / 5) * 2 ^ (L / 5) ≤ n := by
      rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hLn
    have hN1 : 2 ^ (L / 5) ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)) hLn
    have hLB : L / B ≤ L := Nat.div_le_self _ _
    have : 2 ^ (L / 5) * (L / B) ≤ 2 ^ (L / 5) * (5 * 2 ^ (L / 5) + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

end TST

open Classical
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

theorem ct_tcomp : CT tcomp := by
  unfold tcomp seqs I
  repeat (any_goals (first | exact CT.skip | apply CT.seq | apply CT.ite | apply CT.cloop | exact CT.ins _ rfl))
  all_goals simp [NW, wr, seqs]

theorem ct_mainLoop : CT mainLoop := by
  unfold mainLoop col lift liftBlock liftC liftK reduce redP xorRow xorK lead leadP insRow cpK seqs I
  repeat (any_goals (first | exact CT.skip | apply CT.seq | apply CT.ite | apply CT.cloop | exact CT.ins _ rfl))
  all_goals simp [NW, wr, seqs]

theorem noemit_scan (B : ℕ) : NoEmit (scan B) := by
  simp [NoEmit, scan, scanInit, scanBody, lgInc, dblR0, seqs, I, isEmit]

theorem noemit_tcomp : NoEmit tcomp := by simp [NoEmit, tcomp, seqs, I, isEmit]

theorem noemit_mainLoop : NoEmit mainLoop := by
  simp [NoEmit, mainLoop, col, lift, liftBlock, liftC, liftK, reduce, redP, xorRow, xorK, lead, leadP, insRow, cpK,
    seqs, I, isEmit]

theorem wf_prog (B : ℕ) : (prog B).WF := by
  simp [Stmt.WF, prog, scan, scanInit, scanBody, lgInc, dblR0, tcomp, mainLoop, col, lift, liftBlock, liftC, liftK,
    reduce, redP, xorRow, xorK, lead, leadP, insRow, cpK, seqs, I, isBasic]

theorem nocoin_prog (B : ℕ) : NoCoin (prog B) := by
  simp [NoCoin, prog, scan, scanInit, scanBody, lgInc, dblR0, tcomp, mainLoop, col, lift, liftBlock, liftC, liftK,
    reduce, redP, xorRow, xorK, lead, leadP, insRow, cpK, seqs, I, isCoin]

theorem modQ_big (n : ℕ) : (n + 2) * (n + 2) < modQ 4 n := by
  have hP : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
  have : modQ 4 n = (2 ^ (Nat.log2 (n + 2) + 1)) ^ 4 := by
    unfold modQ; rw [← pow_mul, Nat.mul_comm]
  rw [this]
  set P := 2 ^ (Nat.log2 (n + 2) + 1)
  have h2 : (n + 2) * (n + 2) < P * P := Nat.mul_self_lt_mul_self hP
  have h3 : P * P ≤ P ^ 4 := by
    rw [show P ^ 4 = (P * P) * (P * P) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem init_regsLt (M : ℕ) (hM : 0 < M) : RegsLt M DState.init := by
  intro i; simp [DState.init]; exact hM

theorem prog_weak (B n : ℕ) (Y : Graph n) (coins : ℕ → Bool) :
    ∃ t' d', Exec (modQ 4 n) (graphInput Y) [] coins (prog B) 0 DState.init t' d' ∧ ∃ b, d'.output = [b] := by
  have hM := modQ_big n
  have hM0 : 0 < modQ 4 n := by nlinarith
  obtain ⟨t1, d1, h1⟩ := scan_weak (M := modQ 4 n) (inp := graphInput Y) (adv := []) (coins := coins) B n
    (by nlinarith) (by nlinarith) (fun x hx => graphInput_getD_lt Y x hx) (graphInput_getD_n Y) 0 DState.init
    (init_regsLt _ hM0)
  have r1 := h1.regsLt hM0 (init_regsLt _ hM0)
  obtain ⟨t2, d2, h2⟩ := CT.total (M := modQ 4 n) (inp := graphInput Y) (adv := []) (coins := coins) hM0 ct_tcomp t1 d1 r1
  have r2 := h2.regsLt hM0 r1
  obtain ⟨t3, d3, h3⟩ := CT.total (M := modQ 4 n) (inp := graphInput Y) (adv := []) (coins := coins) hM0 ct_mainLoop t2 d2 r2
  refine ⟨_, _, Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq (Exec.ins (.emit 33) _ _) (Exec.skip _ _)))),
    d3.reg 33 % 2 == 1, ?_⟩
  simp only [basicEff]
  rw [h3.output_noemit noemit_mainLoop, h2.output_noemit noemit_tcomp, h1.output_noemit (noemit_scan B)]
  simp [DState.init]

def Ct (B : ℕ) : ℕ := 4 * B + 153 * (2 ^ B - 1) + 300

theorem time_bound (B n s w R0 N0 L : ℕ) (hn : 1 ≤ n) (hR0 : R0 ≤ n) (hN0 : N0 ≤ n) (hNN : N0 * N0 ≤ n)
    (hs : s ≤ n) (hNs : N0 * s ≤ 9 * n) (t1 t2 t3 : ℕ) (h1 : t1 ≤ n * (4 * B + 28) + 13)
    (h2 : t2 ≤ t1 + s * 4 + 3)
    (h3 : t3 ≤ t2 + N0 * (s * (w * (8 * R0 + 9) + 6) + 27 * R0 + (9 * R0 + 5) * N0 + 35) + 4) :
    t3 + 1 + 1 ≤ (4 * B + 153 * w + 300) * n ^ 2 := by
  have e1 : N0 * (s * (w * (8 * R0 + 9) + 6)) ≤ (9 * n) * (w * (8 * n + 9) + 6) := by
    rw [show N0 * (s * (w * (8 * R0 + 9) + 6)) = (N0 * s) * (w * (8 * R0 + 9) + 6) by ring]
    exact Nat.mul_le_mul hNs (by gcongr)
  have e2 : N0 * (27 * R0) ≤ 27 * (n * n) := by nlinarith
  have e3 : N0 * ((9 * R0 + 5) * N0) ≤ n * (9 * n + 5) := by
    rw [show N0 * ((9 * R0 + 5) * N0) = (N0 * N0) * (9 * R0 + 5) by ring]
    exact Nat.mul_le_mul hNN (by omega)
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have e4 : n * (4 * B + 28) ≤ (4 * B + 28) * n ^ 2 := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hn2
  have e5 : (9 * n) * (w * (8 * n + 9) + 6) ≤ (153 * w + 54) * n ^ 2 := by nlinarith
  have hexp : N0 * (s * (w * (8 * R0 + 9) + 6) + 27 * R0 + (9 * R0 + 5) * N0 + 35) =
      N0 * (s * (w * (8 * R0 + 9) + 6)) + N0 * (27 * R0) + N0 * ((9 * R0 + 5) * N0) + 35 * N0 := by ring
  have hsq : n * n = n ^ 2 := by ring
  have hexp2 : (4 * B + 153 * w + 300) * n ^ 2 = (4 * B + 28) * n ^ 2 + (153 * w + 54) * n ^ 2 + 218 * n ^ 2 := by ring
  have hexp3 : n * (9 * n + 5) = 9 * n ^ 2 + 5 * n := by ring
  omega

theorem prog_strong (B : ℕ) (hB : 1 ≤ B) (n : ℕ) (hn : 2 ^ (2 * B + 6) ≤ n) (Y : Graph n) (coins : ℕ → Bool) :
    ∃ t' d', Exec (modQ 4 n) (graphInput Y) [] coins (prog B) 0 DState.init t' d' ∧
      d'.output = [tlTest B Y] ∧ t' + 1 ≤ Ct B * n ^ 2 := by
  set M := modQ 4 n with hMdef
  have hM := modQ_big n
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hBn : 2 ^ B ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn
  have h5n : 64 ≤ n := le_trans (by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (2 * B + 6) := Nat.pow_le_pow_right (by omega) (by omega)) hn
  have hBlt : B < 2 ^ B := Nat.lt_two_pow_self
  obtain ⟨sR0, sN0, sNN, sL, sNs⟩ := size_facts n hn1 B
  have hg := guard_large B n hn
  have hguard : tlAnchors B n + tlCols n ≤ n := by simp only [tlAnchors, tlCols, tlS]; omega
  set L := Nat.log2 n with hL
  set s := L / B with hs
  set w := 2 ^ B - 1 with hw
  set N0 := 2 ^ (L / 5) with hN0
  have hsL : s ≤ L := Nat.div_le_self _ _
  have hwB : w ≤ 2 ^ B := Nat.sub_le _ _
  have hR0' : (w + 1) ^ s = 2 ^ (B * s) := by rw [hw, Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul]
  set R0 := (w + 1) ^ s with hR0
  set T := s * w with hT
  have hTn : T + N0 + 2 ≤ n := hg
  have hR0n : R0 ≤ n := by rw [hR0']; exact sR0
  clear_value R0 T N0
  have hsq : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
  have hnM : n < M := by omega
  have hRR : (R0 + 2) * R0 < M := by
    have : (R0 + 2) * R0 ≤ (n + 2) * n := Nat.mul_le_mul (by omega) hR0n
    have h' : (n + 2) * n = n * n + 2 * n := by ring
    omega
  have hTnn : T * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)

  obtain ⟨t1, d1, hE1, hI1, ht1⟩ := scan_exec (M := M) (inp := graphInput Y) (adv := []) (coins := coins) B w n hB
    (by omega) (by omega) rfl (by omega) (by omega) (fun x hx => graphInput_getD_lt Y x hx)
    (graphInput_getD_n Y) 0 DState.init rfl

  have hsw : s * w ≤ n := by omega
  obtain ⟨t2, d2, hE2, g14, gfr, gm, go, gt2⟩ := tcomp_exec (M := M) (inp := graphInput Y) (adv := []) (coins := coins)
    s w (by omega) (by omega) t1 d1 hI1.r6 hI1.r13

  obtain ⟨t3, d3, hE3, ⟨dep, hd33, hTab⟩, ho3, ht3⟩ := mainLoop_exec (M := M) (inp := graphInput Y) (adv := [])
    (coins := coins) (by omega) n s w R0 T N0 hR0 hT hRR (by omega) (by omega) (by omega)
    (by omega) (by omega) t2 d2
    (by rw [gfr 10 (by omega) (by omega), hN0]; exact hI1.r10) (by rw [g14, hT])
    (by rw [gfr 0 (by omega) (by omega)]; exact hI1.r0) (by rw [gfr 1 (by omega) (by omega)]; exact hI1.r1)
    (by rw [gfr 6 (by omega) (by omega)]; exact hI1.r6)
    (by rw [gfr 11 (by omega) (by omega), hI1.r11]; first | rw [hR0, hR0'] | rw [hR0']) (by rw [gfr 13 (by omega) (by omega)]; exact hI1.r13)
    (by intro p _; rw [gm, hI1.mem]; rfl)
  refine ⟨_, _, Exec.seq hE1 (Exec.seq hE2 (Exec.seq hE3 (Exec.seq (Exec.ins (.emit 33) _ _) (Exec.skip _ _)))),
    ?_, ?_⟩
  · simp only [basicEff]
    rw [ho3, go, hI1.out, hd33]
    have hdep := hTab.dep
    subst hR0 hT hN0
    have htl : tlTest B Y = dep := by
      unfold tlTest
      rw [if_pos hguard, hdep]
      congr 2
      exact propext (linIndep_iff Y B hB hguard).symm
    rw [htl]; cases dep <;> rfl
  · have := time_bound B n s w R0 N0 L hn1 hR0n sN0 sNN (by omega) sNs t1 t2 t3 (by omega) gt2 ht3
    simpa [Ct] using this

end TST

open Classical Filter
set_option autoImplicit false

open MaoLowDegree.Counterexample MaoLowDegree.Counterexample.DSL

namespace TST

theorem runBits_halted_le (A : BitProgram) (n : ℕ) (input advice : List Bool) (coins : ℕ → Bool)
    (k : ℕ) (h : (runBits A n input advice coins k).halted = true) :
    ∀ j, (runBits A n input advice coins (k + j)).halted = true := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [← add_assoc]; simp only [runBits]
    have : bitStep A n input advice (coins (k + j)) (runBits A n input advice coins (k + j)) =
        runBits A n input advice coins (k + j) := by simp [bitStep, ih]
    rw [this]; exact ih

theorem Ct_pos (B : ℕ) : 0 < Ct B := by unfold Ct; omega

end TST

theorem solution (B : ℕ) (hB : 1 ≤ B) :
    ∃ A : BitProgram, QuadraticTest A ∧
      ∀ᶠ n : ℕ in atTop, ∀ Y : Graph n, ∀ out : List Bool,
        outputMass A n (graphInput Y) [] out = if out = [tlTest B Y] then 1 else 0 := by
  refine ⟨mkProgram 4 (TST.prog B), ⟨TST.mkProgram_noCoins 4 _ (TST.nocoin_prog B), by simp [mkProgram],
    TST.Ct B, 2 ^ (2 * B + 6), TST.Ct_pos B, ?_, ?_⟩, ?_⟩
  · intro n hn Y coins
    obtain ⟨t', d', hE, _, ht⟩ := TST.prog_strong B hB n hn Y coins
    obtain ⟨h1, _, _⟩ := tl_dsl_top 4 (TST.prog B) (TST.wf_prog B) n (graphInput Y) [] coins t' d' hE
    have := TST.runBits_halted_le _ n _ _ coins (t' + 1) h1 (TST.Ct B * n ^ 2 - (t' + 1))
    rwa [show t' + 1 + (TST.Ct B * n ^ 2 - (t' + 1)) = TST.Ct B * n ^ 2 by omega] at this
  · intro n Y
    obtain ⟨t', d', hE, b, hb⟩ := TST.prog_weak B n Y (fun _ => false)
    obtain ⟨h1, h2, _⟩ := tl_dsl_top 4 (TST.prog B) (TST.wf_prog B) n (graphInput Y) [] (fun _ => false) t' d' hE
    refine ⟨t' + 1, h1, ?_⟩
    rw [h2, hb]; cases b <;> simp
  · rw [eventually_atTop]
    refine ⟨2 ^ (2 * B + 6), fun n hn Y out => ?_⟩
    obtain ⟨t', d', hE, hout, _⟩ := TST.prog_strong B hB n hn Y (fun _ => false)
    obtain ⟨h1, h2, _⟩ := tl_dsl_top 4 (TST.prog B) (TST.wf_prog B) n (graphInput Y) [] (fun _ => false) t' d' hE
    exact tl_coinfree_outputMass _ (TST.mkProgram_noCoins 4 _ (TST.nocoin_prog B)) n (graphInput Y) [] (t' + 1)
      [tlTest B Y] h1 (by rw [h2, hout]) out
