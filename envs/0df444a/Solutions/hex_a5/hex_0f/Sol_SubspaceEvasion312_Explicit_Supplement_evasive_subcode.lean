-- Prove2me | solution 1 for SubspaceEvasion312.Explicit.Supplement.evasive_subcode
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:27:47.722733+00:00
-- url     : https://prove2.me/submissions/b2c71cce-271c-4517-9e80-ab02acfa906c

import Definitions.hex_31.hex_96.Def_SubspaceEvasion312_Explicit_Supplement_codes
open SubspaceEvasion312.Explicit

namespace EvSubAux
variable {F : Type} [Field F]
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Classical in
noncomputable def exec (ins : Instruction F) (ns : List ℕ) (xs : List F) (z : MachineState F) :
    MachineState F :=
  match ins with
  | .halt => z
  | .literal d v => {z with pc := z.pc + 1, natReg := Function.update z.natReg d v}
  | .inputNat d i => {z with pc := z.pc + 1, natReg := Function.update z.natReg d (ns.getD i 0)}
  | .addNat d a b => {z with pc := z.pc + 1, natReg := Function.update z.natReg d (z.natReg a + z.natReg b)}
  | .subNat d a b => {z with pc := z.pc + 1, natReg := Function.update z.natReg d (z.natReg a - z.natReg b)}
  | .mulNat d a b => {z with pc := z.pc + 1, natReg := Function.update z.natReg d (z.natReg a * z.natReg b)}
  | .divNat d a b => {z with pc := z.pc + 1, natReg := Function.update z.natReg d (z.natReg a / z.natReg b)}
  | .modNat d a b => {z with pc := z.pc + 1, natReg := Function.update z.natReg d (z.natReg a % z.natReg b)}
  | .branchNat a b y n => {z with pc := if z.natReg a = z.natReg b then y else n}
  | .constant d v => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg d v}
  | .add d a b => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg d (z.fieldReg a + z.fieldReg b)}
  | .sub d a b => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg d (z.fieldReg a - z.fieldReg b)}
  | .mul d a b => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg d (z.fieldReg a * z.fieldReg b)}
  | .inv d a => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg d (z.fieldReg a)⁻¹}
  | .load d a => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg d (z.fieldReg (z.natReg a))}
  | .store a s => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg (z.natReg a) (z.fieldReg s)}
  | .input d a => {z with pc := z.pc + 1, fieldReg := Function.update z.fieldReg d (xs.getD (z.natReg a) 0)}
  | .branch a b y n => {z with pc := if z.fieldReg a = z.fieldReg b then y else n}
  | .jump p => {z with pc := p}
  | .output s => {z with pc := z.pc + 1, out := z.fieldReg s :: z.out}
  | .outputNat s => {z with pc := z.pc + 1, natOut := z.natReg s :: z.natOut}

theorem step_of_get {P : Program F} {ns : List ℕ} {xs : List F} {z : MachineState F}
    {ins : Instruction F} (hg : P[z.pc]? = some ins) (hne : ins ≠ .halt) :
    step P ns xs z = some (exec ins ns xs z) := by
  cases ins <;> simp_all [step, exec]

theorem runFrom_succ_of {P : Program F} {ns : List ℕ} {xs : List F} {B t : ℕ}
    {w : MachineState F} {ins : Instruction F}
    (hb : ∀ i, w.natReg i ≤ B) (hg : P[w.pc]? = some ins) (hne : ins ≠ .halt) :
    runFrom P ns xs B (t + 1) w = runFrom P ns xs B t (exec ins ns xs w) := by
  rw [runFrom, if_pos hb, hg]
  cases ins <;> simp_all [step_of_get hg]

theorem runFrom_halt {P : Program F} {ns : List ℕ} {xs : List F} {B t : ℕ}
    {w : MachineState F}
    (hb : ∀ i, w.natReg i ≤ B) (hg : P[w.pc]? = some .halt) :
    runFrom P ns xs B (t + 1) w = some w := by
  rw [runFrom, if_pos hb, hg]

theorem run_step_goal {P : Program F} {ns : List ℕ} {xs : List F} {B t : ℕ}
    {w : MachineState F} {ins : Instruction F} {R : Option (MachineState F)}
    (hb : ∀ i, w.natReg i ≤ B) (hg : P[w.pc]? = some ins) (hne : ins ≠ .halt)
    (h : runFrom P ns xs B t (exec ins ns xs w) = R) :
    runFrom P ns xs B (t + 1) w = R := by
  rw [runFrom_succ_of hb hg hne, h]

theorem runFrom_some_bound {P : Program F} {ns : List ℕ} {xs : List F} {B : ℕ} :
    ∀ {t : ℕ} {w w' : MachineState F}, runFrom P ns xs B t w = some w' → ∀ i, w.natReg i ≤ B
  | 0, w, w', h => by simp [runFrom] at h
  | t + 1, w, w', h => by
      rw [runFrom] at h
      split_ifs at h with hb
      exact hb

theorem runFrom_out_len {P : Program F} {ns : List ℕ} {xs : List F} {B : ℕ} :
    ∀ {t : ℕ} {w w' : MachineState F}, runFrom P ns xs B t w = some w' →
      w.out.length ≤ w'.out.length ∧ w'.out.length ≤ w.out.length + t
  | 0, w, w', h => by simp [runFrom] at h
  | t + 1, w, w', h => by
      rw [runFrom] at h
      split_ifs at h with hb
      cases hg : P[w.pc]? with
      | none => simp [hg, step] at h
      | some ins =>
        by_cases hh : ins = .halt
        · subst hh; simp [hg] at h; subst h; omega
        · have hs := step_of_get (ns := ns) (xs := xs) hg hh
          have h2 : runFrom P ns xs B t (exec ins ns xs w) = some w' := by
            cases ins <;> simp_all
          have ih := runFrom_out_len h2
          have : w.out.length ≤ (exec ins ns xs w).out.length ∧
              (exec ins ns xs w).out.length ≤ w.out.length + 1 := by
            cases ins <;> simp [exec]
          omega

/-! register interleaving -/
def mix3 {α : Type} (a b c : ℕ → α) (i : ℕ) : α :=
  if i % 3 = 0 then a (i / 3) else if i % 3 = 1 then b (i / 3) else c (i / 3)

section mixlemmas
variable {α : Type} (a b c : ℕ → α) (i : ℕ) (v : α)
@[simp] theorem mix3_0 : mix3 a b c (3 * i) = a i := by simp [mix3]
@[simp] theorem mix3_1 : mix3 a b c (3 * i + 1) = b i := by
  simp only [mix3]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
@[simp] theorem mix3_2 : mix3 a b c (3 * i + 2) = c i := by
  simp only [mix3]; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
@[simp] theorem mix3_0' : mix3 a b c (i * 3) = a i := by rw [Nat.mul_comm]; simp
@[simp] theorem mix3_1' : mix3 a b c (i * 3 + 1) = b i := by rw [Nat.mul_comm]; simp
@[simp] theorem mix3_2' : mix3 a b c (i * 3 + 2) = c i := by rw [Nat.mul_comm]; simp
@[simp] theorem mix3_n2 : mix3 a b c 2 = c 0 := mix3_2 a b c 0
@[simp] theorem mix3_n5 : mix3 a b c 5 = c 1 := mix3_2 a b c 1
@[simp] theorem mix3_n8 : mix3 a b c 8 = c 2 := mix3_2 a b c 2
@[simp] theorem mix3_n11 : mix3 a b c 11 = c 3 := mix3_2 a b c 3
@[simp] theorem mix3_n14 : mix3 a b c 14 = c 4 := mix3_2 a b c 4

theorem mix3_ext (f : ℕ → α) (h0 : ∀ i, f (3 * i) = a i) (h1 : ∀ i, f (3 * i + 1) = b i)
    (h2 : ∀ i, f (3 * i + 2) = c i) : f = mix3 a b c := by
  funext j
  obtain ⟨i, rfl | rfl | rfl⟩ : ∃ i, j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2 :=
    ⟨j / 3, by omega⟩
  · simp [h0]
  · simp [h1]
  · simp [h2]

@[simp] theorem upd_mix3_0 : Function.update (mix3 a b c) (3 * i) v = mix3 (Function.update a i v) b c := by
  apply mix3_ext <;> intro j <;> simp [Function.update_apply] <;> (try split_ifs) <;> first | rfl | omega | simp | (intro h; omega)
@[simp] theorem upd_mix3_1 : Function.update (mix3 a b c) (3 * i + 1) v = mix3 a (Function.update b i v) c := by
  apply mix3_ext <;> intro j <;> simp [Function.update_apply] <;> (try split_ifs) <;> first | rfl | omega | simp | (intro h; omega)
@[simp] theorem upd_mix3_2 : Function.update (mix3 a b c) (3 * i + 2) v = mix3 a b (Function.update c i v) := by
  apply mix3_ext <;> intro j <;> simp [Function.update_apply] <;> (try split_ifs) <;> first | rfl | omega | simp | (intro h; omega)
@[simp] theorem upd_mix3_0' : Function.update (mix3 a b c) (i * 3) v = mix3 (Function.update a i v) b c := by
  rw [Nat.mul_comm]; simp
@[simp] theorem upd_mix3_1' : Function.update (mix3 a b c) (i * 3 + 1) v = mix3 a (Function.update b i v) c := by
  rw [Nat.mul_comm]; simp
@[simp] theorem upd_mix3_2' : Function.update (mix3 a b c) (i * 3 + 2) v = mix3 a b (Function.update c i v) := by
  rw [Nat.mul_comm]; simp
@[simp] theorem upd_mix3_n2 : Function.update (mix3 a b c) 2 v = mix3 a b (Function.update c 0 v) :=
  upd_mix3_2 a b c 0 v
@[simp] theorem upd_mix3_n5 : Function.update (mix3 a b c) 5 v = mix3 a b (Function.update c 1 v) :=
  upd_mix3_2 a b c 1 v
end mixlemmas

def tmp (cnt T : ℕ) (j : ℕ) : ℕ :=
  if j = 0 then cnt else if j = 1 then T else if j = 2 then 3 else if j = 3 then 1
  else if j = 4 then 2 else 0

@[simp] theorem tmp_0 (c T : ℕ) : tmp c T 0 = c := rfl
@[simp] theorem tmp_1 (c T : ℕ) : tmp c T 1 = T := rfl
@[simp] theorem tmp_2 (c T : ℕ) : tmp c T 2 = 3 := rfl
@[simp] theorem tmp_3 (c T : ℕ) : tmp c T 3 = 1 := rfl
@[simp] theorem tmp_4 (c T : ℕ) : tmp c T 4 = 2 := rfl
@[simp] theorem upd_tmp_0 (c T v : ℕ) : Function.update (tmp c T) 0 v = tmp v T := by
  funext j; simp [Function.update_apply, tmp]; split_ifs <;> simp_all
@[simp] theorem upd_tmp_1 (c T v : ℕ) : Function.update (tmp c T) 1 v = tmp c v := by
  funext j; simp [Function.update_apply, tmp]; split_ifs <;> simp_all

theorem tmp_le {c T B : ℕ} (hc : c ≤ B) (hT : T ≤ B) (h3 : 3 ≤ B) (j : ℕ) : tmp c T j ≤ B := by
  unfold tmp; split_ifs <;> omega

theorem mix3_le {a b c : ℕ → ℕ} {B : ℕ} (ha : ∀ i, a i ≤ B) (hb : ∀ i, b i ≤ B)
    (hc : ∀ i, c i ≤ B) (j : ℕ) : mix3 a b c j ≤ B := by
  unfold mix3; split_ifs <;> simp_all

def buf (l : List F) (j : ℕ) : F := l.reverse.getD j 0

@[simp] theorem upd_buf (l : List F) (x : F) :
    Function.update (buf l) l.length x = buf (x :: l) := by
  funext j
  simp only [Function.update_apply, buf, List.reverse_cons]
  split_ifs with h
  · subst h; simp
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [List.getElem?_append_left (by simpa using h')]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp [List.getElem?_eq_none (show l.reverse.length ≤ j by simp; omega)]
      rw [List.getElem?_eq_none (by simp; omega)]; simp


/-! translation -/
def nop : Instruction F := .subNat 5 5 5

def pad (l : List (Instruction F)) : List (Instruction F) := l ++ List.replicate (5 - l.length) nop

def trA (base : ℕ) : Instruction F → List (Instruction F)
  | .halt => pad [.jump base]
  | .literal d v => pad [.literal (3 * d) v]
  | .inputNat d i => pad [.inputNat (3 * d) i]
  | .addNat d a b => pad [.addNat (3 * d) (3 * a) (3 * b)]
  | .subNat d a b => pad [.subNat (3 * d) (3 * a) (3 * b)]
  | .mulNat d a b => pad [.mulNat (3 * d) (3 * a) (3 * b)]
  | .divNat d a b => pad [.divNat (3 * d) (3 * a) (3 * b)]
  | .modNat d a b => pad [.modNat (3 * d) (3 * a) (3 * b)]
  | .branchNat a b y n => pad [.branchNat (3 * a) (3 * b) (3 + 5 * y) (3 + 5 * n)]
  | .constant d v => pad [.constant (3 * d) v]
  | .add d a b => pad [.add (3 * d) (3 * a) (3 * b)]
  | .sub d a b => pad [.sub (3 * d) (3 * a) (3 * b)]
  | .mul d a b => pad [.mul (3 * d) (3 * a) (3 * b)]
  | .inv d a => pad [.inv (3 * d) (3 * a)]
  | .load d a => pad [.mulNat 5 (3 * a) 8, .load (3 * d) 5]
  | .store a s => pad [.mulNat 5 (3 * a) 8, .store 5 (3 * s)]
  | .input d a => pad [.input (3 * d) (3 * a)]
  | .branch a b y n => pad [.branch (3 * a) (3 * b) (3 + 5 * y) (3 + 5 * n)]
  | .jump p => pad [.jump (3 + 5 * p)]
  | .output s => pad [.mulNat 5 2 8, .addNat 5 5 14, .store 5 (3 * s), .addNat 2 2 11]
  | .outputNat s => pad [.outputNat (3 * s)]

def trE (base : ℕ) : Instruction F → List (Instruction F)
  | .halt => pad [.halt]
  | .literal d v => pad [.literal (3 * d + 1) v]
  | .inputNat d i => pad [.inputNat (3 * d + 1) i]
  | .addNat d a b => pad [.addNat (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .subNat d a b => pad [.subNat (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .mulNat d a b => pad [.mulNat (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .divNat d a b => pad [.divNat (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .modNat d a b => pad [.modNat (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .branchNat a b y n => pad [.branchNat (3 * a + 1) (3 * b + 1) (base + 5 * y) (base + 5 * n)]
  | .constant d v => pad [.constant (3 * d + 1) v]
  | .add d a b => pad [.add (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .sub d a b => pad [.sub (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .mul d a b => pad [.mul (3 * d + 1) (3 * a + 1) (3 * b + 1)]
  | .inv d a => pad [.inv (3 * d + 1) (3 * a + 1)]
  | .load d a => pad [.mulNat 5 (3 * a + 1) 8, .addNat 5 5 11, .load (3 * d + 1) 5]
  | .store a s => pad [.mulNat 5 (3 * a + 1) 8, .addNat 5 5 11, .store 5 (3 * s + 1)]
  | .input d a => pad [.mulNat 5 (3 * a + 1) 8, .addNat 5 5 14, .load (3 * d + 1) 5]
  | .branch a b y n => pad [.branch (3 * a + 1) (3 * b + 1) (base + 5 * y) (base + 5 * n)]
  | .jump p => pad [.jump (base + 5 * p)]
  | .output s => pad [.output (3 * s + 1)]
  | .outputNat s => pad [.outputNat (3 * s + 1)]

theorem trA_len (b : ℕ) (ins : Instruction F) : (trA b ins).length = 5 := by
  cases ins <;> rfl
theorem trE_len (b : ℕ) (ins : Instruction F) : (trE b ins).length = 5 := by
  cases ins <;> rfl

def pro : Program F := [.literal 8 3, .literal 11 1, .literal 14 2]

def Pc (PA PE : Program F) : Program F :=
  pro ++ PA.flatMap (trA (3 + 5 * PA.length)) ++ PE.flatMap (trE (3 + 5 * PA.length))

theorem flatMap_len5 {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 5) :
    ∀ L : List α, (L.flatMap f).length = 5 * L.length
  | [] => by simp
  | a :: L => by simp [List.flatMap_cons, hf, flatMap_len5 f hf L]; ring

theorem flatMap_get5 {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 5) :
    ∀ (L : List α) (i j : ℕ), j < 5 → (L.flatMap f)[5 * i + j]? = (L[i]?).bind (fun a => (f a)[j]?)
  | [], i, j, hj => by simp
  | a :: L, 0, j, hj => by
      rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]; simp
  | a :: L, i + 1, j, hj => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; omega), hf]
      rw [show 5 * (i + 1) + j - 5 = 5 * i + j by omega, flatMap_get5 f hf L i j hj]
      simp

theorem getA {PA PE : Program F} {p j q : ℕ} {ins X : Instruction F} (hp : PA[p]? = some ins)
    (hj : j < 5) (hq : q = 3 + 5 * p + j) (hX : (trA (3 + 5 * PA.length) ins)[j]? = some X) :
    (Pc PA PE)[q]? = some X := by
  have hpl : p < PA.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hp; simp at hp
  have hl := flatMap_len5 _ (trA_len (3 + 5 * PA.length)) PA
  unfold Pc
  rw [List.getElem?_append_left (by simp [hl, pro]; omega),
    List.getElem?_append_right (by simp [pro]; omega)]
  rw [show q - (pro (F := F)).length = 5 * p + j by simp [pro]; omega,
    flatMap_get5 _ (trA_len _) PA p j hj, hp]
  simpa using hX

theorem getE {PA PE : Program F} {p j q : ℕ} {ins X : Instruction F} (hp : PE[p]? = some ins)
    (hj : j < 5) (hq : q = 3 + 5 * PA.length + 5 * p + j)
    (hX : (trE (3 + 5 * PA.length) ins)[j]? = some X) :
    (Pc PA PE)[q]? = some X := by
  have hl := flatMap_len5 _ (trA_len (3 + 5 * PA.length)) PA
  unfold Pc
  rw [List.getElem?_append_right (by simp [hl, pro]; omega)]
  rw [List.length_append, hl, show q - ((pro (F := F)).length + 5 * PA.length) = 5 * p + j by
      simp [pro]; omega,
    flatMap_get5 _ (trE_len _) PE p j hj, hp]
  simpa using hX

theorem getPro {PA PE : Program F} {q : ℕ} {X : Instruction F} (hX : (pro (F := F))[q]? = some X) :
    (Pc PA PE)[q]? = some X := by
  have hq : q < 3 := by
    by_contra h; rw [List.getElem?_eq_none (by simp [pro]; omega)] at hX; simp at hX
  unfold Pc
  rw [List.getElem?_append_left (by simp [pro]; omega), List.getElem?_append_left (by simp [pro]; omega)]
  exact hX

/-! simulated states -/
def SA (z : MachineState F) (T : ℕ) : MachineState F :=
  ⟨3 + 5 * z.pc, mix3 z.natReg (fun _ => 0) (tmp z.out.length T),
    mix3 z.fieldReg (fun _ => 0) (buf z.out), [], z.natOut⟩

def SE (base : ℕ) (za z : MachineState F) (T : ℕ) : MachineState F :=
  ⟨base + 5 * z.pc, mix3 za.natReg z.natReg (tmp za.out.length T),
    mix3 za.fieldReg z.fieldReg (buf za.out), z.out, z.natOut ++ za.natOut⟩


theorem le3 {x BA B : ℕ} (h : x ≤ BA) (hB : 3 * BA + 2 ≤ B) : x * 3 ≤ B := by omega



theorem simA {PA PE : Program F} {xs : List F} {B BA kmax : ℕ} {z : MachineState F} {T : ℕ}
    {ins : Instruction F}
    (hp : PA[z.pc]? = some ins) (hne : ins ≠ .halt)
    (hz : ∀ i, z.natReg i ≤ BA) (hz' : ∀ i, (exec ins [] xs z).natReg i ≤ BA)
    (hk : (exec ins [] xs z).out.length ≤ kmax) (hT : T ≤ B)
    (hB : 3 * BA + 3 * kmax + 3 ≤ B) :
    ∃ n ≤ 5, ∃ T', T' ≤ B ∧ ∀ t, runFrom (Pc PA PE) [] xs B (n + t) (SA z T) =
      runFrom (Pc PA PE) [] xs B t (SA (exec ins [] xs z) T') := by
  have hkz : z.out.length ≤ kmax := by
    refine le_trans ?_ hk; cases ins <;> simp [exec]
  cases ins with
  | halt => exact absurd rfl hne
  | branchNat a b y n =>
    simp only [exec] at hz' hk
    refine ⟨1, by norm_num, T, hT, fun t => ?_⟩
    rw [Nat.add_comm]
    (refine run_step_goal ?_ (getA hp (j := 0) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i))
    congr 1
    simp only [SA, exec, mix3_0]
    split_ifs <;> simp_all
  | branch a b y n =>
    simp only [exec] at hz' hk
    refine ⟨1, by norm_num, T, hT, fun t => ?_⟩
    rw [Nat.add_comm]
    (refine run_step_goal ?_ (getA hp (j := 0) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i))
    congr 1
    simp only [SA, exec, mix3_0]
    split_ifs <;> simp_all
  | jump p =>
    simp only [exec] at hz' hk
    refine ⟨1, by norm_num, T, hT, fun t => ?_⟩
    rw [Nat.add_comm]
    (refine run_step_goal ?_ (getA hp (j := 0) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i))
    rfl
  | _ =>
    simp only [exec, List.length_cons] at hz' hk
    refine ⟨5, le_refl _, 0, by omega, fun t => ?_⟩
    rw [show 5 + t = t + 1 + 1 + 1 + 1 + 1 by omega]
    (refine run_step_goal ?_ (getA hp (j := 0) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getA hp (j := 1) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getA hp (j := 2) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getA hp (j := 3) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getA hp (j := 4) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i))
    congr 1
    simp [SA, exec, nop] <;> omega

theorem haltA {PA PE : Program F} {xs : List F} {B BA kmax : ℕ} {z : MachineState F} {T : ℕ}
    (hp : PA[z.pc]? = some .halt) (hz : ∀ i, z.natReg i ≤ BA) (hkz : z.out.length ≤ kmax)
    (hT : T ≤ B) (hB : 3 * BA + 3 * kmax + 3 ≤ B) (t : ℕ) :
    runFrom (Pc PA PE) [] xs B (1 + t) (SA z T) =
      runFrom (Pc PA PE) [] xs B t (SE (3 + 5 * PA.length) z initialState T) := by
  have hz' : ∀ i, z.natReg i ≤ BA := hz
  rw [Nat.add_comm]
  (refine run_step_goal ?_ (getA hp (j := 0) (by norm_num) (by simp [SA, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SA, exec, nop, upd_mix3_0, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => by simp) (fun j => tmp_le (by first | omega | exact le3 (hz _) (by omega)) (by first | omega | exact le3 (hz _) (by omega)) (by omega) j) i))
  rfl

theorem le3' {x BA B : ℕ} (h : x ≤ BA) (hB : 3 * BA + 2 ≤ B) : x * 3 + 1 ≤ B := by omega
theorem le3'' {x BA B : ℕ} (h : x ≤ BA) (hB : 3 * BA + 2 ≤ B) : x * 3 + 2 ≤ B := by omega



theorem simE {PA PE : Program F} {xs : List F} {B BA BE kmax : ℕ} {za z : MachineState F} {T : ℕ}
    {ins : Instruction F}
    (hp : PE[z.pc]? = some ins) (hne : ins ≠ .halt)
    (hza : ∀ i, za.natReg i ≤ BA) (hka : za.out.length ≤ kmax)
    (hz : ∀ i, z.natReg i ≤ BE) (hz' : ∀ i, (exec ins [] za.out.reverse z).natReg i ≤ BE)
    (hT : T ≤ B) (hB : 3 * BA + 3 * BE + 3 * kmax + 3 ≤ B) :
    ∃ n ≤ 5, ∃ T', T' ≤ B ∧ ∀ t, runFrom (Pc PA PE) [] xs B (n + t) (SE (3 + 5 * PA.length) za z T) =
      runFrom (Pc PA PE) [] xs B t (SE (3 + 5 * PA.length) za (exec ins [] za.out.reverse z) T') := by
  cases ins with
  | halt => exact absurd rfl hne
  | branchNat a b y n =>
    simp only [exec] at hz'
    refine ⟨1, by norm_num, T, hT, fun t => ?_⟩
    rw [Nat.add_comm]
    (refine run_step_goal ?_ (getE hp (j := 0) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i))
    congr 1
    simp only [SE, exec, mix3_1]
    split_ifs <;> simp_all
  | branch a b y n =>
    simp only [exec] at hz'
    refine ⟨1, by norm_num, T, hT, fun t => ?_⟩
    rw [Nat.add_comm]
    (refine run_step_goal ?_ (getE hp (j := 0) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i))
    congr 1
    simp only [SE, exec, mix3_1]
    split_ifs <;> simp_all
  | jump p =>
    simp only [exec] at hz'
    refine ⟨1, by norm_num, T, hT, fun t => ?_⟩
    rw [Nat.add_comm]
    (refine run_step_goal ?_ (getE hp (j := 0) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i))
    rfl
  | _ =>
    simp only [exec, List.length_cons] at hz'
    refine ⟨5, le_refl _, 0, by omega, fun t => ?_⟩
    rw [show 5 + t = t + 1 + 1 + 1 + 1 + 1 by omega]
    (refine run_step_goal ?_ (getE hp (j := 0) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getE hp (j := 1) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getE hp (j := 2) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getE hp (j := 3) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i)); (refine run_step_goal ?_ (getE hp (j := 4) (by norm_num) (by simp [SE, exec, nop] <;> omega) rfl) (by simp [nop]) ?_; (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i))
    congr 1
    simp [SE, exec, nop, buf] <;> omega

theorem haltE {PA PE : Program F} {xs : List F} {B BA BE kmax : ℕ} {za z : MachineState F} {T : ℕ}
    (hp : PE[z.pc]? = some .halt)
    (hza : ∀ i, za.natReg i ≤ BA) (hka : za.out.length ≤ kmax)
    (hz : ∀ i, z.natReg i ≤ BE) (hT : T ≤ B) (hB : 3 * BA + 3 * BE + 3 * kmax + 3 ≤ B) :
    runFrom (Pc PA PE) [] xs B 1 (SE (3 + 5 * PA.length) za z T) =
      some (SE (3 + 5 * PA.length) za z T) := by
  have hz' : ∀ i, z.natReg i ≤ BE := hz
  refine runFrom_halt (t := 0) ?_ (getE hp (j := 0) (by norm_num) (by simp [SE]) rfl)
  (intro i; simp only [SE, exec, nop, upd_mix3_1, upd_mix3_n2, upd_mix3_n5, mix3_0, mix3_1, mix3_1', mix3_2', mix3_n2, mix3_n5, mix3_n8, mix3_n11, mix3_n14, tmp_0, tmp_1, tmp_2, tmp_3, tmp_4, upd_tmp_0, upd_tmp_1, Nat.sub_self, List.length_cons]; exact mix3_le (fun j => le_trans (hza j) (by omega)) (fun j => by first | exact le_trans (hz j) (by omega) | exact le_trans (hz' j) (by omega)) (fun j => tmp_le (by omega) (by first | omega | exact le3 (hz _) (by omega) | exact le3' (hz _) (by omega) | exact le3'' (hz _) (by omega)) (by omega) j) i)

theorem runFrom_final_bound {P : Program F} {ns : List ℕ} {xs : List F} {B : ℕ} :
    ∀ {t : ℕ} {w w' : MachineState F}, runFrom P ns xs B t w = some w' → ∀ i, w'.natReg i ≤ B
  | 0, w, w', h => by simp [runFrom] at h
  | t + 1, w, w', h => by
      have hb := runFrom_some_bound h
      rw [runFrom, if_pos hb] at h
      cases hg : P[w.pc]? with
      | none => simp [hg, step] at h
      | some ins =>
        by_cases hh : ins = .halt
        · subst hh; simp [hg] at h; subst h; exact hb
        · have hs := step_of_get (ns := ns) (xs := xs) hg hh
          have h2 : runFrom P ns xs B t (exec ins ns xs w) = some w' := by
            cases ins <;> simp_all
          exact runFrom_final_bound h2

theorem runFrom_next {P : Program F} {ns : List ℕ} {xs : List F} {B t : ℕ}
    {w w' : MachineState F} {ins : Instruction F} (h : runFrom P ns xs B (t + 1) w = some w')
    (hg : P[w.pc]? = some ins) (hh : ins ≠ .halt) :
    runFrom P ns xs B t (exec ins ns xs w) = some w' := by
  have hb := runFrom_some_bound h
  rw [runFrom_succ_of hb hg hh] at h; exact h

theorem runFrom_halted {P : Program F} {ns : List ℕ} {xs : List F} {B t : ℕ}
    {w w' : MachineState F} (h : runFrom P ns xs B (t + 1) w = some w')
    (hg : P[w.pc]? = some .halt) : w' = w := by
  have hb := runFrom_some_bound h
  rw [runFrom_halt hb hg] at h; exact (Option.some.inj h).symm

theorem runFrom_cases {P : Program F} {ns : List ℕ} {xs : List F} {B t : ℕ}
    {w w' : MachineState F} (h : runFrom P ns xs B (t + 1) w = some w') :
    ∃ ins, P[w.pc]? = some ins := by
  have hb := runFrom_some_bound h
  rw [runFrom, if_pos hb] at h
  cases hg : P[w.pc]? with
  | none => simp [hg, step] at h
  | some ins => exact ⟨ins, rfl⟩

theorem phaseA {PA PE : Program F} {xs : List F} {B BA kmax : ℕ} {zf : MachineState F}
    (hB : 3 * BA + 3 * kmax + 3 ≤ B) (hkf : zf.out.length ≤ kmax) :
    ∀ (t : ℕ) (z : MachineState F) (T : ℕ), T ≤ B → runFrom PA [] xs BA t z = some zf →
      ∃ n ≤ 5 * t, ∃ T', T' ≤ B ∧ ∀ r, runFrom (Pc PA PE) [] xs B (n + r) (SA z T) =
        runFrom (Pc PA PE) [] xs B r (SE (3 + 5 * PA.length) zf initialState T')
  | 0, z, T, hT, h => by simp [runFrom] at h
  | t + 1, z, T, hT, h => by
      have hb := runFrom_some_bound h
      obtain ⟨ins, hg⟩ := runFrom_cases h
      by_cases hh : ins = .halt
      · subst hh
        have := runFrom_halted h hg; subst this
        exact ⟨1, by omega, T, hT, haltA hg hb hkf hT hB⟩
      · have h2 := runFrom_next h hg hh
        have hz' := runFrom_some_bound h2
        have hk := (runFrom_out_len h2).1
        obtain ⟨n1, hn1, T1, hT1, h1⟩ := simA (PE := PE) hg hh hb hz' (le_trans hk hkf) hT hB
        obtain ⟨n2, hn2, T2, hT2, h3⟩ := phaseA hB hkf t _ T1 hT1 h2
        refine ⟨n1 + n2, by omega, T2, hT2, fun r => ?_⟩
        rw [show n1 + n2 + r = n1 + (n2 + r) by omega, h1, h3]

theorem phaseE {PA PE : Program F} {xs : List F} {B BA BE kmax : ℕ} {za zf : MachineState F}
    (hza : ∀ i, za.natReg i ≤ BA) (hka : za.out.length ≤ kmax)
    (hB : 3 * BA + 3 * BE + 3 * kmax + 3 ≤ B) :
    ∀ (t : ℕ) (z : MachineState F) (T : ℕ), T ≤ B →
      runFrom PE [] za.out.reverse BE t z = some zf →
      ∃ n ≤ 5 * t, ∃ T', runFrom (Pc PA PE) [] xs B n (SE (3 + 5 * PA.length) za z T) =
        some (SE (3 + 5 * PA.length) za zf T')
  | 0, z, T, hT, h => by simp [runFrom] at h
  | t + 1, z, T, hT, h => by
      have hb := runFrom_some_bound h
      obtain ⟨ins, hg⟩ := runFrom_cases h
      by_cases hh : ins = .halt
      · subst hh
        have := runFrom_halted h hg; subst this
        exact ⟨1, by omega, T, haltE hg hza hka hb hT hB⟩
      · have h2 := runFrom_next h hg hh
        have hz' := runFrom_some_bound h2
        obtain ⟨n1, hn1, T1, hT1, h1⟩ := simE (PA := PA) (xs := xs) hg hh hza hka hb hz' hT hB
        obtain ⟨n2, hn2, T2, h3⟩ := phaseE hza hka hB t _ T1 hT1 h2
        refine ⟨n1 + n2, by omega, T2, ?_⟩
        rw [h1, h3]

theorem prologue {PA PE : Program F} {xs : List F} {B : ℕ} (hB : 3 ≤ B) (r : ℕ) :
    runFrom (Pc PA PE) [] xs B (3 + r) initialState =
      runFrom (Pc PA PE) [] xs B r (SA initialState 0) := by
  rw [show 3 + r = r + 1 + 1 + 1 by omega]
  refine run_step_goal ?_ (getPro (q := 0) rfl) (by simp) ?_
  · intro i; simp [initialState]
  refine run_step_goal ?_ (getPro (q := 1) rfl) (by simp) ?_
  · intro i; simp [initialState, exec, Function.update_apply]; split_ifs <;> omega
  refine run_step_goal ?_ (getPro (q := 2) rfl) (by simp) ?_
  · intro i; simp [initialState, exec, Function.update_apply]; split_ifs <;> omega
  congr 1
  simp only [exec, SA, initialState, List.length_nil, MachineState.mk.injEq, true_and]
  refine ⟨?_, ?_, trivial⟩
  · apply mix3_ext <;> intro j <;> simp [Function.update_apply, tmp] <;> (try split_ifs) <;> omega
  · apply mix3_ext <;> intro j <;> simp [buf]

theorem size_flatMap (f : Instruction F → List (Instruction F))
    (hf : ∀ ins, programSize (f ins) ≤ 5 * instructionSize ins) :
    ∀ L : Program F, programSize (L.flatMap f) ≤ 5 * programSize L
  | [] => by simp [programSize]
  | a :: L => by
      have := size_flatMap f hf L
      have h1 := hf a
      simp only [programSize, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at *
      omega

theorem size_Pc (PA PE : Program F) :
    programSize (Pc PA PE) ≤ 8 + 5 * programSize PA + 5 * programSize PE := by
  have hA := size_flatMap (trA (3 + 5 * PA.length)) (fun ins => by
    cases ins <;> simp [trA, pad, nop, programSize, instructionSize] <;> omega) PA
  have hE := size_flatMap (trE (3 + 5 * PA.length)) (fun ins => by
    cases ins <;> simp [trE, pad, nop, programSize, instructionSize] <;> omega) PE
  have hp : programSize (pro (F := F)) = 8 := by
    simp only [pro, programSize, List.map_cons, List.map_nil, instructionSize, List.sum_cons,
      List.sum_nil]
    decide
  unfold Pc
  simp only [programSize, List.map_append, List.sum_append] at *
  omega

theorem compose_runs {PA PE : Program F} {xs mid ys : List F} {TA BA TE BE : ℕ}
    (hA : RunsWithin PA [] xs TA BA mid) (hE : RunsWithin PE [] mid TE BE ys) :
    RunsWithin (Pc PA PE) [] xs (16 * (TA + TE)) (3 * BA + 3 * BE + 3 * TA + 3) ys := by
  obtain ⟨tA, za, hsA, hrA, hoA, hnA⟩ := hA
  obtain ⟨tE, ze, hsE, hrE, hoE, hnE⟩ := hE
  have htA : 1 ≤ tA := by
    rcases tA with _ | _
    · simp [runFrom] at hrA
    · omega
  have hka : za.out.length ≤ TA := by
    have := (runFrom_out_len hrA).2; simp [initialState] at this; omega
  have hza := runFrom_final_bound hrA
  subst hoA
  have hB : 3 * BA + 3 * BE + 3 * TA + 3 = 3 * BA + 3 * BE + 3 * TA + 3 := rfl
  obtain ⟨n1, hn1, T1, hT1, h1⟩ := phaseA (PE := PE) (B := 3 * BA + 3 * BE + 3 * TA + 3)
    (by omega) hka tA initialState 0 (by omega) hrA
  obtain ⟨n2, hn2, T2, h2⟩ := phaseE (PA := PA) (xs := xs) (B := 3 * BA + 3 * BE + 3 * TA + 3)
    hza hka (by omega) tE initialState T1 hT1 hrE
  have hs := size_Pc PA PE
  refine ⟨3 + (n1 + n2), SE (3 + 5 * PA.length) za ze T2, by omega, ?_, ?_, ?_⟩
  · rw [prologue (by omega), h1, h2]
  · exact hoE
  · simp only [SE, List.reverse_append, List.append_eq_nil_iff]
    exact ⟨hnA, hnE⟩

open SubspaceEvasion312.Explicit.Supplement in
theorem enc_injective {F : Type} [Field F] {s n k : ℕ} {C : Code F s n}
    {E : Vec F k →ₗ[F] Blocks F s n} (h : IsEncoder C E) : Function.Injective E := by
  obtain ⟨hk, hr⟩ := h
  have h1 := LinearMap.finrank_range_add_finrank_ker E
  rw [hr, ← hk, Module.finrank_fin_fun] at h1
  have h2 : Module.finrank F (LinearMap.ker E) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp h2

theorem comap_finrank_le {F : Type} [Field F] {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (E : V →ₗ[F] W) (hE : Function.Injective E) (U : Submodule F W) :
    Module.finrank F (U.comap E) ≤ Module.finrank F U := by
  have h1 : Module.finrank F ((U.comap E).map E) = Module.finrank F (U.comap E) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective E hE (U.comap E))).symm
  rw [← h1]
  exact Submodule.finrank_mono (Submodule.map_comap_le E U)
end EvSubAux

open SubspaceEvasion312.Explicit SubspaceEvasion312.Explicit.Supplement EvSubAux

theorem solution :
    ∃ K : ℕ, 0 < K ∧
    ∀ (F : Type) [Field F] [Fintype F] (s n k r c ℓ : ℕ) (R ε ρ : ℝ),
      1 ≤ s → 1 ≤ n → 1 ≤ k → 1 ≤ r → 1 ≤ c → 1 ≤ ℓ → 0 < R → 0 < ε → 0 < ρ →
    ∀ (A : Set (Vec F k)) (C : Code F s n) (E : Vec F k →ₗ[F] Blocks F s n),
      Evasive (F := F) A r c →
      (Fintype.card F : ℝ) ^ ((1 - ε / 2) * k) ≤ (A.ncard : ℝ) →
      IsEncoder C E → R + ε ≤ (k : ℝ) / ((s * n : ℕ) : ℝ) →
      DimensionListRecoverable C ρ ℓ r →
      SetListRecoverable (E '' A) ρ ℓ c ∧ R ≤ setRate (E '' A) ∧
      ∀ (alphabet : Fin (Fintype.card F) ≃ F) (PA PE : Program F) (TA TE BA BE : ℕ),
        Constructable A alphabet PA [] TA BA →
        EvaluatesBlocks PE (fun x => E x) TE BE →
        ∃ (P : Program F) (B : ℕ), B ≤ (BA + BE + TA + TE + 2) ^ K ∧
          EncodableSet (E '' A) alphabet P [] (K * (TA + TE)) B := by
  refine ⟨16, by norm_num, ?_⟩
  intro F _ _ s n k r c ℓ R ε ρ hs hn hk hr hc hl hR hε hρ A C E hev hcard henc hrate hdlr
  have hinj := enc_injective henc
  have hAfin : A.Finite := Set.toFinite A
  have hncard : (E '' A).ncard = A.ncard := Set.ncard_image_of_injective A hinj
  refine ⟨?_, ?_, ?_⟩
  · -- list recovery
    intro S hS T hT
    obtain ⟨U, hUdim, hsub⟩ := hdlr S hS
    have hV := hev (U.comap E) (le_trans (comap_finrank_le E hinj U) hUdim)
    have hTsub : (↑T : Set (Blocks F s n)) ⊆ E '' (A ∩ (U.comap E : Set (Vec F k))) := by
      intro t ht
      obtain ⟨htA, y, hy1, hy2⟩ := hT ht
      obtain ⟨a, ha, rfl⟩ := htA
      have hC : E a ∈ C := by rw [← henc.2]; exact LinearMap.mem_range_self E a
      have hU : E a ∈ U := hsub ⟨hC, y, hy1, hy2⟩
      exact ⟨a, ⟨ha, hU⟩, rfl⟩
    have h1 : (↑T : Set (Blocks F s n)).ncard ≤ (E '' (A ∩ (U.comap E : Set (Vec F k)))).ncard :=
      Set.ncard_le_ncard hTsub (hV.1.image _)
    have h2 := Set.ncard_image_le (f := E) hV.1
    rw [Set.ncard_coe_finset] at h1
    omega
  · -- rate
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hkle : k ≤ s * n := by
      have h1 := Submodule.finrank_le C
      rw [← henc.1] at h1
      have h2 : Module.finrank F (Blocks F s n) = n * s := by
        simp [Blocks, Vec, Module.finrank_pi_fintype, Module.finrank_fin_fun]
      rw [h2] at h1; linarith [Nat.mul_comm n s]
    have hsn : (0 : ℝ) < ((s * n : ℕ) : ℝ) := by
      have : 0 < s * n := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hx1 : (k : ℝ) / ((s * n : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hsn]; exact_mod_cast hkle
    have hx0 : 0 ≤ (k : ℝ) / ((s * n : ℕ) : ℝ) := by positivity
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ ((1 - ε / 2) * k) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hlog : (1 - ε / 2) * k ≤ Real.logb (Fintype.card F) (A.ncard : ℝ) := by
      have := Real.logb_le_logb_of_le hq hpos hcard
      rwa [Real.logb_rpow (by linarith) (ne_of_gt hq)] at this
    unfold setRate
    rw [hncard]
    have h3 : (1 - ε / 2) * k / ((s * n : ℕ) : ℝ) ≤
        Real.logb (Fintype.card F) (A.ncard : ℝ) / ((s * n : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hlog hsn.le
    have h4 : (1 - ε / 2) * k / ((s * n : ℕ) : ℝ) =
        (k : ℝ) / ((s * n : ℕ) : ℝ) - ε / 2 * ((k : ℝ) / ((s * n : ℕ) : ℝ)) := by
      field_simp
    have h5 : ε / 2 * ((k : ℝ) / ((s * n : ℕ) : ℝ)) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ ε / 2)
      linarith
    linarith
  · -- algorithms
    intro alphabet PA PE TA TE BA BE hcon hevl
    obtain ⟨_, d, e, hd, hrun⟩ := hcon
    refine ⟨Pc PA PE, 3 * BA + 3 * BE + 3 * TA + 3, ?_, ?_⟩
    · have h1 : 3 * BA + 3 * BE + 3 * TA + 3 ≤ (BA + BE + TA + TE + 2) ^ 2 := by
        rcases (show BA + BE + TA + TE + 2 ≤ 3 ∨ 3 ≤ BA + BE + TA + TE + 2 by omega) with hx | hx
        · nlinarith
        · nlinarith [Nat.mul_le_mul_left (BA + BE + TA + TE + 2) hx]
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by norm_num))
    · refine ⟨hAfin.image _, d, (finCongr hncard).trans (e.trans (Equiv.Set.image E A hinj)),
        by rw [hncard]; exact hd, fun i => ?_⟩
      exact compose_runs (hrun (finCongr hncard i)) (hevl _)
