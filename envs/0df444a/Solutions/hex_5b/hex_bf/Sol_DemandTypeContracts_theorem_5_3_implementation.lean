-- Prove2me | solution 1 for DemandTypeContracts.theorem_5_3_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:39:44.142385+00:00
-- url     : https://prove2.me/submissions/c858bac7-fd78-44cd-a945-2c9db1f944ea

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model
import Theorems.hex_d0.hex_88.Thm_DemandTypeContracts_facetNormal_of_demandSet_pair

/-! # A small Hoare logic for the unit-cost real-RAM of the mission

Structured commands are compiled to the flat instruction list `Program`; jumps are absolute.
Registers `N 1 = 0` and `N 2 = 1` are reserved constants used for unconditional jumps. -/

namespace DemandTypeContracts
namespace RAM

abbrev Assn := (ℕ → ℕ) → (ℕ → ℝ) → List (ℕ × ℕ) → Prop

def sat (s : MachineState) (A : Assn) : Prop := A s.natReg s.realReg s.output

def jmp (t : ℕ) : Instr := .jumpIfNatLt 1 2 t

def WF (N : ℕ → ℕ) : Prop := N 1 = 0 ∧ N 2 = 1

inductive Cmd where
  | skip
  | basic (i : Instr)
  | seq (c1 c2 : Cmd)
  | ifN (a b : ℕ) (c1 c2 : Cmd)
  | ifR (a b : ℕ) (c1 c2 : Cmd)
  | whileN (a b : ℕ) (body : Cmd)

namespace Cmd

def len : Cmd → ℕ
  | skip => 0
  | basic _ => 1
  | seq c1 c2 => c1.len + c2.len
  | ifN _ _ c1 c2 => c1.len + c2.len + 2
  | ifR _ _ c1 c2 => c1.len + c2.len + 2
  | whileN _ _ b => b.len + 3

def compile : Cmd → ℕ → List Instr
  | skip, _ => []
  | basic i, _ => [i]
  | seq c1 c2, off => c1.compile off ++ c2.compile (off + c1.len)
  | ifN a b c1 c2, off =>
      [Instr.jumpIfNatLt a b (off + c2.len + 2)] ++ c2.compile (off + 1) ++
        [jmp (off + c2.len + 2 + c1.len)] ++ c1.compile (off + c2.len + 2)
  | ifR a b c1 c2, off =>
      [Instr.jumpIfRealLt a b (off + c2.len + 2)] ++ c2.compile (off + 1) ++
        [jmp (off + c2.len + 2 + c1.len)] ++ c1.compile (off + c2.len + 2)
  | whileN a b body, off =>
      [Instr.jumpIfNatLt a b (off + 2), jmp (off + body.len + 3)] ++
        body.compile (off + 2) ++ [jmp off]

theorem length_compile : ∀ (c : Cmd) (off : ℕ), (c.compile off).length = c.len
  | skip, _ => rfl
  | basic _, _ => rfl
  | seq c1 c2, off => by
      simp [compile, len, length_compile c1, length_compile c2]
  | ifN _ _ c1 c2, off => by
      simp [compile, len, length_compile c1, length_compile c2]; omega
  | ifR _ _ c1 c2, off => by
      simp [compile, len, length_compile c1, length_compile c2]; omega
  | whileN _ _ b, off => by
      simp [compile, len, length_compile b]

end Cmd

def CodeAt (P : Program) (off : ℕ) (l : List Instr) : Prop :=
  ∀ k (hk : k < l.length), P[off + k]? = some (l[k]'hk)

theorem CodeAt.append_left {P : Program} {off : ℕ} {l1 l2 : List Instr}
    (h : CodeAt P off (l1 ++ l2)) : CodeAt P off l1 := by
  intro k hk
  have := h k (by simp; omega)
  rw [this]
  simp [List.getElem_append_left hk]

theorem CodeAt.append_right {P : Program} {off : ℕ} {l1 l2 : List Instr}
    (h : CodeAt P off (l1 ++ l2)) : CodeAt P (off + l1.length) l2 := by
  intro k hk
  have := h (l1.length + k) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  simp [List.getElem_append_right]

theorem CodeAt.single {P : Program} {off : ℕ} {i : Instr} (h : CodeAt P off [i]) :
    P[off]? = some i := by
  have := h 0 (by simp)
  simpa using this

/-! ### Run lemmas -/

theorem run_none (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState)
    (h : P[s.pc]? = none) : ∀ t, P.run inp t s = s := by
  intro t; cases t with
  | zero => rfl
  | succ t => simp [Program.run, h]

theorem run_halt (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState)
    (h : P[s.pc]? = some .halt) : ∀ t, P.run inp t s = s := by
  intro t; cases t with
  | zero => rfl
  | succ t => simp [Program.run, h]

theorem run_halted (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState)
    (h : P.IsHalted s) : ∀ t, P.run inp t s = s := by
  rcases h with h | h
  · exact run_none P inp s h
  · exact run_halt P inp s h

theorem run_step (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) (i : Instr)
    (h : P[s.pc]? = some i) (hi : i ≠ .halt) (t : ℕ) :
    P.run inp (t + 1) s = P.run inp t (i.exec inp s) := by
  cases i <;> first | exact absurd rfl hi | simp [Program.run, h]

theorem run_add (P : Program) {n : ℕ} (inp : OracleInput n) :
    ∀ (t1 t2 : ℕ) (s : MachineState), P.run inp (t1 + t2) s = P.run inp t2 (P.run inp t1 s) := by
  intro t1
  induction t1 with
  | zero => intro t2 s; simp [Program.run]
  | succ t1 ih =>
    intro t2 s
    rw [Nat.add_right_comm]
    rcases hs : P[s.pc]? with _ | i
    · rw [run_none P inp s hs, run_none P inp s hs, run_none P inp s hs]
    · by_cases hi : i = .halt
      · subst hi
        rw [run_halt P inp s hs, run_halt P inp s hs, run_halt P inp s hs]
      · rw [run_step P inp s i hs hi, run_step P inp s i hs hi, ih]

/-! ### Instruction effects -/

def IsBasic : Instr → Prop
  | .jumpIfNatLt _ _ _ => False
  | .jumpIfRealLt _ _ _ => False
  | .halt => False
  | _ => True

theorem exec_pc_basic {n : ℕ} (inp : OracleInput n) (s : MachineState) (i : Instr)
    (hi : IsBasic i) : (i.exec inp s).pc = s.pc + 1 := by
  cases i <;> simp_all [IsBasic, Instr.exec]

theorem IsBasic.ne_halt {i : Instr} (hi : IsBasic i) : i ≠ .halt := by
  intro h; subst h; exact hi

/-! ### Hoare triples -/

def HT (P : Program) {n : ℕ} (inp : OracleInput n) (c : Cmd) (Pre Post : Assn) (B : ℕ) :
    Prop :=
  ∀ off, CodeAt P off (c.compile off) → ∀ s : MachineState, s.pc = off → sat s Pre →
    ∃ t ≤ B, (P.run inp t s).pc = off + c.len ∧ sat (P.run inp t s) Post

variable {P : Program} {n : ℕ} {inp : OracleInput n}

theorem HT.conseq {c : Cmd} {Pre Post Pre' Post' : Assn} {B B' : ℕ}
    (h : HT P inp c Pre Post B) (hpre : ∀ N R O, Pre' N R O → Pre N R O)
    (hpost : ∀ N R O, Post N R O → Post' N R O) (hB : B ≤ B') :
    HT P inp c Pre' Post' B' := by
  intro off hcode s hpc hs
  obtain ⟨t, ht, hpc', hpost'⟩ := h off hcode s hpc (hpre _ _ _ hs)
  exact ⟨t, le_trans ht hB, hpc', hpost _ _ _ hpost'⟩

theorem HT.exists_pre {α : Type} {c : Cmd} {Pre : α → Assn} {Post : Assn} {B : ℕ}
    (h : ∀ x, HT P inp c (Pre x) Post B) :
    HT P inp c (fun N R O => ∃ x, Pre x N R O) Post B := by
  intro off hcode s hpc ⟨x, hx⟩
  exact h x off hcode s hpc hx

theorem HT_skip {Pre Post : Assn} (h : ∀ N R O, Pre N R O → Post N R O) :
    HT P inp .skip Pre Post 0 := by
  intro off _ s hpc hs
  exact ⟨0, le_rfl, by simp [Program.run, hpc, Cmd.len], h _ _ _ hs⟩

theorem HT_basic {i : Instr} (hi : IsBasic i) {Pre Post : Assn}
    (h : ∀ s, sat s Pre → sat (i.exec inp s) Post) :
    HT P inp (.basic i) Pre Post 1 := by
  intro off hcode s hpc hs
  have hP : P[s.pc]? = some i := by rw [hpc]; exact (hcode 0 (by simp [Cmd.compile]))
  refine ⟨1, le_rfl, ?_, ?_⟩
  · rw [run_step P inp s i hP hi.ne_halt 0]
    simp [Program.run, exec_pc_basic inp s i hi, hpc, Cmd.len]
  · rw [run_step P inp s i hP hi.ne_halt 0]
    exact h s hs

theorem HT_seq {c1 c2 : Cmd} {Pre Mid Post : Assn} {B1 B2 : ℕ}
    (h1 : HT P inp c1 Pre Mid B1) (h2 : HT P inp c2 Mid Post B2) :
    HT P inp (.seq c1 c2) Pre Post (B1 + B2) := by
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hc1 := hcode.append_left
  have hc2 := hcode.append_right
  rw [Cmd.length_compile] at hc2
  obtain ⟨t1, ht1, hpc1, hs1⟩ := h1 off hc1 s hpc hs
  obtain ⟨t2, ht2, hpc2, hs2⟩ := h2 (off + c1.len) hc2 _ hpc1 hs1
  refine ⟨t1 + t2, by omega, ?_, ?_⟩
  · rw [run_add, hpc2]; simp [Cmd.len]; omega
  · rw [run_add]; exact hs2

/-- the effect of an unconditional jump -/
theorem run_jmp (s : MachineState) (t : ℕ) (hP : P[s.pc]? = some (jmp t)) (hwf : WF s.natReg)
    (k : ℕ) : P.run inp (k + 1) s = P.run inp k { s with pc := t } := by
  rw [run_step P inp s _ hP (by simp [jmp]) k]
  congr 1
  simp [jmp, Instr.exec, hwf.1, hwf.2]

theorem HT_ifN {a b : ℕ} {c1 c2 : Cmd} {Pre Post : Assn} {B1 B2 : ℕ}
    (h1 : HT P inp c1 (fun N R O => Pre N R O ∧ N a < N b) Post B1)
    (h2 : HT P inp c2 (fun N R O => Pre N R O ∧ ¬ N a < N b) Post B2)
    (hwf : ∀ N R O, Post N R O → WF N) :
    HT P inp (.ifN a b c1 c2) Pre Post (B1 + B2 + 2) := by
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hA := hcode.append_left.append_left.append_left
  have hB := hcode.append_left.append_left.append_right
  have hJ := hcode.append_left.append_right
  have hC := hcode.append_right
  simp only [List.length_append, List.length_singleton, Cmd.length_compile] at hB hJ hC
  have hP0 : P[s.pc]? = some (Instr.jumpIfNatLt a b (off + c2.len + 2)) := by
    rw [hpc]; exact hA.single
  by_cases hab : s.natReg a < s.natReg b
  · -- then branch
    set s1 : MachineState := { s with pc := off + c2.len + 2 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1]
    obtain ⟨t, ht, hpc', hpost⟩ := h1 (off + c2.len + 2) (by
      have := hC; rwa [show off + (1 + c2.len + 1) = off + c2.len + 2 by omega] at this)
      s1 rfl ⟨hs, hab⟩
    refine ⟨t + 1, by omega, ?_, ?_⟩
    · rw [hrun, hpc']; simp [Cmd.len]; omega
    · rw [hrun]; exact hpost
  · set s1 : MachineState := { s with pc := off + 1 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1, hpc]
    obtain ⟨t, ht, hpc', hpost⟩ := h2 (off + 1) hB s1 rfl ⟨hs, hab⟩
    have hJ' : P[(P.run inp t s1).pc]? = some (jmp (off + c2.len + 2 + c1.len)) := by
      rw [hpc']; have := hJ.single; rwa [show off + (1 + c2.len) = off + 1 + c2.len by omega]
        at this
    have hwf' : WF (P.run inp t s1).natReg := hwf _ _ _ hpost
    refine ⟨t + 1 + 1, by omega, ?_, ?_⟩
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      simp [Program.run, Cmd.len]; omega
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      exact hpost

theorem HT_ifR {a b : ℕ} {c1 c2 : Cmd} {Pre Post : Assn} {B1 B2 : ℕ}
    (h1 : HT P inp c1 (fun N R O => Pre N R O ∧ R a < R b) Post B1)
    (h2 : HT P inp c2 (fun N R O => Pre N R O ∧ ¬ R a < R b) Post B2)
    (hwf : ∀ N R O, Post N R O → WF N) :
    HT P inp (.ifR a b c1 c2) Pre Post (B1 + B2 + 2) := by
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hA := hcode.append_left.append_left.append_left
  have hB := hcode.append_left.append_left.append_right
  have hJ := hcode.append_left.append_right
  have hC := hcode.append_right
  simp only [List.length_append, List.length_singleton, Cmd.length_compile] at hB hJ hC
  have hP0 : P[s.pc]? = some (Instr.jumpIfRealLt a b (off + c2.len + 2)) := by
    rw [hpc]; exact hA.single
  by_cases hab : s.realReg a < s.realReg b
  · set s1 : MachineState := { s with pc := off + c2.len + 2 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1]
    obtain ⟨t, ht, hpc', hpost⟩ := h1 (off + c2.len + 2) (by
      have := hC; rwa [show off + (1 + c2.len + 1) = off + c2.len + 2 by omega] at this)
      s1 rfl ⟨hs, hab⟩
    refine ⟨t + 1, by omega, ?_, ?_⟩
    · rw [hrun, hpc']; simp [Cmd.len]; omega
    · rw [hrun]; exact hpost
  · set s1 : MachineState := { s with pc := off + 1 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1, hpc]
    obtain ⟨t, ht, hpc', hpost⟩ := h2 (off + 1) hB s1 rfl ⟨hs, hab⟩
    have hJ' : P[(P.run inp t s1).pc]? = some (jmp (off + c2.len + 2 + c1.len)) := by
      rw [hpc']; have := hJ.single; rwa [show off + (1 + c2.len) = off + 1 + c2.len by omega]
        at this
    have hwf' : WF (P.run inp t s1).natReg := hwf _ _ _ hpost
    refine ⟨t + 1 + 1, by omega, ?_, ?_⟩
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      simp [Program.run, Cmd.len]; omega
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      exact hpost

/-- While rule with a natural-number variant `m`. -/
theorem HT_while {a b : ℕ} {body : Cmd} (J : ℕ → Assn) {Bb : ℕ}
    (hbody : ∀ m, HT P inp body (fun N R O => J m N R O ∧ N a < N b)
      (fun N R O => ∃ m' < m, J m' N R O) Bb)
    (hwf : ∀ m N R O, J m N R O → WF N) :
    ∀ m, HT P inp (.whileN a b body) (J m)
      (fun N R O => ∃ m', J m' N R O ∧ ¬ N a < N b) (m * (Bb + 2) + 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hA := hcode.append_left.append_left
  have hB := hcode.append_left.append_right
  have hJ := hcode.append_right
  simp only [List.length_append, List.length_cons, List.length_nil, Cmd.length_compile] at hB hJ
  have hP0 : P[s.pc]? = some (Instr.jumpIfNatLt a b (off + 2)) := by
    rw [hpc]; have := hA 0 (by simp); simpa using this
  have hP1 : P[off + 1]? = some (jmp (off + body.len + 3)) := by
    have := hA 1 (by simp); simpa using this
  have hwfs := hwf m _ _ _ hs
  by_cases hab : s.natReg a < s.natReg b
  · set s1 : MachineState := { s with pc := off + 2 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1]
    obtain ⟨t, ht, hpc', hpost⟩ := hbody m (off + 2) (by
      have := hB; rwa [show off + (1 + 1) = off + 2 by omega] at this) s1 rfl ⟨hs, hab⟩
    obtain ⟨m', hm', hJm'⟩ := hpost
    set s2 := P.run inp t s1 with hs2
    have hJ' : P[s2.pc]? = some (jmp off) := by
      rw [hpc']; have := hJ.single
      rwa [show off + (1 + 1 + body.len) = off + 2 + body.len by omega] at this
    have hwf2 := hwf m' _ _ _ hJm'
    set s3 : MachineState := { s2 with pc := off } with hs3
    obtain ⟨t', ht', hpc3, hpost3⟩ := ih m' hm' off (by
      simp only [Cmd.compile]; exact hcode) s3 rfl hJm'
    refine ⟨t + 1 + 1 + t', ?_, ?_, ?_⟩
    · have : m' * (Bb + 2) + 2 + (Bb + 2) ≤ m * (Bb + 2) + 2 := by
        have : (m' + 1) * (Bb + 2) ≤ m * (Bb + 2) := Nat.mul_le_mul_right _ hm'
        nlinarith
      omega
    · rw [show t + 1 + 1 + t' = (t + (t' + 1)) + 1 by omega, hrun, run_add P inp t (t' + 1),
        run_jmp _ _ hJ' hwf2 t']
      exact hpc3
    · rw [show t + 1 + 1 + t' = (t + (t' + 1)) + 1 by omega, hrun, run_add P inp t (t' + 1),
        run_jmp _ _ hJ' hwf2 t']
      exact hpost3
  · set s1 : MachineState := { s with pc := off + 1 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1, hpc]
    have hwf1 : WF s1.natReg := hwfs
    refine ⟨1 + 1, by nlinarith, ?_, ?_⟩
    · rw [hrun, run_jmp s1 _ hP1 hwf1 0]; simp [Program.run, Cmd.len]; omega
    · rw [hrun, run_jmp s1 _ hP1 hwf1 0]
      exact ⟨m, hs, hab⟩

/-! ### Whole programs -/

def mkProgram (c : Cmd) : Program := c.compile 0 ++ [.halt]

theorem mkProgram_codeAt (c : Cmd) : CodeAt (mkProgram c) 0 (c.compile 0) := by
  intro k hk
  simp only [mkProgram, Nat.zero_add]
  rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem mkProgram_halt (c : Cmd) : (mkProgram c)[c.len]? = some .halt := by
  simp [mkProgram, ← Cmd.length_compile c 0]

theorem mkProgram_after {c : Cmd} {Pre Post : Assn} {B : ℕ}
    (h : HT (mkProgram c) inp c Pre Post B) (hinit : sat MachineState.init Pre)
    (T : ℕ) (hT : B ≤ T) :
    (mkProgram c).IsHalted ((mkProgram c).after inp T) ∧
      sat ((mkProgram c).after inp T) Post := by
  obtain ⟨t, ht, hpc, hpost⟩ := h 0 (mkProgram_codeAt c) _ rfl hinit
  have hhalt : (mkProgram c).IsHalted ((mkProgram c).run inp t MachineState.init) := by
    right; rw [hpc]; simpa using mkProgram_halt c
  have : (mkProgram c).after inp T = (mkProgram c).run inp t MachineState.init := by
    unfold Program.after
    rw [show T = t + (T - t) by omega, run_add, run_halted _ _ _ hhalt]
  rw [this]
  exact ⟨hhalt, hpost⟩

end RAM
end DemandTypeContracts

namespace DemandTypeContracts
namespace RAM

variable {P : Program} {n : ℕ} {inp : OracleInput n}

/-- weakest precondition of a basic instruction -/
def wp {n : ℕ} (inp : OracleInput n) (i : Instr) (Q : Assn) : Assn :=
  fun N R O => sat (i.exec inp ⟨0, N, R, O⟩) Q

theorem exec_data {n : ℕ} (inp : OracleInput n) (i : Instr) (hi : IsBasic i)
    (s : MachineState) :
    (i.exec inp s).natReg = (i.exec inp ⟨0, s.natReg, s.realReg, s.output⟩).natReg ∧
    (i.exec inp s).realReg = (i.exec inp ⟨0, s.natReg, s.realReg, s.output⟩).realReg ∧
    (i.exec inp s).output = (i.exec inp ⟨0, s.natReg, s.realReg, s.output⟩).output := by
  cases i <;> simp_all [IsBasic, Instr.exec]

theorem HT_wp {i : Instr} (hi : IsBasic i) (Q : Assn) :
    HT P inp (.basic i) (wp inp i Q) Q 1 := by
  apply HT_basic hi
  intro s hs
  unfold sat wp at *
  obtain ⟨h1, h2, h3⟩ := exec_data inp i hi s
  rw [h1, h2, h3]
  exact hs

/-- straight-line code -/
def line : List Instr → Cmd
  | [] => .skip
  | i :: is => .seq (.basic i) (line is)

def wpL {n : ℕ} (inp : OracleInput n) : List Instr → Assn → Assn
  | [], Q => Q
  | i :: is, Q => wp inp i (wpL inp is Q)

theorem HT_line : ∀ (is : List Instr), (∀ i ∈ is, IsBasic i) → ∀ (Q : Assn),
    HT P inp (line is) (wpL inp is Q) Q is.length
  | [], _, Q => HT_skip (fun _ _ _ h => h)
  | i :: is, h, Q => by
      have h1 := HT_wp (P := P) (inp := inp) (h i (by simp)) (wpL inp is Q)
      have h2 := HT_line is (fun j hj => h j (by simp [hj])) Q
      have := HT_seq h1 h2
      simpa [line, wpL, Nat.add_comm] using this

theorem HT_line' (is : List Instr) (h : ∀ i ∈ is, IsBasic i) {Pre Q : Assn} {B : ℕ}
    (hpre : ∀ N R O, Pre N R O → wpL inp is Q N R O) (hB : is.length ≤ B) :
    HT P inp (line is) Pre Q B :=
  (HT_line is h Q).conseq hpre (fun _ _ _ h => h) hB

/-- `if N r ≠ 0 then c1 else c2` (using `N 1 = 0`). -/
def ifz (r : ℕ) (c1 c2 : Cmd) : Cmd := .ifN 1 r c1 c2

theorem HT_ifz {r : ℕ} {c1 c2 : Cmd} {Pre Post : Assn} {B1 B2 : ℕ}
    (hwfpre : ∀ N R O, Pre N R O → WF N)
    (h1 : HT P inp c1 (fun N R O => Pre N R O ∧ N r ≠ 0) Post B1)
    (h2 : HT P inp c2 (fun N R O => Pre N R O ∧ N r = 0) Post B2)
    (hwf : ∀ N R O, Post N R O → WF N) :
    HT P inp (ifz r c1 c2) Pre Post (B1 + B2 + 2) := by
  apply HT_ifN _ _ hwf
  · apply h1.conseq _ (fun _ _ _ h => h) le_rfl
    rintro N R O ⟨hp, hlt⟩
    refine ⟨hp, ?_⟩
    have := (hwfpre N R O hp).1
    omega
  · apply h2.conseq _ (fun _ _ _ h => h) le_rfl
    rintro N R O ⟨hp, hlt⟩
    refine ⟨hp, ?_⟩
    have := (hwfpre N R O hp).1
    omega

end RAM
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Bits

theorem mod_two_pow_succ' (x j : ℕ) :
    x % 2 ^ (j + 1) = x % 2 ^ j + (if x.testBit j then 2 ^ j else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

theorem mod_two_pow_lt (x j : ℕ) : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)

/-- range sums of distinct powers of two -/
def rsum (tb : ℕ → Bool) (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, if tb j then 2 ^ j else 0

theorem rsum_lt (tb : ℕ → Bool) : ∀ m, rsum tb m < 2 ^ m
  | 0 => by simp [rsum]
  | m + 1 => by
      have := rsum_lt tb m
      simp only [rsum, Finset.sum_range_succ] at this ⊢
      split_ifs <;> rw [pow_succ] <;> omega

theorem rsum_testBit (tb : ℕ → Bool) : ∀ m i, (rsum tb m).testBit i = (decide (i < m) && tb i)
  | 0, i => by simp [rsum]
  | m + 1, i => by
      have ih := rsum_testBit tb m
      have hlt := rsum_lt tb m
      simp only [rsum, Finset.sum_range_succ] at ih hlt ⊢
      by_cases hm : tb m
      · rw [if_pos hm, Nat.add_comm, ]
        rcases lt_trichotomy i m with h | h | h
        · rw [Nat.testBit_two_pow_add_gt h, ih]
          simp [h, show i < m + 1 by omega]
        · subst h
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
          simp [hm]
        · have : (2 ^ m + ∑ x ∈ Finset.range m, if tb x = true then 2 ^ x else 0) < 2 ^ i := by
            have : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
            rw [pow_succ] at this
            omega
          rw [Nat.testBit_lt_two_pow this]
          simp [show ¬ i < m + 1 by omega]
      · rw [if_neg hm, Nat.add_zero, ih]
        by_cases h : i = m
        · subst h; simp [hm]
        · by_cases hi : i < m
          · simp [hi, show i < m + 1 by omega]
          · simp [hi, show ¬ i < m + 1 by omega]

theorem bundleOfMask_rsum (n : ℕ) (tb : ℕ → Bool) :
    bundleOfMask n (rsum tb n) = Finset.univ.filter (fun i : Fin n => tb i.val) := by
  ext i
  simp [bundleOfMask, rsum_testBit]

theorem testBit_of_bundleOfMask {n m : ℕ} (i : Fin n) :
    i ∈ bundleOfMask n m ↔ m.testBit i.val = true := by
  simp [bundleOfMask]

/-- `rsum` on an interval -/
def isum (tb : ℕ → Bool) (lo hi : ℕ) : ℕ := ∑ j ∈ Finset.Ico lo hi, if tb j then 2 ^ j else 0

theorem isum_zero (tb : ℕ → Bool) (hi : ℕ) : isum tb 0 hi = rsum tb hi := by
  unfold isum rsum; rw [Finset.range_eq_Ico]

theorem isum_self (tb : ℕ → Bool) (hi : ℕ) : isum tb hi hi = 0 := by simp [isum]

theorem isum_step (tb : ℕ → Bool) {lo hi : ℕ} (h : lo < hi) :
    isum tb lo hi = (if tb lo then 2 ^ lo else 0) + isum tb (lo + 1) hi := by
  simp only [isum]
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

/-- sums of masks over `Fin n` -/
theorem sumFin_eq_rsum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ i : Fin n, if p i then 2 ^ i.val else 0) =
      rsum (fun j => if h : j < n then decide (p ⟨j, h⟩) else false) n := by
  rw [rsum, ← Fin.sum_univ_eq_sum_range (fun j => if (if h : j < n then decide (p ⟨j, h⟩)
    else false) then 2 ^ j else 0) n]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [i.isLt]

theorem posMask_eq {n : ℕ} (v : SignedVector n) :
    posMask v = rsum (fun j => if h : j < n then decide (v ⟨j, h⟩ = 1) else false) n := by
  unfold posMask; exact sumFin_eq_rsum (fun i => v i = 1)

theorem negMask_eq {n : ℕ} (v : SignedVector n) :
    negMask v = rsum (fun j => if h : j < n then decide (v ⟨j, h⟩ = -1) else false) n := by
  unfold negMask; exact sumFin_eq_rsum (fun i => v i = -1)

theorem posMask_lt {n : ℕ} (v : SignedVector n) : posMask v < 2 ^ n := by
  rw [posMask_eq]; exact rsum_lt _ _

theorem negMask_lt {n : ℕ} (v : SignedVector n) : negMask v < 2 ^ n := by
  rw [negMask_eq]; exact rsum_lt _ _

theorem posMask_testBit {n : ℕ} (v : SignedVector n) (i : Fin n) :
    (posMask v).testBit i.val = decide (v i = 1) := by
  rw [posMask_eq, rsum_testBit]; simp [i.isLt]

theorem negMask_testBit {n : ℕ} (v : SignedVector n) (i : Fin n) :
    (negMask v).testBit i.val = decide (v i = -1) := by
  rw [negMask_eq, rsum_testBit]; simp [i.isLt]

/-- reading the encoded cover -/
theorem flatMap_getD {n : ℕ} (L : List (SignedVector n)) :
    ∀ i, i < L.length →
      (L.flatMap fun v => [posMask v, negMask v]).getD (2 * i) 0 = posMask (L[i]!) ∧
      (L.flatMap fun v => [posMask v, negMask v]).getD (2 * i + 1) 0 = negMask (L[i]!) := by
  induction L with
  | nil => intro i h; simp at h
  | cons v L ih =>
    intro i hi
    rcases i with _ | i
    · simp
    · have := ih i (by simp at hi; omega)
      simp only [List.flatMap_cons]
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring]
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [show [posMask v, negMask v] ++ (L.flatMap fun v => [posMask v, negMask v]) =
        posMask v :: negMask v :: (L.flatMap fun v => [posMask v, negMask v]) by rfl]
      simpa using this

theorem encodeCover_getD_len {n : ℕ} (L : List (SignedVector n)) :
    (encodeCover L).getD 0 0 = L.length := by simp [encodeCover]

theorem encodeCover_getD_pos {n : ℕ} (L : List (SignedVector n)) (i : ℕ) (hi : i < L.length) :
    (encodeCover L).getD (1 + 2 * i) 0 = posMask (L[i]!) := by
  have := (flatMap_getD L i hi).1
  simp only [encodeCover, List.getD_eq_getElem?_getD] at this ⊢
  rw [show 1 + 2 * i = 2 * i + 1 by ring, List.getElem?_cons_succ]
  exact this

theorem encodeCover_getD_neg {n : ℕ} (L : List (SignedVector n)) (i : ℕ) (hi : i < L.length) :
    (encodeCover L).getD (1 + 2 * i + 1) 0 = negMask (L[i]!) := by
  have := (flatMap_getD L i hi).2
  simp only [encodeCover, List.getD_eq_getElem?_getD] at this ⊢
  rw [List.getElem?_cons_succ, show 1 + 2 * i = 2 * i + 1 by ring]
  exact this

end Bits
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

variable {P : Program} {n : ℕ} {inp : OracleInput n}

/-! ### Frame (stability) predicates -/

def Stable (Q : Assn) (W : List ℕ) : Prop :=
  ∀ N R O d x, d ∈ W → Q N R O → Q (Function.update N d x) R O

def StableR (Q : Assn) (W : List ℕ) : Prop :=
  ∀ N R O d x, d ∈ W → Q N R O → Q N (Function.update R d x) O

theorem Stable.and {Q1 Q2 : Assn} {W : List ℕ} (h1 : Stable Q1 W) (h2 : Stable Q2 W) :
    Stable (fun N R O => Q1 N R O ∧ Q2 N R O) W :=
  fun N R O d x hd h => ⟨h1 N R O d x hd h.1, h2 N R O d x hd h.2⟩

theorem StableR.and {Q1 Q2 : Assn} {W : List ℕ} (h1 : StableR Q1 W) (h2 : StableR Q2 W) :
    StableR (fun N R O => Q1 N R O ∧ Q2 N R O) W :=
  fun N R O d x hd h => ⟨h1 N R O d x hd h.1, h2 N R O d x hd h.2⟩

theorem Stable.reg {W : List ℕ} (r : ℕ) (hr : r ∉ W) (p : ℕ → Prop) :
    Stable (fun N _ _ => p (N r)) W := by
  intro N R O d x hd h
  have : r ≠ d := fun e => hr (e ▸ hd)
  simpa [Function.update_of_ne this] using h

theorem Stable.real {W : List ℕ} (p : (ℕ → ℝ) → List (ℕ × ℕ) → Prop) :
    Stable (fun _ R O => p R O) W := fun _ _ _ _ _ _ h => h

theorem StableR.reg {W : List ℕ} (r : ℕ) (hr : r ∉ W) (p : ℝ → Prop) :
    StableR (fun _ R _ => p (R r)) W := by
  intro N R O d x hd h
  have : r ≠ d := fun e => hr (e ▸ hd)
  simpa [Function.update_of_ne this] using h

theorem StableR.nat {W : List ℕ} (p : (ℕ → ℕ) → List (ℕ × ℕ) → Prop) :
    StableR (fun N _ O => p N O) W := fun _ _ _ _ _ _ h => h

theorem Stable.mono {Q : Assn} {W W' : List ℕ} (h : Stable Q W) (hW : ∀ d ∈ W', d ∈ W) :
    Stable Q W' := fun N R O d x hd hq => h N R O d x (hW d hd) hq

theorem StableR.mono {Q : Assn} {W W' : List ℕ} (h : StableR Q W) (hW : ∀ d ∈ W', d ∈ W) :
    StableR Q W' := fun N R O d x hd hq => h N R O d x (hW d hd) hq

theorem HT_false {c : Cmd} {Pre Post : Assn} {B : ℕ} (h : ∀ N R O, Pre N R O → False) :
    HT P inp c Pre Post B := by
  intro off _ s _ hs
  exact (h _ _ _ hs).elim

def b2n (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem b2n_true : b2n true = 1 := rfl
@[simp] theorem b2n_false : b2n false = 0 := rfl

theorem b2n_eq_zero {b : Bool} : b2n b = 0 ↔ b = false := by cases b <;> simp

/-! ### The power-of-two loop -/

def pwLoop : Cmd := .whileN 16 14 (line [.natAdd 15 15 15, .natAdd 16 16 2])

theorem HT_pwLoop {Q : Assn} (hQ : Stable Q [15, 16]) (hwf : ∀ N R O, Q N R O → WF N)
    (j : ℕ) :
    HT P inp pwLoop (fun N R O => Q N R O ∧ N 14 = j ∧ N 15 = 1 ∧ N 16 = 0)
      (fun N R O => Q N R O ∧ N 15 = 2 ^ j) (j * 4 + 2) := by
  have hb : ∀ m, HT P inp (line [.natAdd 15 15 15, .natAdd 16 16 2])
      (fun N R O => (Q N R O ∧ N 14 = j ∧ N 16 + m = j ∧ N 15 = 2 ^ N 16) ∧ N 16 < N 14)
      (fun N R O => ∃ m' < m, Q N R O ∧ N 14 = j ∧ N 16 + m' = j ∧ N 15 = 2 ^ N 16) 2 := by
    intro m
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h14, h16, h15⟩, hlt⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨m - 1, by omega, ?_, ?_, ?_, ?_⟩
    · exact hQ _ _ _ 16 _ (by simp) (hQ _ _ _ 15 _ (by simp) hq)
    · simp [h14]
    · simp; have := (hwf _ _ _ hq).2; omega
    · simp [h15, (hwf _ _ _ hq).2, pow_succ]; ring
  have := HT_while (P := P) (inp := inp) (a := 16) (b := 14)
    (body := line [.natAdd 15 15 15, .natAdd 16 16 2]) (Bb := 2)
    (fun m N R O => Q N R O ∧ N 14 = j ∧ N 16 + m = j ∧ N 15 = 2 ^ N 16) hb
    (fun m N R O h => hwf _ _ _ h.1) j
  apply this.conseq
  · rintro N R O ⟨hq, h14, h15, h16⟩
    exact ⟨hq, h14, by omega, by rw [h15, h16]; rfl⟩
  · rintro N R O ⟨m, ⟨hq, h14, h16, h15⟩, hlt⟩
    refine ⟨hq, ?_⟩
    rw [h15]; congr 1; omega
  · omega

/-! ### Extracting one bit -/

def bitCmd (r b : ℕ) : Cmd := .ifN r 15 .skip (line [.natConst b 1, .natSub r r 15])

theorem HT_bit (r b : ℕ) (hrb : r ≠ b) (hr15 : r ≠ 15) (hb15 : b ≠ 15) {Q : Assn}
    (hQ : Stable Q [r, b]) (hwf : ∀ N R O, Q N R O → WF N) (x j : ℕ) :
    HT P inp (bitCmd r b) (fun N R O => Q N R O ∧ N r = x % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N b = 0)
      (fun N R O => Q N R O ∧ N r = x % 2 ^ j ∧ N b = b2n (x.testBit j)) 4 := by
  have hsplit := mod_two_pow_succ' x j
  have hlt := mod_two_pow_lt x j
  apply (HT_ifN (B1 := 0) (B2 := 2) (Pre := fun N R O => Q N R O ∧ N r = x % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N b = 0)
    (Post := fun N R O => Q N R O ∧ N r = x % 2 ^ j ∧ N b = b2n (x.testBit j)) ?_ ?_
    (fun N R O h => hwf _ _ _ h.1)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by norm_num)
  · apply HT_skip
    rintro N R O ⟨⟨hq, hr, h15, hb⟩, hc⟩
    by_cases ht : x.testBit j
    · rw [hr, h15, hsplit, if_pos ht] at hc; omega
    · refine ⟨hq, ?_, ?_⟩
      · rw [hr, hsplit, if_neg ht]; simp
      · rw [hb]; simp [ht]
  · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, hr, h15, hb⟩, hc⟩
    simp only [wpL, wp, sat, Instr.exec]
    have ht : x.testBit j = true := by
      by_contra ht
      rw [hr, h15, hsplit, if_neg ht] at hc; omega
    refine ⟨hQ _ _ _ r _ (by simp) (hQ _ _ _ b _ (by simp) hq), ?_, ?_⟩
    · simp [Function.update_of_ne (Ne.symm hb15), Function.update_of_ne hrb, hr, h15, hsplit, ht]
    · simp [Function.update_of_ne (Ne.symm hrb), ht]

/-! ### Combining the three bits -/

/-- `N 18 += N 15` when `N a < N b`. -/
def condAdd (a b : ℕ) : Cmd := .ifN a b (line [.natAdd 18 18 15]) .skip

theorem HT_condAdd (a b : ℕ) (ha : a ≠ 18) (hb : b ≠ 18) {Q : Assn} (hQ : Stable Q [18])
    (hwf : ∀ N R O, Q N R O → WF N) (va vb w x : ℕ) :
    HT P inp (condAdd a b) (fun N R O => Q N R O ∧ N a = va ∧ N b = vb ∧ N 15 = w ∧ N 18 = x)
      (fun N R O => Q N R O ∧ N 18 = x + (if va < vb then w else 0)) 3 := by
  apply (HT_ifN (B1 := 1) (B2 := 0)
    (Pre := fun N R O => Q N R O ∧ N a = va ∧ N b = vb ∧ N 15 = w ∧ N 18 = x)
    (Post := fun N R O => Q N R O ∧ N 18 = x + (if va < vb then w else 0)) ?_ ?_
    (fun N R O h => hwf _ _ _ h.1)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by norm_num)
  · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, ha', hb', h15, h18⟩, hc⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQ _ _ _ 18 _ (by simp) hq, ?_⟩
    rw [ha', hb'] at hc
    simp [h15, h18, hc]
  · apply HT_skip
    rintro N R O ⟨⟨hq, ha', hb', h15, h18⟩, hc⟩
    rw [ha', hb'] at hc
    exact ⟨hq, by simp [h18, hc]⟩

def logicCmd : Cmd :=
  .seq (line [.natAdd 23 19 20]) (.seq (condAdd 2 23)
    (.seq (line [.natSub 25 21 19]) (.seq (condAdd 1 25) (line [.natSub 23 23 21]))))

def badb (bs bp bn : Bool) : Bool := (bp && bs) || (bn && !bs)
def tbn (bs bp bn : Bool) : ℕ := b2n bs + b2n bp - b2n bn

theorem badb_add (bs bp bn : Bool) (w : ℕ) :
    (if 1 < b2n bs + b2n bp then w else 0) + (if 0 < b2n bn - b2n bs then w else 0) =
      if badb bs bp bn then w else 0 := by
  cases bs <;> cases bp <;> cases bn <;> simp [badb]

theorem HT_logic {Q : Assn} (hQ : Stable Q [18, 23, 25]) (hwf : ∀ N R O, Q N R O → WF N)
    (bs bp bn : Bool) (w x : ℕ) :
    HT P inp logicCmd (fun N R O => Q N R O ∧ N 19 = b2n bs ∧ N 20 = b2n bp ∧ N 21 = b2n bn ∧
        N 15 = w ∧ N 18 = x)
      (fun N R O => Q N R O ∧ N 18 = x + (if badb bs bp bn then w else 0) ∧
        N 23 = tbn bs bp bn) 9 := by
  set Q1 : Assn := fun N R O => Q N R O ∧ N 19 = b2n bs ∧ N 20 = b2n bp ∧ N 21 = b2n bn ∧
    N 15 = w with hQ1
  have hQ1s : ∀ d, d ∈ [18, 23, 25] → Stable Q1 [d] := by
    intro d hd
    have hd' : d = 18 ∨ d = 23 ∨ d = 25 := by simpa using hd
    have hr : ∀ r, r ≠ 18 → r ≠ 23 → r ≠ 25 → r ∉ [d] := by
      intro r h1 h2 h3; simp only [List.mem_singleton]; omega
    refine Stable.and (hQ.mono (by simpa using hd)) ?_
    refine Stable.and (Stable.reg 19 (hr 19 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = b2n bs)) ?_
    refine Stable.and (Stable.reg 20 (hr 20 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = b2n bp)) ?_
    refine Stable.and (Stable.reg 21 (hr 21 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = b2n bn)) ?_
    exact Stable.reg 15 (hr 15 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = w)
  have hQ1wf : ∀ N R O, Q1 N R O → WF N := fun N R O h => hwf _ _ _ h.1
  -- step 1
  have h1 : HT P inp (line [.natAdd 23 19 20]) (fun N R O => Q1 N R O ∧ N 18 = x)
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧ N 2 = 1 ∧ N 23 = b2n bs + b2n bp ∧
        N 15 = w ∧ N 18 = x) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h18⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hq' := hQ1s 23 (by simp) _ _ _ 23 (N 19 + N 20) (by simp) hq
    have hw := hwf _ _ _ hq.1
    obtain ⟨_, h19, h20, _, h15⟩ := hq
    exact ⟨⟨hq', by simp [h19, h20]⟩, by simp [hw.2], by simp [h19, h20],
      by simp [h15], by simp [h18]⟩
  have h2 := HT_condAdd (P := P) (inp := inp) 2 23 (by norm_num) (by norm_num)
    (Q := fun N R O => Q1 N R O ∧ N 23 = b2n bs + b2n bp)
    (Stable.and (hQ1s 18 (by simp)) (Stable.reg 23 (by decide) (fun v => v = b2n bs + b2n bp)))
    (fun N R O h => hQ1wf _ _ _ h.1) 1 (b2n bs + b2n bp) w x
  have h3 : HT P inp (line [.natSub 25 21 19])
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧
        N 18 = x + (if 1 < b2n bs + b2n bp then w else 0))
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧ N 1 = 0 ∧ N 25 = b2n bn - b2n bs ∧
        N 15 = w ∧ N 18 = x + (if 1 < b2n bs + b2n bp then w else 0)) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h23⟩, h18⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hq' := hQ1s 25 (by simp) _ _ _ 25 (N 21 - N 19) (by simp) hq
    have hw := hwf _ _ _ hq.1
    obtain ⟨_, h19, h20, h21, h15⟩ := hq
    exact ⟨⟨hq', by simp [h23]⟩, by simp [hw.1], by simp [h19, h21],
      by simp [h15], by simp [h18]⟩
  have h4 := HT_condAdd (P := P) (inp := inp) 1 25 (by norm_num) (by norm_num)
    (Q := fun N R O => Q1 N R O ∧ N 23 = b2n bs + b2n bp)
    (Stable.and (hQ1s 18 (by simp)) (Stable.reg 23 (by decide) (fun v => v = b2n bs + b2n bp)))
    (fun N R O h => hQ1wf _ _ _ h.1) 0 (b2n bn - b2n bs) w
    (x + (if 1 < b2n bs + b2n bp then w else 0))
  have h5 : HT P inp (line [.natSub 23 23 21])
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧
        N 18 = x + (if 1 < b2n bs + b2n bp then w else 0) + (if 0 < b2n bn - b2n bs then w else 0))
      (fun N R O => Q N R O ∧ N 18 = x + (if badb bs bp bn then w else 0) ∧
        N 23 = tbn bs bp bn) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h23⟩, h18⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hq' := hQ1s 23 (by simp) _ _ _ 23 (N 23 - N 21) (by simp) hq
    obtain ⟨_, h19, h20, h21, h15⟩ := hq
    refine ⟨hq'.1, ?_, ?_⟩
    · simp only [Function.update_of_ne (show (18:ℕ) ≠ 23 by norm_num), h18, add_assoc, badb_add]
    · simp [h23, h21, tbn]
  have := HT_seq h1 (HT_seq h2 (HT_seq h3 (HT_seq h4 h5)))
  exact this.conseq (fun N R O h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩)
    (fun _ _ _ h => h) (by norm_num)

/-! ### Accumulating the target mask and its cost -/

def pr (ps : List ℝ) (Mv : ℝ) (k j : ℕ) : ℝ := if j < k then ps.getD j 0 else Mv

def addCmd : Cmd :=
  ifz 23 (.seq (line [.natAdd 17 17 15])
    (.seq (.ifN 14 22 (.basic (.readReal 3 14)) (.basic (.realAdd 3 0 6)))
      (line [.realAdd 2 2 3]))) .skip

theorem HT_addCmd {Q : Assn} (hQ : Stable Q [17]) (hQR : StableR Q [2, 3])
    (hwf : ∀ N R O, Q N R O → WF N) (t w y j k : ℕ) (c Mv : ℝ) :
    HT P inp addCmd (fun N R O => Q N R O ∧ N 23 = t ∧ N 17 = y ∧ R 2 = c ∧ N 15 = w ∧
        N 14 = j ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 8 := by
  set Pre : Assn := fun N R O => Q N R O ∧ N 23 = t ∧ N 17 = y ∧ R 2 = c ∧ N 15 = w ∧
        N 14 = j ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0
  have hpost : ∀ N R O, (Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) → WF N :=
    fun N R O h => hwf _ _ _ h.1
  have hA : HT P inp (line [.natAdd 17 17 15]) (fun N R O => Pre N R O ∧ N 23 ≠ 0)
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ N 14 = j ∧ N 22 = k ∧ t ≠ 0 ∧
        R 0 = Mv ∧ R 6 = 0) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h23, h17, h2, h15, h14, h22, h0, h6⟩, hne⟩
    simp only [wpL, wp, sat, Instr.exec]
    exact ⟨⟨hQ _ _ _ 17 _ (by simp) hq, by simp [h17, h15], h2⟩, by simp [h14],
      by simp [h22], by omega, h0, h6⟩
  have hB : HT P inp (.ifN 14 22 (.basic (.readReal 3 14)) (.basic (.realAdd 3 0 6)))
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ N 14 = j ∧ N 22 = k ∧ t ≠ 0 ∧
        R 0 = Mv ∧ R 6 = 0)
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ t ≠ 0 ∧ R 3 = pr inp.reals Mv k j)
      4 := by
    apply HT_ifN (B1 := 1) (B2 := 1) _ _ (fun N R O h => hwf _ _ _ h.1.1)
    · apply HT_basic (by simp [IsBasic])
      rintro ⟨pc, N, R, O⟩ ⟨⟨⟨hq, h17, h2⟩, h14, h22, ht, h0, h6⟩, hlt⟩
      simp only [sat, Instr.exec] at *
      refine ⟨⟨hQR _ _ _ 3 _ (by simp) hq, h17, by simp [h2]⟩, ht, ?_⟩
      rw [h14, h22] at hlt
      simp [pr, hlt, h14]
    · apply HT_basic (by simp [IsBasic])
      rintro ⟨pc, N, R, O⟩ ⟨⟨⟨hq, h17, h2⟩, h14, h22, ht, h0, h6⟩, hlt⟩
      simp only [sat, Instr.exec] at *
      refine ⟨⟨hQR _ _ _ 3 _ (by simp) hq, h17, by simp [h2]⟩, ht, ?_⟩
      rw [h14, h22] at hlt
      simp [pr, hlt, h0, h6]
  have hC : HT P inp (line [.realAdd 2 2 3])
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ t ≠ 0 ∧ R 3 = pr inp.reals Mv k j)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h17, h2⟩, ht, h3⟩
    simp only [wpL, wp, sat, Instr.exec]
    exact ⟨hQR _ _ _ 2 _ (by simp) hq, by simp [ht, h17], by simp [ht, h2, h3]⟩
  have h1 : HT P inp (.seq (line [.natAdd 17 17 15])
      (.seq (.ifN 14 22 (.basic (.readReal 3 14)) (.basic (.realAdd 3 0 6)))
      (line [.realAdd 2 2 3]))) (fun N R O => Pre N R O ∧ N 23 ≠ 0)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 6 :=
    HT_seq hA (HT_seq hB hC)
  have h2 : HT P inp .skip (fun N R O => Pre N R O ∧ N 23 = 0)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 0 := by
    apply HT_skip
    rintro N R O ⟨⟨hq, h23, h17, h2, _⟩, h0⟩
    have : t = 0 := by omega
    simp [this, h17, h2, hq]
  exact HT_ifz (fun N R O h => hwf _ _ _ h.1) h1 h2 hpost

/-! ### The evaluation loop -/

def tf (s pm nm : ℕ) (j : ℕ) : Bool := decide (tbn (s.testBit j) (pm.testBit j) (nm.testBit j) ≠ 0)
def bd (s pm nm : ℕ) (j : ℕ) : Bool := badb (s.testBit j) (pm.testBit j) (nm.testBit j)

def csum (tb : ℕ → Bool) (c : ℕ → ℝ) (lo hi : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico lo hi, if tb j then c j else 0

theorem csum_step (tb : ℕ → Bool) (c : ℕ → ℝ) {lo hi : ℕ} (h : lo < hi) :
    csum tb c lo hi = (if tb lo then c lo else 0) + csum tb c (lo + 1) hi := by
  simp only [csum]
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem stable_conj {QF : Assn} {W W' : List ℕ} (hQF : Stable QF W) (hW : ∀ d ∈ W', d ∈ W)
    {F : Assn} (hF : ∀ N R O d x, d ∈ W' → F N R O → F (Function.update N d x) R O) :
    Stable (fun N R O => QF N R O ∧ F N R O) W' :=
  fun N R O d x hd h => ⟨hQF N R O d x (hW d hd) h.1, hF N R O d x hd h.2⟩

theorem stableR_conj {QF : Assn} {W W' : List ℕ} (hQF : StableR QF W) (hW : ∀ d ∈ W', d ∈ W)
    {F : Assn} (hF : ∀ N R O d x, d ∈ W' → F N R O → F N (Function.update R d x) O) :
    StableR (fun N R O => QF N R O ∧ F N R O) W' :=
  fun N R O d x hd h => ⟨hQF N R O d x (hW d hd) h.1, hF N R O d x hd h.2⟩

def WE : List ℕ := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25]
def WER : List ℕ := [2, 3, 4, 5]

def evalBody : Cmd :=
  .seq (line [.natSub 14 14 2, .natConst 15 1, .natConst 16 0]) (.seq pwLoop
    (.seq (line [.natConst 19 0, .natConst 20 0, .natConst 21 0]) (.seq (bitCmd 11 19)
      (.seq (bitCmd 12 20) (.seq (bitCmd 13 21) (.seq logicCmd addCmd))))))

/-- the frame of the evaluation: caller facts plus the inputs of the subroutine -/
def EFrame (Q : Assn) (s pm nm nn k : ℕ) (Mv : ℝ) : Assn := fun N R O =>
  Q N R O ∧ N 0 = s ∧ N 8 = pm ∧ N 9 = nm ∧ N 3 = nn ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0

theorem EFrame_stable {Q : Assn} (hQ : Stable Q WE) (s pm nm nn k : ℕ) (Mv : ℝ) :
    Stable (EFrame Q s pm nm nn k Mv) WE := by
  intro N R O d x hd h
  obtain ⟨hq, h0, h8, h9, h3, h22, hr⟩ := h
  have hd' : d ∈ WE := hd
  simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
  refine ⟨hQ _ _ _ _ _ hd' hq, ?_⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h8, h9, h3, h22, hr]

theorem EFrame_stableR {Q : Assn} (hQ : StableR Q WER) (s pm nm nn k : ℕ) (Mv : ℝ) :
    StableR (EFrame Q s pm nm nn k Mv) WER := by
  intro N R O d x hd h
  obtain ⟨hq, h0, h8, h9, h3, h22, hr0, hr6⟩ := h
  have hd' : d ∈ WER := hd
  simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd
  refine ⟨hQ _ _ _ _ _ hd' hq, ?_⟩
  rcases hd with rfl | rfl | rfl | rfl <;> simp [h0, h8, h9, h3, h22, hr0, hr6]

def EInv (Q : Assn) (s pm nm nn k : ℕ) (Mv : ℝ) (c : ℕ → ℝ) (jj : ℕ) : Assn := fun N R O =>
  EFrame Q s pm nm nn k Mv N R O ∧ N 14 = jj ∧ jj ≤ nn ∧ N 11 = s % 2 ^ jj ∧
    N 12 = pm % 2 ^ jj ∧ N 13 = nm % 2 ^ jj ∧ N 17 = isum (tf s pm nm) jj nn ∧
    N 18 = isum (bd s pm nm) jj nn ∧ R 2 = csum (tf s pm nm) c jj nn

theorem HT_evalBody {Q : Assn} (hQ : Stable Q WE) (hQR : StableR Q WER)
    (hwf : ∀ N R O, Q N R O → WF N) (s pm nm nn k : ℕ) (Mv : ℝ) (j : ℕ) (hjn : j + 1 ≤ nn) :
    HT P inp evalBody
      (fun N R O => EInv Q s pm nm nn k Mv (pr inp.reals Mv k) (j + 1) N R O)
      (fun N R O => EInv Q s pm nm nn k Mv (pr inp.reals Mv k) j N R O) (4 * nn + 41) := by
  set QF := EFrame Q s pm nm nn k Mv with hQFdef
  have hQF : Stable QF WE := EFrame_stable hQ s pm nm nn k Mv
  have hQFR : StableR QF WER := EFrame_stableR hQR s pm nm nn k Mv
  have hQFwf : ∀ N R O, QF N R O → WF N := fun N R O h => hwf _ _ _ h.1
  set c := pr inp.reals Mv k
  set X := isum (tf s pm nm) (j + 1) nn with hX
  set Y := isum (bd s pm nm) (j + 1) nn with hY
  set C := csum (tf s pm nm) c (j + 1) nn with hC
  -- step 0
  set QA : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ (j + 1) ∧
    N 12 = pm % 2 ^ (j + 1) ∧ N 13 = nm % 2 ^ (j + 1) ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C)
    with hQA
  have hQAs : Stable QA [15, 16] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have s0 : HT P inp (line [.natSub 14 14 2, .natConst 15 1, .natConst 16 0])
      (EInv Q s pm nm nn k Mv c (j + 1))
      (fun N R O => QA N R O ∧ N 14 = j ∧ N 15 = 1 ∧ N 16 = 0) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h14, hle, h11, h12, h13, h17, h18, h2⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hw := hQFwf _ _ _ hq
    refine ⟨⟨hQF _ _ _ 16 _ (by simp [WE]) (hQF _ _ _ 15 _ (by simp [WE])
      (hQF _ _ _ 14 _ (by simp [WE]) hq)), ?_⟩, ?_⟩
    · simp [h14, hw.2, h11, h12, h13, h17, h18, h2, hle, hX, hY, hC]
    · simp [h14, hw.2]
  have s1 := HT_pwLoop (P := P) (inp := inp) hQAs (fun N R O h => hQFwf _ _ _ h.1) j
  -- zero the bit registers
  set sb := s.testBit j
  set pb := pm.testBit j
  set nb := nm.testBit j
  set Q1 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 12 = pm % 2 ^ (j + 1) ∧
    N 13 = nm % 2 ^ (j + 1) ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C ∧ N 15 = 2 ^ j ∧ N 20 = 0 ∧
    N 21 = 0) with hQ1
  have s2 : HT P inp (line [.natConst 19 0, .natConst 20 0, .natConst 21 0])
      (fun N R O => QA N R O ∧ N 15 = 2 ^ j)
      (fun N R O => Q1 N R O ∧ N 11 = s % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 19 = 0) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h14, hle, h11, h12, h13, h17, h18, h2⟩, h15⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨hQF _ _ _ 21 _ (by simp [WE]) (hQF _ _ _ 20 _ (by simp [WE])
      (hQF _ _ _ 19 _ (by simp [WE]) hq)), ?_⟩, ?_⟩
    · simp [h14, h12, h13, h17, h18, h2, hle, h15]
    · simp [h11, h15]
  have hQ1s : Stable Q1 [11, 19] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have b1 := HT_bit (P := P) (inp := inp) 11 19 (by norm_num) (by norm_num) (by norm_num) hQ1s
    (fun N R O h => hQFwf _ _ _ h.1) s j
  set Q2 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 19 = b2n sb ∧ N 13 = nm % 2 ^ (j + 1) ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C ∧ N 15 = 2 ^ j ∧
    N 21 = 0) with hQ2
  have hQ2s : Stable Q2 [12, 20] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have b2 := HT_bit (P := P) (inp := inp) 12 20 (by norm_num) (by norm_num) (by norm_num) hQ2s
    (fun N R O h => hQFwf _ _ _ h.1) pm j
  set Q3 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 19 = b2n sb ∧ N 12 = pm % 2 ^ j ∧ N 20 = b2n pb ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C ∧
    N 15 = 2 ^ j) with hQ3
  have hQ3s : Stable Q3 [13, 21] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have b3 := HT_bit (P := P) (inp := inp) 13 21 (by norm_num) (by norm_num) (by norm_num) hQ3s
    (fun N R O h => hQFwf _ _ _ h.1) nm j
  set Q4 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 12 = pm % 2 ^ j ∧ N 13 = nm % 2 ^ j ∧ N 17 = X ∧ R 2 = C ∧ N 15 = 2 ^ j) with hQ4
  have hQ4s : Stable Q4 [18, 23, 25] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl | rfl <;> simpa using h)
  have lg := HT_logic (P := P) (inp := inp) hQ4s (fun N R O h => hQFwf _ _ _ h.1) sb pb nb
    (2 ^ j) Y
  set Y' := Y + (if badb sb pb nb then 2 ^ j else 0) with hY'
  set Q5 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 12 = pm % 2 ^ j ∧ N 13 = nm % 2 ^ j ∧ N 18 = Y') with hQ5
  have hQ5s : Stable Q5 [17] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl <;> simpa using h)
  have hQ5r : StableR Q5 [2, 3] := stableR_conj hQFR (by simp [WER]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have ad := HT_addCmd (P := P) (inp := inp) hQ5s hQ5r (fun N R O h => hQFwf _ _ _ h.1)
    (tbn sb pb nb) (2 ^ j) X j k C Mv
  -- glue
  have g1 := HT_seq s0 (HT_seq s1 (HT_seq s2 (HT_seq (b1.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q2 N R O ∧ N 12 = pm % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 20 = 0)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h12, h13, h17, h18, h2, h15, h20, h21⟩, h11, h19⟩
      exact ⟨⟨hq, h14, hle, h11, h19, h13, h17, h18, h2, h15, h21⟩, h12, h15, h20⟩) le_rfl)
    (HT_seq (b2.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q3 N R O ∧ N 13 = nm % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 21 = 0)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h11, h19, h13, h17, h18, h2, h15, h21⟩, h12, h20⟩
      exact ⟨⟨hq, h14, hle, h11, h19, h12, h20, h17, h18, h2, h15⟩, h13, h15, h21⟩) le_rfl)
    (HT_seq (b3.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q4 N R O ∧ N 19 = b2n sb ∧ N 20 = b2n pb ∧ N 21 = b2n nb ∧
        N 15 = 2 ^ j ∧ N 18 = Y)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h11, h19, h12, h20, h17, h18, h2, h15⟩, h13, h21⟩
      exact ⟨⟨hq, h14, hle, h11, h12, h13, h17, h2, h15⟩, h19, h20, h21, h15, h18⟩) le_rfl)
    (HT_seq (lg.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q5 N R O ∧ N 23 = tbn sb pb nb ∧ N 17 = X ∧ R 2 = C ∧ N 15 = 2 ^ j ∧
        N 14 = j ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h11, h12, h13, h17, h2, h15⟩, h18, h23⟩
      exact ⟨⟨hq, h14, hle, h11, h12, h13, h18⟩, h23, h17, h2, h15, h14, hq.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩) le_rfl) ad))))))
  apply g1.conseq (fun _ _ _ h => h) _ (by omega)
  rintro N R O ⟨⟨hq, h14, hle, h11, h12, h13, h18⟩, h17, h2⟩
  have hj : j < nn := by omega
  refine ⟨hq, h14, by omega, h11, h12, h13, ?_, ?_, ?_⟩
  · rw [h17, isum_step _ hj, hX]
    simp only [tf, sb, pb, nb, decide_eq_true_eq]
    split_ifs <;> omega
  · rw [h18, hY', isum_step _ hj, hY]
    simp only [bd, sb, pb, nb]
    split_ifs <;> simp_all <;> omega
  · rw [h2, csum_step _ _ hj, hC]
    simp only [tf, sb, pb, nb, decide_eq_true_eq]
    split_ifs <;> ring

def evalCmd : Cmd :=
  .seq (line [.natAdd 11 0 1, .natAdd 12 8 1, .natAdd 13 9 1, .natConst 17 0, .natConst 18 0,
      .realConst 2 0, .natAdd 14 3 1])
    (.seq (.whileN 1 14 evalBody) (line [.query 4 17, .realSub 5 4 2]))

def Beval (nn : ℕ) : ℕ := 7 + (nn * (4 * nn + 41 + 2) + 2) + 2

theorem HT_eval {Q : Assn} (hQ : Stable Q WE) (hQR : StableR Q WER)
    (hwf : ∀ N R O, Q N R O → WF N) (s pm nm nn k : ℕ) (Mv : ℝ) (hs : s < 2 ^ nn)
    (hpm : pm < 2 ^ nn) (hnm : nm < 2 ^ nn) :
    HT P inp evalCmd (EFrame Q s pm nm nn k Mv)
      (fun N R O => EFrame Q s pm nm nn k Mv N R O ∧ N 17 = rsum (tf s pm nm) nn ∧
        N 18 = rsum (bd s pm nm) nn ∧
        R 4 = inp.oracle (bundleOfMask n (rsum (tf s pm nm) nn)) ∧
        R 5 = R 4 - csum (tf s pm nm) (pr inp.reals Mv k) 0 nn) (Beval nn) := by
  have hQF : Stable (EFrame Q s pm nm nn k Mv) WE := EFrame_stable hQ s pm nm nn k Mv
  have hQFR : StableR (EFrame Q s pm nm nn k Mv) WER := EFrame_stableR hQR s pm nm nn k Mv
  set c := pr inp.reals Mv k
  have i0 : HT P inp (line [.natAdd 11 0 1, .natAdd 12 8 1, .natAdd 13 9 1, .natConst 17 0,
      .natConst 18 0, .realConst 2 0, .natAdd 14 3 1]) (EFrame Q s pm nm nn k Mv)
      (EInv Q s pm nm nn k Mv c nn) 7 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    intro N R O hq
    simp only [wpL, wp, sat, Instr.exec]
    have hw := hwf _ _ _ hq.1
    have hq0 := hq
    obtain ⟨_, h0, h8, h9, h3, _⟩ := hq
    refine ⟨hQFR _ _ _ 2 _ (by simp [WER]) ?_, ?_⟩
    · repeat' apply hQF _ _ _ _ _ (by simp [WE])
      exact hq0
    · simp [hw.1, h0, h8, h9, h3, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hpm,
        Nat.mod_eq_of_lt hnm, isum_self, csum]
  have hloop := HT_while (P := P) (inp := inp) (a := 1) (b := 14) (body := evalBody)
    (Bb := 4 * nn + 41) (fun m => EInv Q s pm nm nn k Mv c m) (by
      intro m
      rcases m with _ | j
      · apply HT_false
        rintro N R O ⟨⟨_, h14, _⟩, hlt⟩
        omega
      · by_cases hj : j + 1 ≤ nn
        · apply (HT_evalBody hQ hQR hwf s pm nm nn k Mv j hj).conseq (fun N R O h => h.1)
            (fun N R O h => ⟨j, by omega, h⟩) le_rfl
        · apply HT_false
          rintro N R O ⟨⟨_, _, hle, _⟩, _⟩
          exact hj hle)
    (fun m N R O h => hwf _ _ _ h.1.1) nn
  have fin : HT P inp (line [.query 4 17, .realSub 5 4 2])
      (fun N R O => ∃ m', EInv Q s pm nm nn k Mv c m' N R O ∧ ¬ N 1 < N 14)
      (fun N R O => EFrame Q s pm nm nn k Mv N R O ∧ N 17 = rsum (tf s pm nm) nn ∧
        N 18 = rsum (bd s pm nm) nn ∧
        R 4 = inp.oracle (bundleOfMask n (rsum (tf s pm nm) nn)) ∧
        R 5 = R 4 - csum (tf s pm nm) c 0 nn) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨m, ⟨hq, h14, hle, h11, h12, h13, h17, h18, h2⟩, hlt⟩
    have hw := hwf _ _ _ hq.1
    have hm : m = 0 := by rw [hw.1] at hlt; omega
    subst hm
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQFR _ _ _ 5 _ (by simp [WER]) (hQFR _ _ _ 4 _ (by simp [WER]) hq), ?_, ?_, ?_, ?_⟩
    · rw [h17, isum_zero]
    · rw [h18, isum_zero]
    · simp [h17, isum_zero]
    · simp [h2]
  exact (HT_seq i0 (HT_seq hloop fin)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    (by simp only [Beval]; omega)

end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

theorem rsum_eq_zero_iff (tb : ℕ → Bool) (m : ℕ) : rsum tb m = 0 ↔ ∀ j < m, tb j = false := by
  constructor
  · intro h j hj
    have := rsum_testBit tb m j
    rw [h, Nat.zero_testBit] at this
    simpa [hj] using this.symm
  · intro h
    unfold rsum
    apply Finset.sum_eq_zero
    intro j hj
    simp [h j (Finset.mem_range.mp hj)]

theorem mem_bundleOfMask_rsum {nn : ℕ} (tb : ℕ → Bool) (i : Fin nn) :
    i ∈ bundleOfMask nn (rsum tb nn) ↔ tb i.val = true := by
  rw [bundleOfMask_rsum]; simp

theorem bundleOfMask_eq_empty {nn x : ℕ} (hx : x < 2 ^ nn) :
    bundleOfMask nn x = ∅ ↔ x = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < nn
    · have : (⟨i, hi⟩ : Fin nn) ∉ bundleOfMask nn x := by rw [h]; simp
      simpa [bundleOfMask] using this
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
  · rintro rfl; ext i; simp [bundleOfMask]

theorem testBit_mask_lt {nn x : ℕ} (hx : x < 2 ^ nn) (i : Fin nn) :
    x.testBit i.val = decide (i ∈ bundleOfMask nn x) := by
  simp [bundleOfMask]

/-- the target bit and the validity bit for one coordinate of a ternary vector -/
theorem coord_valid (sb : Bool) (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    badb sb (decide (z = 1)) (decide (z = -1)) = false →
      ((if (tbn sb (decide (z = 1)) (decide (z = -1)) ≠ 0) then (1 : ℤ) else 0) -
        (if sb then 1 else 0) = z) := by
  rcases hz with rfl | rfl | rfl <;> cases sb <;> simp [badb, tbn]

theorem coord_of_diff (sb tb : Bool) (z : ℤ)
    (h : (if tb then (1 : ℤ) else 0) - (if sb then 1 else 0) = z) :
    badb sb (decide (z = 1)) (decide (z = -1)) = false ∧
      decide (tbn sb (decide (z = 1)) (decide (z = -1)) ≠ 0) = tb := by
  subst h; cases sb <;> cases tb <;> simp [badb, tbn]

section
variable {nn : ℕ}

/-- (a): a valid neighbour vector gives the bundle difference -/
theorem diff_of_valid (s : ℕ) (hs : s < 2 ^ nn) (v : SignedVector nn) (hv : IsTernary v)
    (hval : rsum (bd s (posMask v) (negMask v)) nn = 0) :
    (fun i => indicator (bundleOfMask nn (rsum (tf s (posMask v) (negMask v)) nn)) i -
      indicator (bundleOfMask nn s) i) = v := by
  funext i
  rw [rsum_eq_zero_iff] at hval
  have hb := hval i.val i.isLt
  simp only [bd, posMask_testBit, negMask_testBit] at hb
  have := coord_valid (s.testBit i.val) (v i) (hv i) hb
  rw [← this]
  simp only [indicator, mem_bundleOfMask_rsum, tf, posMask_testBit, negMask_testBit]
  simp [bundleOfMask]

/-- (b): a bundle difference in the list is detected as valid, with the right target -/
theorem valid_of_diff (s : ℕ) (v : SignedVector nn) (T : Bundle nn)
    (hT : (fun i => indicator T i - indicator (bundleOfMask nn s) i) = v) :
    rsum (bd s (posMask v) (negMask v)) nn = 0 ∧
      bundleOfMask nn (rsum (tf s (posMask v) (negMask v)) nn) = T := by
  have hc : ∀ i : Fin nn, badb (s.testBit i.val) (decide (v i = 1)) (decide (v i = -1)) = false ∧
      decide (tbn (s.testBit i.val) (decide (v i = 1)) (decide (v i = -1)) ≠ 0) =
        decide (i ∈ T) := by
    intro i
    apply coord_of_diff
    rw [← hT]
    simp [indicator, bundleOfMask]
  constructor
  · rw [rsum_eq_zero_iff]
    intro j hj
    have := (hc ⟨j, hj⟩).1
    have e1 := posMask_testBit v ⟨j, hj⟩
    have e2 := negMask_testBit v ⟨j, hj⟩
    simp only at e1 e2
    simp only [bd, e1, e2]; exact this
  · ext i
    rw [mem_bundleOfMask_rsum]
    have := (hc i).2
    rw [decide_eq_decide] at this
    simp only [tf, posMask_testBit, negMask_testBit, decide_eq_true_eq]
    exact this

theorem tf_zero (s : ℕ) (j : ℕ) : tf s 0 0 j = s.testBit j := by
  cases h : s.testBit j <;> simp [tf, tbn, h]

theorem bd_zero (s : ℕ) : rsum (bd s 0 0) nn = 0 := by
  rw [rsum_eq_zero_iff]; intro j _; cases h : s.testBit j <;> simp [bd, badb, h]

theorem bundle_tf_zero (s : ℕ) : bundleOfMask nn (rsum (tf s 0 0) nn) = bundleOfMask nn s := by
  ext i; rw [mem_bundleOfMask_rsum, tf_zero]; simp [bundleOfMask]

/-- the cost computed by the evaluation loop -/
theorem csum_eq_cost (p : Price nn) (Mv : ℝ) (k : ℕ) (tb : ℕ → Bool) :
    csum tb (pr (List.ofFn p) Mv k) 0 nn =
      bundleCost (stagedPrice p Mv k) (bundleOfMask nn (rsum tb nn)) := by
  unfold csum bundleCost
  rw [bundleOfMask_rsum, Finset.sum_filter, ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range (fun j => if tb j then pr (List.ofFn p) Mv k j else 0) nn]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · simp [pr, stagedPrice]
  · rfl

end

end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts

namespace C1

/-- For every set function and every item `i`, the basis vector `e_i` is a facet normal. -/
theorem basisVector_mem_facetNormals {n : ℕ} (f : Valuation n) (i : Fin n) :
    basisVector i ∈ facetNormals f := by
  classical
  set B : ℝ := ∑ S : Bundle n, |f S| with hB
  have hle : ∀ S, |f S| ≤ B := fun S =>
    Finset.single_le_sum (f := fun S => |f S|) (fun _ _ => abs_nonneg _) (Finset.mem_univ S)
  set a : ℝ := f {i} - f ∅ with ha
  set H : ℝ := 4 * B + 1 with hH
  set p : Price n := fun k => if k = i then a else H with hp
  have hcost : ∀ X : Bundle n, bundleCost p X =
      (if i ∈ X then a else 0) + H * (X.filter (fun k => k ≠ i)).card := by
    intro X
    unfold bundleCost
    rw [hp, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.filter_eq']
    split_ifs <;> simp [mul_comm]
  have hu0 : buyerUtility f p ∅ = f ∅ := by
    unfold buyerUtility; rw [hcost]; simp
  have hui : buyerUtility f p {i} = f ∅ := by
    unfold buyerUtility; rw [hcost]
    have : ({i} : Finset (Fin n)).filter (fun k => k ≠ i) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; intro h; exact absurd h
    rw [this]; simp [ha]
  have hother : ∀ X : Bundle n, X ≠ ∅ → X ≠ {i} → buyerUtility f p X < f ∅ := by
    intro X h0 hi
    have hj : ∃ j ∈ X, j ≠ i := by
      by_contra h
      push Not at h
      apply hi
      apply Finset.eq_singleton_iff_unique_mem.mpr
      obtain ⟨j, hjX⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have := h j hjX
      subst this
      exact ⟨hjX, h⟩
    obtain ⟨j, hjX, hji⟩ := hj
    have hcard : 1 ≤ (X.filter (fun k => k ≠ i)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjX, hji⟩⟩
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hle ∅)
    have hH0 : 0 ≤ H := by rw [hH]; linarith
    have hHc : H ≤ H * (X.filter (fun k => k ≠ i)).card := by
      have : (1 : ℝ) ≤ (X.filter (fun k => k ≠ i)).card := by exact_mod_cast hcard
      nlinarith
    unfold buyerUtility
    rw [hcost]
    have h1 := abs_le.mp (hle X)
    have h2 := abs_le.mp (hle {i})
    have h3 := abs_le.mp (hle ∅)
    split_ifs <;> linarith
  have hD : demandSet f p = {({i} : Bundle n), ∅} := by
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hX
      by_contra h
      push Not at h
      have := hX ∅
      have := hother X (Finset.nonempty_iff_ne_empty.mp h.2) h.1
      linarith
    · rintro (rfl | rfl)
      · intro T
        rw [hui]
        by_cases h0 : T = ∅
        · rw [h0, hu0]
        by_cases h1 : T = {i}
        · rw [h1, hui]
        exact (hother T h0 h1).le
      · intro T
        rw [hu0]
        by_cases h0 : T = ∅
        · rw [h0, hu0]
        by_cases h1 : T = {i}
        · rw [h1, hui]
        exact (hother T h0 h1).le
  have hne : ({i} : Bundle n) ≠ ∅ := Finset.singleton_ne_empty i
  have key := facetNormal_of_demandSet_pair f p {i} ∅ hne hD
  have hv : (fun k => indicator ({i} : Bundle n) k - indicator (∅ : Bundle n) k :
      SignedVector n) = basisVector i := by
    funext k
    simp [indicator, basisVector]
  rw [hv] at key
  exact key

end C1

end DemandTypeContracts



open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (L : List (SignedVector n))

def inpOf : OracleInput n := ⟨f, List.ofFn p, encodeCover L⟩

variable {P : Program}

def readv : Cmd := line [.readNat 8 6, .natAdd 6 6 2, .readNat 9 6, .natAdd 6 6 2, .natAdd 7 7 2]

theorem HT_readv {Q : Assn} (hQ : Stable Q [6, 7, 8, 9]) (hwf : ∀ N R O, Q N R O → WF N)
    (cnt : ℕ) (hc : cnt < L.length) :
    HT P (inpOf f p L) readv (fun N R O => Q N R O ∧ N 6 = 1 + 2 * cnt ∧ N 7 = cnt)
      (fun N R O => Q N R O ∧ N 6 = 1 + 2 * (cnt + 1) ∧ N 7 = cnt + 1 ∧
        N 8 = posMask (L[cnt]!) ∧ N 9 = negMask (L[cnt]!)) 5 := by
  apply HT_line' _ (by simp [IsBasic]) _ le_rfl
  rintro N R O ⟨hq, h6, h7⟩
  have hw := hwf _ _ _ hq
  simp only [wpL, wp, sat, Instr.exec]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · repeat' apply hQ _ _ _ _ _ (by simp)
    exact hq
  · simp [h6, hw.2]; ring
  · simp [h7, hw.2]
  · simpa [h6, inpOf] using encodeCover_getD_pos L cnt hc
  · simpa [h6, hw.2, inpOf] using encodeCover_getD_neg L cnt hc


theorem HT_pure {Pu : Prop} {c : Cmd} {S Post : Assn} {B : ℕ} {inp : OracleInput n}
    (h : Pu → HT P inp c S Post B) :
    HT P inp c (fun N R O => Pu ∧ S N R O) Post B := by
  intro off hc st hpc hst
  exact h hst.1 off hc st hpc hst.2

def Tm (s : ℕ) (v : SignedVector n) : ℕ := rsum (tf s (posMask v) (negMask v)) n
def Vd (s : ℕ) (v : SignedVector n) : Prop := rsum (bd s (posMask v) (negMask v)) n = 0

theorem Tm_lt (s : ℕ) (v : SignedVector n) : Tm s v < 2 ^ n := rsum_lt _ _

def MInv (cnt fl : ℕ) (M : ℝ) : Prop :=
  (fl = 0 ∧ ∀ j < cnt, Vd 0 L[j]! → Tm 0 L[j]! = 0) ∨
  (fl = 1 ∧ (∃ B, B ∈ adjacentBundles V ∅ ∧ B ≠ ∅ ∧ f B = M) ∧
    ∀ j < cnt, Vd 0 L[j]! → Tm 0 L[j]! ≠ 0 → f (bundleOfMask n (Tm 0 L[j]!)) ≤ M)

theorem bundleOfMask_zero : bundleOfMask n 0 = ∅ := by
  ext i; simp [bundleOfMask]

theorem mem_X (hV : ∀ v ∈ V, IsTernary v) (v : SignedVector n) (hv : v ∈ V) (hval : Vd 0 v)
    (hT : Tm 0 v ≠ 0) :
    bundleOfMask n (Tm 0 v) ∈ adjacentBundles V ∅ ∧ bundleOfMask n (Tm 0 v) ≠ ∅ := by
  refine ⟨Or.inr ?_, ?_⟩
  · have := diff_of_valid 0 (by positivity) v (hV v hv) hval
    rw [bundleOfMask_zero] at this
    unfold Tm; rw [this]; exact hv
  · rw [Ne, bundleOfMask_eq_empty (Tm_lt 0 v)]; exact hT

theorem MInv_step (hV : ∀ v ∈ V, IsTernary v) (cnt fl : ℕ) (M : ℝ) (hm : MInv V f L cnt fl M)
    (hv : L[cnt]! ∈ V) (fl' : ℕ) (M' : ℝ)
    (hcase : (¬ Vd 0 L[cnt]! ∧ fl' = fl ∧ M' = M) ∨
      (Vd 0 L[cnt]! ∧ Tm 0 L[cnt]! = 0 ∧ fl' = fl ∧ M' = M) ∨
      (Vd 0 L[cnt]! ∧ Tm 0 L[cnt]! ≠ 0 ∧ fl' = 1 ∧
        ((fl = 0 ∧ M' = f (bundleOfMask n (Tm 0 L[cnt]!))) ∨
         (fl ≠ 0 ∧ M < f (bundleOfMask n (Tm 0 L[cnt]!)) ∧
            M' = f (bundleOfMask n (Tm 0 L[cnt]!))) ∨
         (fl ≠ 0 ∧ ¬ M < f (bundleOfMask n (Tm 0 L[cnt]!)) ∧ M' = M)))) :
    MInv V f L (cnt + 1) fl' M' := by
  have hj : ∀ j, j < cnt + 1 → j < cnt ∨ j = cnt := fun j hj => by omega
  rcases hcase with ⟨hnv, rfl, rfl⟩ | ⟨hval, hz, rfl, rfl⟩ | ⟨hval, hz, rfl, hc⟩
  · rcases hm with ⟨h0, h⟩ | ⟨h1, hB, h⟩
    · refine Or.inl ⟨h0, fun j hjc hvj => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj
      · exact absurd hvj hnv
    · refine Or.inr ⟨h1, hB, fun j hjc hvj hT => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj hT
      · exact absurd hvj hnv
  · rcases hm with ⟨h0, h⟩ | ⟨h1, hB, h⟩
    · refine Or.inl ⟨h0, fun j hjc hvj => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj
      · exact hz
    · refine Or.inr ⟨h1, hB, fun j hjc hvj hT => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj hT
      · exact absurd hz hT
  · have hX := mem_X V hV _ hv hval hz
    rcases hc with ⟨rfl, rfl⟩ | ⟨hne, hlt, rfl⟩ | ⟨hne, hlt, rfl⟩
    · rcases hm with ⟨_, h⟩ | ⟨h1, _, _⟩
      · refine Or.inr ⟨rfl, ⟨_, hX.1, hX.2, rfl⟩, fun j hjc hvj hT => ?_⟩
        rcases hj j hjc with hjc | rfl
        · exact absurd (h j hjc hvj) hT
        · exact le_rfl
      · omega
    · rcases hm with ⟨h0, _⟩ | ⟨_, _, h⟩
      · exact absurd h0 hne
      · refine Or.inr ⟨rfl, ⟨_, hX.1, hX.2, rfl⟩, fun j hjc hvj hT => ?_⟩
        rcases hj j hjc with hjc | rfl
        · exact le_trans (h j hjc hvj hT) hlt.le
        · exact le_rfl
    · rcases hm with ⟨h0, _⟩ | ⟨_, hB, h⟩
      · exact absurd h0 hne
      · refine Or.inr ⟨rfl, hB, fun j hjc hvj hT => ?_⟩
        rcases hj j hjc with hjc | rfl
        · exact h j hjc hvj hT
        · exact not_lt.mp hlt

def mupd : Cmd :=
  ifz 18 .skip (ifz 17 (ifz 24 (.ifR 0 4 (line [.realAdd 0 4 6]) .skip)
    (line [.realAdd 0 4 6, .natConst 24 1])) .skip)

theorem HT_mupd (hV : ∀ v ∈ V, IsTernary v) {Q0 : Assn} (hQ : Stable Q0 [24])
    (hQR : StableR Q0 [0]) (hwf : ∀ N R O, Q0 N R O → WF N) (cnt fl : ℕ) (M : ℝ)
    (hm : MInv V f L cnt fl M) (hv : L[cnt]! ∈ V) {inp : OracleInput n} :
    HT P inp mupd (fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧
        N 17 = Tm 0 L[cnt]! ∧ N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 4 = f (bundleOfMask n (Tm 0 L[cnt]!)))
      (fun N R O => Q0 N R O ∧ MInv V f L (cnt + 1) (N 24) (R 0)) 11 := by
  have hqw : ∀ N R O, (Q0 N R O ∧ MInv V f L (cnt + 1) (N 24) (R 0)) → WF N :=
    fun N R O h => hwf _ _ _ h.1
  have hfl : fl = 0 ∨ fl = 1 := by rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  show HT P inp (ifz 18 _ _) _ _ (0 + 9 + 2)
  apply HT_ifz (B1 := 0) (B2 := 9) (fun N R O h => hwf _ _ _ h.1) _ _ hqw
  · apply HT_skip
    rintro N R O ⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, hne⟩
    refine ⟨hq, ?_⟩
    rw [h24, h0]
    exact MInv_step V f L hV cnt fl M hm hv fl M (Or.inl ⟨by unfold Vd; rw [← h18]; exact hne,
      rfl, rfl⟩)
  apply HT_ifz (B1 := 7) (B2 := 0) (fun N R O h => hwf _ _ _ h.1.1) _ _ hqw
  · apply HT_ifz (B1 := 3) (B2 := 2) (fun N R O h => hwf _ _ _ h.1.1.1) _ _ hqw
    · apply HT_ifR (B1 := 1) (B2 := 0) _ _ hqw
      · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17n⟩, h24n⟩, hlt⟩
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨hQR _ _ _ 0 _ (by simp) hq, ?_⟩
        rw [h0, h4] at hlt
        have := MInv_step V f L hV cnt fl M hm hv 1 (f (bundleOfMask n (Tm 0 L[cnt]!)))
          (Or.inr (Or.inr ⟨by unfold Vd; rw [← h18]; exact h18z, by rw [← h17]; exact h17n, rfl,
            Or.inr (Or.inl ⟨by rw [← h24]; exact h24n, hlt, rfl⟩)⟩))
        have hfl1 : fl = 1 := by omega
        simpa [h24, hfl1, h4, h6] using this
      · apply HT_skip
        rintro N R O ⟨⟨⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17n⟩, h24n⟩, hlt⟩
        refine ⟨hq, ?_⟩
        rw [h0, h4] at hlt
        have := MInv_step V f L hV cnt fl M hm hv 1 M
          (Or.inr (Or.inr ⟨by unfold Vd; rw [← h18]; exact h18z, by rw [← h17]; exact h17n, rfl,
            Or.inr (Or.inr ⟨by rw [← h24]; exact h24n, hlt, rfl⟩)⟩))
        have hfl1 : fl = 1 := by omega
        rw [h24, hfl1, h0]; exact this
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17n⟩, h24z⟩
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨hQ _ _ _ 24 _ (by simp) (hQR _ _ _ 0 _ (by simp) hq), ?_⟩
      have := MInv_step V f L hV cnt fl M hm hv 1 (f (bundleOfMask n (Tm 0 L[cnt]!)))
          (Or.inr (Or.inr ⟨by unfold Vd; rw [← h18]; exact h18z, by rw [← h17]; exact h17n, rfl,
            Or.inl ⟨by rw [← h24]; exact h24z, rfl⟩⟩))
      simpa [h4, h6] using this
  · apply HT_skip
    rintro N R O ⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17z⟩
    refine ⟨hq, ?_⟩
    rw [h24, h0]
    have e1 : Vd 0 L[cnt]! := by unfold Vd; rw [← h18]; exact h18z
    have e2 : Tm 0 L[cnt]! = 0 := by rw [← h17]; exact h17z
    exact MInv_step V f L hV cnt fl M hm hv fl M (Or.inr (Or.inl ⟨e1, e2, rfl, rfl⟩))


theorem getElem!_mem (cnt : ℕ) (hc : cnt < L.length) : L[cnt]! ∈ L := by
  rw [getElem!_pos L cnt hc]; exact List.getElem_mem hc

def mpass : Cmd :=
  .seq (line [.natConst 0 0, .natConst 24 0, .natConst 7 0, .natConst 6 1])
    (.whileN 7 4 (.seq readv (.seq evalCmd mupd)))

def MBase (N : ℕ → ℕ) (R : ℕ → ℝ) : Prop :=
  WF N ∧ N 3 = n ∧ N 4 = L.length ∧ N 22 = 0 ∧ R 6 = 0

def JM (m : ℕ) : Assn := fun N R O =>
  (MBase L N R ∧ N 0 = 0) ∧ N 7 + m = L.length ∧ N 6 = 1 + 2 * N 7 ∧ MInv V f L (N 7) (N 24) (R 0)

def Bmpass (nn len : ℕ) : ℕ := 4 + (len * (5 + (Beval nn + 11) + 2) + 2)

theorem HT_mpass (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V) :
    HT P (inpOf f p L) mpass (fun N R O => MBase L N R)
      (fun N R O => ∃ m', JM V f L m' N R O ∧ ¬ N 7 < N 4) (Bmpass n L.length) := by
  have i0 : HT P (inpOf f p L) (line [.natConst 0 0, .natConst 24 0, .natConst 7 0, .natConst 6 1])
      (fun N R O => MBase L N R) (JM V f L L.length) 4 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hw, h3, h4, h22, h6⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · exact ⟨by simp [hw.1], by simp [hw.2]⟩
    all_goals simp [h3, h4, h22, h6]
    exact Or.inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hbody : ∀ m, HT P (inpOf f p L) (.seq readv (.seq evalCmd mupd))
      (fun N R O => JM V f L m N R O ∧ N 7 < N 4)
      (fun N R O => ∃ m' < m, JM V f L m' N R O) (5 + (Beval n + 11)) := by
    intro m
    apply (HT.exists_pre (α := ℕ × ℕ × ℝ) (Pre := fun x N R O =>
      (x.1 < L.length ∧ x.1 + m = L.length ∧ MInv V f L x.1 x.2.1 x.2.2) ∧
      (MBase L N R ∧ N 0 = 0 ∧ N 24 = x.2.1 ∧ R 0 = x.2.2) ∧ N 6 = 1 + 2 * x.1 ∧ N 7 = x.1)
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
    · rintro ⟨cnt, fl, M⟩
      apply HT_pure
      rintro ⟨hc, hcm, hm⟩
      have hv : L[cnt]! ∈ V := by rw [← hLV]; exact getElem!_mem L cnt hc
      have r := HT_readv (P := P) f p L (Q := fun N R O => MBase L N R ∧ N 0 = 0 ∧ N 24 = fl ∧
        R 0 = M) (by
          intro N R O d x hd ⟨⟨hw, h3, h4, h22, h6⟩, h0, h24, hr0⟩
          simp at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], by simp [h22],
              h6⟩, by simp [h0], by simp [h24], hr0⟩)
        (fun N R O h => h.1.1) cnt hc
      set pm := posMask (L[cnt]!)
      set nm := negMask (L[cnt]!)
      set QE : Assn := fun N R O => WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1 ∧ N 24 = fl with hQE
      have hQEs : Stable QE WE := by
        intro N R O d x hd ⟨hw, h4, h6, h7, h24⟩
        simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7],
            by simp [h24]⟩
      have hQEr : StableR QE WER := fun N R O d x _ h => h
      have e := HT_eval (P := P) (inp := inpOf f p L) hQEs hQEr (fun N R O h => h.1) 0 pm nm n 0 M
        (by positivity) (posMask_lt _) (negMask_lt _)
      set Q0 : Assn := fun N R O => (WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1) ∧ N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0 with hQ0
      have hQ0s : Stable Q0 [24] := by
        intro N R O d x hd ⟨⟨hw, h4, h6, h7⟩, h0, h3, h22, hr6⟩
        simp at hd; subst hd
        exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7]⟩,
          by simp [h0], by simp [h3], by simp [h22], hr6⟩
      have hQ0r : StableR Q0 [0] := by
        intro N R O d x hd ⟨hA, h0, h3, h22, hr6⟩
        simp at hd; subst hd
        exact ⟨hA, h0, h3, h22, by simp [hr6]⟩
      have u := HT_mupd (P := P) (inp := inpOf f p L) V f L hV hQ0s hQ0r (fun N R O h => h.1.1)
        cnt fl M hm hv
      have e' : HT P (inpOf f p L) evalCmd
          (fun N R O => (MBase L N R ∧ N 0 = 0 ∧ N 24 = fl ∧ R 0 = M) ∧
            N 6 = 1 + 2 * (cnt + 1) ∧ N 7 = cnt + 1 ∧ N 8 = pm ∧ N 9 = nm)
          (fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧ N 17 = Tm 0 L[cnt]! ∧
            N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 4 = f (bundleOfMask n (Tm 0 L[cnt]!))) (Beval n) := by
        apply e.conseq _ _ le_rfl
        · rintro N R O ⟨⟨⟨hw, h3, h4, h22, h6⟩, h0, h24, hr0⟩, h6', h7, h8, h9⟩
          exact ⟨⟨hw, h4, h6', h7, h24⟩, h0, h8, h9, h3, h22, hr0, h6⟩
        · rintro N R O ⟨⟨⟨hw, h4, h6', h7, h24⟩, h0, h8, h9, h3, h22, hr0, h6⟩, h17, h18, h4', h5⟩
          exact ⟨⟨⟨hw, h4, h6', h7⟩, h0, h3, h22, h6⟩, h24, hr0, h6, h17, h18, h4'⟩
      have u' : HT P (inpOf f p L) mupd
          (fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧ N 17 = Tm 0 L[cnt]! ∧
            N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 4 = f (bundleOfMask n (Tm 0 L[cnt]!)))
          (fun N R O => ∃ m' < m, JM V f L m' N R O) 11 := by
        apply u.conseq (fun _ _ _ h => h) _ le_rfl
        rintro N R O ⟨⟨⟨hw, h4, h6', h7⟩, h0, h3, h22, hr6⟩, hm'⟩
        refine ⟨m - 1, by omega, ⟨⟨hw, h3, h4, h22, hr6⟩, h0⟩, by omega, by rw [h6', h7], ?_⟩
        rw [h7]; exact hm'
      exact HT_seq r (HT_seq e' u')
    · rintro N R O ⟨⟨⟨hb, h0⟩, h7m, h6, hm⟩, hlt⟩
      exact ⟨⟨N 7, N 24, R 0⟩, ⟨by rw [← hb.2.2.1]; exact hlt, h7m, hm⟩, ⟨hb, h0, rfl, rfl⟩, h6, rfl⟩
  have hloop := HT_while (P := P) (inp := inpOf f p L) (a := 7) (b := 4) (J := JM V f L) hbody
    (fun m N R O h => h.1.1.1) L.length
  exact (HT_seq i0 hloop).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by simp [Bmpass])

end
end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (L : List (SignedVector n))
variable {P : Program}

/-- data invariant of the scan of stage `k` (computing `S_{k}` from `S_{k-1}` = mask `s`) -/
def SInv (Mv : ℝ) (s k cnt best : ℕ) (bu : ℝ) : Prop :=
  best < 2 ^ n ∧ bundleOfMask n best ∈ adjacentBundles V (bundleOfMask n s) ∧
    bu = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n best) ∧
    buyerUtility f (stagedPrice p Mv k) (bundleOfMask n s) ≤ bu ∧
    ∀ j < cnt, Vd s L[j]! →
      buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[j]!)) ≤ bu

theorem SInv_step (hV : ∀ v ∈ V, IsTernary v) (Mv : ℝ) (s k cnt best : ℕ) (bu : ℝ)
    (hs : s < 2 ^ n) (h : SInv V f p L Mv s k cnt best bu) (hv : L[cnt]! ∈ V)
    (best' : ℕ) (bu' : ℝ)
    (hcase : (¬ Vd s L[cnt]! ∧ best' = best ∧ bu' = bu) ∨
      (Vd s L[cnt]! ∧ bu < buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!)) ∧
        best' = Tm s L[cnt]! ∧
        bu' = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!))) ∨
      (Vd s L[cnt]! ∧ ¬ bu < buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!)) ∧
        best' = best ∧ bu' = bu)) :
    SInv V f p L Mv s k (cnt + 1) best' bu' := by
  obtain ⟨hb, hadj, hbu, hS, hall⟩ := h
  have hj : ∀ j, j < cnt + 1 → j < cnt ∨ j = cnt := fun j hj => by omega
  rcases hcase with ⟨hnv, rfl, rfl⟩ | ⟨hval, hlt, rfl, rfl⟩ | ⟨hval, hlt, rfl, rfl⟩
  · refine ⟨hb, hadj, hbu, hS, fun j hjc hvj => ?_⟩
    rcases hj j hjc with hjc | rfl
    · exact hall j hjc hvj
    · exact absurd hvj hnv
  · refine ⟨Tm_lt _ _, Or.inr ?_, rfl, le_trans hS hlt.le, fun j hjc hvj => ?_⟩
    · have := diff_of_valid s hs _ (hV _ hv) hval
      unfold Tm; rw [this]; exact hv
    · rcases hj j hjc with hjc | rfl
      · exact le_trans (hall j hjc hvj) hlt.le
      · exact le_rfl
  · refine ⟨hb, hadj, hbu, hS, fun j hjc hvj => ?_⟩
    rcases hj j hjc with hjc | rfl
    · exact hall j hjc hvj
    · exact not_lt.mp hlt

def supd : Cmd := ifz 18 .skip (.ifR 1 5 (line [.natAdd 10 17 1, .realAdd 1 5 6]) .skip)

theorem HT_supd (hV : ∀ v ∈ V, IsTernary v) {Q0 : Assn} (hQ : Stable Q0 [10])
    (hQR : StableR Q0 [1]) (hwf : ∀ N R O, Q0 N R O → WF N) (Mv : ℝ) (s k cnt best : ℕ)
    (bu : ℝ) (hs : s < 2 ^ n) (h : SInv V f p L Mv s k cnt best bu) (hv : L[cnt]! ∈ V)
    {inp : OracleInput n} :
    HT P inp supd (fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧
        N 17 = Tm s L[cnt]! ∧ N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 5 = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!)))
      (fun N R O => Q0 N R O ∧ SInv V f p L Mv s k (cnt + 1) (N 10) (R 1)) 6 := by
  have hqw : ∀ N R O, (Q0 N R O ∧ SInv V f p L Mv s k (cnt + 1) (N 10) (R 1)) → WF N :=
    fun N R O h => hwf _ _ _ h.1
  show HT P inp (ifz 18 _ _) _ _ (0 + 4 + 2)
  apply HT_ifz (B1 := 0) (B2 := 4) (fun N R O h => hwf _ _ _ h.1) _ _ hqw
  · apply HT_skip
    rintro N R O ⟨⟨hq, h10, h1, h6, h17, h18, h5⟩, hne⟩
    refine ⟨hq, ?_⟩
    have e1 : ¬ Vd s L[cnt]! := by unfold Vd; rw [← h18]; exact hne
    rw [h10, h1]
    exact SInv_step V f p L hV Mv s k cnt best bu hs h hv best bu (Or.inl ⟨e1, rfl, rfl⟩)
  · apply HT_ifR (B1 := 2) (B2 := 0) _ _ hqw
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨hq, h10, h1, h6, h17, h18, h5⟩, h18z⟩, hlt⟩
      have hw := hwf _ _ _ hq
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨hQR _ _ _ 1 _ (by simp) (hQ _ _ _ 10 _ (by simp) hq), ?_⟩
      have e1 : Vd s L[cnt]! := by unfold Vd; rw [← h18]; exact h18z
      rw [h1, h5] at hlt
      have := SInv_step V f p L hV Mv s k cnt best bu hs h hv _ _
        (Or.inr (Or.inl ⟨e1, hlt, rfl, rfl⟩))
      simpa [h17, h5, h6, hw.1] using this
    · apply HT_skip
      rintro N R O ⟨⟨⟨hq, h10, h1, h6, h17, h18, h5⟩, h18z⟩, hlt⟩
      refine ⟨hq, ?_⟩
      have e1 : Vd s L[cnt]! := by unfold Vd; rw [← h18]; exact h18z
      rw [h1, h5] at hlt
      rw [h10, h1]
      exact SInv_step V f p L hV Mv s k cnt best bu hs h hv _ _
        (Or.inr (Or.inr ⟨e1, hlt, rfl, rfl⟩))


def scan : Cmd := .whileN 7 4 (.seq readv (.seq evalCmd supd))

def SB (Mv : ℝ) (s i : ℕ) (N : ℕ → ℕ) (R : ℕ → ℝ) : Prop :=
  WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0 ∧ N 0 = s ∧ N 5 = i ∧ N 22 = i + 1

def JC (Mv : ℝ) (s i : ℕ) (m : ℕ) : Assn := fun N R O =>
  SB L Mv s i N R ∧ N 7 + m = L.length ∧ N 6 = 1 + 2 * N 7 ∧
    SInv V f p L Mv s (i + 1) (N 7) (N 10) (R 1)

theorem util_eval (Mv : ℝ) (k s pm nm : ℕ) (r4 r5 : ℝ)
    (h4 : r4 = (inpOf f p L).oracle (bundleOfMask n (rsum (tf s pm nm) n)))
    (h5 : r5 = r4 - csum (tf s pm nm) (pr (inpOf f p L).reals Mv k) 0 n) :
    r5 = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (rsum (tf s pm nm) n)) := by
  rw [h5, h4]
  simp only [inpOf, buyerUtility]
  rw [csum_eq_cost]

theorem HT_scan (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V) (Mv : ℝ) (s i : ℕ)
    (hs : s < 2 ^ n) :
    ∀ m, HT P (inpOf f p L) scan (JC V f p L Mv s i m)
      (fun N R O => ∃ m', JC V f p L Mv s i m' N R O ∧ ¬ N 7 < N 4)
      (m * (5 + (Beval n + 6) + 2) + 2) := by
  have hbody : ∀ m, HT P (inpOf f p L) (.seq readv (.seq evalCmd supd))
      (fun N R O => JC V f p L Mv s i m N R O ∧ N 7 < N 4)
      (fun N R O => ∃ m' < m, JC V f p L Mv s i m' N R O) (5 + (Beval n + 6)) := by
    intro m
    apply (HT.exists_pre (α := ℕ × ℕ × ℝ) (Pre := fun x N R O =>
      (x.1 < L.length ∧ x.1 + m = L.length ∧ SInv V f p L Mv s (i + 1) x.1 x.2.1 x.2.2) ∧
      (SB L Mv s i N R ∧ N 10 = x.2.1 ∧ R 1 = x.2.2) ∧ N 6 = 1 + 2 * x.1 ∧ N 7 = x.1)
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
    · rintro ⟨cnt, best, bu⟩
      apply HT_pure
      rintro ⟨hc, hcm, hm⟩
      have hv : L[cnt]! ∈ V := by rw [← hLV]; exact getElem!_mem L cnt hc
      have r := HT_readv (P := P) f p L (Q := fun N R O => SB L Mv s i N R ∧ N 10 = best ∧
        R 1 = bu) (by
          intro N R O d x hd ⟨⟨hw, h3, h4, h0, h6, hs0, h5, h22⟩, h10, h1⟩
          simp at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], h0, h6,
              by simp [hs0], by simp [h5], by simp [h22]⟩, by simp [h10], h1⟩)
        (fun N R O h => h.1.1) cnt hc
      set pm := posMask (L[cnt]!)
      set nm := negMask (L[cnt]!)
      set QE : Assn := fun N R O => WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1 ∧ N 5 = i ∧ N 10 = best ∧ R 1 = bu with hQE
      have hQEs : Stable QE WE := by
        intro N R O d x hd ⟨hw, h4, h6, h7, h5, h10, h1⟩
        simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7],
            by simp [h5], by simp [h10], h1⟩
      have hQEr : StableR QE WER := by
        intro N R O d x hd ⟨hw, h4, h6, h7, h5, h10, h1⟩
        simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨hw, h4, h6, h7, h5, h10, by simp [h1]⟩
      have e := HT_eval (P := P) (inp := inpOf f p L) hQEs hQEr (fun N R O h => h.1) s pm nm n
        (i + 1) Mv hs (posMask_lt _) (negMask_lt _)
      set Q0 : Assn := fun N R O => (WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1) ∧ N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ N 5 = i ∧ R 0 = Mv ∧ R 6 = 0 with hQ0
      have hQ0s : Stable Q0 [10] := by
        intro N R O d x hd ⟨⟨hw, h4, h6, h7⟩, h0, h3, h22, h5, hr⟩
        simp at hd; subst hd
        exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7]⟩,
          by simp [h0], by simp [h3], by simp [h22], by simp [h5], hr⟩
      have hQ0r : StableR Q0 [1] := by
        intro N R O d x hd ⟨hA, h0, h3, h22, h5, hr0, hr6⟩
        simp at hd; subst hd
        exact ⟨hA, h0, h3, h22, h5, by simp [hr0], by simp [hr6]⟩
      have u := HT_supd (P := P) (inp := inpOf f p L) V f p L hV hQ0s hQ0r (fun N R O h => h.1.1)
        Mv s (i + 1) cnt best bu hs hm hv
      have e' : HT P (inpOf f p L) evalCmd
          (fun N R O => (SB L Mv s i N R ∧ N 10 = best ∧ R 1 = bu) ∧
            N 6 = 1 + 2 * (cnt + 1) ∧ N 7 = cnt + 1 ∧ N 8 = pm ∧ N 9 = nm)
          (fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧ N 17 = Tm s L[cnt]! ∧
            N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 5 = buyerUtility f (stagedPrice p Mv (i + 1)) (bundleOfMask n (Tm s L[cnt]!)))
          (Beval n) := by
        apply e.conseq _ _ le_rfl
        · rintro N R O ⟨⟨⟨hw, h3, h4, hr0, h6, hs0, h5, h22⟩, h10, h1⟩, h6', h7, h8, h9⟩
          exact ⟨⟨hw, h4, h6', h7, h5, h10, h1⟩, hs0, h8, h9, h3, h22, hr0, h6⟩
        · rintro N R O ⟨⟨⟨hw, h4, h6', h7, h5, h10, h1⟩, hs0, h8, h9, h3, h22, hr0, h6⟩, h17, h18,
            h4', h5'⟩
          exact ⟨⟨⟨hw, h4, h6', h7⟩, hs0, h3, h22, h5, hr0, h6⟩, h10, h1, h6, h17, h18,
            util_eval f p L Mv (i + 1) s pm nm _ _ h4' h5'⟩
      have u' : HT P (inpOf f p L) supd
          (fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧ N 17 = Tm s L[cnt]! ∧
            N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 5 = buyerUtility f (stagedPrice p Mv (i + 1)) (bundleOfMask n (Tm s L[cnt]!)))
          (fun N R O => ∃ m' < m, JC V f p L Mv s i m' N R O) 6 := by
        apply u.conseq (fun _ _ _ h => h) _ le_rfl
        rintro N R O ⟨⟨⟨hw, h4, h6', h7⟩, hs0, h3, h22, h5, hr0, hr6⟩, hm'⟩
        refine ⟨m - 1, by omega, ⟨hw, h3, h4, hr0, hr6, hs0, h5, h22⟩, by omega, by rw [h6', h7], ?_⟩
        rw [h7]; exact hm'
      exact HT_seq r (HT_seq e' u')
    · rintro N R O ⟨⟨hb, h7m, h6, hm⟩, hlt⟩
      exact ⟨⟨N 7, N 10, R 1⟩, ⟨by rw [← hb.2.2.1]; exact hlt, h7m, hm⟩, ⟨hb, rfl, rfl⟩, h6, rfl⟩
  exact HT_while (P := P) (inp := inpOf f p L) (a := 7) (b := 4) (J := JC V f p L Mv s i) hbody
    (fun m N R O h => h.1.1)

end
end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (L : List (SignedVector n))
variable {P : Program}

def StepP (Mv : ℝ) (tr : ℕ → Bundle n) (j : ℕ) : Prop :=
  tr (j + 1) ∈ adjacentBundles V (tr j) ∧ ∀ T ∈ adjacentBundles V (tr j),
    buyerUtility f (stagedPrice p Mv (j + 1)) T ≤ buyerUtility f (stagedPrice p Mv (j + 1)) (tr (j + 1))

def TrInv (Mv : ℝ) (i s : ℕ) : Prop :=
  ∃ tr : ℕ → Bundle n, tr 0 = ∅ ∧ (∀ j < i, StepP V f p Mv tr j) ∧ bundleOfMask n s = tr i

theorem mem_L (hLV : {v | v ∈ L} = V) (v : SignedVector n) (hv : v ∈ V) :
    ∃ j < L.length, L[j]! = v := by
  rw [← hLV] at hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact ⟨j, hj, getElem!_pos L j hj⟩

theorem ext_trace (hLV : {v | v ∈ L} = V) (Mv : ℝ) (i s best : ℕ) (bu : ℝ)
    (ht : TrInv V f p Mv i s) (hS : SInv V f p L Mv s (i + 1) L.length best bu) :
    TrInv V f p Mv (i + 1) best := by
  obtain ⟨tr, h0, hstep, hs⟩ := ht
  obtain ⟨_, hadj, hbu, hSle, hall⟩ := hS
  refine ⟨fun j => if j ≤ i then tr j else bundleOfMask n best, by simp [h0], ?_, by simp⟩
  intro j hj
  by_cases hji : j < i
  · have := hstep j hji
    simp only [StepP] at this ⊢
    simp only [show j ≤ i by omega, show j + 1 ≤ i by omega, if_true]
    exact this
  · have hji : j = i := by omega
    subst hji
    simp only [StepP, le_refl, if_true, show ¬ j + 1 ≤ j by omega, if_false]
    rw [← hs]
    refine ⟨hadj, fun T hT => ?_⟩
    rw [← hbu]
    rcases hT with rfl | hT
    · exact hSle
    · obtain ⟨k, hk, hkv⟩ := mem_L V L hLV _ hT
      obtain ⟨hval, hTm⟩ := valid_of_diff s (L[k]!) T (by rw [hkv])
      have := hall k hk hval
      unfold Tm at this
      rw [hTm] at this
      exact this

theorem mpass_max (hn : 0 < n) (hf : facetNormals f ⊆ V) (hLV : {v | v ∈ L} = V)
    (fl : ℕ) (M : ℝ) (hm : MInv V f L L.length fl M) :
    IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) M := by
  -- the singleton {0} is adjacent to the empty bundle
  have h0 : (fun i => indicator ({⟨0, hn⟩} : Bundle n) i - indicator (∅ : Bundle n) i) =
      basisVector ⟨0, hn⟩ := by
    funext i; simp [indicator, basisVector]
  have hbv : basisVector ⟨0, hn⟩ ∈ V := hf (C1.basisVector_mem_facetNormals f _)
  rcases hm with ⟨_, h⟩ | ⟨_, hB, h⟩
  · exfalso
    obtain ⟨k, hk, hkv⟩ := mem_L V L hLV _ hbv
    obtain ⟨hval, hTm⟩ := valid_of_diff 0 (L[k]!) ({⟨0, hn⟩} : Bundle n) (by
      rw [bundleOfMask_zero, h0, hkv])
    have := h k hk hval
    unfold Tm at this
    rw [this, bundleOfMask_zero] at hTm
    exact absurd hTm.symm (Finset.singleton_ne_empty _)
  · refine ⟨by obtain ⟨B, hB1, hB2, hB3⟩ := hB; exact ⟨B, ⟨hB1, hB2⟩, hB3⟩, ?_⟩
    rintro S ⟨hS, hSne⟩
    rcases hS with rfl | hS
    · exact absurd rfl hSne
    · obtain ⟨k, hk, hkv⟩ := mem_L V L hLV _ hS
      obtain ⟨hval, hTm⟩ := valid_of_diff 0 (L[k]!) S (by rw [bundleOfMask_zero, hkv])
      have hT : Tm 0 L[k]! ≠ 0 := by
        intro hz
        unfold Tm at hz
        rw [hz, bundleOfMask_zero] at hTm
        exact hSne hTm.symm
      have := h k hk hval hT
      unfold Tm at this
      rw [hTm] at this
      exact this


def stageCmd : Cmd :=
  .seq (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1]) (.seq evalCmd
    (.seq (line [.natAdd 10 17 1, .realAdd 1 5 6, .natConst 7 0, .natConst 6 1])
      (.seq scan (line [.natAdd 0 10 1, .natAdd 5 5 2]))))

def JS (Mv : ℝ) (m : ℕ) : Assn := fun N R O =>
  (WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 + m = n ∧ N 0 < 2 ^ n ∧
    TrInv V f p Mv (N 5) (N 0)

def Bstage (nn len : ℕ) : ℕ :=
  3 + (Beval nn + (4 + ((len * (5 + (Beval nn + 6) + 2) + 2) + 2)))

theorem HT_stage (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V) (Mv : ℝ) (m : ℕ) :
    HT P (inpOf f p L) stageCmd (fun N R O => JS V f p L Mv m N R O ∧ N 5 < N 3)
      (fun N R O => ∃ m' < m, JS V f p L Mv m' N R O) (Bstage n L.length) := by
  apply (HT.exists_pre (α := ℕ × ℕ) (Pre := fun x N R O =>
      (x.1 < n ∧ x.1 + m = n ∧ x.2 < 2 ^ n ∧ TrInv V f p Mv x.1 x.2) ∧
      ((WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 = x.1 ∧ N 0 = x.2))
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
  · rintro ⟨i, s⟩
    apply HT_pure
    rintro ⟨hi, him, hs, htr⟩
    set QE : Assn := fun N R O => WF N ∧ N 4 = L.length ∧ N 5 = i with hQE
    have hQEs : Stable QE WE := by
      intro N R O d x hd ⟨hw, h4, h5⟩
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h5]⟩
    have hQEr : StableR QE WER := fun N R O d x _ h => h
    have sa : HT P (inpOf f p L) (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1])
        (fun N R O => (WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 = i ∧ N 0 = s)
        (EFrame QE s 0 0 n (i + 1) Mv) 3 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨hw, h3, h4, hr0, hr6⟩, h5, h0⟩
      simp only [wpL, wp, sat, Instr.exec]
      exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h5]⟩, by simp [h0],
        by simp [hw.1], by simp [hw.1], by simp [h3], by simp [h5, hw.2], hr0, hr6⟩
    have sb := HT_eval (P := P) (inp := inpOf f p L) hQEs hQEr (fun N R O h => h.1) s 0 0 n
      (i + 1) Mv hs (by positivity) (by positivity)
    have sc : HT P (inpOf f p L)
        (line [.natAdd 10 17 1, .realAdd 1 5 6, .natConst 7 0, .natConst 6 1])
        (fun N R O => EFrame QE s 0 0 n (i + 1) Mv N R O ∧ N 17 = rsum (tf s 0 0) n ∧
          N 18 = rsum (bd s 0 0) n ∧
          R 4 = (inpOf f p L).oracle (bundleOfMask n (rsum (tf s 0 0) n)) ∧
          R 5 = R 4 - csum (tf s 0 0) (pr (inpOf f p L).reals Mv (i + 1)) 0 n)
        (JC V f p L Mv s i L.length) 4 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨hw, h4, h5⟩, h0, h8, h9, h3, h22, hr0, hr6⟩, h17, h18, h4', h5'⟩
      have hu := util_eval f p L Mv (i + 1) s 0 0 _ _ h4' h5'
      rw [bundle_tf_zero] at hu
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], by simp [hr0],
        by simp [hr6], by simp [h0], by simp [h5], by simp [h22]⟩, by simp, by simp, ?_⟩
      refine ⟨by simp [h17, hw.1, rsum_lt], ?_, ?_, ?_, ?_⟩
      · simp [h17, hw.1, bundle_tf_zero]; exact Or.inl rfl
      · simp [h17, hw.1, bundle_tf_zero, hu, hr6]
      · simp [hu, hr6]
      · simp
    have sd := HT_scan (P := P) V f p L hV hLV Mv s i hs L.length
    have se : HT P (inpOf f p L) (line [.natAdd 0 10 1, .natAdd 5 5 2])
        (fun N R O => ∃ m', JC V f p L Mv s i m' N R O ∧ ¬ N 7 < N 4)
        (fun N R O => ∃ m' < m, JS V f p L Mv m' N R O) 2 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨m', ⟨⟨hw, h3, h4, hr0, hr6, h0, h5, h22⟩, h7m, h6, hS⟩, hlt⟩
      have h7 : N 7 = L.length := by omega
      rw [h7] at hS
      have htr' := ext_trace V f p L hLV Mv i s (N 10) (R 1) htr hS
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨m - 1, by omega, ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4],
        hr0, hr6⟩, by simp [h5, hw.2]; omega, by simp [hw.1]; exact hS.1, ?_⟩
      simp [h5, hw.1, hw.2]
      exact htr'
    exact HT_seq sa (HT_seq sb (HT_seq sc (HT_seq sd se)))
  · rintro N R O ⟨⟨hb, h5m, h0, htr⟩, hlt⟩
    exact ⟨⟨N 5, N 0⟩, ⟨by rw [← hb.2.1]; exact hlt, h5m, h0, htr⟩, hb, rfl, rfl⟩


def stages : Cmd := .seq (line [.natConst 5 0]) (.whileN 5 3 stageCmd)

def prog : Cmd :=
  .seq (line [.natConst 2 1, .readDim 3, .readNat 4 1]) (.seq mpass stages)

def Btot (nn len : ℕ) : ℕ :=
  3 + (Bmpass nn len + (1 + (nn * (Bstage nn len + 2) + 2)))

def FinalPost : Assn := fun N R O =>
  ∃ Mv, IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) Mv ∧
    ∃ m', JS V f p L Mv m' N R O ∧ ¬ N 5 < N 3

theorem HT_prog (hn : 0 < n) (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V)
    (hf : facetNormals f ⊆ V) :
    HT P (inpOf f p L) prog (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0))
      (FinalPost V f p L) (Btot n L.length) := by
  have s0 : HT P (inpOf f p L) (line [.natConst 2 1, .readDim 3, .readNat 4 1])
      (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0)) (fun N R O => MBase L N R) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨rfl, rfl⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨by simp, by simp⟩, by simp, ?_, by simp, by simp⟩
    simp [inpOf, encodeCover]
  have s1 := HT_mpass (P := P) V f p L hV hLV
  have s2 : HT P (inpOf f p L) stages
      (fun N R O => ∃ m', JM V f L m' N R O ∧ ¬ N 7 < N 4) (FinalPost V f p L)
      (1 + (n * (Bstage n L.length + 2) + 2)) := by
    apply (HT.exists_pre (α := ℝ) (Pre := fun Mv N R O =>
      IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) Mv ∧
      ((WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 0 = 0)) ?_).conseq ?_
      (fun _ _ _ h => h) le_rfl
    · intro Mv
      apply HT_pure
      intro hmax
      have l0 : HT P (inpOf f p L) (line [.natConst 5 0])
          (fun N R O => (WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 0 = 0)
          (JS V f p L Mv n) 1 := by
        apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨hw, h3, h4, hr0, hr6⟩, h0⟩
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], hr0, hr6⟩, by simp,
          by simp [h0], ?_⟩
        refine ⟨fun _ => ∅, rfl, fun j hj => absurd hj (by simp), ?_⟩
        simp [h0, bundleOfMask_zero]
      have lw := HT_while (P := P) (inp := inpOf f p L) (a := 5) (b := 3) (J := JS V f p L Mv)
        (HT_stage V f p L hV hLV Mv) (fun m N R O h => h.1.1) n
      exact HT_seq l0 (lw.conseq (fun _ _ _ h => h) (fun N R O h => ⟨Mv, hmax, h⟩) le_rfl)
    · rintro N R O ⟨m', ⟨⟨⟨hw, h3, h4, h22, hr6⟩, h0⟩, h7m, h6, hm⟩, hlt⟩
      have h7 : N 7 = L.length := by omega
      rw [h7] at hm
      exact ⟨R 0, mpass_max V f L hn hf hLV _ _ hm, ⟨hw, h3, h4, rfl, hr6⟩, h0⟩
  exact (HT_seq s0 (HT_seq s1 s2)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    (by simp [Btot])

theorem Btot_le (nn len : ℕ) : Btot nn len ≤ 1000 * ((nn + 1) * (len + 1)) ^ 3 := by
  have h1 : Btot nn len ≤ 1000 * ((nn + 1) ^ 3 * (len + 1)) := by
    simp only [Btot, Bmpass, Bstage, Beval]
    ring_nf
    nlinarith [Nat.zero_le (nn * len), Nat.zero_le (nn ^ 2 * len), Nat.zero_le (nn ^ 3 * len),
      Nat.zero_le (nn ^ 3), Nat.zero_le (nn ^ 2)]
  have h2 : (nn + 1) ^ 3 * (len + 1) ≤ ((nn + 1) * (len + 1)) ^ 3 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  omega

end

theorem implementation :
    ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (L : List (SignedVector n)), L.Nodup → {v | v ∈ L} = V →
        ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
          let s := P.after (⟨f, List.ofFn p, encodeCover L⟩ : OracleInput n)
            (a * ((n + 1) * (L.length + 1)) ^ d)
          P.IsHalted s ∧ ∃ R : AlgorithmOneRun V f p, R.output = bundleOfMask n (s.natReg 0) := by
  refine ⟨mkProgram prog, 1000, 3, ?_⟩
  intro n hn V hV L _ hLV f hf p
  have h := HT_prog (P := mkProgram prog) V f p L hn hV.1 hLV hf.2
  obtain ⟨hhalt, hpost⟩ := mkProgram_after h (by simp [sat, MachineState.init])
    (1000 * ((n + 1) * (L.length + 1)) ^ 3) (Btot_le n L.length)
  refine ⟨hhalt, ?_⟩
  obtain ⟨Mv, hmax, m', ⟨⟨hw, h3, _, _, _⟩, h5m, _, htr⟩, hlt⟩ := hpost
  have h5 : ((mkProgram prog).after (inpOf f p L) (1000 * ((n + 1) * (L.length + 1)) ^ 3)).natReg 5
      = n := by rw [h3] at hlt; omega
  rw [h5] at htr
  obtain ⟨tr, h0, hstep, hs⟩ := htr
  exact ⟨⟨Mv, tr, h0, hmax, fun i hi => hstep i hi⟩, hs.symm⟩

end Alg
end DemandTypeContracts


open DemandTypeContracts in
theorem solution :
    ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (L : List (SignedVector n)), L.Nodup → {v | v ∈ L} = V →
        ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
          let s := P.after (⟨f, List.ofFn p, encodeCover L⟩ : OracleInput n)
            (a * ((n + 1) * (L.length + 1)) ^ d)
          P.IsHalted s ∧ ∃ R : AlgorithmOneRun V f p, R.output = bundleOfMask n (s.natReg 0) :=
  Alg.implementation

