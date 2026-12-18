-- Prove2me | solution 1 for IdentifyControl.corollary_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:59:53.350465+00:00
-- url     : https://prove2.me/submissions/34bc4abd-999d-4440-88f5-3b848d17f5cf

import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Theorems.hex_98.hex_01.Thm_IdentifyControl_theorem_5_3
import Theorems.hex_72.hex_15.Thm_IdentifyControl_theorem_5_1

set_option autoImplicit false

-- ===== Solutions/ICRAM0.lean =====
section

set_option autoImplicit false

/-! # Structured programs for the real RAM, with a verified compiler -/

namespace ICRAM
open IdentifyControl

/-- data part of a machine state -/
structure Mem where
  R : ℕ → ℝ
  N : ℕ → ℕ

/-- straight-line instructions (no jump, no halt) -/
def Plain : Instr → Prop
  | .rblt .. => False
  | .nblt .. => False
  | .halt => False
  | _ => True

/-- effect of a straight-line instruction on the data -/
noncomputable def eff (O : Oracle) : Instr → Mem → Mem
  | .rconst i c, s => ⟨Function.update s.R i (c : ℝ), s.N⟩
  | .radd i j k, s => ⟨Function.update s.R i (s.R j + s.R k), s.N⟩
  | .rsub i j k, s => ⟨Function.update s.R i (s.R j - s.R k), s.N⟩
  | .rmul i j k, s => ⟨Function.update s.R i (s.R j * s.R k), s.N⟩
  | .rdiv i j k, s => ⟨Function.update s.R i (s.R j / s.R k), s.N⟩
  | .rload i j, s => ⟨Function.update s.R i (s.R (s.N j)), s.N⟩
  | .rstore i j, s => ⟨Function.update s.R (s.N i) (s.R j), s.N⟩
  | .nconst i m, s => ⟨s.R, Function.update s.N i m⟩
  | .nadd i j k, s => ⟨s.R, Function.update s.N i (s.N j + s.N k)⟩
  | .nsub i j k, s => ⟨s.R, Function.update s.N i (s.N j - s.N k)⟩
  | .nload i j, s => ⟨s.R, Function.update s.N i (s.N (s.N j))⟩
  | .nstore i j, s => ⟨s.R, Function.update s.N (s.N i) (s.N j)⟩
  | .oracle i j k, s =>
      ⟨Function.update s.R i (O (List.ofFn fun t : Fin (s.N k) => s.N (s.N j + t))), s.N⟩
  | _, s => s

lemma step_plain (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (x : Instr) (hx : P[pc]? = some x)
    (hp : Plain x) : step P O ⟨pc, s.R, s.N⟩ = ⟨pc + 1, (eff O x s).R, (eff O x s).N⟩ := by
  cases x <;> simp_all [step, eff, Plain]

lemma step_nblt (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (i j l : ℕ)
    (hx : P[pc]? = some (Instr.nblt i j l)) :
    step P O ⟨pc, s.R, s.N⟩ = if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨pc + 1, s.R, s.N⟩ := by
  simp [step, hx]

lemma step_rblt (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (i j l : ℕ)
    (hx : P[pc]? = some (Instr.rblt i j l)) :
    step P O ⟨pc, s.R, s.N⟩ = if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨pc + 1, s.R, s.N⟩ := by
  simp [step, hx]

/-- structured code; conditions compare two index cells (`N i < N j`) or two real cells -/
inductive Code
  | skip
  | ins (x : Instr)
  | seq (c d : Code)
  | iteN (i j : ℕ) (c d : Code)
  | iteR (i j : ℕ) (c d : Code)
  | whileN (i j : ℕ) (c : Code)

namespace Code

def size : Code → ℕ
  | skip => 0
  | ins _ => 1
  | seq c d => c.size + d.size
  | iteN _ _ c d => c.size + d.size + 2
  | iteR _ _ c d => c.size + d.size + 2
  | whileN _ _ c => c.size + 3

/-- compile at address `p`; unconditional jumps are `nblt a b`, valid while `N a < N b` -/
def compile (a b : ℕ) : ℕ → Code → List Instr
  | _, skip => []
  | _, ins x => [x]
  | p, seq c d => compile a b p c ++ compile a b (p + c.size) d
  | p, iteN i j c d => [Instr.nblt i j (p + 2 + d.size)] ++ compile a b (p + 1) d ++
      [Instr.nblt a b (p + 2 + d.size + c.size)] ++ compile a b (p + 2 + d.size) c
  | p, iteR i j c d => [Instr.rblt i j (p + 2 + d.size)] ++ compile a b (p + 1) d ++
      [Instr.nblt a b (p + 2 + d.size + c.size)] ++ compile a b (p + 2 + d.size) c
  | p, whileN i j c => [Instr.nblt i j (p + 2), Instr.nblt a b (p + 3 + c.size)] ++
      compile a b (p + 2) c ++ [Instr.nblt a b p]

lemma length_compile (a b : ℕ) : ∀ (c : Code) (p : ℕ), (compile a b p c).length = c.size
  | skip, _ => rfl
  | ins _, _ => rfl
  | seq c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]
  | iteN _ _ c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]; try omega
  | iteR _ _ c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]; try omega
  | whileN _ _ c, p => by simp [compile, size, length_compile a b c]; try omega

end Code

open Code

/-- big-step semantics with exact step count -/
inductive Exec (O : Oracle) (a b : ℕ) : Code → Mem → Mem → ℕ → Prop
  | skip (s : Mem) : Exec O a b skip s s 0
  | ins (x : Instr) (s : Mem) : Plain x → Exec O a b (ins x) s (eff O x s) 1
  | seq (c d : Code) (s s1 s2 : Mem) (t1 t2 : ℕ) :
      Exec O a b c s s1 t1 → Exec O a b d s1 s2 t2 → Exec O a b (seq c d) s s2 (t1 + t2)
  | iteN_t (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      s.N i < s.N j → Exec O a b c s s' t → Exec O a b (iteN i j c d) s s' (t + 1)
  | iteN_f (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      ¬ s.N i < s.N j → Exec O a b d s s' t → s'.N a < s'.N b →
        Exec O a b (iteN i j c d) s s' (t + 2)
  | iteR_t (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      s.R i < s.R j → Exec O a b c s s' t → Exec O a b (iteR i j c d) s s' (t + 1)
  | iteR_f (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      ¬ s.R i < s.R j → Exec O a b d s s' t → s'.N a < s'.N b →
        Exec O a b (iteR i j c d) s s' (t + 2)
  | wh_x (i j : ℕ) (c : Code) (s : Mem) :
      ¬ s.N i < s.N j → s.N a < s.N b → Exec O a b (whileN i j c) s s 2
  | wh_s (i j : ℕ) (c : Code) (s s1 s2 : Mem) (t1 t2 : ℕ) :
      s.N i < s.N j → Exec O a b c s s1 t1 → s1.N a < s1.N b →
        Exec O a b (whileN i j c) s1 s2 t2 → Exec O a b (whileN i j c) s s2 (t1 + 2 + t2)

/-- the code `l` sits at address `p` of `P` -/
def CodeAt (P : Program) (p : ℕ) (l : List Instr) : Prop := ∀ k < l.length, P[p + k]? = l[k]?

lemma CodeAt.left {P : Program} {p : ℕ} {l l' : List Instr} (h : CodeAt P p (l ++ l')) :
    CodeAt P p l := by
  intro k hk
  have := h k (by simp; omega)
  rw [this, List.getElem?_append_left hk]

lemma CodeAt.right {P : Program} {p : ℕ} {l l' : List Instr} (h : CodeAt P p (l ++ l')) :
    CodeAt P (p + l.length) l' := by
  intro k hk
  have := h (l.length + k) (by simp; omega)
  rw [show p + l.length + k = p + (l.length + k) by omega, this,
    List.getElem?_append_right (by omega)]
  simp

lemma CodeAt.get {P : Program} {p : ℕ} {l : List Instr} (h : CodeAt P p l) (k : ℕ) (x : Instr)
    (hk : l[k]? = some x) : P[p + k]? = some x := by
  have hlt : k < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
  rw [h k hlt, hk]

/-- **compiler correctness** -/
theorem exec_compile (O : Oracle) (a b : ℕ) (c : Code) (s s' : Mem) (t : ℕ)
    (h : Exec O a b c s s' t) :
    ∀ (P : Program) (p : ℕ), CodeAt P p (compile a b p c) →
      (step P O)^[t] ⟨p, s.R, s.N⟩ = ⟨p + c.size, s'.R, s'.N⟩ := by
  induction h with
  | skip s => intro P p _; simp [size]
  | ins x s hx =>
    intro P p hP
    have := hP.get 0 x (by simp [compile])
    simp only [add_zero] at this
    simp [step_plain P O p s x this hx, size]
  | seq c d s s1 s2 t1 t2 _ _ ih1 ih2 =>
    intro P p hP
    simp only [compile] at hP
    rw [add_comm, Function.iterate_add_apply, ih1 P p hP.left]
    have := ih2 P (p + c.size) (by have := hP.right; rwa [length_compile] at this)
    rw [this, size]; congr 1; omega
  | iteN_t i j c d s s' t hc _ ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    rw [Function.iterate_succ_apply, step_nblt P O p s i j _ h0, if_pos hc]
    have hc' := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at hc'
    rw [show p + (0 + 1 + d.size + 1) = p + 2 + d.size by omega] at hc'
    rw [ih P _ hc', size]; congr 1; omega
  | iteN_f i j c d s s' t hc _ ha ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hd := hP.left.left.right
    simp only [List.length_cons, List.length_nil, zero_add] at hd
    have hj := hP.left.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t + 2 = (t + 1) + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      step_nblt P O p s i j _ h0, if_neg hc, ih P (p + 1) hd]
    rw [show p + 1 + d.size = p + (0 + 1 + d.size) by omega]
    rw [step_nblt P O _ s' a b _ hj, if_pos ha, size]; congr 1; omega
  | iteR_t i j c d s s' t hc _ ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    rw [Function.iterate_succ_apply, step_rblt P O p s i j _ h0, if_pos hc]
    have hc' := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at hc'
    rw [show p + (0 + 1 + d.size + 1) = p + 2 + d.size by omega] at hc'
    rw [ih P _ hc', size]; congr 1; omega
  | iteR_f i j c d s s' t hc _ ha ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hd := hP.left.left.right
    simp only [List.length_cons, List.length_nil, zero_add] at hd
    have hj := hP.left.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t + 2 = (t + 1) + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      step_rblt P O p s i j _ h0, if_neg hc, ih P (p + 1) hd]
    rw [show p + 1 + d.size = p + (0 + 1 + d.size) by omega]
    rw [step_nblt P O _ s' a b _ hj, if_pos ha, size]; congr 1; omega
  | wh_x i j c s hc ha =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left 0 (by simp)
    have h1 := hP.left.left 1 (by simp)
    simp only [add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      Function.iterate_zero_apply, step_nblt P O p s i j _ h0, if_neg hc,
      step_nblt P O _ s a b _ h1, if_pos ha, size]
    congr 1; omega
  | wh_s i j c s s1 s2 t1 t2 hc _ ha _ ih1 ih2 =>
    intro P p hP
    have hP' := hP
    simp only [compile] at hP
    have h0 := hP.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hb := hP.left.right
    simp only [List.length_cons, List.length_nil] at hb
    have hj := hP.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t1 + 2 + t2 = t2 + ((t1 + 1) + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply, step_nblt P O p s i j _ h0,
      if_pos hc, ih1 P (p + (0 + 1 + 1)) hb]
    rw [show p + (0 + 1 + 1) + c.size = p + (0 + 1 + 1 + c.size) by omega,
      step_nblt P O _ s1 a b _ hj, if_pos ha]
    exact ih2 P p hP'

/-- a state past the end of the program is fixed by `step` -/
lemma step_end (P : Program) (O : Oracle) (st : RAMState) (h : P.length ≤ st.pc) :
    step P O st = st := by
  simp [step, List.getElem?_eq_none h]

lemma iterate_end (P : Program) (O : Oracle) (st : RAMState) (h : P.length ≤ st.pc) (n : ℕ) :
    (step P O)^[n] st = st := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, step_end P O st h]

/-- **running a whole compiled program** -/
theorem run_program (O : Oracle) (a b : ℕ) (c : Code) (nIn : List ℕ) (rIn : List ℝ) (s' : Mem)
    (t T : ℕ) (h : Exec O a b c ⟨fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ s' t) (hT : t ≤ T) :
    HaltsWithin (compile a b 0 c) O nIn rIn T ∧
      (stateAt (compile a b 0 c) O nIn rIn T).N = s'.N := by
  have hrun := exec_compile O a b c _ s' t h (compile a b 0 c) 0 (by intro k hk; simp)
  have hst : stateAt (compile a b 0 c) O nIn rIn T = ⟨c.size, s'.R, s'.N⟩ := by
    unfold stateAt initState
    rw [show T = (T - t) + t by omega, Function.iterate_add_apply]
    simp only at hrun
    rw [show (⟨0, fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ : RAMState) =
      ⟨0, (⟨fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ : Mem).R,
        (⟨fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ : Mem).N⟩ from rfl, hrun, zero_add]
    exact iterate_end _ O _ (by simp [length_compile]) _
  refine ⟨?_, by rw [hst]⟩
  unfold HaltsWithin IsHalted
  left; rw [hst]; simp [length_compile]

end ICRAM

end

-- ===== Solutions/ICRAM1.lean =====
section

set_option autoImplicit false

namespace ICRAM
open IdentifyControl Code

/-- a straight-line block -/
def block : List Instr → Code
  | [] => skip
  | x :: l => seq (ins x) (block l)

/-- effect of a straight-line block -/
noncomputable def runB (O : Oracle) : List Instr → Mem → Mem
  | [], s => s
  | x :: l, s => runB O l (eff O x s)

lemma exec_block (O : Oracle) (a b : ℕ) : ∀ (l : List Instr), (∀ x ∈ l, Plain x) → ∀ s : Mem,
    Exec O a b (block l) s (runB O l s) l.length
  | [], _, s => Exec.skip s
  | x :: l, h, s => by
    have := Exec.seq (ins x) (block l) s (eff O x s) (runB O l (eff O x s)) 1 l.length
      (Exec.ins x s (h x (List.mem_cons_self ..)))
      (exec_block O a b l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (eff O x s))
    simpa [block, runB, add_comm] using this

/-- sequence of codes -/
def seqs : List Code → Code
  | [] => skip
  | c :: l => seq c (seqs l)

lemma exec_seq' {O : Oracle} {a b : ℕ} {c d : Code} {s s1 s2 : Mem} {t1 t2 : ℕ}
    (h1 : Exec O a b c s s1 t1) (h2 : Exec O a b d s1 s2 t2) : Exec O a b (seq c d) s s2 (t1 + t2) :=
  Exec.seq c d s s1 s2 t1 t2 h1 h2

/-- **counting loop rule**: the loop counter `N i` runs from `o + k` up to `o + n` -/
theorem for_rule (O : Oracle) (a b i j : ℕ) (c : Code) (o n B : ℕ) (Inv : ℕ → Mem → Prop)
    (hab : ∀ k s, Inv k s → s.N a < s.N b)
    (hi : ∀ k s, Inv k s → s.N i = o + k) (hj : ∀ k s, Inv k s → s.N j = o + n)
    (hbody : ∀ k s, k < n → Inv k s → ∃ s1 t1, Exec O a b c s s1 t1 ∧ Inv (k + 1) s1 ∧ t1 ≤ B) :
    ∀ k s, k ≤ n → Inv k s → ∃ s' t, Exec O a b (whileN i j c) s s' t ∧ Inv n s' ∧
      t ≤ (n - k) * (B + 2) + 2 := by
  intro k
  induction h : n - k generalizing k with
  | zero =>
    intro s hk hI
    have hkn : k = n := by omega
    subst hkn
    refine ⟨s, 2, Exec.wh_x i j c s ?_ (hab k s hI), hI, by omega⟩
    rw [hi k s hI, hj k s hI]; omega
  | succ d ih =>
    intro s hk hI
    have hkn : k < n := by omega
    obtain ⟨s1, t1, he1, hI1, ht1⟩ := hbody k s hkn hI
    obtain ⟨s', t', he', hI', ht'⟩ := ih (k + 1) (by omega) s1 (by omega) hI1
    refine ⟨s', t1 + 2 + t', Exec.wh_s i j c s s1 s' t1 t' ?_ he1 (hab _ s1 hI1) he', hI', ?_⟩
    · rw [hi k s hI, hj k s hI]; omega
    · have : (d + 1) * (B + 2) = d * (B + 2) + (B + 2) := by ring
      rw [this]; omega

/-- **measure loop rule** -/
theorem while_rule (O : Oracle) (a b i j : ℕ) (c : Code) (B : ℕ) (Inv : Mem → Prop) (μ : Mem → ℕ)
    (hab : ∀ s, Inv s → s.N a < s.N b)
    (hbody : ∀ s, Inv s → s.N i < s.N j →
      ∃ s1 t1, Exec O a b c s s1 t1 ∧ Inv s1 ∧ μ s1 < μ s ∧ t1 ≤ B) :
    ∀ s, Inv s → ∃ s' t, Exec O a b (whileN i j c) s s' t ∧ Inv s' ∧ ¬ s'.N i < s'.N j ∧
      t ≤ μ s * (B + 2) + 2 := by
  intro s
  induction h : μ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hI
    by_cases hc : s.N i < s.N j
    · obtain ⟨s1, t1, he1, hI1, hμ, ht1⟩ := hbody s hI hc
      obtain ⟨s', t', he', hI', hn', ht'⟩ := ih (μ s1) (by omega) s1 rfl hI1
      refine ⟨s', t1 + 2 + t', Exec.wh_s i j c s s1 s' t1 t' hc he1 (hab s1 hI1) he', hI', hn', ?_⟩
      have : μ s1 * (B + 2) + (B + 2) ≤ n * (B + 2) := by
        have := Nat.mul_le_mul_right (B + 2) (show μ s1 + 1 ≤ n by omega)
        linarith
      omega
    · exact ⟨s, 2, Exec.wh_x i j c s hc (hab s hI), hI, hc, by omega⟩


end ICRAM

end

-- ===== Solutions/IC61Prog.lean =====
section

set_option autoImplicit false

/-! # The greedy program for Theorem 6.1

Index registers (cells): 2 `Z0`(=0), 3 `Z1`(=1), 4 `m`, 5 `L`, 6 `XB` (bit region), 7 `FB`
(first-occurrence flags), 8 `CB` (chosen flags), 9 `CVB` (uncovered-pair flags), 10 `RB`
(weights), 11 `I`, 12 `J`, 13 `E`, 14 `PI`, 15 `PJ`, 16 `Q`, 17–19 temporaries, 20 `V1`,
21 `V2`, 22 `FL`, 23 `DF`, 24 `GO`, 25 `HB`, 26 `BEST`, 27 `KK`, 28 `PK`.
Real registers: 0 (=0), 1 (=1), 2 `CNT`, 3 `CBEST`, 4 `WBEST`, 5 `WE`, 6, 7 temporaries. -/

namespace IC61P
open IdentifyControl ICRAM Code

abbrev nc (i v : ℕ) : Code := ins (.nconst i v)
abbrev na (i j k : ℕ) : Code := ins (.nadd i j k)
abbrev nsb (i j k : ℕ) : Code := ins (.nsub i j k)
abbrev nl (i j : ℕ) : Code := ins (.nload i j)
abbrev nst (i j : ℕ) : Code := ins (.nstore i j)

/-- fold the bits of cells `cs` into cell 1 -/
def foldI (cs : List ℕ) : List Instr := cs.flatMap (fun c => [.nadd 1 1 1, .nadd 1 1 c])

/-- the register cells -/
def regs : List ℕ := List.range' 2 27

/-- prologue, part 1: fold, constants, decode `L` -/
def pro1 : Code := seqs [
  block (foldI regs),
  block [.nconst 2 0, .nconst 3 1, .nadd 4 0 2, .nconst 5 0, .nconst 17 134217728,
    .nconst 18 134217727],
  whileN 18 1 (block [.nsub 1 1 17, .nadd 5 5 3])]

/-- prologue, part 2: `L * m`, bases -/
def pro2 : Code := seqs [
  block [.nconst 19 0, .nconst 11 0],
  whileN 11 5 (block [.nadd 19 19 4, .nadd 11 11 3]),
  block [.nconst 17 29, .nadd 6 19 17, .nadd 6 6 4, .nadd 6 6 5, .nadd 7 6 19, .nadd 8 7 5,
    .nadd 9 8 4, .nconst 17 8, .nadd 10 4 17]]

/-- prologue, part 3: copy the bits stored at cells `≥ 29` -/
def pro3 : Code := seqs [
  block [.nconst 17 2, .nadd 18 19 17, .nconst 11 29, .nconst 17 27, .nadd 12 6 17],
  whileN 11 18 (block [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3])]

/-- extraction of the bit of cell `c` (weight `2 ^ n`) -/
def ext1 (c n : ℕ) : Code := seqs [
  block [.nconst 17 (2 ^ n), .nconst 18 (2 ^ n - 1), .nconst 19 (c - 2), .nadd 19 19 6],
  iteN 18 1 (block [.nsub 1 1 17, .nstore 19 3]) (block [.nstore 19 2])]

/-- extraction of the folded bits, cell `c` has weight `2 ^ (28 - c)` -/
def pro4 : Code := seqs (regs.map (fun c => ext1 c (28 - c)))

/-- prologue, part 5: move the weights to `RB`, real constants -/
def pro5 : Code := seqs [
  block [.rstore 10 0, .nconst 11 1],
  whileN 11 4 (block [.rload 0 11, .nadd 17 10 11, .rstore 17 0, .nadd 11 11 3]),
  block [.rconst 0 0, .rconst 1 1]]

/-- the rows `PI` and `PK` differ at coordinate `E` → `DF := 1` -/
def cmpE : Code := seqs [
  block [.nadd 17 14 13, .nload 20 17, .nadd 17 28 13, .nload 21 17],
  iteN 20 21 (nc 23 1) (iteN 21 20 (nc 23 1) skip),
  na 13 13 3]

/-- first-occurrence flags -/
def firstP : Code := seqs [
  block [.nconst 11 0, .nadd 14 6 2],
  whileN 11 5 (seqs [
    block [.nconst 22 1, .nconst 27 0, .nadd 28 6 2],
    whileN 27 11 (seqs [
      block [.nconst 23 0, .nconst 13 0],
      whileN 13 4 cmpE,
      iteN 23 3 (nc 22 0) skip,
      block [.nadd 27 27 3, .nadd 28 28 4]]),
    block [.nadd 17 7 11, .nstore 17 22, .nadd 11 11 3, .nadd 14 14 4]])]

/-- initial uncovered pairs: `i < j`, both first occurrences -/
def uncP : Code := seqs [
  block [.nconst 11 0, .nadd 16 9 2],
  whileN 11 5 (seqs [
    block [.nconst 12 0, .nadd 17 7 11, .nload 20 17],
    whileN 12 5 (seqs [
      block [.nadd 17 7 12, .nload 21 17],
      iteN 11 12 (iteN 2 20 (iteN 2 21 (nst 16 3) (nst 16 2)) (nst 16 2)) (nst 16 2),
      block [.nadd 12 12 3, .nadd 16 16 3]]),
    na 11 11 3]),
  block [.nconst 13 0],
  whileN 13 4 (block [.nadd 17 8 13, .nstore 17 2, .nadd 13 13 3])]

/-- a pass over all pairs; `act` runs when the pair is uncovered and rows `I`, `J` differ at
column `N[col]` -/
def pairPass (col : ℕ) (act : Code) : Code := seqs [
  block [.nconst 11 0, .nadd 14 6 2, .nadd 16 9 2],
  whileN 11 5 (seqs [
    block [.nconst 12 0, .nadd 15 6 2],
    whileN 12 5 (seqs [
      nl 20 16,
      iteN 2 20 (seqs [
        block [.nadd 17 14 col, .nload 20 17, .nadd 17 15 col, .nload 21 17],
        iteN 20 21 act (iteN 21 20 act skip)]) skip,
      block [.nadd 12 12 3, .nadd 15 15 4, .nadd 16 16 3]]),
    block [.nadd 11 11 3, .nadd 14 14 4]])]

/-- record `E` as the best element so far -/
def takeBest : Code := block [.nadd 26 13 2, .radd 3 2 0, .radd 4 5 0]

/-- one scan over the elements -/
def scan : Code := seqs [
  block [.nconst 25 0, .nconst 13 0],
  whileN 13 4 (seqs [
    ins (.rconst 2 0),
    pairPass 13 (ins (.radd 2 2 1)),
    iteR 0 2 (seqs [
      block [.nadd 17 10 13, .rload 5 17],
      iteN 25 3 (seqs [takeBest, nc 25 1])
        (seqs [block [.rmul 6 5 3, .rmul 7 4 2], iteR 6 7 takeBest skip])]) skip,
    na 13 13 3])]

/-- the greedy loop -/
def greedy : Code := seqs [
  nc 24 0,
  whileN 24 3 (seqs [
    scan,
    iteN 25 3 (nc 24 1) (seqs [block [.nadd 17 8 26, .nstore 17 3], pairPass 26 (nst 16 2)])])]

/-- the epilogue: write the chosen flags to cells `0, …, m - 1` -/
def epi : Code := seqs [
  nc 13 29,
  whileN 13 4 (block [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]),
  block [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3],
  block ((List.range' 2 27).reverse.flatMap (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])),
  block [.nadd 0 1 1, .nload 0 0, .nload 1 1]]

def prog : Code := seqs [pro1, pro2, pro3, pro4, pro5, firstP, uncP, greedy, epi]

/-- the program -/
def P : Program := compile 2 3 0 prog

end IC61P

end

-- ===== Solutions/IC54P.lean =====
section

set_option autoImplicit false

/-! # The program for Corollary 5.4

Index cells: 0 input `m` (later output), 2 `Z0`, 3 `Z1`, 4 `m`, 5 `BF = 40` (basis flags),
6 `QB = 40 + m` (query buffer), 7 `RM = 40 + 2m` (relation matrix), 8 `OB = RM + m²` (output flags),
9 `RB = m + 8` (weights), 10 `X`, 11 `Y`, 12 `E`, 13 `LEN`, 14 `ADDR`, 15 `VAL`, 16 `I`, 17 `J`,
18 `K`, 19 `CH`, 20, 21 temporaries, 22 `m²`, 23 `I·m`, 24 `J·m`, 25 `K·m`.
Real cells: 0 (=0), 1 (=1), 2 oracle answer, 3, 4 temporaries; weights at `R[m + 8 + e]`. -/

namespace IC54P
open IdentifyControl ICRAM Code IC61P

def pro : Code := seqs [
  block [.nconst 3 1, .nadd 4 0 2, .nconst 5 40, .nadd 6 5 4, .nadd 7 6 4, .nconst 22 0,
    .nconst 16 0],
  whileN 16 4 (block [.nadd 22 22 4, .nadd 16 16 3]),
  block [.nadd 8 7 22, .nconst 20 8, .nadd 9 4 20, .nadd 10 9 2],
  pro5]

/-- append `E` to the query buffer -/
def store : Code := block [.nadd 14 6 13, .nstore 14 12, .nadd 13 13 3]

/-- `E = Y` test -/
def eqY : Code := iteN 12 11 skip (iteN 11 12 skip store)

/-- the query buffer lists `{v < m : (BF[v] ≠ 0 ∧ v ≠ X) ∨ v = Y}` -/
def build : Code := seqs [
  block [.nconst 13 0, .nconst 12 0],
  whileN 12 4 (seqs [
    block [.nadd 14 5 12, .nload 15 14],
    iteN 2 15 (iteN 12 10 store (iteN 10 12 store eqY)) eqY,
    na 12 12 3])]

def query : Code := ins (.oracle 2 6 13)

/-- greedy basis -/
def basisP : Code := seqs [
  nc 18 0,
  whileN 18 4 (seqs [
    block [.nadd 10 4 2, .nadd 11 18 2],
    build, query,
    iteR 0 2 (block [.nadd 14 5 18, .nstore 14 3]) skip,
    na 18 18 3])]

def setBoth : Code := block [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3,
  .nadd 14 7 24, .nadd 14 14 16, .nstore 14 3]

def qry : Code := seqs [block [.nadd 10 16 2, .nadd 11 17 2], build, query, iteR 0 2 setBoth skip]

def offd : Code := seqs [
  block [.nadd 14 5 16, .nload 15 14, .nadd 14 5 17, .nload 20 14],
  iteN 2 15 (iteN 2 20 skip qry) skip]

def diag : Code := block [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3]

def adjBody : Code := iteN 16 17 offd (iteN 17 16 offd diag)

/-- the fundamental graph (with the diagonal) -/
def adjP : Code := seqs [
  block [.nconst 16 0, .nconst 23 0],
  whileN 16 4 (seqs [
    block [.nconst 17 0, .nconst 24 0],
    whileN 17 4 (seqs [adjBody, block [.nadd 17 17 3, .nadd 24 24 4]]),
    block [.nadd 16 16 3, .nadd 23 23 4]])]

def tri : Code := seqs [
  block [.nadd 14 7 23, .nadd 14 14 18, .nload 15 14, .nadd 14 7 25, .nadd 14 14 17, .nload 20 14,
    .nadd 14 7 23, .nadd 14 14 17, .nload 21 14],
  iteN 2 15 (iteN 2 20 (iteN 2 21 skip (block [.nstore 14 3, .nconst 19 1])) skip) skip]

def pass : Code := seqs [
  block [.nconst 16 0, .nconst 23 0],
  whileN 16 4 (seqs [
    nc 17 0,
    whileN 17 4 (seqs [
      block [.nconst 18 0, .nconst 25 0],
      whileN 18 4 (seqs [tri, block [.nadd 18 18 3, .nadd 25 25 4]]),
      na 17 17 3]),
    block [.nadd 16 16 3, .nadd 23 23 4]])]

/-- transitive closure: repeat passes until nothing changes -/
def closP : Code := seqs [nc 19 1, whileN 2 19 (seqs [nc 19 0, pass])]

def selInner : Code := seqs [
  block [.nadd 14 7 23, .nadd 14 14 17, .nload 15 14, .nadd 20 9 17, .rload 4 20],
  iteN 2 15 (iteR 3 4 (nc 21 1) (iteR 4 3 skip (iteN 17 16 (nc 21 1) skip))) skip,
  na 17 17 3]

/-- output flag `1` unless the element is the best positive one of its class -/
def selP : Code := seqs [
  block [.nconst 16 0, .nconst 23 0],
  whileN 16 4 (seqs [
    block [.nconst 21 0, .nadd 20 9 16, .rload 3 20],
    iteR 0 3 skip (nc 21 1),
    nc 17 0,
    whileN 17 4 selInner,
    block [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4]])]

def prog : Code := seqs [pro, basisP, adjP, closP, selP, epi]

def P : Program := compile 2 3 0 prog

end IC54P

end

-- ===== Solutions/IC61C.lean =====
section

set_option autoImplicit false

namespace IC61
open IdentifyControl

variable (I : ExplicitInst)

/-- the `k`-th listed vector -/
def row (k : ℕ) : Fin I.m → Bool := I.X.getD k (fun _ => false)

/-- `k` is the first index of its vector -/
def First (k : ℕ) : Prop := ∀ k' < k, row I k' ≠ row I k

instance (k : ℕ) : Decidable (First I k) := by unfold First; infer_instance

/-- the universe: pairs `i < j` of first occurrences -/
def Upairs : Finset (ℕ × ℕ) :=
  ((Finset.range I.X.length) ×ˢ (Finset.range I.X.length)).filter
    (fun p => p.1 < p.2 ∧ First I p.1 ∧ First I p.2)

/-- the pairs separated by coordinate `e` -/
def Tset (e : Fin I.m) : Finset (ℕ × ℕ) :=
  ((Finset.range I.X.length) ×ˢ (Finset.range I.X.length)).filter
    (fun p => row I p.1 e ≠ row I p.2 e)

/-- a bit vector as a real 0/1 vector -/
def vec (x : Fin I.m → Bool) : Fin I.m → ℝ := fun e => if x e then 1 else 0

/-- the first occurrences -/
def Dset : Finset ℕ := (Finset.range I.X.length).filter (First I)

end IC61

end

-- ===== Solutions/IC61V1.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

/-! ## The input -/

noncomputable def mem0 (I : ExplicitInst) (w : Fin I.m → ℝ) : Mem :=
  ⟨fun i => (explicitInput I w).2.getD i 0, fun i => (explicitInput I w).1.getD i 0⟩

/-- the bit `x_k(e)` as `0/1` -/
def bitv (I : ExplicitInst) (k e : ℕ) : ℕ :=
  if h : e < I.m then (if row I k ⟨e, h⟩ then 1 else 0) else 0

section flat
variable {m : ℕ}

def fl (x : Fin m → Bool) : List ℕ := List.ofFn fun e => if x e then 1 else 0

end flat

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-! ## Fold -/

lemma runB_append (O : Oracle) (l l' : List Instr) (s : Mem) :
    runB O (l ++ l') s = runB O l' (runB O l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp [runB, ih]

end IC61P

end

-- ===== Solutions/IC61V2.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

lemma exec_seqs3 {O : Oracle} {a b : ℕ} {c1 c2 c3 : Code} {s s1 s2 s3 : Mem} {t1 t2 t3 : ℕ}
    (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2) (h3 : Exec O a b c3 s2 s3 t3) :
    Exec O a b (seqs [c1, c2, c3]) s s3 (t1 + (t2 + (t3 + 0))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (Exec.skip _)))

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- the folded value of the register bits -/
noncomputable def rv : ℕ := regs.foldl (fun v c => 2 * v + (mem0 I w).N c) 0

end IC61P

end

-- ===== Solutions/IC61V3.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

/-- base of the bit region -/
def XBv (m L : ℕ) : ℕ := L * m + 29 + m + L

end IC61P

end

-- ===== Solutions/IC61V4.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

lemma exec_seqs2 {O : Oracle} {a b : ℕ} {c1 c2 : Code} {s s1 s2 : Mem} {t1 t2 : ℕ}
    (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2) :
    Exec O a b (seqs [c1, c2]) s s2 (t1 + (t2 + 0)) :=
  exec_seq' h1 (exec_seq' h2 (Exec.skip _))

/-! ## Extraction of the folded bits -/

end IC61P

end

-- ===== Solutions/IC61V5.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

lemma body_w (O : Oracle) (s : Mem) :
    let s' := runB O [.rload 0 11, .nadd 17 10 11, .rstore 17 0, .nadd 11 11 3] s
    s'.N 11 = s.N 11 + s.N 3 ∧ (∀ x, x ≠ 11 → x ≠ 17 → s'.N x = s.N x) ∧
      s'.R (s.N 10 + s.N 11) = s.R (s.N 11) ∧
      (∀ y, y ≠ 0 → y ≠ s.N 10 + s.N 11 → s'.R y = s.R y) := by
  refine ⟨by simp [runB, eff, Function.update_apply], fun x a b => by
    simp [runB, eff, Function.update_apply, a, b], by simp [runB, eff, Function.update_apply], ?_⟩
  intro y a b
  simp [runB, eff, Function.update_apply, a, b]

theorem pro5_spec (O : Oracle) (s : Mem) (m : ℕ) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (h10 : s.N 10 = m + 8) :
    ∃ s' t, Exec O 2 3 pro5 s s' t ∧ (∀ e, e < m → s'.R (m + 8 + e) = s.R e) ∧ s'.R 0 = 0 ∧
      s'.R 1 = 1 ∧ (∀ x, x ≠ 11 → x ≠ 17 → s'.N x = s.N x) ∧ t ≤ 6 * m + 10 := by
  set l1 : List Instr := [.rstore 10 0, .nconst 11 1] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s
  set s1 := runB O l1 s with hs1
  have hN1 : ∀ x, s1.N x = if x = 11 then 1 else s.N x := by
    intro x; simp [hs1, hl1, runB, eff, Function.update_apply]
  have hR1 : ∀ y, s1.R y = if y = m + 8 then s.R 0 else s.R y := by
    intro y; simp [hs1, hl1, runB, eff, Function.update_apply, h10]
  let Inv : ℕ → Mem → Prop := fun k s' => s'.N 11 = 1 + k ∧
    (∀ x, x ≠ 11 → x ≠ 17 → s'.N x = s.N x) ∧
    (∀ e, e < 1 + k → e < m → s'.R (m + 8 + e) = s.R e) ∧ (∀ y, 1 ≤ y → y < m → s'.R y = s.R y)
  have hI0 : Inv 0 s1 := by
    refine ⟨by simp [hN1], fun x a b => by simp [hN1, a], fun e he hem => ?_, fun y hy hym => ?_⟩
    · have : e = 0 := by omega
      subst this; rw [hR1]; simp
    · rw [hR1, if_neg (by omega)]
  have hbody : ∀ k s', k < m - 1 → Inv k s' →
      ∃ s1 t1, Exec O 2 3 (block [.rload 0 11, .nadd 17 10 11, .rstore 17 0, .nadd 11 11 3]) s' s1 t1 ∧
        Inv (k + 1) s1 ∧ t1 ≤ 4 := by
    intro k s' hk ⟨h11, hfr, hcp, hsrc⟩
    obtain ⟨b1, b2, b3, b4⟩ := body_w O s'
    have h10' : s'.N 10 = m + 8 := by rw [hfr 10 (by omega) (by omega), h10]
    have h3' : s'.N 3 = 1 := by rw [hfr 3 (by omega) (by omega), h3]
    refine ⟨_, 4, exec_block O 2 3 _ (by simp [Plain]) s', ⟨by rw [b1, h11, h3']; omega,
      fun x a b => by rw [b2 x a b, hfr x a b], fun e he hem => ?_, fun y hy hym => ?_⟩, le_refl _⟩
    · rcases Nat.lt_or_ge e (1 + k) with hlt | hge
      · rw [b4 _ (by omega) (by rw [h10', h11]; omega), hcp e hlt hem]
      · have : e = 1 + k := by omega
        subst this
        rw [show m + 8 + (1 + k) = s'.N 10 + s'.N 11 by rw [h10', h11], b3, h11, hsrc _ (by omega) hem]
    · rw [b4 _ (by omega) (by rw [h10', h11]; omega), hsrc y hy hym]
  set l3 : List Instr := [.rconst 0 0, .rconst 1 1] with hl3
  by_cases hm : m = 0
  · subst hm
    have e2 := Exec.wh_x (O := O) (a := 2) (b := 3) 11 4
      (block [.rload 0 11, .nadd 17 10 11, .rstore 17 0, .nadd 11 11 3]) s1
      (by rw [hN1, hN1]; simp [h4]) (by rw [hN1, hN1]; simp [h2, h3])
    have e3 := exec_block O 2 3 l3 (by simp [hl3, Plain]) s1
    refine ⟨_, _, exec_seqs3 e1 e2 e3, fun e he => by omega, by simp [hl3, runB, eff],
      by simp [hl3, runB, eff], fun x a b => by simp [hl3, runB, eff, hN1, a], by simp [hl1, hl3]⟩
  · obtain ⟨s2, t2, e2, hI2, ht2⟩ := for_rule O 2 3 11 4 _ 1 (m - 1) 4 Inv
      (fun k s' h => by rw [h.2.1 2 (by omega) (by omega), h.2.1 3 (by omega) (by omega), h2, h3]; omega)
      (fun k s' h => h.1) (fun k s' h => by rw [h.2.1 4 (by omega) (by omega), h4]; omega)
      hbody 0 s1 (by omega) hI0
    obtain ⟨_, hfr2, hcp2, _⟩ := hI2
    have e3 := exec_block O 2 3 l3 (by simp [hl3, Plain]) s2
    refine ⟨_, _, exec_seqs3 e1 e2 e3, fun e he => ?_, by simp [hl3, runB, eff],
      by simp [hl3, runB, eff], fun x a b => by simp [hl3, runB, eff, hfr2 x a b], ?_⟩
    · simp only [hl3, runB, eff]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hcp2 e (by omega) he
    · simp [hl1, hl3] at ht2 ⊢
      have : (m - 1) * 6 ≤ m * 6 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega

end IC61P

end

-- ===== Solutions/IC61V6.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- the memory layout after the prologue -/
structure Lay (s : Mem) : Prop where
  z0 : s.N 2 = 0
  z1 : s.N 3 = 1
  hm : s.N 4 = I.m
  hL : s.N 5 = I.X.length
  xb : s.N 6 = XBv I.m I.X.length
  fb : s.N 7 = XBv I.m I.X.length + I.X.length * I.m
  cb : s.N 8 = XBv I.m I.X.length + I.X.length * I.m + I.X.length
  cvb : s.N 9 = XBv I.m I.X.length + I.X.length * I.m + I.X.length + I.m
  rb : s.N 10 = I.m + 8
  bits : ∀ k < I.X.length, ∀ e < I.m, s.N (XBv I.m I.X.length + k * I.m + e) = bitv I k e
  wt : ∀ e (h : e < I.m), s.R (I.m + 8 + e) = w ⟨e, h⟩
  r0 : s.R 0 = 0
  r1 : s.R 1 = 1

lemma exec_seqs5 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 : Code} {s s1 s2 s3 s4 s5 : Mem}
    {t1 t2 t3 t4 t5 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5) :
    Exec O a b (seqs [c1, c2, c3, c4, c5]) s s5 (t1 + (t2 + (t3 + (t4 + (t5 + 0))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (Exec.skip _)))))

end IC61P

end

-- ===== Solutions/IC61V7.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

lemma exec_seqs4 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 : Code} {s s1 s2 s3 s4 : Mem}
    {t1 t2 t3 t4 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) :
    Exec O a b (seqs [c1, c2, c3, c4]) s s4 (t1 + (t2 + (t3 + (t4 + 0)))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (Exec.skip _))))

/-- the protected cells of the layout -/
def ProtN (I : ExplicitInst) (x : ℕ) : Prop :=
  (2 ≤ x ∧ x ≤ 10) ∨ (XBv I.m I.X.length ≤ x ∧ x < XBv I.m I.X.length + I.X.length * I.m)

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

end IC61P

end

-- ===== Solutions/IC54V1.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P

variable {m : ℕ} (w : Fin m → ℝ)

/-- the initial memory -/
noncomputable def mem0 : Mem :=
  ⟨fun i => (weightInput w).2.getD i 0, fun i => (weightInput w).1.getD i 0⟩

lemma mem0_N0 : (mem0 w).N 0 = m := by simp [mem0, weightInput]
lemma mem0_N (x : ℕ) (hx : 1 ≤ x) : (mem0 w).N x = 0 := by
  simp [mem0, weightInput]
  rcases x with _ | x
  · omega
  · simp
lemma mem0_R (e : ℕ) (he : e < m) : (mem0 w).R e = w ⟨e, he⟩ := by
  simp [mem0, weightInput, vecList, he]

structure Lay (s : Mem) : Prop where
  z0 : s.N 2 = 0
  z1 : s.N 3 = 1
  hm : s.N 4 = m
  bf : s.N 5 = 40
  qb : s.N 6 = 40 + m
  rm : s.N 7 = 40 + m + m
  ob : s.N 8 = 40 + m + m + m * m
  rb : s.N 9 = m + 8
  wt : ∀ e (h : e < m), s.R (m + 8 + e) = w ⟨e, h⟩
  r0 : s.R 0 = 0
  r1 : s.R 1 = 1

lemma lay_keep {s s' : Mem} (h : Lay w s) (hN : ∀ x, 2 ≤ x → x ≤ 9 → s'.N x = s.N x)
    (hR : ∀ y, (y ≤ 1 ∨ m + 8 ≤ y) → s'.R y = s.R y) : Lay w s' := by
  refine ⟨by rw [hN 2 (by omega) (by omega), h.z0], by rw [hN 3 (by omega) (by omega), h.z1],
    by rw [hN 4 (by omega) (by omega), h.hm], by rw [hN 5 (by omega) (by omega), h.bf],
    by rw [hN 6 (by omega) (by omega), h.qb], by rw [hN 7 (by omega) (by omega), h.rm],
    by rw [hN 8 (by omega) (by omega), h.ob], by rw [hN 9 (by omega) (by omega), h.rb],
    fun e he => by rw [hR _ (Or.inr (by omega)), h.wt e he], by rw [hR 0 (Or.inl (by omega)), h.r0],
    by rw [hR 1 (Or.inl (by omega)), h.r1]⟩

theorem pro_spec (O : Oracle) : ∃ s' t, Exec O 2 3 pro (mem0 w) s' t ∧ Lay w s' ∧
    (∀ x, 40 ≤ x → s'.N x = 0) ∧ t ≤ 10 * m + 25 := by
  set l1 : List Instr := [.nconst 3 1, .nadd 4 0 2, .nconst 5 40, .nadd 6 5 4, .nadd 7 6 4,
    .nconst 22 0, .nconst 16 0] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) (mem0 w)
  set s1 := runB O l1 (mem0 w) with hs1
  have h0 := mem0_N0 w
  have hz : ∀ x, 1 ≤ x → (mem0 w).N x = 0 := mem0_N w
  have hN1 : ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 22 → x ≠ 16 → s1.N x = (mem0 w).N x := by
    intro x a b c d e f g; simp [hs1, hl1, runB, eff, Function.update_apply, a, b, c, d, e, f, g]
  have v3 : s1.N 3 = 1 := by simp [hs1, hl1, runB, eff, Function.update_apply]
  have v4 : s1.N 4 = m := by simp [hs1, hl1, runB, eff, Function.update_apply, h0, hz 2 (by omega)]
  have v5 : s1.N 5 = 40 := by simp [hs1, hl1, runB, eff, Function.update_apply]
  have v6 : s1.N 6 = 40 + m := by simp [hs1, hl1, runB, eff, Function.update_apply, h0, hz 2 (by omega)]
  have v7 : s1.N 7 = 40 + m + m := by
    simp [hs1, hl1, runB, eff, Function.update_apply, h0, hz 2 (by omega)]
  have v2 : s1.N 2 = 0 := by rw [hN1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega), hz 2 (by omega)]
  have v22 : s1.N 22 = 0 := by simp [hs1, hl1, runB, eff, Function.update_apply]
  have v16 : s1.N 16 = 0 := by simp [hs1, hl1, runB, eff, Function.update_apply]
  have hR1 : s1.R = (mem0 w).R := by simp [hs1, hl1, runB, eff]
  let Inv : ℕ → Mem → Prop := fun k s' => s'.N 16 = k ∧ s'.N 22 = k * m ∧
    (∀ x, x ≠ 16 → x ≠ 22 → s'.N x = s1.N x) ∧ s'.R = s1.R
  obtain ⟨s2, t2, e2, ⟨_, h22, hfr2, hR2⟩, ht2⟩ := for_rule O 2 3 16 4 _ 0 m 2 Inv
    (fun k s' h => by rw [h.2.2.1 2 (by omega) (by omega), h.2.2.1 3 (by omega) (by omega), v2, v3]; omega)
    (fun k s' h => by rw [h.1]; simp) (fun k s' h => by rw [h.2.2.1 4 (by omega) (by omega), v4]; simp)
    (fun k s' hk ⟨a, b, c, d⟩ => by
      refine ⟨_, _, exec_block O 2 3 [.nadd 22 22 4, .nadd 16 16 3] (by simp [Plain]) s', ⟨?_, ?_, ?_, ?_⟩,
        by simp⟩
      · simp [runB, eff, Function.update_apply, a, c 3 (by omega) (by omega), v3]
      · simp [runB, eff, Function.update_apply, b, c 4 (by omega) (by omega), v4]; ring
      · intro x p q; simp [runB, eff, Function.update_apply, p, q, c x p q]
      · simp [runB, eff, d]) 0 s1 (by omega) ⟨v16, by simp [v22], fun _ _ _ => rfl, rfl⟩
  set l3 : List Instr := [.nadd 8 7 22, .nconst 20 8, .nadd 9 4 20, .nadd 10 9 2] with hl3
  have e3 := exec_block O 2 3 l3 (by simp [hl3, Plain]) s2
  set s3 := runB O l3 s2 with hs3
  have g : ∀ x, x ≠ 16 → x ≠ 22 → s2.N x = s1.N x := hfr2
  have hN3 : ∀ x, x ≠ 8 → x ≠ 20 → x ≠ 9 → x ≠ 10 → s3.N x = s2.N x := by
    intro x a b c d; simp [hs3, hl3, runB, eff, Function.update_apply, a, b, c, d]
  have w8 : s3.N 8 = 40 + m + m + m * m := by
    simp [hs3, hl3, runB, eff, Function.update_apply, h22]; rw [g 7 (by omega) (by omega), v7]
  have w9 : s3.N 9 = m + 8 := by
    simp [hs3, hl3, runB, eff, Function.update_apply]; rw [g 4 (by omega) (by omega), v4]
  have w10 : s3.N 10 = m + 8 := by
    simp [hs3, hl3, runB, eff, Function.update_apply]
    rw [g 4 (by omega) (by omega), g 2 (by omega) (by omega), v4, v2]
  have hR3 : s3.R = (mem0 w).R := by simp [hs3, hl3, runB, eff, hR2, hR1]
  have w2 : s3.N 2 = 0 := by rw [hN3 2 (by omega) (by omega) (by omega) (by omega), g 2 (by omega) (by omega), v2]
  have w3 : s3.N 3 = 1 := by rw [hN3 3 (by omega) (by omega) (by omega) (by omega), g 3 (by omega) (by omega), v3]
  have w4 : s3.N 4 = m := by rw [hN3 4 (by omega) (by omega) (by omega) (by omega), g 4 (by omega) (by omega), v4]
  obtain ⟨s4, t4, e4, hw4, hr04, hr14, hfr4, ht4⟩ := pro5_spec O s3 m w2 w3 w4 w10
  have hfr : ∀ x, 2 ≤ x → x ≤ 9 → x ≠ 8 → x ≠ 9 → s4.N x = s1.N x := fun x a b c d => by
    rw [hfr4 x (by omega) (by omega), hN3 x c (by omega) d (by omega), g x (by omega) (by omega)]
  refine ⟨s4, _, exec_seqs4 e1 e2 e3 e4, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e he => ?_, hr04, hr14⟩, ?_, ?_⟩
  · rw [hfr 2 (by omega) (by omega) (by omega) (by omega), v2]
  · rw [hfr 3 (by omega) (by omega) (by omega) (by omega), v3]
  · rw [hfr 4 (by omega) (by omega) (by omega) (by omega), v4]
  · rw [hfr 5 (by omega) (by omega) (by omega) (by omega), v5]
  · rw [hfr 6 (by omega) (by omega) (by omega) (by omega), v6]
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega), v7]
  · rw [hfr4 8 (by omega) (by omega), w8]
  · rw [hfr4 9 (by omega) (by omega), w9]
  · rw [hw4 e he, hR3, mem0_R w e he]
  · intro x hx
    rw [hfr4 x (by omega) (by omega), hN3 x (by omega) (by omega) (by omega) (by omega),
      g x (by omega) (by omega), hN1 x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hz x (by omega)]
  · simp [hl1, hl3] at ht2 ⊢; omega

end IC54P

end

-- ===== Solutions/IC54V2.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P

variable {m : ℕ} (w : Fin m → ℝ)

def storeL : List Instr := [.nadd 14 6 13, .nstore 14 12, .nadd 13 13 3]

lemma store_facts (O : Oracle) (s : Mem) (q : ℕ) (h6 : s.N 6 = q) (hq : 40 ≤ q) :
    (runB O storeL s).N (q + s.N 13) = s.N 12 ∧ (runB O storeL s).N 13 = s.N 13 + s.N 3 ∧
    (∀ x, x ≠ 13 → x ≠ 14 → x ≠ q + s.N 13 → (runB O storeL s).N x = s.N x) ∧
    (runB O storeL s).R = s.R := by
  have a1 : q + s.N 13 ≠ 13 := by omega
  have a2 : q + s.N 13 ≠ 3 := by omega
  have a3 : (14 : ℕ) ≠ 12 := by omega
  refine ⟨by simp [storeL, runB, eff, Function.update_apply, h6, a1, a3], ?_, ?_, by simp [storeL, runB, eff]⟩
  · simp [storeL, runB, eff, Function.update_apply, h6, a1.symm, a2.symm]
  · intro x b c d; simp [storeL, runB, eff, Function.update_apply, h6, b, c, d]

/-- the decision `pred` for the element `k = N[12]` -/
lemma dec_spec (O : Oracle) (s : Mem) (hL : Lay w s) (k X Y b : ℕ) (h12 : s.N 12 = k)
    (h10 : s.N 10 = X) (h11 : s.N 11 = Y) (h15 : s.N 15 = b) :
    ∃ s' t, Exec O 2 3 (iteN 2 15 (iteN 12 10 store (iteN 10 12 store eqY)) eqY) s s' t ∧
      (((0 < b ∧ k ≠ X) ∨ k = Y) → s' = runB O storeL s) ∧
      (¬ ((0 < b ∧ k ≠ X) ∨ k = Y) → s' = s) ∧ t ≤ 12 := by
  have hz : s.N 2 < s.N 3 := by rw [hL.z0, hL.z1]; omega
  obtain ⟨_, _, sf, sR⟩ := store_facts O s (40 + m) hL.qb (by omega)
  have hzs : (runB O storeL s).N 2 < (runB O storeL s).N 3 := by
    rw [sf 2 (by omega) (by omega) (by omega), sf 3 (by omega) (by omega) (by omega)]; exact hz
  have es : Exec O 2 3 store s (runB O storeL s) 3 := exec_block O 2 3 storeL (by simp [storeL, Plain]) s
  -- the `E = Y` test
  have eq_spec : ∃ s' t, Exec O 2 3 eqY s s' t ∧ (k = Y → s' = runB O storeL s) ∧
      (k ≠ Y → s' = s) ∧ t ≤ 7 := by
    by_cases h1 : s.N 12 < s.N 11
    · exact ⟨s, _, Exec.iteN_t _ _ _ _ _ _ _ h1 (Exec.skip _), fun h => by omega, fun _ => rfl, by simp⟩
    · by_cases h2 : s.N 11 < s.N 12
      · exact ⟨s, _, Exec.iteN_f _ _ _ _ _ _ _ h1 (Exec.iteN_t _ _ _ _ _ _ _ h2 (Exec.skip _)) hz,
          fun h => by omega, fun _ => rfl, by simp⟩
      · exact ⟨_, _, Exec.iteN_f _ _ _ _ _ _ _ h1 (Exec.iteN_f _ _ _ _ _ _ _ h2 es hzs) hzs,
          fun _ => rfl, fun h => by omega, by simp⟩
  obtain ⟨se, te, ee, hse1, hse2, hte⟩ := eq_spec
  have hzse : se.N 2 < se.N 3 := by
    by_cases h : k = Y
    · rw [hse1 h]; exact hzs
    · rw [hse2 h]; exact hz
  by_cases hb : s.N 2 < s.N 15
  · have hb' : 0 < b := by rw [hL.z0, h15] at hb; exact hb
    by_cases hx1 : s.N 12 < s.N 10
    · exact ⟨_, _, Exec.iteN_t _ _ _ _ _ _ _ hb (Exec.iteN_t _ _ _ _ _ _ _ hx1 es),
        fun _ => rfl, fun h => absurd (Or.inl ⟨hb', by omega⟩) h, by simp⟩
    · by_cases hx2 : s.N 10 < s.N 12
      · exact ⟨_, _, Exec.iteN_t _ _ _ _ _ _ _ hb (Exec.iteN_f _ _ _ _ _ _ _ hx1
          (Exec.iteN_t _ _ _ _ _ _ _ hx2 es) hzs), fun _ => rfl,
          fun h => absurd (Or.inl ⟨hb', by omega⟩) h, by simp⟩
      · have hkX : k = X := by omega
        refine ⟨se, _, Exec.iteN_t _ _ _ _ _ _ _ hb (Exec.iteN_f _ _ _ _ _ _ _ hx1
          (Exec.iteN_f _ _ _ _ _ _ _ hx2 ee hzse) hzse), fun h => hse1 (by
            rcases h with h | h
            · exact absurd hkX h.2
            · exact h), fun h => hse2 (fun h' => h (Or.inr h')), by omega⟩
  · have hb' : ¬ 0 < b := by rw [hL.z0, h15] at hb; exact hb
    refine ⟨se, _, Exec.iteN_f _ _ _ _ _ _ _ hb ee hzse, fun h => hse1 (by
      rcases h with h | h
      · exact absurd h.1 hb'
      · exact h), fun h => hse2 (fun h' => h (Or.inr h')), by omega⟩

theorem build_spec (O : Oracle) (s : Mem) (hL : Lay w s) (X Y : ℕ) (h10 : s.N 10 = X)
    (h11 : s.N 11 = Y) :
    ∃ s' t, Exec O 2 3 build s s' t ∧ Lay w s' ∧ s'.N 13 ≤ m ∧
      (∀ v, (∃ j < s'.N 13, s'.N (40 + m + j) = v) ↔ (v < m ∧ ((0 < s.N (40 + v) ∧ v ≠ X) ∨ v = Y))) ∧
      (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → (x < 40 + m ∨ 40 + m + m ≤ x) → s'.N x = s.N x) ∧
      s'.R = s.R ∧ t ≤ m * 17 + 4 := by
  have e0 := exec_block O 2 3 [.nconst 13 0, .nconst 12 0] (by simp [Plain]) s
  set s0 := runB O [.nconst 13 0, .nconst 12 0] s with hs0
  have hN0 : ∀ x, x ≠ 12 → x ≠ 13 → s0.N x = s.N x := by
    intro x a b; simp [hs0, runB, eff, Function.update_apply, a, b]
  have hL0 : Lay w s0 := lay_keep w hL (fun x a b => hN0 x (by omega) (by omega)) (fun y _ => by
    simp [hs0, runB, eff])
  let Inv : ℕ → Mem → Prop := fun k s' => Lay w s' ∧ s'.N 12 = k ∧ s'.N 13 ≤ k ∧
    (∀ v, (∃ j < s'.N 13, s'.N (40 + m + j) = v) ↔ (v < k ∧ ((0 < s.N (40 + v) ∧ v ≠ X) ∨ v = Y))) ∧
    (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → (x < 40 + m ∨ 40 + m + m ≤ x) → s'.N x = s.N x) ∧
    s'.R = s.R
  have hI0 : Inv 0 s0 := ⟨hL0, by simp [hs0, runB, eff], by simp [hs0, runB, eff, Function.update_apply],
    fun v => by simp [hs0, runB, eff, Function.update_apply],
    fun x a b _ _ _ => hN0 x a b, by simp [hs0, runB, eff]⟩
  obtain ⟨s1, t1, e1, ⟨hL1, _, h13, hlist, hfr, hR⟩, ht1⟩ := for_rule O 2 3 12 4 _ 0 m 15 Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun k s' hk ⟨hLk, h12, h13, hl, hf, hRk⟩ => by
      have ea := exec_block O 2 3 [.nadd 14 5 12, .nload 15 14] (by simp [Plain]) s'
      set sa := runB O [.nadd 14 5 12, .nload 15 14] s' with hsa
      have hNa : ∀ x, x ≠ 14 → x ≠ 15 → sa.N x = s'.N x := by
        intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
      have hLa : Lay w sa := lay_keep w hLk (fun x a b => hNa x (by omega) (by omega))
        (fun y _ => by simp [hsa, runB, eff])
      have hbk : s'.N (40 + k) = s.N (40 + k) := hf _ (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega))
      have q1 : 40 + k ≠ 14 := by omega
      have h15a : sa.N 15 = s.N (40 + k) := by
        simp [hsa, runB, eff, Function.update_apply, hLk.bf, h12, q1]; exact hbk
      obtain ⟨sb, tb, eb, hst, hsk, htb⟩ := dec_spec w O sa hLa k X Y (s.N (40 + k))
        (by rw [hNa 12 (by omega) (by omega), h12])
        (by rw [hNa 10 (by omega) (by omega), hf 10 (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)), h10])
        (by rw [hNa 11 (by omega) (by omega), hf 11 (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)), h11]) h15a
      have ec := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 12 12 3) sb trivial
      set sc := eff O (.nadd 12 12 3) sb with hsc
      have hNc : ∀ x, x ≠ 12 → sc.N x = sb.N x := fun x hx => by
        simp [hsc, eff, Function.update_apply, hx]
      -- facts about `sb`
      obtain ⟨st1, st2, st3, st4⟩ := store_facts O sa (40 + m) hLa.qb (by omega)
      have h13a : sa.N 13 = s'.N 13 := hNa 13 (by omega) (by omega)
      have h12a : sa.N 12 = k := by rw [hNa 12 (by omega) (by omega), h12]
      have hLb : Lay w sb := by
        by_cases hp : (0 < s.N (40 + k) ∧ k ≠ X) ∨ k = Y
        · rw [hst hp]; exact lay_keep w hLa (fun x a b => st3 x (by omega) (by omega) (by omega))
            (fun y _ => by rw [st4])
        · rw [hsk hp]; exact hLa
      have h12b : sb.N 12 = k := by
        by_cases hp : (0 < s.N (40 + k) ∧ k ≠ X) ∨ k = Y
        · rw [hst hp, st3 12 (by omega) (by omega) (by omega), h12a]
        · rw [hsk hp, h12a]
      refine ⟨sc, _, exec_seqs3 ea eb ec, ⟨lay_keep w hLb (fun x a b => hNc x (by omega))
        (fun y _ => by simp [hsc, eff]), ?_, ?_, ?_, ?_, ?_⟩, by simp; omega⟩
      · rw [hsc]; simp [eff, h12b, hLb.z1]
      · by_cases hp : (0 < s.N (40 + k) ∧ k ≠ X) ∨ k = Y
        · rw [hNc 13 (by omega), hst hp, st2, h13a, hLa.z1]; omega
        · rw [hNc 13 (by omega), hsk hp, h13a]; omega
      · intro v
        by_cases hp : (0 < s.N (40 + k) ∧ k ≠ X) ∨ k = Y
        · have h13b : sc.N 13 = s'.N 13 + 1 := by rw [hNc 13 (by omega), hst hp, st2, h13a, hLa.z1]
          rw [h13b]
          constructor
          · rintro ⟨j, hj, hjv⟩
            rw [hNc _ (by omega), hst hp] at hjv
            rcases Nat.lt_or_ge j (s'.N 13) with hlt | hge
            · rw [st3 _ (by omega) (by omega) (by rw [h13a]; omega), hNa _ (by omega) (by omega)] at hjv
              have := (hl v).1 ⟨j, hlt, hjv⟩
              exact ⟨by omega, this.2⟩
            · have : j = s'.N 13 := by omega
              subst this
              rw [← h13a, st1, h12a] at hjv
              subst hjv; exact ⟨by omega, hp⟩
          · rintro ⟨hv, hpv⟩
            rcases Nat.lt_or_ge v k with hlt | hge
            · obtain ⟨j, hj, hjv⟩ := (hl v).2 ⟨hlt, hpv⟩
              refine ⟨j, by omega, ?_⟩
              rw [hNc _ (by omega), hst hp, st3 _ (by omega) (by omega) (by rw [h13a]; omega),
                hNa _ (by omega) (by omega), hjv]
            · have : v = k := by omega
              subst this
              refine ⟨s'.N 13, by omega, ?_⟩
              rw [hNc _ (by omega), hst hp, ← h13a, st1, h12a]
        · rw [hNc 13 (by omega), hsk hp, h13a]
          constructor
          · rintro ⟨j, hj, hjv⟩
            rw [hNc _ (by omega), hsk hp, hNa _ (by omega) (by omega)] at hjv
            have := (hl v).1 ⟨j, hj, hjv⟩
            exact ⟨by omega, this.2⟩
          · rintro ⟨hv, hpv⟩
            rcases Nat.lt_or_ge v k with hlt | hge
            · obtain ⟨j, hj, hjv⟩ := (hl v).2 ⟨hlt, hpv⟩
              exact ⟨j, hj, by rw [hNc _ (by omega), hsk hp, hNa _ (by omega) (by omega), hjv]⟩
            · have : v = k := by omega
              subst this; exact absurd hpv hp
      · intro x a b c d f
        rw [hNc x a]
        by_cases hp : (0 < s.N (40 + k) ∧ k ≠ X) ∨ k = Y
        · rw [hst hp, st3 x b c (by rw [h13a]; omega), hNa x c d, hf x a b c d f]
        · rw [hsk hp, hNa x c d, hf x a b c d f]
      · simp only [hsc, eff]
        by_cases hp : (0 < s.N (40 + k) ∧ k ≠ X) ∨ k = Y
        · rw [hst hp, st4]; simp [hsa, runB, eff, hRk]
        · rw [hsk hp]; simp [hsa, runB, eff, hRk]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hL1, h13, hlist, hfr, hR, by simp at ht1 ⊢; omega⟩

end IC54P

end

-- ===== Solutions/IC54V3.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P

variable {m : ℕ} (w : Fin m → ℝ)

def Bset (m : ℕ) (s : Mem) : Set (Fin m) := {e | 0 < s.N (40 + e.val)}

end IC54P

end

-- ===== Solutions/IC54M.lean =====
section

set_option autoImplicit false

namespace IC54
open Set

variable {α : Type} [Finite α] (M : Matroid α)

/-- `e` and `f` are equal or lie in a common circuit -/
def Rel (e f : α) : Prop := e = f ∨ ∃ C, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C

/-- adjacency in the fundamental graph of the base `B` -/
def adjB (B : Set α) (x y : α) : Prop := x ∈ B ∧ y ∉ B ∧ M.Indep (insert y B \ {x})

def Gr (B : Set α) (x y : α) : Prop := adjB M B x y ∨ adjB M B y x

end IC54

end

-- ===== Solutions/IC54V4.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P IC54

variable {m : ℕ} (w : Fin m → ℝ) (M : Matroid (Fin m))

lemma pinj {L i j i' j' : ℕ} (hj : j < L) (hj' : j' < L) (h : i' * L + j' = i * L + j) :
    i' = i ∧ j' = j := by
  have hL : 0 < L := by omega
  have h1 : (i' * L + j') / L = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj']; simp
  have h2 : (i * L + j) / L = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj]; simp
  have hi : i' = i := by rw [← h1, ← h2, h]
  subst hi; omega

lemma plt {L i j i' j' : ℕ} (hj : j < L) (hj' : j' < L) :
    i' * L + j' < i * L + j + 1 ↔ i' * L + j' < i * L + j ∨ (i' = i ∧ j' = j) := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (i' * L + j') (i * L + j) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (pinj hj hj' (by omega))
  · rintro (h | ⟨rfl, rfl⟩) <;> omega

lemma pmlt {L i j : ℕ} (hi : i < L) (hj : j < L) : i * L + j < L * L := by
  have : (i + 1) * L ≤ L * L := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at this; omega

/-- address of the relation-matrix cell `(a, b)` -/
abbrev RMa (m a b : ℕ) : ℕ := 40 + m + m + a * m + b

def adjN (B : Set (Fin m)) (a b : ℕ) : Prop := ∃ (ha : a < m) (hb : b < m), adjB M B ⟨a, ha⟩ ⟨b, hb⟩

def want (B : Set (Fin m)) (p a b : ℕ) : Prop :=
  (a = b ∧ a * m + b < p) ∨ (adjN M B a b ∧ a * m + b < p) ∨ (adjN M B b a ∧ b * m + a < p)

def RMInv (B : Set (Fin m)) (p : ℕ) (s : Mem) : Prop :=
  ∀ a < m, ∀ b < m, s.N (RMa m a b) ≤ 1 ∧ (0 < s.N (RMa m a b) ↔ want M B p a b)

/-- addresses of distinct cells differ -/
lemma rma_ne {a b a' b' : ℕ} (hb : b < m) (hb' : b' < m) (h : ¬ (a = a' ∧ b = b')) :
    RMa m a b ≠ RMa m a' b' := by
  intro he
  have : a' * m + b' = a * m + b := by unfold RMa at he; omega
  obtain ⟨h1, h2⟩ := pinj hb hb' this
  exact h ⟨h1.symm, h2.symm⟩


lemma rma_lo (a b : ℕ) : 40 + m + m ≤ RMa m a b := by unfold RMa; omega
lemma rma_hi {a b : ℕ} (ha : a < m) (hb : b < m) : RMa m a b < 40 + m + m + m * m := by
  have := pmlt ha hb; unfold RMa; omega

def FrA (m x : ℕ) : Prop := x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 15 ∧ x ≠ 16 ∧
  x ≠ 17 ∧ x ≠ 20 ∧ x ≠ 23 ∧ x ≠ 24 ∧ (x < 40 + m ∨ 40 + m + m + m * m ≤ x)

end IC54P

end

-- ===== Solutions/IC54V5.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P IC54

variable {m : ℕ} (w : Fin m → ℝ) (M : Matroid (Fin m))

def Sound (B : Set (Fin m)) (s : Mem) : Prop :=
  ∀ a b : Fin m, 0 < s.N (RMa m a.val b.val) → Relation.ReflTransGen (Gr M B) a b

def FrC (m x : ℕ) : Prop := x ≠ 14 ∧ x ≠ 15 ∧ x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 18 ∧ x ≠ 19 ∧ x ≠ 20 ∧
  x ≠ 21 ∧ x ≠ 23 ∧ x ≠ 25 ∧ (x < 40 + m + m ∨ 40 + m + m + m * m ≤ x)

structure PI (B : Set (Fin m)) (s0 s : Mem) (p : ℕ) : Prop where
  lay : Lay w s
  le1 : ∀ a < m, ∀ b < m, s.N (RMa m a b) ≤ 1
  mono : ∀ a < m, ∀ b < m, 0 < s0.N (RMa m a b) → 0 < s.N (RMa m a b)
  sound : Sound M B s
  ch : s.N 19 = 0 ∨ s.N 19 = 1
  nochg : s.N 19 = 0 → ∀ a < m, ∀ b < m, s.N (RMa m a b) = s0.N (RMa m a b)
  trans : s.N 19 = 0 → ∀ a < m, ∀ b < m, ∀ c < m, (a * m + b) * m + c < p →
    0 < s.N (RMa m a c) → 0 < s.N (RMa m c b) → 0 < s.N (RMa m a b)
  chg : s.N 19 = 1 → ∃ a < m, ∃ b < m, s0.N (RMa m a b) = 0 ∧ 0 < s.N (RMa m a b)
  bset : Bset m s = B
  fr : ∀ x, FrC m x → s.N x = s0.N x

lemma idx_lt {a b c i j k : ℕ} (hb : b < m) (hj : j < m) (hc : c < m) (hk : k < m) :
    (a * m + b) * m + c < (i * m + j) * m + k + 1 ↔
      (a * m + b) * m + c < (i * m + j) * m + k ∨ (a = i ∧ b = j ∧ c = k) := by
  rw [plt hk hc]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · obtain ⟨p, q⟩ := pinj hj hb h1; exact Or.inr ⟨p, q, h2⟩
  · rintro (h | ⟨rfl, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl⟩

lemma rma_inj {a b i j : ℕ} (hb : b < m) (hj : j < m) (h : RMa m a b = RMa m i j) : a = i ∧ b = j :=
  pinj hj hb (by unfold RMa at h; omega)

abbrev L9 : List Instr := [.nadd 14 7 23, .nadd 14 14 18, .nload 15 14, .nadd 14 7 25, .nadd 14 14 17,
  .nload 20 14, .nadd 14 7 23, .nadd 14 14 17, .nload 21 14]

lemma blk3 (O : Oracle) (s : Mem) (a b d : ℕ) (ha : a ≠ 14) (hb : b ≠ 14) (hd : d ≠ 14)
    (A : ℕ) (hA : s.N 7 + s.N a + s.N b = A) (hA14 : A ≠ 14) (hAd : A ≠ d) :
    (runB O [.nadd 14 7 a, .nadd 14 14 b, .nload d 14] s).N 14 = A ∧
    (runB O [.nadd 14 7 a, .nadd 14 14 b, .nload d 14] s).N d = s.N A ∧
    (∀ x, x ≠ 14 → x ≠ d → (runB O [.nadd 14 7 a, .nadd 14 14 b, .nload d 14] s).N x = s.N x) ∧
    (runB O [.nadd 14 7 a, .nadd 14 14 b, .nload d 14] s).R = s.R := by
  subst hA
  refine ⟨?_, ?_, fun x h1 h2 => ?_, by simp [runB, eff]⟩
  · simp [runB, eff, Function.update_apply, hd, ha, hb]
    intro h; exact absurd h.symm hd
  · simp [runB, eff, Function.update_apply, ha, hb, hA14]
  · simp [runB, eff, Function.update_apply, h1, h2]

lemma tri_blk (O : Oracle) (s : Mem) (h7 : s.N 7 = 40 + m + m) (i j k : ℕ) (h23 : s.N 23 = i * m)
    (h25 : s.N 25 = k * m) (h17 : s.N 17 = j) (h18 : s.N 18 = k) :
    (runB O L9 s).N 14 = RMa m i j ∧ (runB O L9 s).N 15 = s.N (RMa m i k) ∧
    (runB O L9 s).N 20 = s.N (RMa m k j) ∧ (runB O L9 s).N 21 = s.N (RMa m i j) ∧
    (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 20 → x ≠ 21 → (runB O L9 s).N x = s.N x) ∧
    (runB O L9 s).R = s.R := by
  have e : runB O L9 s = runB O [.nadd 14 7 23, .nadd 14 14 17, .nload 21 14]
    (runB O [.nadd 14 7 25, .nadd 14 14 17, .nload 20 14]
      (runB O [.nadd 14 7 23, .nadd 14 14 18, .nload 15 14] s)) := rfl
  rw [e]
  obtain ⟨a1, a2, a3, a4⟩ := blk3 O s 23 18 15 (by omega) (by omega) (by omega) (RMa m i k)
    (by rw [h7, h23, h18]) (by unfold RMa; omega) (by unfold RMa; omega)
  set s1 := runB O [.nadd 14 7 23, .nadd 14 14 18, .nload 15 14] s
  obtain ⟨b1, b2, b3, b4⟩ := blk3 O s1 25 17 20 (by omega) (by omega) (by omega) (RMa m k j)
    (by rw [a3 7 (by omega) (by omega), a3 25 (by omega) (by omega), a3 17 (by omega) (by omega),
      h7, h25, h17]) (by unfold RMa; omega) (by unfold RMa; omega)
  set s2 := runB O [.nadd 14 7 25, .nadd 14 14 17, .nload 20 14] s1
  obtain ⟨c1, c2, c3, c4⟩ := blk3 O s2 23 17 21 (by omega) (by omega) (by omega) (RMa m i j)
    (by rw [b3 7 (by omega) (by omega), b3 23 (by omega) (by omega), b3 17 (by omega) (by omega),
      a3 7 (by omega) (by omega), a3 23 (by omega) (by omega), a3 17 (by omega) (by omega),
      h7, h23, h17]) (by unfold RMa; omega) (by unfold RMa; omega)
  have l1 := rma_lo (m := m) i k
  have l2 := rma_lo (m := m) k j
  have l3 := rma_lo (m := m) i j
  refine ⟨c1, ?_, ?_, ?_, fun x p q r t => ?_, by rw [c4, b4, a4]⟩
  · rw [c3 15 (by omega) (by omega), b3 15 (by omega) (by omega), a2]
  · rw [c3 20 (by omega) (by omega), b2, a3 _ (by omega) (by omega)]
  · rw [c2, b3 _ (by omega) (by omega), a3 _ (by omega) (by omega)]
  · rw [c3 x p t, b3 x p r, a3 x p q]


lemma frc_of {x : ℕ} (h : FrC m x) : x ≠ 14 ∧ x ≠ 15 ∧ x ≠ 19 ∧ x ≠ 20 ∧ x ≠ 21 ∧
    (x < 40 + m + m ∨ 40 + m + m + m * m ≤ x) :=
  ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- local frame of `tri` -/
def LocT (s s' : Mem) : Prop := ∀ x, x ≠ 14 → x ≠ 15 → x ≠ 19 → x ≠ 20 → x ≠ 21 →
  (x < 40 + m + m ∨ 40 + m + m + m * m ≤ x) → s'.N x = s.N x

abbrev kBody : Code := seqs [tri, block [.nadd 18 18 3, .nadd 25 25 4]]
abbrev jBody : Code := seqs [block [.nconst 18 0, .nconst 25 0], whileN 18 4 kBody, na 17 17 3]
abbrev iBody : Code := seqs [nc 17 0, whileN 17 4 jBody, block [.nadd 16 16 3, .nadd 23 23 4]]

noncomputable def Zc (m : ℕ) (s : Mem) : ℕ :=
  ((Finset.range m ×ˢ Finset.range m).filter (fun p => s.N (RMa m p.1 p.2) = 0)).card

lemma zc_le (s : Mem) : Zc m s ≤ m * m := by
  unfold Zc
  calc _ ≤ (Finset.range m ×ˢ Finset.range m).card := Finset.card_filter_le _ _
    _ = m * m := by simp

lemma zc_eq {s s' : Mem} (h : ∀ a < m, ∀ b < m, s'.N (RMa m a b) = s.N (RMa m a b)) :
    Zc m s' = Zc m s := by
  unfold Zc
  congr 1
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rw [h p.1 hp.1 p.2 hp.2]

lemma zc_lt {s s' : Mem} (hmono : ∀ a < m, ∀ b < m, 0 < s.N (RMa m a b) → 0 < s'.N (RMa m a b))
    (hex : ∃ a < m, ∃ b < m, s.N (RMa m a b) = 0 ∧ 0 < s'.N (RMa m a b)) : Zc m s' < Zc m s := by
  unfold Zc
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨a, ha, b, hb, h1, h2⟩ := hex
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; exact ⟨⟨ha, hb⟩, h1⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_contra hne
    have := hmono p.1 hp.1.1 p.2 hp.1.2 (by omega)
    omega

lemma idx_full {a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) : (a * m + b) * m + c < m * m * m := by
  have h1 := pmlt ha hb
  have h2 : (a * m + b + 1) * m ≤ m * m * m := Nat.mul_le_mul_right m h1
  rw [Nat.add_mul, one_mul] at h2; omega

def Base (B : Set (Fin m)) (s : Mem) : Prop :=
  ∀ a b : Fin m, a = b ∨ Gr M B a b → 0 < s.N (RMa m a.val b.val)

def TransC (m : ℕ) (s : Mem) : Prop := ∀ a < m, ∀ b < m, ∀ c < m,
  0 < s.N (RMa m a c) → 0 < s.N (RMa m c b) → 0 < s.N (RMa m a b)

structure CI (B : Set (Fin m)) (sS s : Mem) : Prop where
  lay : Lay w s
  le1 : ∀ a < m, ∀ b < m, s.N (RMa m a b) ≤ 1
  sound : Sound M B s
  base : Base M B s
  bset : Bset m s = B
  ch : s.N 19 = 0 ∨ s.N 19 = 1
  tr : s.N 19 = 0 → TransC m s
  fr : ∀ x, FrC m x → s.N x = sS.N x

end IC54P

end

-- ===== Solutions/IC54S.lean =====
section

set_option autoImplicit false

namespace IC54
open IdentifyControl Set

variable {m : ℕ} (M : Matroid (Fin m))

/-- the elements left out of the output: positive weight and lexicographically best in their class -/
def Top (Rm : Fin m → Fin m → Prop) (w : Fin m → ℝ) (e : Fin m) : Prop :=
  0 < w e ∧ ∀ y, Rm e y → ¬ (w e < w y ∨ (w e = w y ∧ y < e))

lemma exists_rep (Rm : Fin m → Fin m → Prop) (w : Fin m → ℝ) (e : Fin m) (he : Rm e e) :
    ∃ r, Rm e r ∧ ∀ y, Rm e y → w y ≤ w r ∧ (w y = w r → r ≤ y) := by
  classical
  set Y := Finset.univ.filter (Rm e) with hY
  have hne : Y.Nonempty := ⟨e, by simp [hY, he]⟩
  obtain ⟨r0, hr0, hmax⟩ := Finset.exists_max_image Y w hne
  set Z := Y.filter (fun y => w y = w r0) with hZ
  have hZne : Z.Nonempty := ⟨r0, by simp [hZ, hr0]⟩
  set r := Z.min' hZne with hr
  have hrZ : r ∈ Z := Finset.min'_mem Z hZne
  simp only [hZ, Finset.mem_filter] at hrZ
  refine ⟨r, by simpa [hY] using hrZ.1, fun y hy => ⟨?_, fun h => ?_⟩⟩
  · rw [hrZ.2]; exact hmax y (by simp [hY, hy])
  · apply Finset.min'_le
    simp only [hZ, Finset.mem_filter]
    exact ⟨by simp [hY, hy], by rw [h, hrZ.2]⟩

end IC54

end

-- ===== Solutions/IC54V6.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P IC54

variable {m : ℕ} (w : Fin m → ℝ)

/-- `e` is beaten (or nonpositive) by some `y' < y` in its class -/
def Cond (Rr : Fin m → Fin m → Prop) (e : Fin m) (y : ℕ) : Prop :=
  ¬ 0 < w e ∨ ∃ y' : Fin m, y'.val < y ∧ Rr e y' ∧ (w e < w y' ∨ (w e = w y' ∧ y' < e))

lemma cond_succ (Rr : Fin m → Fin m → Prop) (e : Fin m) (y : ℕ) (hy : y < m) :
    Cond w Rr e (y + 1) ↔ Cond w Rr e y ∨ (Rr e ⟨y, hy⟩ ∧ (w e < w ⟨y, hy⟩ ∨ (w e = w ⟨y, hy⟩ ∧ y < e.val))) := by
  unfold Cond
  constructor
  · rintro (h | ⟨y', h1, h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_ge y'.val y with h | h
      · exact Or.inl (Or.inr ⟨y', h, h2, h3⟩)
      · have : y' = ⟨y, hy⟩ := Fin.ext (by simp; omega)
        subst this
        exact Or.inr ⟨h2, h3⟩
  · rintro ((h | ⟨y', h1, h2, h3⟩) | ⟨h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y', by omega, h2, h3⟩
    · exact Or.inr ⟨⟨y, hy⟩, by simp, h2, h3⟩

theorem selInner_spec (O : Oracle) (Rr : Fin m → Fin m → Prop) (s : Mem) (hL : Lay w s)
    (hRr : ∀ a b : Fin m, Rr a b ↔ 0 < s.N (RMa m a.val b.val))
    (e : Fin m) (y : ℕ) (hy : y < m) (h16 : s.N 16 = e.val) (h17 : s.N 17 = y)
    (h23 : s.N 23 = e.val * m) (hR3 : s.R 3 = w e) (h21 : s.N 21 = 0 ∨ s.N 21 = 1)
    (hc : 0 < s.N 21 ↔ Cond w Rr e y) :
    ∃ s' t, Exec O 2 3 selInner s s' t ∧ Lay w s' ∧ s'.N 17 = y + 1 ∧ s'.R 3 = w e ∧
      (s'.N 21 = 0 ∨ s'.N 21 = 1) ∧ (0 < s'.N 21 ↔ Cond w Rr e (y + 1)) ∧
      (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 17 → x ≠ 20 → x ≠ 21 → s'.N x = s.N x) ∧ t ≤ 14 := by
  obtain ⟨a1, a2, a3, a4⟩ := blk3 O s 23 17 15 (by omega) (by omega) (by omega) (RMa m e.val y)
    (by rw [hL.rm, h23, h17]) (by unfold RMa; omega) (by unfold RMa; omega)
  set s1 := runB O [.nadd 14 7 23, .nadd 14 14 17, .nload 15 14] s with hs1
  set s2 := eff O (.rload 4 20) (eff O (.nadd 20 9 17) s1) with hs2
  have ea : Exec O 2 3 (block [.nadd 14 7 23, .nadd 14 14 17, .nload 15 14, .nadd 20 9 17, .rload 4 20])
      s s2 5 := exec_block O 2 3 _ (by simp [Plain]) s
  have hN2 : ∀ x, x ≠ 20 → s2.N x = s1.N x := fun x hx => by
    simp [hs2, eff, Function.update_apply, hx]
  have h20 : s2.N 20 = m + 8 + y := by
    simp [hs2, eff, a3 9 (by omega) (by omega), a3 17 (by omega) (by omega), hL.rb, h17]
  have hR4 : s2.R 4 = w ⟨y, hy⟩ := by
    simp only [hs2, eff, Function.update_self]
    rw [a3 9 (by omega) (by omega), a3 17 (by omega) (by omega), hL.rb, h17, a4, hL.wt y hy]
  have hRo : ∀ z, z ≠ 4 → s2.R z = s.R z := fun z hz => by
    simp [hs2, eff, Function.update_apply, hz, a4]
  have hfr2 : ∀ x, x ≠ 14 → x ≠ 15 → x ≠ 20 → s2.N x = s.N x := fun x p q r => by
    rw [hN2 x r, a3 x p q]
  have hL2 : Lay w s2 := lay_keep w hL (fun x a b => hfr2 x (by omega) (by omega) (by omega))
    (fun z hz => hRo z (by omega))
  have h15 : s2.N 15 = s.N (RMa m e.val y) := by rw [hN2 15 (by omega), a2]
  have hz2 : s2.N 2 < s2.N 3 := by rw [hL2.z0, hL2.z1]; omega
  have hR3' : s2.R 3 = w e := by rw [hRo 3 (by omega), hR3]
  -- the final counter increment
  have fin : ∀ s3 : Mem, Lay w s3 → s3.R 3 = w e → (∀ x, x ≠ 21 → s3.N x = s2.N x) →
      (s3.N 21 = 0 ∨ s3.N 21 = 1) → (0 < s3.N 21 ↔ Cond w Rr e (y + 1)) →
      ∃ s' t, Exec O 2 3 (na 17 17 3) s3 s' t ∧ Lay w s' ∧ s'.N 17 = y + 1 ∧ s'.R 3 = w e ∧
        (s'.N 21 = 0 ∨ s'.N 21 = 1) ∧ (0 < s'.N 21 ↔ Cond w Rr e (y + 1)) ∧
        (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 17 → x ≠ 20 → x ≠ 21 → s'.N x = s.N x) ∧ t ≤ 1 := by
    intro s3 hL3 hR33 h3 h21' hc'
    have hN : ∀ x, x ≠ 17 → (eff O (.nadd 17 17 3) s3).N x = s3.N x := fun x hx => by
      simp [eff, Function.update_apply, hx]
    refine ⟨_, _, Exec.ins _ s3 trivial, lay_keep w hL3 (fun x a b => hN x (by omega))
        (fun z _ => by simp [eff]), ?_, by simp [eff, hR33], by rw [hN 21 (by omega)]; exact h21',
      by rw [hN 21 (by omega)]; exact hc', fun x a b c d f => by
        rw [hN x c, h3 x f, hfr2 x a b d], le_refl _⟩
    simp [eff, h3 17 (by omega), hfr2 17 (by omega) (by omega) (by omega), h17, hL3.z1]
  have hRy : Rr e ⟨y, hy⟩ ↔ 0 < s.N (RMa m e.val y) := hRr e ⟨y, hy⟩
  have h21s2 : s2.N 21 = s.N 21 := hfr2 21 (by omega) (by omega) (by omega)
  -- the "no change" outcome
  have keep : ¬ (Rr e ⟨y, hy⟩ ∧ (w e < w ⟨y, hy⟩ ∨ (w e = w ⟨y, hy⟩ ∧ y < e.val))) →
      (0 < s2.N 21 ↔ Cond w Rr e (y + 1)) := by
    intro hn; rw [cond_succ w Rr e y hy, h21s2, hc]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => absurd h' hn)⟩
  have setv : (0 < (eff O (.nconst 21 1) s2).N 21 ↔ Cond w Rr e (y + 1)) →
      ∃ s' t, Exec O 2 3 (nc 21 1) s2 s' t ∧ Lay w s' ∧ s'.R 3 = w e ∧
        (∀ x, x ≠ 21 → s'.N x = s2.N x) ∧ (s'.N 21 = 0 ∨ s'.N 21 = 1) ∧
        (0 < s'.N 21 ↔ Cond w Rr e (y + 1)) ∧ t = 1 := fun h =>
    ⟨_, _, Exec.ins _ s2 trivial, lay_keep w hL2 (fun x a b => by simp [eff, Function.update_apply]; omega)
      (fun z _ => by simp [eff]), by simp [eff, hR3'], fun x hx => by simp [eff, Function.update_apply, hx],
      by simp [eff], h, rfl⟩
  have hsetC : Rr e ⟨y, hy⟩ ∧ (w e < w ⟨y, hy⟩ ∨ (w e = w ⟨y, hy⟩ ∧ y < e.val)) →
      (0 < (eff O (.nconst 21 1) s2).N 21 ↔ Cond w Rr e (y + 1)) := fun h => by
    rw [cond_succ w Rr e y hy]; simp [eff]; exact Or.inr h
  by_cases cA : 0 < s.N (RMa m e.val y)
  swap
  · obtain ⟨s', t', e', hL', h17', hR3'', h21', hc', hfr', ht'⟩ := fin s2 hL2 hR3' (fun _ _ => rfl)
      (by rw [h21s2]; exact h21) (keep (fun h => cA (hRy.1 h.1)))
    exact ⟨s', _, exec_seqs3 ea (Exec.iteN_f _ _ _ _ _ _ _ (by rw [hL2.z0, h15]; exact cA)
      (Exec.skip s2) hz2) e', hL', h17', hR3'', h21', hc', hfr', by omega⟩
  have hR := hRy.2 cA
  have ct : s2.N 2 < s2.N 15 := by rw [hL2.z0, h15]; exact cA
  by_cases cB : w e < w ⟨y, hy⟩
  · obtain ⟨s3, t3, e3, hL3, hR33, h3, h213, hc3, rfl⟩ := setv (hsetC ⟨hR, Or.inl cB⟩)
    obtain ⟨s', t', e', hL', h17', hR3'', h21', hc', hfr', ht'⟩ := fin s3 hL3 hR33 h3 h213 hc3
    exact ⟨s', _, exec_seqs3 ea (Exec.iteN_t _ _ _ _ _ _ _ ct
      (Exec.iteR_t _ _ _ _ _ _ _ (by rw [hR3', hR4]; exact cB) e3)) e', hL', h17', hR3'', h21', hc',
      hfr', by omega⟩
  have cB' : ¬ s2.R 3 < s2.R 4 := by rw [hR3', hR4]; exact cB
  by_cases cC : w ⟨y, hy⟩ < w e
  · have hn : ¬ (Rr e ⟨y, hy⟩ ∧ (w e < w ⟨y, hy⟩ ∨ (w e = w ⟨y, hy⟩ ∧ y < e.val))) := by
      rintro ⟨_, h | ⟨h, _⟩⟩
      · exact cB h
      · rw [h] at cC; exact lt_irrefl _ cC
    obtain ⟨s', t', e', hL', h17', hR3'', h21', hc', hfr', ht'⟩ := fin s2 hL2 hR3' (fun _ _ => rfl)
      (by rw [h21s2]; exact h21) (keep hn)
    exact ⟨s', _, exec_seqs3 ea (Exec.iteN_t _ _ _ _ _ _ _ ct
      (Exec.iteR_f _ _ _ _ _ _ _ cB' (Exec.iteR_t _ _ _ _ _ _ _ (by rw [hR3', hR4]; exact cC)
        (Exec.skip s2)) hz2)) e', hL', h17', hR3'', h21', hc', hfr', by omega⟩
  have cC' : ¬ s2.R 4 < s2.R 3 := by rw [hR3', hR4]; exact cC
  have heq : w e = w ⟨y, hy⟩ := le_antisymm (not_lt.1 cC) (not_lt.1 cB)
  have h16' : s2.N 16 = e.val := by rw [hfr2 16 (by omega) (by omega) (by omega), h16]
  have h17'' : s2.N 17 = y := by rw [hfr2 17 (by omega) (by omega) (by omega), h17]
  by_cases cD : y < e.val
  · obtain ⟨s3, t3, e3, hL3, hR33, h3, h213, hc3, rfl⟩ := setv (hsetC ⟨hR, Or.inr ⟨heq, cD⟩⟩)
    obtain ⟨s', t', e', hL', h17', hR3'', h21', hc', hfr', ht'⟩ := fin s3 hL3 hR33 h3 h213 hc3
    exact ⟨s', _, exec_seqs3 ea (Exec.iteN_t _ _ _ _ _ _ _ ct
      (Exec.iteR_f _ _ _ _ _ _ _ cB' (Exec.iteR_f _ _ _ _ _ _ _ cC'
        (Exec.iteN_t _ _ _ _ _ _ _ (by rw [h16', h17'']; exact cD) e3)
        (by rw [hL3.z0, hL3.z1]; omega)) (by rw [hL3.z0, hL3.z1]; omega))) e', hL', h17', hR3'',
      h21', hc', hfr', by omega⟩
  · have hn : ¬ (Rr e ⟨y, hy⟩ ∧ (w e < w ⟨y, hy⟩ ∨ (w e = w ⟨y, hy⟩ ∧ y < e.val))) := by
      rintro ⟨_, h | ⟨_, h⟩⟩
      · exact cB h
      · exact cD h
    obtain ⟨s', t', e', hL', h17', hR3'', h21', hc', hfr', ht'⟩ := fin s2 hL2 hR3' (fun _ _ => rfl)
      (by rw [h21s2]; exact h21) (keep hn)
    exact ⟨s', _, exec_seqs3 ea (Exec.iteN_t _ _ _ _ _ _ _ ct
      (Exec.iteR_f _ _ _ _ _ _ _ cB' (Exec.iteR_f _ _ _ _ _ _ _ cC'
        (Exec.iteN_f _ _ _ _ _ _ _ (by rw [h16', h17'']; exact cD) (Exec.skip s2) hz2) hz2) hz2))
      e', hL', h17', hR3'', h21', hc', hfr', by omega⟩


lemma cond_top (Rr : Fin m → Fin m → Prop) (e : Fin m) : Cond w Rr e m ↔ ¬ IC54.Top Rr w e := by
  unfold Cond IC54.Top
  constructor
  · rintro (h | ⟨y, _, h1, h2⟩) ⟨h3, h4⟩
    · exact h h3
    · exact h4 y h1 h2
  · intro h
    by_cases hp : 0 < w e
    · right
      by_contra hn
      apply h
      refine ⟨hp, fun y hy hb => hn ⟨y, y.2, hy, hb⟩⟩
    · exact Or.inl hp

abbrev OBa (m e : ℕ) : ℕ := 40 + m + m + m * m + e

lemma fin_blk0 (O : Oracle) (s : Mem) (A : ℕ) (hA : s.N 8 + s.N 16 = A) (h14 : A ≠ 14)
    (h16 : A ≠ 16) (h23 : A ≠ 23) (h3 : A ≠ 3) (h4 : A ≠ 4) (h21 : A ≠ 21) :
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N A = s.N 21 ∧
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N 16 = s.N 16 + s.N 3 ∧
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N 23 = s.N 23 + s.N 4 ∧
    (∀ x, x ≠ 14 → x ≠ 16 → x ≠ 23 → x ≠ A →
      (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N x = s.N x) ∧
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).R = s.R := by
  subst hA
  refine ⟨?_, ?_, ?_, fun x a b c d => ?_, by simp [runB, eff]⟩
  · simp [runB, eff, Function.update_apply, h16, h23, Ne.symm h16, Ne.symm h23]
  · simp [runB, eff, Function.update_apply, Ne.symm h16, Ne.symm h3, h16]
  · simp [runB, eff, Function.update_apply, Ne.symm h23, Ne.symm h4, Ne.symm h16, Ne.symm h14]
  · simp [runB, eff, Function.update_apply, a, b, c, d]

lemma fin_blk (O : Oracle) (s : Mem) (k : ℕ) (h8 : s.N 8 = 40 + m + m + m * m) (h16 : s.N 16 = k)
    (h3 : s.N 3 = 1) (h4 : s.N 4 = m) (h23 : s.N 23 = k * m) :
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N (OBa m k) = s.N 21 ∧
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N 16 = k + 1 ∧
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N 23 = (k + 1) * m ∧
    (∀ x, x ≠ 14 → x ≠ 16 → x ≠ 23 → x ≠ OBa m k →
      (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).N x = s.N x) ∧
    (runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] s).R = s.R := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := fin_blk0 O s (OBa m k) (by rw [h8, h16])
    (by unfold OBa; omega) (by unfold OBa; omega) (by unfold OBa; omega) (by unfold OBa; omega)
    (by unfold OBa; omega) (by unfold OBa; omega)
  exact ⟨a1, by rw [a2, h16, h3], by rw [a3, h23, h4]; ring, a4, a5⟩

theorem selP_spec (O : Oracle) (s : Mem) (hL : Lay w s) (Rr : Fin m → Fin m → Prop)
    (hRr : ∀ a b : Fin m, Rr a b ↔ 0 < s.N (RMa m a.val b.val)) :
    ∃ s' t, Exec O 2 3 selP s s' t ∧ Lay w s' ∧
      (∀ e : Fin m, s'.N (OBa m e.val) ≤ 1 ∧ (0 < s'.N (OBa m e.val) ↔ ¬ IC54.Top Rr w e)) ∧
      t ≤ m * (m * 16 + 15) + 4 := by
  have ea := exec_block O 2 3 [.nconst 16 0, .nconst 23 0] (by simp [Plain]) s
  set sa := runB O [.nconst 16 0, .nconst 23 0] s with hsa
  have hNa : ∀ x, x ≠ 16 → x ≠ 23 → sa.N x = s.N x := by
    intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun k s' => Lay w s' ∧ s'.N 16 = k ∧ s'.N 23 = k * m ∧
    (∀ a b : Fin m, Rr a b ↔ 0 < s'.N (RMa m a.val b.val)) ∧
    (∀ e : Fin m, e.val < k → s'.N (OBa m e.val) ≤ 1 ∧ (0 < s'.N (OBa m e.val) ↔ ¬ IC54.Top Rr w e))
  have hI0 : Inv 0 sa := ⟨lay_keep w hL (fun x a b => hNa x (by omega) (by omega))
      (fun y _ => by simp [hsa, runB, eff]), by simp [hsa, runB, eff], by simp [hsa, runB, eff],
    fun a b => by rw [hRr, hNa _ (by unfold RMa; omega) (by unfold RMa; omega)],
    fun e he => absurd he (by omega)⟩
  obtain ⟨s1, t1, e1, ⟨hL1, _, _, _, hOB1⟩, ht1⟩ :=
    for_rule O 2 3 16 4 (seqs [
      block [.nconst 21 0, .nadd 20 9 16, .rload 3 20],
      iteR 0 3 skip (nc 21 1),
      nc 17 0,
      whileN 17 4 selInner,
      block [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4]]) 0 m (m * 16 + 13) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun k s' hk ⟨hLk, h16k, h23k, hRrk, hOBk⟩ => by
      set e : Fin m := ⟨k, hk⟩ with he
      have eb := exec_block O 2 3 [.nconst 21 0, .nadd 20 9 16, .rload 3 20] (by simp [Plain]) s'
      set sb := runB O [.nconst 21 0, .nadd 20 9 16, .rload 3 20] s' with hsb
      have hNb : ∀ x, x ≠ 20 → x ≠ 21 → sb.N x = s'.N x := by
        intro x a b; simp [hsb, runB, eff, Function.update_apply, a, b]
      have hRb : ∀ z, z ≠ 3 → sb.R z = s'.R z := by
        intro z hz; simp [hsb, runB, eff, Function.update_apply, hz]
      have hR3b : sb.R 3 = w e := by
        simp [hsb, runB, eff, Function.update_apply, hLk.rb, h16k]; exact hLk.wt k hk
      have h21b : sb.N 21 = 0 := by simp [hsb, runB, eff]
      have hLb : Lay w sb := lay_keep w hLk (fun x a b => hNb x (by omega) (by omega))
        (fun z hz => hRb z (by omega))
      have hzb : sb.N 2 < sb.N 3 := by rw [hLb.z0, hLb.z1]; omega
      have step2 : ∃ sc tc, Exec O 2 3 (iteR 0 3 skip (nc 21 1)) sb sc tc ∧ Lay w sc ∧
          sc.R 3 = w e ∧ (∀ x, x ≠ 21 → sc.N x = sb.N x) ∧ (sc.N 21 = 0 ∨ sc.N 21 = 1) ∧
          (0 < sc.N 21 ↔ Cond w Rr e 0) ∧ tc ≤ 3 := by
        by_cases hp : 0 < w e
        · refine ⟨sb, _, Exec.iteR_t _ _ _ _ _ _ _ (by rw [hLb.r0, hR3b]; exact hp) (Exec.skip sb),
            hLb, hR3b, fun _ _ => rfl, Or.inl h21b, ?_, by omega⟩
          rw [h21b]; simp only [lt_irrefl, false_iff, Cond, not_or, not_not, not_exists]
          exact ⟨hp, fun y h => absurd h.1 (by omega)⟩
        · have hN : ∀ x, x ≠ 21 → (eff O (.nconst 21 1) sb).N x = sb.N x := fun x hx => by
            simp [eff, Function.update_apply, hx]
          have hL' : Lay w (eff O (.nconst 21 1) sb) := lay_keep w hLb (fun x a b => hN x (by omega))
            (fun z _ => by simp [eff])
          refine ⟨_, _, Exec.iteR_f _ _ _ _ _ _ _ (by rw [hLb.r0, hR3b]; exact hp)
            (Exec.ins _ sb trivial) (by rw [hL'.z0, hL'.z1]; omega), hL', by simp [eff, hR3b], hN,
            Or.inr (by simp [eff]), ?_, by omega⟩
          simp only [eff, Function.update_self]
          exact ⟨fun _ => Or.inl hp, fun _ => by omega⟩
      obtain ⟨sc, tc, ec, hLc, hR3c, hNc, h21c, hcc, htc⟩ := step2
      have ed := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 17 0) sc trivial
      set sd := eff O (.nconst 17 0) sc with hsd
      have hNd : ∀ x, x ≠ 17 → sd.N x = sc.N x := fun x hx => by
        simp [hsd, eff, Function.update_apply, hx]
      have hLd : Lay w sd := lay_keep w hLc (fun x a b => hNd x (by omega)) (fun z _ => by simp [hsd, eff])
      have hdb : ∀ x, x ≠ 17 → x ≠ 20 → x ≠ 21 → sd.N x = s'.N x := fun x a b c => by
        rw [hNd x a, hNc x c, hNb x b c]
      let J : ℕ → Mem → Prop := fun y u => Lay w u ∧ u.N 16 = k ∧ u.N 23 = k * m ∧ u.N 17 = y ∧
        u.R 3 = w e ∧ (u.N 21 = 0 ∨ u.N 21 = 1) ∧ (0 < u.N 21 ↔ Cond w Rr e y) ∧
        (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 17 → x ≠ 20 → x ≠ 21 → u.N x = s'.N x)
      have hJ0 : J 0 sd := ⟨hLd, by rw [hdb 16 (by omega) (by omega) (by omega), h16k],
        by rw [hdb 23 (by omega) (by omega) (by omega), h23k], by simp [hsd, eff],
        by simp [hsd, eff, hR3c], by rw [hNd 21 (by omega)]; exact h21c,
        by rw [hNd 21 (by omega)]; exact hcc, fun x _ _ a b c => hdb x a b c⟩
      obtain ⟨sf, tf, ef, ⟨hLf, h16f, h23f, _, _, h21f, hcf, hfrf⟩, htf⟩ :=
        for_rule O 2 3 17 4 selInner 0 m 14 J
        (fun y u h => by rw [h.1.z0, h.1.z1]; omega) (fun y u h => by rw [h.2.2.2.1]; simp)
        (fun y u h => by rw [h.1.hm]; simp)
        (fun y u hy ⟨hLu, h16u, h23u, h17u, hR3u, h21u, hcu, hfru⟩ => by
          have hRru : ∀ a b : Fin m, Rr a b ↔ 0 < u.N (RMa m a.val b.val) := fun a b => by
            have := rma_lo (m := m) a.val b.val
            rw [hRrk, hfru _ (by omega) (by omega) (by omega) (by omega) (by omega)]
          obtain ⟨u', tu, eu, hLu', h17u', hR3u', h21u', hcu', hfru', htu⟩ :=
            selInner_spec w O Rr u hLu hRru e y hy h16u h17u h23u hR3u h21u hcu
          exact ⟨u', tu, eu, ⟨hLu', by rw [hfru' 16 (by omega) (by omega) (by omega) (by omega)
            (by omega), h16u], by rw [hfru' 23 (by omega) (by omega) (by omega) (by omega)
            (by omega), h23u], h17u', hR3u', h21u', hcu', fun x a b c d f => by
              rw [hfru' x a b c d f, hfru x a b c d f]⟩, htu⟩) 0 sd (by omega) hJ0
      obtain ⟨g1, g2, g3, g4, g5⟩ := fin_blk O sf k hLf.ob h16f hLf.z1 hLf.hm h23f
      have eg := exec_block O 2 3 [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4]
        (by simp [Plain]) sf
      set sg := runB O [.nadd 14 8 16, .nstore 14 21, .nadd 16 16 3, .nadd 23 23 4] sf with hsg
      have hLg : Lay w sg := lay_keep w hLf (fun x a b => g4 x (by omega) (by omega) (by omega)
        (by unfold OBa; omega)) (fun z _ => by rw [g5])
      refine ⟨sg, _, exec_seqs5 eb ec ed ef eg, ⟨hLg, g2, g3, fun a b => ?_, fun e' he' => ?_⟩, ?_⟩
      · have := rma_lo (m := m) a.val b.val
        have := rma_hi a.2 b.2
        rw [hRrk, g4 _ (by omega) (by omega) (by omega) (by unfold OBa; omega),
          hfrf _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      · by_cases hek : e'.val = k
        · have : e' = e := Fin.ext hek
          subst this
          rw [hek, g1]
          refine ⟨by rcases h21f with h | h <;> omega, ?_⟩
          rw [hcf, cond_top]
        · have hek' : e'.val < k := by omega
          rw [g4 _ (by unfold OBa; omega) (by unfold OBa; omega) (by unfold OBa; omega)
              (by unfold OBa; omega),
            hfrf _ (by unfold OBa; omega) (by unfold OBa; omega) (by unfold OBa; omega)
              (by unfold OBa; omega) (by unfold OBa; omega)]
          exact hOBk e' hek'
      · simp at htf ⊢; omega) 0 sa (by omega) hI0
  exact ⟨s1, _, exec_seqs2 ea e1, hL1, fun e => hOB1 e e.2, by simp at ht1 ⊢; nlinarith⟩

end IC54P

end

-- ===== Solutions/IC54V7.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P

lemma rev1 (O : Oracle) (B c : ℕ) (hc : 2 ≤ c) (hB : c < B) (s : Mem) (h1 : s.N 1 = B + 1) :
    (runB O [.nconst c (c - 1), .nadd c c 1, .nload c c] s).N c = s.N (B + c) ∧
    ∀ x, x ≠ c → (runB O [.nconst c (c - 1), .nadd c c 1, .nload c c] s).N x = s.N x := by
  have c1 : (1 : ℕ) ≠ c := by omega
  have e1 : c - 1 + (B + 1) = B + c := by omega
  have e2 : B + c ≠ c := by omega
  constructor
  have e3 : B ≠ 0 := by omega
  · simp [runB, eff, Function.update_apply, c1, h1, e1, e3]
  · intro x hx; simp [runB, eff, Function.update_apply, hx]

lemma rev_spec (O : Oracle) (B : ℕ) (hB : 29 ≤ B) : ∀ n ≤ 27, ∀ s : Mem, s.N 1 = B + 1 →
    (∀ c, 2 ≤ c → c < 2 + n → (runB O ((List.range' 2 n).reverse.flatMap
      (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s).N c = s.N (B + c)) ∧
    (∀ x, (x < 2 ∨ 2 + n ≤ x) → (runB O ((List.range' 2 n).reverse.flatMap
      (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s).N x = s.N x) := by
  intro n
  induction n with
  | zero => intro _ s _; exact ⟨fun c a b => by omega, fun x _ => by simp [runB]⟩
  | succ n ih =>
    intro hn s h1
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, runB_append]
    obtain ⟨a1, a2⟩ := rev1 O B (2 + 1 * n) (by omega) (by omega) s h1
    set s1 := runB O [.nconst (2 + 1 * n) (2 + 1 * n - 1), .nadd (2 + 1 * n) (2 + 1 * n) 1,
      .nload (2 + 1 * n) (2 + 1 * n)] s with hs1
    obtain ⟨b1, b2⟩ := ih (by omega) s1 (by rw [a2 1 (by omega), h1])
    refine ⟨fun c hc hc' => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_or_ge c (2 + n) with h | h
      · rw [b1 c hc h, a2 _ (by omega)]
      · have : c = 2 + 1 * n := by omega
        rw [b2 c (Or.inr (by omega)), this, a1]
    · rw [b2 x (by omega), a2 x (by omega)]

lemma epiLoop_g (O : Oracle) (m C : ℕ) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (h8 : s.N 8 = C) (hCB : C ≥ 29 + m) (h13 : s.N 13 = 29) :
    ∃ s' t, Exec O 2 3 (whileN 13 4 (block [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]))
      s s' t ∧ (∀ e, 29 ≤ e → e < m → s'.N e = s.N (C + e)) ∧
      (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ m ≤ x) → s'.N x = s.N x) ∧ t ≤ m * 6 + 2 := by
  have hz : s.N 2 < s.N 3 := by rw [h2, h3]; omega
  by_cases hm : m ≤ 29
  · exact ⟨s, 2, Exec.wh_x _ _ _ _ (by rw [h13, h4]; omega) hz, fun e a b => by omega,
      fun _ _ _ _ _ => rfl, by omega⟩
  let Inv : ℕ → Mem → Prop := fun k s' => s'.N 13 = 29 + k ∧
    (∀ e, 29 ≤ e → e < 29 + k → s'.N e = s.N (C + e)) ∧
    (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ 29 + k ≤ x) → s'.N x = s.N x)
  have hI0 : Inv 0 s := ⟨h13, fun e a b => by omega, fun _ _ _ _ _ => rfl⟩
  obtain ⟨s', t, ex, ⟨_, hv, hfr⟩, ht⟩ := for_rule O 2 3 13 4 _ 29 (m - 29) 4 Inv
    (fun k s' h => by
      rw [h.2.2 2 (by omega) (by omega) (by omega) (Or.inl (by omega)),
        h.2.2 3 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact hz)
    (fun k s' h => h.1)
    (fun k s' h => by rw [h.2.2 4 (by omega) (by omega) (by omega) (Or.inl (by omega)), h4]; omega)
    (fun k s' hk ⟨a, b, c⟩ => by
      have ex := exec_block O 2 3 [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]
        (by simp [Plain]) s'
      have g8 : s'.N 8 = C := by rw [c 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), h8]
      have g3 : s'.N 3 = 1 := by rw [c 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), h3]
      have gv : s'.N (C + (29 + k)) = s.N (C + (29 + k)) :=
        c _ (by omega) (by omega) (by omega) (Or.inr (by omega))
      have q1 : 29 + k ≠ 13 := by omega
      have q2 : 29 + k ≠ 17 := by omega
      have q3 : 29 + k ≠ 20 := by omega
      have q4 : (3 : ℕ) ≠ 29 + k := by omega
      have q5 : C + (29 + k) ≠ 17 := by omega
      have q6 : (13 : ℕ) ≠ 29 + k := by omega
      have hN : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 29 + k →
          (runB O [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3] s').N x = s'.N x := by
        intro x d1 d2 d3 d4; simp [runB, eff, Function.update_apply, d1, d2, d3, a, d4]
      refine ⟨_, _, ex, ⟨?_, fun e d1 d2 => ?_, fun x d1 d2 d3 d4 => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, a, q4, q6, g3]; omega
      · rcases Nat.lt_or_ge e (29 + k) with h | h
        · rw [hN e (by omega) (by omega) (by omega) (by omega), b e d1 h]
        · have : e = 29 + k := by omega
          subst this
          simp [runB, eff, Function.update_apply, a, q1, q2, q3, q5, g8]
          rw [← gv]
      · rw [hN x d1 d2 d3 (by omega), c x d1 d2 d3 (by omega)]) 0 s (by omega) hI0
  refine ⟨s', t, ex, fun e d1 d2 => hv e d1 (by omega), fun x d1 d2 d3 d4 => hfr x d1 d2 d3 (by omega), ?_⟩
  have : (m - 29 - 0) * (4 + 2) + 2 ≤ m * 6 + 2 := by omega
  omega


theorem epi_g (O : Oracle) (m C : ℕ) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (h8 : s.N 8 = C) (hCB : C ≥ 29 + m) :
    ∃ s' t, Exec O 2 3 epi s s' t ∧ (∀ e < m, s'.N e = s.N (C + e)) ∧ t ≤ m * 6 + 92 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 13 29) s trivial
  set s0 := eff O (.nconst 13 29) s with hs0
  have hN0 : ∀ x, x ≠ 13 → s0.N x = s.N x := fun x hx => by simp [hs0, eff, Function.update_apply, hx]
  obtain ⟨s1, t1, e1, hv1, hfr1, ht1⟩ := epiLoop_g O m C s0 (by rw [hN0 2 (by omega), h2])
    (by rw [hN0 3 (by omega), h3]) (by rw [hN0 4 (by omega), h4]) (by rw [hN0 8 (by omega), h8]) hCB
    (by simp [hs0, eff])
  have g : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ m ≤ x) → s1.N x = s.N x := fun x a b c d => by
    rw [hfr1 x a b c d, hN0 x a]
  have g8 : s1.N 8 = C := by rw [g 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), h8]
  have g3 : s1.N 3 = 1 := by rw [g 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), h3]
  have e2 := exec_block O 2 3 [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3]
    (by simp [Plain]) s1
  set s2 := runB O [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3] s1 with hs2
  have q1 : C + 1 + (C + 1) ≠ 1 := by omega
  have q2 : C + 1 + (C + 1) ≠ 17 := by omega
  have q3 : C + 1 + (C + 1) ≠ 18 := by omega
  have q4 : C + 1 + (C + 1) ≠ 20 := by omega
  have q5 : C ≠ 17 := by omega
  have q6 : (8 : ℕ) ≠ C + 1 + (C + 1) := by omega
  have q7 : (3 : ℕ) ≠ C + 1 + (C + 1) := by omega
  have a1 : s2.N 1 = C + 1 := by simp [hs2, runB, eff, Function.update_apply, q1.symm, q6, q7, g8, g3]
  have q8 : C ≠ 18 := by omega
  have a2 : s2.N (C + 1 + (C + 1)) = s1.N C := by
    simp [hs2, runB, eff, Function.update_apply, q1, q2, q3, q4, q5, q8, g8, g3]
  have a3 : ∀ x, x ≠ 1 → x ≠ 17 → x ≠ 18 → x ≠ 20 → x ≠ C + 1 + (C + 1) → s2.N x = s1.N x := by
    intro x d1 d2 d3 d4 d5
    simp [hs2, runB, eff, Function.update_apply, d1, d2, d3, d4, g8, g3]; intro h; exact absurd h d5
  have e3 := exec_block O 2 3 ((List.range' 2 27).reverse.flatMap
    (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c]))
    (by simp [Plain]; intro x c _ _ h; rcases h with rfl | rfl | rfl <;> trivial) s2
  obtain ⟨b1, b2⟩ := rev_spec O C (by omega) 27 (le_refl _) s2 a1
  set s3 := runB O ((List.range' 2 27).reverse.flatMap
    (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s2 with hs3
  have e4 := exec_block O 2 3 [.nadd 0 1 1, .nload 0 0, .nload 1 1] (by simp [Plain]) s3
  set s4 := runB O [.nadd 0 1 1, .nload 0 0, .nload 1 1] s3 with hs4
  have c1 : s3.N 1 = C + 1 := by rw [b2 1 (Or.inl (by omega)), a1]
  have r1 : C + 1 ≠ 0 := by omega
  have r2 : C + 1 + (C + 1) ≠ 0 := by omega
  have f0 : s4.N 0 = s3.N (C + 1 + (C + 1)) := by simp [hs4, runB, eff, Function.update_apply, c1]
  have f1 : s4.N 1 = s3.N (C + 1) := by simp [hs4, runB, eff, Function.update_apply, c1, r1]
  have f2 : ∀ x, 2 ≤ x → s4.N x = s3.N x := by
    intro x hx; simp [hs4, runB, eff, Function.update_apply, show x ≠ 0 by omega, show x ≠ 1 by omega]
  have hlen : ((List.range' 2 27).reverse.flatMap
      (fun c => [Instr.nconst c (c - 1), .nadd c c 1, .nload c c])).length = 81 := by rfl
  refine ⟨s4, _, exec_seqs5 e0 e1 e2 e3 e4, fun e he => ?_, ?_⟩
  · rcases Nat.lt_or_ge e 2 with h | h
    · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · rw [f0, b2 _ (Or.inr (by omega)), a2, g C (by omega) (by omega) (by omega) (Or.inr (by omega))]
        simp
      · rw [f1, b2 _ (Or.inr (by omega)), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          g _ (by omega) (by omega) (by omega) (Or.inr (by omega))]
    · rcases Nat.lt_or_ge e 29 with h' | h'
      · rw [f2 e h, b1 e h (by omega), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          g _ (by omega) (by omega) (by omega) (Or.inr (by omega))]
      · rw [f2 e h, b2 e (Or.inr (by omega)), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hv1 e h' he, hN0 _ (by omega)]
  · rw [hlen]; simp; omega

end IC54P

end

-- ===== Solutions/IC52V5.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: the transitive-closure phase of Corollary 5.4, for an arbitrary oracle and an
arbitrary base relation `G0` -/

namespace IC54P
open IdentifyControl ICRAM Code IC61P IC54

variable {m : ℕ} (w : Fin m → ℝ) (O : Oracle) (G0 : Fin m → Fin m → Prop)

def Sound2 (B : Set (Fin m)) (s : Mem) : Prop :=
  ∀ a b : Fin m, 0 < s.N (RMa m a.val b.val) → Relation.ReflTransGen (G0) a b


structure PI2 (B : Set (Fin m)) (s0 s : Mem) (p : ℕ) : Prop where
  lay : Lay w s
  le1 : ∀ a < m, ∀ b < m, s.N (RMa m a b) ≤ 1
  mono : ∀ a < m, ∀ b < m, 0 < s0.N (RMa m a b) → 0 < s.N (RMa m a b)
  sound : Sound2 G0 B s
  ch : s.N 19 = 0 ∨ s.N 19 = 1
  nochg : s.N 19 = 0 → ∀ a < m, ∀ b < m, s.N (RMa m a b) = s0.N (RMa m a b)
  trans : s.N 19 = 0 → ∀ a < m, ∀ b < m, ∀ c < m, (a * m + b) * m + c < p →
    0 < s.N (RMa m a c) → 0 < s.N (RMa m c b) → 0 < s.N (RMa m a b)
  chg : s.N 19 = 1 → ∃ a < m, ∃ b < m, s0.N (RMa m a b) = 0 ∧ 0 < s.N (RMa m a b)
  bset : Bset m s = B
  fr : ∀ x, FrC m x → s.N x = s0.N x


theorem tri_spec2 (B : Set (Fin m)) (s0 s : Mem) (i j k : ℕ) (hi : i < m) (hj : j < m) (hk : k < m)
    (h17 : s.N 17 = j) (h18 : s.N 18 = k) (h23 : s.N 23 = i * m) (h25 : s.N 25 = k * m)
    (hP : PI2 w G0 B s0 s ((i * m + j) * m + k)) :
    ∃ s' t, Exec O 2 3 tri s s' t ∧ PI2 w G0 B s0 s' ((i * m + j) * m + k + 1) ∧
      LocT (m := m) s s' ∧ t ≤ 20 := by
  have hL := hP.lay
  obtain ⟨b14, b15, b20, b21, bfr, bR⟩ := tri_blk O s hL.rm i j k h23 h25 h17 h18
  have ea := exec_block O 2 3 L9 (by simp [Plain]) s
  set sa := runB O L9 s with hsa
  have hLa : Lay w sa := lay_keep w hL (fun x a b => bfr x (by omega) (by omega) (by omega) (by omega))
    (fun y _ => by rw [bR])
  have hcell : ∀ a b, sa.N (RMa m a b) = s.N (RMa m a b) := fun a b => by
    have := rma_lo (m := m) a b
    exact bfr _ (by omega) (by omega) (by omega) (by omega)
  have hz : sa.N 2 < sa.N 3 := by rw [hLa.z0, hLa.z1]; omega
  have h19a : sa.N 19 = s.N 19 := bfr 19 (by omega) (by omega) (by omega) (by omega)
  have locA : LocT (m := m) s sa := fun x a b _ c d _ => bfr x a b c d
  have nost : (0 < s.N (RMa m i k) → 0 < s.N (RMa m k j) → 0 < s.N (RMa m i j)) →
      PI2 w G0 B s0 sa ((i * m + j) * m + k + 1) := by
    intro hn
    refine ⟨hLa, fun a ha b hb => by rw [hcell]; exact hP.le1 a ha b hb,
      fun a ha b hb h => by rw [hcell]; exact hP.mono a ha b hb h,
      fun a b h => hP.sound a b (by rw [← hcell]; exact h), by rw [h19a]; exact hP.ch,
      fun h a ha b hb => by rw [hcell]; exact hP.nochg (by rw [← h19a]; exact h) a ha b hb,
      fun h a ha b hb c hc hlt hac hcb => ?_,
      fun h => by
        obtain ⟨a, ha, b, hb, h1, h2⟩ := hP.chg (by rw [← h19a]; exact h)
        exact ⟨a, ha, b, hb, h1, by rw [hcell]; exact h2⟩,
      by rw [← hP.bset]; ext e; simp only [Bset, Set.mem_setOf_eq];
         rw [bfr _ (by omega) (by omega) (by omega) (by omega)],
      fun x hx => by
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := frc_of hx
        rw [bfr x q1 q2 q4 q5, hP.fr x hx]⟩
    rw [hcell] at hac hcb ⊢
    rcases (idx_lt hb hj hc hk).1 hlt with hlt | ⟨rfl, rfl, rfl⟩
    · exact hP.trans (by rw [← h19a]; exact h) a ha b hb c hc hlt hac hcb
    · exact hn hac hcb
  have cA' : ∀ q : Prop, (sa.N 2 < sa.N 15 ↔ 0 < s.N (RMa m i k)) := fun _ => by rw [hLa.z0, b15]
  by_cases cA : 0 < s.N (RMa m i k)
  swap
  · exact ⟨sa, _, exec_seqs2 ea (Exec.iteN_f _ _ _ _ _ _ _ (by rw [hLa.z0, b15]; exact cA)
      (Exec.skip sa) hz), nost (fun h => absurd h cA), locA, by simp⟩
  by_cases cB : 0 < s.N (RMa m k j)
  swap
  · exact ⟨sa, _, exec_seqs2 ea (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, b15]; exact cA)
      (Exec.iteN_f _ _ _ _ _ _ _ (by rw [hLa.z0, b20]; exact cB) (Exec.skip sa) hz)),
      nost (fun _ h => absurd h cB), locA, by simp⟩
  by_cases cC : 0 < s.N (RMa m i j)
  · exact ⟨sa, _, exec_seqs2 ea (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, b15]; exact cA)
      (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, b20]; exact cB)
        (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, b21]; exact cC) (Exec.skip sa)))),
      nost (fun _ _ => cC), locA, by simp⟩
  have ee := exec_block O 2 3 [.nstore 14 3, .nconst 19 1] (by simp [Plain]) sa
  set se := runB O [.nstore 14 3, .nconst 19 1] sa with hse
  have l3 := rma_lo (m := m) i j
  have hNe : ∀ x, x ≠ 19 → x ≠ RMa m i j → se.N x = sa.N x := by
    intro x a b; simp [hse, runB, eff, Function.update_apply, a, b14, b]
  have he19 : se.N 19 = 1 := by simp [hse, runB, eff]
  have heij : se.N (RMa m i j) = 1 := by
    simp [hse, runB, eff, Function.update_apply, b14, hLa.z1]
  have hLe : Lay w se := lay_keep w hLa (fun x a b => hNe x (by omega) (by omega))
    (fun y _ => by simp [hse, runB, eff])
  have hcellE : ∀ a < m, ∀ b < m, (a = i ∧ b = j → se.N (RMa m a b) = 1) ∧
      (¬ (a = i ∧ b = j) → se.N (RMa m a b) = s.N (RMa m a b)) := by
    intro a ha b hb
    refine ⟨fun ⟨p, q⟩ => by subst p q; exact heij, fun h => ?_⟩
    have := rma_lo (m := m) a b
    rw [hNe _ (by omega) (rma_ne hb hj h), hcell]
  refine ⟨se, _, exec_seqs2 ea (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, b15]; exact cA)
      (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, b20]; exact cB)
        (Exec.iteN_f _ _ _ _ _ _ _ (by rw [hLa.z0, b21]; exact cC) ee
          (by rw [hLe.z0, hLe.z1]; omega)))), ⟨hLe, ?_, ?_, ?_, Or.inr he19, ?_, ?_, ?_, ?_, ?_⟩,
      fun x a b c d f g => ?_, by simp⟩
  · intro a ha b hb
    by_cases h : a = i ∧ b = j
    · rw [(hcellE a ha b hb).1 h]
    · rw [(hcellE a ha b hb).2 h]; exact hP.le1 a ha b hb
  · intro a ha b hb h0
    by_cases h : a = i ∧ b = j
    · rw [(hcellE a ha b hb).1 h]; omega
    · rw [(hcellE a ha b hb).2 h]; exact hP.mono a ha b hb h0
  · intro a b h0
    by_cases h : a.val = i ∧ b.val = j
    · have ea' : a = ⟨i, hi⟩ := Fin.ext h.1
      have eb' : b = ⟨j, hj⟩ := Fin.ext h.2
      subst ea' eb'
      exact (hP.sound ⟨i, hi⟩ ⟨k, hk⟩ cA).trans (hP.sound ⟨k, hk⟩ ⟨j, hj⟩ cB)
    · rw [(hcellE a.val a.2 b.val b.2).2 h] at h0; exact hP.sound a b h0
  · intro h; rw [he19] at h; omega
  · intro h; rw [he19] at h; omega
  · intro _
    refine ⟨i, hi, j, hj, ?_, by rw [heij]; omega⟩
    by_contra hne
    exact cC (hP.mono i hi j hj (by omega))
  · rw [← hP.bset]; ext e; simp only [Bset, Set.mem_setOf_eq]
    rw [hNe _ (by omega) (by omega), bfr _ (by omega) (by omega) (by omega) (by omega)]
  · intro x hx
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := frc_of hx
    have u := rma_hi hi hj
    rw [hNe x q3 (by omega), bfr x q1 q2 q4 q5, hP.fr x hx]
  · have u := rma_hi hi hj
    rw [hNe x c (by omega), bfr x a b d f]



lemma pi_keep2 (B : Set (Fin m)) {s0 s s' : Mem} {p : ℕ} (hP : PI2 w G0 B s0 s p)
    (hN : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 23 → x ≠ 25 → s'.N x = s.N x) (hR : s'.R = s.R) :
    PI2 w G0 B s0 s' p := by
  have hc : ∀ a b, s'.N (RMa m a b) = s.N (RMa m a b) := fun a b => by
    have := rma_lo (m := m) a b; exact hN _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h19 : s'.N 19 = s.N 19 := hN 19 (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨lay_keep w hP.lay (fun x a b => hN x (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun y _ => by rw [hR]), fun a ha b hb => by rw [hc]; exact hP.le1 a ha b hb,
    fun a ha b hb h => by rw [hc]; exact hP.mono a ha b hb h,
    fun a b h => hP.sound a b (by rw [← hc]; exact h), by rw [h19]; exact hP.ch,
    fun h a ha b hb => by rw [hc]; exact hP.nochg (by rw [← h19]; exact h) a ha b hb,
    fun h a ha b hb c hc' hlt hac hcb => by
      rw [hc] at hac hcb ⊢; exact hP.trans (by rw [← h19]; exact h) a ha b hb c hc' hlt hac hcb,
    fun h => by
      obtain ⟨a, ha, b, hb, h1, h2⟩ := hP.chg (by rw [← h19]; exact h)
      exact ⟨a, ha, b, hb, h1, by rw [hc]; exact h2⟩,
    by rw [← hP.bset]; ext e; simp only [Bset, Set.mem_setOf_eq];
       rw [hN _ (by omega) (by omega) (by omega) (by omega) (by omega)],
    fun x hx => by
      rw [hN x hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.1,
        hP.fr x hx]⟩



theorem jBody_spec2 (B : Set (Fin m)) (s0 s : Mem) (i j : ℕ) (hi : i < m) (hj : j < m)
    (h16 : s.N 16 = i) (h17 : s.N 17 = j) (h23 : s.N 23 = i * m)
    (hP : PI2 w G0 B s0 s ((i * m + j) * m)) :
    ∃ s' t, Exec O 2 3 jBody s s' t ∧ PI2 w G0 B s0 s' ((i * m + (j + 1)) * m) ∧
      s'.N 16 = i ∧ s'.N 17 = j + 1 ∧ s'.N 23 = i * m ∧ t ≤ m * 24 + 5 := by
  have ea := exec_block O 2 3 [.nconst 18 0, .nconst 25 0] (by simp [Plain]) s
  set sa := runB O [.nconst 18 0, .nconst 25 0] s with hsa
  have hNa : ∀ x, x ≠ 18 → x ≠ 25 → sa.N x = s.N x := by
    intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun k s' => PI2 w G0 B s0 s' ((i * m + j) * m + k) ∧
    s'.N 16 = i ∧ s'.N 17 = j ∧ s'.N 23 = i * m ∧ s'.N 18 = k ∧ s'.N 25 = k * m
  have hI0 : Inv 0 sa := ⟨pi_keep2 w G0 B hP (fun x _ _ c _ d => hNa x c d) (by simp [hsa, runB, eff]),
    by rw [hNa 16 (by omega) (by omega), h16], by rw [hNa 17 (by omega) (by omega), h17],
    by rw [hNa 23 (by omega) (by omega), h23], by simp [hsa, runB, eff], by simp [hsa, runB, eff]⟩
  obtain ⟨s1, t1, e1, ⟨hP1, h161, h171, h231, _, _⟩, ht1⟩ :=
    for_rule O 2 3 18 4 kBody 0 m 22 Inv
    (fun k s' h => by rw [h.1.lay.z0, h.1.lay.z1]; omega) (fun k s' h => by rw [h.2.2.2.2.1]; simp)
    (fun k s' h => by rw [h.1.lay.hm]; simp)
    (fun k s' hk ⟨hPk, h16k, h17k, h23k, h18k, h25k⟩ => by
      obtain ⟨sb, tb, eb, hPb, locb, htb⟩ := tri_spec2 w O G0 B s0 s' i j k hi hj hk h17k h18k h23k h25k hPk
      have ec := exec_block O 2 3 [.nadd 18 18 3, .nadd 25 25 4] (by simp [Plain]) sb
      set sc := runB O [.nadd 18 18 3, .nadd 25 25 4] sb with hsc
      have hNc : ∀ x, x ≠ 18 → x ≠ 25 → sc.N x = sb.N x := by
        intro x a b; simp [hsc, runB, eff, Function.update_apply, a, b]
      have lb : ∀ x, x = 3 ∨ x = 4 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 23 ∨ x = 25 → sb.N x = s'.N x :=
        fun x hx => locb x (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      refine ⟨sc, _, exec_seqs2 eb ec, ⟨pi_keep2 w G0 B hPb (fun x _ _ c _ d => hNc x c d)
        (by simp [hsc, runB, eff]), ?_, ?_, ?_, ?_, ?_⟩, by simp; omega⟩
      · rw [hNc 16 (by omega) (by omega), lb 16 (by omega), h16k]
      · rw [hNc 17 (by omega) (by omega), lb 17 (by omega), h17k]
      · rw [hNc 23 (by omega) (by omega), lb 23 (by omega), h23k]
      · simp [hsc, runB, eff, Function.update_apply, lb 18 (by omega), lb 3 (by omega), h18k,
          hPk.lay.z1]
      · simp [hsc, runB, eff, Function.update_apply, lb 25 (by omega), lb 4 (by omega), h25k,
          hPk.lay.hm]; ring) 0 sa (by omega) hI0
  have eb := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 17 17 3) s1 trivial
  set sb := eff O (.nadd 17 17 3) s1 with hsb
  have hNb : ∀ x, x ≠ 17 → sb.N x = s1.N x := fun x hx => by
    simp [hsb, eff, Function.update_apply, hx]
  refine ⟨sb, _, exec_seqs3 ea e1 eb, ?_, by rw [hNb 16 (by omega), h161],
    by simp [hsb, eff, h171, hP1.lay.z1], by rw [hNb 23 (by omega), h231], ?_⟩
  · have e : (i * m + (j + 1)) * m = (i * m + j) * m + m := by ring
    rw [e]; exact pi_keep2 w G0 B hP1 (fun x _ b _ _ _ => hNb x b) (by simp [hsb, eff])
  · simp at ht1 ⊢; omega


theorem iBody_spec2 (B : Set (Fin m)) (s0 s : Mem) (i : ℕ) (hi : i < m)
    (h16 : s.N 16 = i) (h23 : s.N 23 = i * m) (hP : PI2 w G0 B s0 s ((i * m + 0) * m)) :
    ∃ s' t, Exec O 2 3 iBody s s' t ∧ PI2 w G0 B s0 s' (((i + 1) * m + 0) * m) ∧
      s'.N 16 = i + 1 ∧ s'.N 23 = (i + 1) * m ∧ t ≤ m * (m * 24 + 7) + 5 := by
  have ea := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 17 0) s trivial
  set sa := eff O (.nconst 17 0) s with hsa
  have hNa : ∀ x, x ≠ 17 → sa.N x = s.N x := fun x hx => by
    simp [hsa, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j s' => PI2 w G0 B s0 s' ((i * m + j) * m) ∧
    s'.N 16 = i ∧ s'.N 17 = j ∧ s'.N 23 = i * m
  have hI0 : Inv 0 sa := ⟨pi_keep2 w G0 B hP (fun x _ b _ _ _ => hNa x b) (by simp [hsa, eff]),
    by rw [hNa 16 (by omega), h16], by simp [hsa, eff], by rw [hNa 23 (by omega), h23]⟩
  obtain ⟨s1, t1, e1, ⟨hP1, h161, _, h231⟩, ht1⟩ :=
    for_rule O 2 3 17 4 jBody 0 m (m * 24 + 5) Inv
    (fun k s' h => by rw [h.1.lay.z0, h.1.lay.z1]; omega) (fun k s' h => by rw [h.2.2.1]; simp)
    (fun k s' h => by rw [h.1.lay.hm]; simp)
    (fun j s' hj ⟨hPj, h16j, h17j, h23j⟩ => by
      obtain ⟨sb, tb, eb, hPb, h16b, h17b, h23b, htb⟩ :=
        jBody_spec2 w O G0 B s0 s' i j hi hj h16j h17j h23j hPj
      exact ⟨sb, tb, eb, ⟨hPb, h16b, h17b, h23b⟩, htb⟩) 0 sa (by omega) hI0
  have eb := exec_block O 2 3 [.nadd 16 16 3, .nadd 23 23 4] (by simp [Plain]) s1
  set sb := runB O [.nadd 16 16 3, .nadd 23 23 4] s1 with hsb
  have hNb : ∀ x, x ≠ 16 → x ≠ 23 → sb.N x = s1.N x := by
    intro x a b; simp [hsb, runB, eff, Function.update_apply, a, b]
  refine ⟨sb, _, exec_seqs3 ea e1 eb, ?_, by simp [hsb, runB, eff, Function.update_apply, h161,
    hP1.lay.z1], by simp [hsb, runB, eff, Function.update_apply, h231, hP1.lay.hm]; ring, ?_⟩
  · have e : ((i + 1) * m + 0) * m = (i * m + m) * m := by ring
    rw [e]; exact pi_keep2 w G0 B hP1 (fun x a _ _ b _ => hNb x a b) (by simp [hsb, runB, eff])
  · simp at ht1 ⊢; nlinarith


theorem pass_spec2 (B : Set (Fin m)) (s : Mem) (hP : PI2 w G0 B s s 0) :
    ∃ s' t, Exec O 2 3 pass s s' t ∧ PI2 w G0 B s s' (m * m * m) ∧
      t ≤ m * (m * (m * 24 + 7) + 7) + 4 := by
  have ea := exec_block O 2 3 [.nconst 16 0, .nconst 23 0] (by simp [Plain]) s
  set sa := runB O [.nconst 16 0, .nconst 23 0] s with hsa
  have hNa : ∀ x, x ≠ 16 → x ≠ 23 → sa.N x = s.N x := by
    intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun i s' => PI2 w G0 B s s' ((i * m + 0) * m) ∧
    s'.N 16 = i ∧ s'.N 23 = i * m
  have hP0 : PI2 w G0 B s sa 0 := pi_keep2 w G0 B hP (fun x a _ _ b _ => hNa x a b)
      (by simp [hsa, runB, eff])
  have hI0 : Inv 0 sa := ⟨by simpa using hP0, by simp [hsa, runB, eff], by simp [hsa, runB, eff]⟩
  obtain ⟨s1, t1, e1, ⟨hP1, _, _⟩, ht1⟩ :=
    for_rule O 2 3 16 4 iBody 0 m (m * (m * 24 + 7) + 5) Inv
    (fun k s' h => by rw [h.1.lay.z0, h.1.lay.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.lay.hm]; simp)
    (fun i s' hi ⟨hPi, h16i, h23i⟩ => by
      obtain ⟨sb, tb, eb, hPb, h16b, h23b, htb⟩ := iBody_spec2 w O G0 B s s' i hi h16i h23i hPi
      exact ⟨sb, tb, eb, ⟨hPb, h16b, h23b⟩, htb⟩) 0 sa (by omega) hI0
  refine ⟨s1, _, exec_seqs2 ea e1, by simpa using hP1, ?_⟩
  simp at ht1 ⊢; nlinarith




def Base2 (B : Set (Fin m)) (s : Mem) : Prop :=
  ∀ a b : Fin m, a = b ∨ G0 a b → 0 < s.N (RMa m a.val b.val)


structure CI2 (B : Set (Fin m)) (sS s : Mem) : Prop where
  lay : Lay w s
  le1 : ∀ a < m, ∀ b < m, s.N (RMa m a b) ≤ 1
  sound : Sound2 G0 B s
  base : Base2 G0 B s
  bset : Bset m s = B
  ch : s.N 19 = 0 ∨ s.N 19 = 1
  tr : s.N 19 = 0 → TransC m s
  fr : ∀ x, FrC m x → s.N x = sS.N x


theorem closP_spec2 (B : Set (Fin m)) (s : Mem) (hL : Lay w s) (hle : ∀ a < m, ∀ b < m, s.N (RMa m a b) ≤ 1)
    (hS : Sound2 G0 B s) (hBa : Base2 G0 B s) (hB : Bset m s = B) :
    ∃ s' t, Exec O 2 3 closP s s' t ∧ Lay w s' ∧ Bset m s' = B ∧
      (∀ a < m, ∀ b < m, s'.N (RMa m a b) ≤ 1) ∧ Sound2 G0 B s' ∧ Base2 G0 B s' ∧ TransC m s' ∧
      (∀ x, FrC m x → s'.N x = s.N x) ∧
      t ≤ (2 * (m * m) + 1) * (m * (m * (m * 24 + 7) + 7) + 7) + 3 := by
  have ea := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 19 1) s trivial
  set sa := eff O (.nconst 19 1) s with hsa
  have hNa : ∀ x, x ≠ 19 → sa.N x = s.N x := fun x hx => by
    simp [hsa, eff, Function.update_apply, hx]
  have hca : ∀ a b, sa.N (RMa m a b) = s.N (RMa m a b) := fun a b => by
    have := rma_lo (m := m) a b; exact hNa _ (by omega)
  have hLa : Lay w sa := lay_keep w hL (fun x a b => hNa x (by omega)) (fun y _ => by simp [hsa, eff])
  have h19a : sa.N 19 = 1 := by simp [hsa, eff]
  have hCa : CI2 w G0 B s sa := ⟨hLa, fun a ha b hb => by rw [hca]; exact hle a ha b hb,
    fun a b h => hS a b (by rw [← hca]; exact h), fun a b h => by rw [hca]; exact hBa a b h,
    by rw [← hB]; ext e; simp only [Bset, Set.mem_setOf_eq]; rw [hNa _ (by omega)],
    Or.inr h19a, fun h => by omega, fun x hx => hNa x hx.2.2.2.2.2.1⟩
  obtain ⟨s1, t1, e1, hC1, hn1, ht1⟩ :=
    while_rule O 2 3 2 19 (seqs [nc 19 0, pass]) (m * (m * (m * 24 + 7) + 7) + 5) (CI2 w G0 B s)
    (fun s' => 2 * Zc m s' + s'.N 19)
    (fun s' h => by rw [h.lay.z0, h.lay.z1]; omega)
    (fun s' hC hlt => by
      have h19 : s'.N 19 = 1 := by rcases hC.ch with h | h <;> [rw [hC.lay.z0, h] at hlt; exact h]; omega
      have eb := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 19 0) s' trivial
      set sb := eff O (.nconst 19 0) s' with hsb
      have hNb : ∀ x, x ≠ 19 → sb.N x = s'.N x := fun x hx => by
        simp [hsb, eff, Function.update_apply, hx]
      have hcb : ∀ a b, sb.N (RMa m a b) = s'.N (RMa m a b) := fun a b => by
        have := rma_lo (m := m) a b; exact hNb _ (by omega)
      have h19b : sb.N 19 = 0 := by simp [hsb, eff]
      have hPb : PI2 w G0 B sb sb 0 := ⟨lay_keep w hC.lay (fun x a b => hNb x (by omega))
          (fun y _ => by simp [hsb, eff]), fun a ha b hb => by rw [hcb]; exact hC.le1 a ha b hb,
        fun a ha b hb h => h, fun a b h => hC.sound a b (by rw [← hcb]; exact h), Or.inl h19b,
        fun _ a ha b hb => rfl, fun _ a ha b hb c hc h => by omega, fun h => by omega,
        by rw [← hC.bset]; ext e; simp only [Bset, Set.mem_setOf_eq]; rw [hNb _ (by omega)],
        fun x _ => rfl⟩
      obtain ⟨sc, tc, ec, hPc, htc⟩ := pass_spec2 w O G0 B sb hPb
      refine ⟨sc, _, exec_seqs2 eb ec, ⟨hPc.lay, hPc.le1, hPc.sound, fun a b h => ?_, hPc.bset, hPc.ch,
        fun h a ha b hb c hc hac hcb => hPc.trans h a ha b hb c hc (idx_full ha hb hc) hac hcb,
        fun x hx => by rw [hPc.fr x hx, hNb x hx.2.2.2.2.2.1, hC.fr x hx]⟩, ?_, by omega⟩
      · exact hPc.mono a.val a.2 b.val b.2 (by rw [hcb]; exact hC.base a b h)
      · rcases hPc.ch with h | h
        · have := zc_eq (m := m) (s := s') (s' := sc) (fun a ha b hb => by
            rw [hPc.nochg h a ha b hb, hcb])
          omega
        · have hz := zc_lt (m := m) (s := sb) (s' := sc) hPc.mono (hPc.chg h)
          have := zc_eq (m := m) (s := s') (s' := sb) (fun a ha b hb => hcb a b)
          omega) sa hCa
  have h19 : s1.N 19 = 0 := by
    rcases hC1.ch with h | h
    · exact h
    · exfalso; apply hn1; rw [hC1.lay.z0, h]; omega
  refine ⟨s1, _, exec_seqs2 ea e1, hC1.lay, hC1.bset, hC1.le1, hC1.sound, hC1.base, hC1.tr h19,
    hC1.fr, ?_⟩
  have hz := zc_le (m := m) sa
  rw [h19a] at ht1
  have : (2 * Zc m sa + 1) * (m * (m * (m * 24 + 7) + 7) + 5 + 2) ≤
      (2 * (m * m) + 1) * (m * (m * (m * 24 + 7) + 7) + 7) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega




end IC54P

end

-- ===== Solutions/IC52P.lean =====
section

set_option autoImplicit false

/-! # The program for Corollary 5.2

Layout of Corollary 5.4 (`IC54P.Lay`): index cells 2 `Z0`, 3 `Z1`, 4 `m`, 5 `BF = 40` (the flags of
the current set `D`), 6 `QB = 40 + m` (query buffer), 7 `RM = 40 + 2m` (relation matrix), 8 `OB`,
9 `RB = m + 8`; real cells 0 (=0), 1 (=1), 2 oracle answer, 3 running sum, 4 previous value,
5 temporary; the greedy base `x_e` at `R[8 + e]`, the weights at `R[m + 8 + e]`.

1. `xP`: `x_i = f({0..i}) − f({0..i−1})`.
2. `depP`: for every `k`, `D := {0..k}`, then for `i = k−1, …, 0` drop `i` from `D` when
   `x(D ∖ i) = f(D ∖ i)` (tested as `¬ x(D ∖ i) < f(D ∖ i)`); finally `RM[k][j] = RM[j][k] = 1`
   for `j ∈ D`.
3. `closP`, `selP`, `epi` of Corollary 5.4. -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P

def xBody : Code := seqs [
  block [.nadd 14 6 13, .nstore 14 16, .nadd 13 13 3],
  ins (.oracle 2 6 13),
  block [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0, .nadd 16 16 3]]

/-- the greedy base -/
def xP : Code := seqs [block [.nconst 13 0, .nconst 16 0, .rconst 4 0], whileN 16 4 xBody]

def addx : Code := block [.nconst 20 8, .nadd 20 20 12, .rload 5 20, .radd 3 3 5]

/-- `R3 = x(D ∖ X)` -/
def sumP : Code := seqs [
  block [.rconst 3 0, .nconst 12 0],
  whileN 12 4 (seqs [block [.nadd 14 5 12, .nload 15 14],
    iteN 2 15 (iteN 12 10 addx (iteN 10 12 addx skip)) skip, na 12 12 3])]

def flagP : Code := seqs [nc 17 0,
  whileN 17 4 (seqs [block [.nadd 14 5 17], iteN 16 17 (nst 14 2) (nst 14 3), na 17 17 3])]

def shrBody : Code := seqs [
  block [.nsub 10 16 3, .nsub 10 10 19, .nadd 11 4 2],
  build, query, sumP,
  iteR 3 2 skip (block [.nadd 14 5 10, .nstore 14 2]),
  na 19 19 3]

def recP : Code := seqs [block [.nconst 17 0, .nconst 24 0],
  whileN 17 4 (seqs [block [.nadd 14 5 17, .nload 15 14], iteN 2 15 setBoth skip,
    block [.nadd 17 17 3, .nadd 24 24 4]])]

def depBody : Code := seqs [flagP, nc 19 0, whileN 19 16 shrBody, recP,
  block [.nadd 16 16 3, .nadd 23 23 4]]

/-- the dependence graph -/
def depP : Code := seqs [block [.nconst 16 0, .nconst 23 0], whileN 16 4 depBody]

def prog : Code := seqs [pro, xP, depP, closP, selP, epi]

def P : Program := compile 2 3 0 prog

end IC52P

end

-- ===== Solutions/IC52M.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: the connected components of a polymatroid from a value oracle

`x` is the greedy (extreme) base of `B(f)` for the order `0 < 1 < … < m-1`. A set `T` is *tight*
when `x(T) = f(T)`. Tight sets are closed under `∪` and `∩`, every separator is tight, and the
minimal tight set `M_k ∋ k` is found by shrinking the prefix `{0,…,k}` from the top. The components
of the graph `k — M_k` are the separators' atoms, that is, the classes `componentOf f e`. -/

namespace IC52
open IdentifyControl

variable {m : ℕ} (f : Finset (Fin m) → ℝ)

/-- the prefix `{0, …, i-1}` -/
def Lp (i : ℕ) : Finset (Fin m) := Finset.univ.filter (fun e => e.val < i)

/-- the greedy base -/
def xg (e : Fin m) : ℝ := f (Lp (e.val + 1)) - f (Lp e.val)

/-- `x(T)` -/
def xs (T : Finset (Fin m)) : ℝ := ∑ e ∈ T, xg f e

def Tight (T : Finset (Fin m)) : Prop := xs f T = f T

variable {f}

lemma lp_succ (i : ℕ) (hi : i < m) : Lp (m := m) (i + 1) = insert ⟨i, hi⟩ (Lp i) := by
  ext e; simp only [Lp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

lemma lp_ge (i : ℕ) (hi : m ≤ i) : Lp (m := m) i = Finset.univ := by
  ext e; simp only [Lp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

lemma lp_zero : Lp (m := m) 0 = ∅ := by ext e; simp [Lp]

lemma xs_lp (hf : PolyContract.IsRankFunction f) (i : ℕ) (hi : i ≤ m) : xs f (Lp i) = f (Lp i) := by
  induction i with
  | zero => rw [lp_zero]; simp [xs, hf.2.1]
  | succ i ih =>
    rw [lp_succ i (by omega), xs, Finset.sum_insert (by simp [Lp]), ← xs, ih (by omega), xg]
    simp only
    rw [lp_succ i (by omega)]; ring

lemma xs_univ (hf : PolyContract.IsRankFunction f) : xs f Finset.univ = f Finset.univ := by
  rw [← lp_ge m le_rfl]; exact xs_lp hf m le_rfl

lemma xs_le_aux (hf : PolyContract.IsRankFunction f) (i : ℕ) :
    ∀ T : Finset (Fin m), T ⊆ Lp i → xs f T ≤ f T := by
  induction i with
  | zero => intro T hT; rw [lp_zero, Finset.subset_empty] at hT; subst hT; simp [xs, hf.2.1]
  | succ i ih =>
    intro T hT
    by_cases hi : i < m
    · by_cases he : (⟨i, hi⟩ : Fin m) ∈ T
      · set T' := T.erase ⟨i, hi⟩ with hT'
        have hT'L : T' ⊆ Lp i := by
          intro x hx
          have hxT := Finset.mem_of_mem_erase hx
          have hne := Finset.ne_of_mem_erase hx
          have := hT hxT
          simp only [Lp, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
          have : x.val ≠ i := fun h => hne (Fin.ext h)
          omega
        have h1 := ih T' hT'L
        have hsub := hf.1 T (Lp i)
        have hU : T ∪ Lp i = Lp (i + 1) := by
          rw [lp_succ i hi]; ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (h | h)
            · have := hT h; rw [lp_succ i hi, Finset.mem_insert] at this; exact this
            · exact Or.inr h
          · rintro (h | h)
            · rw [h]; exact Or.inl he
            · exact Or.inr h
        have hI : T ∩ Lp i = T' := by
          ext x; simp only [Finset.mem_inter, hT', Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun h => ?_, h1⟩
            rw [h] at h2; simp [Lp] at h2
          · rintro ⟨h1, h2⟩; exact ⟨h2, hT'L (Finset.mem_erase.2 ⟨h1, h2⟩)⟩
        rw [hU, hI] at hsub
        have hx : xs f T = xs f T' + xg f ⟨i, hi⟩ := by
          rw [xs, xs, ← Finset.insert_erase he, Finset.sum_insert (Finset.notMem_erase _ _),
            add_comm]
        rw [hx, xg]; simp only; linarith
      · apply ih
        intro x hx
        have := hT hx
        simp only [Lp, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
        have : x.val ≠ i := fun h => he (by rw [show x = ⟨i, hi⟩ from Fin.ext h] at hx; exact hx)
        omega
    · apply ih; rw [lp_ge i (by omega)]; exact Finset.subset_univ T

lemma xs_le (hf : PolyContract.IsRankFunction f) (T : Finset (Fin m)) : xs f T ≤ f T :=
  xs_le_aux hf m T (by rw [lp_ge m le_rfl]; exact Finset.subset_univ T)

lemma xs_ui (T U : Finset (Fin m)) : xs f (T ∪ U) + xs f (T ∩ U) = xs f T + xs f U :=
  Finset.sum_union_inter

lemma tight_ui (hf : PolyContract.IsRankFunction f) {T U : Finset (Fin m)} (hT : Tight f T)
    (hU : Tight f U) : Tight f (T ∪ U) ∧ Tight f (T ∩ U) := by
  have h1 := xs_le hf (T ∪ U)
  have h2 := xs_le hf (T ∩ U)
  have h3 := hf.1 T U
  have h4 := xs_ui (f := f) T U
  unfold Tight at *
  constructor <;> linarith

lemma tight_empty (hf : PolyContract.IsRankFunction f) : Tight f ∅ := by simp [Tight, xs, hf.2.1]

lemma tight_lp (hf : PolyContract.IsRankFunction f) (i : ℕ) : Tight f (Lp i) := by
  rcases le_or_gt i m with h | h
  · exact xs_lp hf i h
  · rw [lp_ge i h.le]; exact xs_univ hf

lemma xs_compl (T : Finset (Fin m)) : xs f T + xs f (Finset.univ \ T) = xs f Finset.univ := by
  unfold xs; rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T)]

lemma sep_tight (hf : PolyContract.IsRankFunction f) {T : Finset (Fin m)} (hT : IsSeparator f T) :
    Tight f T := by
  have h1 := xs_le hf T
  have h2 := xs_le hf (Finset.univ \ T)
  have h3 := xs_compl (f := f) T
  have h4 := xs_univ hf
  unfold IsSeparator at hT; unfold Tight; linarith

lemma tight_biUnion (hf : PolyContract.IsRankFunction f) (C : Finset (Fin m))
    (M : Fin m → Finset (Fin m)) (hM : ∀ c ∈ C, Tight f (M c)) : Tight f (C.biUnion M) := by
  classical
  induction C using Finset.induction_on with
  | empty => simpa using tight_empty hf
  | insert a C ha ih =>
    rw [Finset.biUnion_insert]
    exact (tight_ui hf (hM a (Finset.mem_insert_self a C))
      (ih (fun c hc => hM c (Finset.mem_insert_of_mem hc)))).1

/-! ### Shrinking a prefix -/

variable (f)

/-- after `c` steps: the prefix `{0,…,k}` with the elements `k-1, …, k-c` tested for removal -/
noncomputable def shrink (k : ℕ) : ℕ → Finset (Fin m)
  | 0 => Lp (k + 1)
  | c + 1 =>
    open Classical in
    if xs f ((shrink k c).filter (fun e => e.val ≠ k - 1 - c)) <
        f ((shrink k c).filter (fun e => e.val ≠ k - 1 - c)) then shrink k c
    else (shrink k c).filter (fun e => e.val ≠ k - 1 - c)

/-- the minimal tight set containing `k` -/
noncomputable def Mk (k : ℕ) : Finset (Fin m) := shrink f k k

variable {f}

lemma shrink_inv (hf : PolyContract.IsRankFunction f) (k : ℕ) (hk : k < m) (c : ℕ) (hc : c ≤ k) :
    Tight f (shrink f k c) ∧ (⟨k, hk⟩ : Fin m) ∈ shrink f k c ∧
      ∀ T, Tight f T → (⟨k, hk⟩ : Fin m) ∈ T → ∀ e ∈ shrink f k c, e ∉ T → e.val < k - c := by
  classical
  induction c with
  | zero =>
    refine ⟨tight_lp hf _, by simp [shrink, Lp], fun T _ hkT e he heT => ?_⟩
    simp only [shrink, Lp, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have : e.val ≠ k := fun h => heT (by rw [show e = ⟨k, hk⟩ from Fin.ext h]; exact hkT)
    omega
  | succ c ih =>
    obtain ⟨hT, hk', hsub⟩ := ih (by omega)
    set D := shrink f k c with hD
    set i := k - 1 - c with hi
    have hF : ∀ T, Tight f T → (⟨k, hk⟩ : Fin m) ∈ T → (⟨i, by omega⟩ : Fin m) ∈ D →
        (⟨i, by omega⟩ : Fin m) ∉ T → Tight f (D.filter (fun e => e.val ≠ i)) := by
      intro T hTT hkT hiD hiT
      have heq : D.filter (fun e => e.val ≠ i) = D ∩ (T ∪ Lp i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Lp, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_cases hxT : x ∈ T
          · exact Or.inl hxT
          · have := hsub T hTT hkT x h1 hxT; right; omega
        · rintro ⟨h1, h2 | h2⟩
          · refine ⟨h1, fun h => hiT ?_⟩
            rw [show (⟨i, by omega⟩ : Fin m) = x from Fin.ext h.symm]; exact h2
          · exact ⟨h1, by omega⟩
      rw [heq]
      exact (tight_ui hf hT (tight_ui hf hTT (tight_lp hf i)).1).2
    have hstep : shrink f k (c + 1) = if xs f (D.filter (fun e => e.val ≠ i)) <
        f (D.filter (fun e => e.val ≠ i)) then D else D.filter (fun e => e.val ≠ i) := by
      simp only [shrink, hD, hi]
    rw [hstep]
    split_ifs with hlt
    · refine ⟨hT, hk', fun T hTT hkT e he heT => ?_⟩
      have := hsub T hTT hkT e he heT
      by_contra hcon
      have hei : e.val = i := by omega
      have hiD : (⟨i, by omega⟩ : Fin m) ∈ D := by
        rw [show (⟨i, by omega⟩ : Fin m) = e from Fin.ext hei.symm]; exact he
      have hiT : (⟨i, by omega⟩ : Fin m) ∉ T := by
        rw [show (⟨i, by omega⟩ : Fin m) = e from Fin.ext hei.symm]; exact heT
      have := hF T hTT hkT hiD hiT
      unfold Tight at this; linarith
    · refine ⟨?_, ?_, fun T hTT hkT e he heT => ?_⟩
      · have := xs_le hf (D.filter (fun e => e.val ≠ i))
        unfold Tight; push_neg at hlt; linarith
      · simp only [Finset.mem_filter]; exact ⟨hk', by omega⟩
      · simp only [Finset.mem_filter] at he
        have := hsub T hTT hkT e he.1 heT
        omega

lemma mk_tight (hf : PolyContract.IsRankFunction f) (k : Fin m) : Tight f (Mk f k.val) :=
  (shrink_inv hf k.val k.2 k.val le_rfl).1

lemma mk_self (hf : PolyContract.IsRankFunction f) (k : Fin m) : k ∈ Mk f k.val :=
  (shrink_inv hf k.val k.2 k.val le_rfl).2.1

lemma mk_sub (hf : PolyContract.IsRankFunction f) (k : Fin m) (T : Finset (Fin m)) (hT : Tight f T)
    (hk : k ∈ T) : Mk f k.val ⊆ T := by
  intro e he
  by_contra heT
  have := (shrink_inv hf k.val k.2 k.val le_rfl).2.2 T hT hk e he heT
  omega

end IC52

end

-- ===== Solutions/IC52S.lean =====
section

set_option autoImplicit false

namespace IC52
open IdentifyControl

variable {m : ℕ} {f : Finset (Fin m) → ℝ}

lemma sep_compl {T : Finset (Fin m)} (hT : IsSeparator f T) : IsSeparator f (Finset.univ \ T) := by
  unfold IsSeparator at *
  rw [show Finset.univ \ (Finset.univ \ T) = T by simp]; linarith

lemma same_refl (a : Fin m) : SameComponent f a a := fun _ _ h => h

lemma same_trans {a b c : Fin m} (h1 : SameComponent f a b) (h2 : SameComponent f b c) :
    SameComponent f a c := fun T hT ha => h2 T hT (h1 T hT ha)

lemma same_symm {a b : Fin m} (h : SameComponent f a b) : SameComponent f b a := by
  intro T hT hb
  by_contra ha
  have := h _ (sep_compl hT) (by simp [ha])
  simp [hb] at this

variable (f)

/-- the dependence graph: `a ∈ M_b` or `b ∈ M_a` -/
def Adj (a b : Fin m) : Prop := a ∈ Mk f b.val ∨ b ∈ Mk f a.val

variable {f}

lemma adj_same (hf : PolyContract.IsRankFunction f) {a b : Fin m} (h : Adj f a b) :
    SameComponent f a b := by
  have key : ∀ a b : Fin m, b ∈ Mk f a.val → SameComponent f a b :=
    fun a b hb T hT ha => mk_sub hf a T (sep_tight hf hT) ha hb
  rcases h with h | h
  · exact same_symm (key b a h)
  · exact key a b h

lemma rt_same (hf : PolyContract.IsRankFunction f) {a b : Fin m}
    (h : Relation.ReflTransGen (Adj f) a b) : SameComponent f a b := by
  induction h with
  | refl => exact same_refl a
  | tail _ hbc ih => exact same_trans ih (adj_same hf hbc)

lemma same_rt (hf : PolyContract.IsRankFunction f) {a b : Fin m} (h : SameComponent f a b) :
    Relation.ReflTransGen (Adj f) a b := by
  classical
  set C := Finset.univ.filter (fun c => Relation.ReflTransGen (Adj f) a c) with hC
  have hCU : C = C.biUnion (fun c => Mk f c.val) := by
    ext d
    simp only [Finset.mem_biUnion]
    constructor
    · intro hd; exact ⟨d, hd, mk_self hf d⟩
    · rintro ⟨c, hc, hd⟩
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.tail (Or.inr hd)
  have hDU : Finset.univ \ C = (Finset.univ \ C).biUnion (fun c => Mk f c.val) := by
    ext d
    simp only [Finset.mem_biUnion]
    constructor
    · intro hd; exact ⟨d, hd, mk_self hf d⟩
    · rintro ⟨c, hc, hd⟩
      simp only [hC, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      intro had
      exact hc (had.tail (Or.inl hd))
  have t1 : Tight f C := by
    rw [hCU]; exact tight_biUnion hf _ _ (fun c _ => mk_tight hf c)
  have t2 : Tight f (Finset.univ \ C) := by
    rw [hDU]; exact tight_biUnion hf _ _ (fun c _ => mk_tight hf c)
  have hsep : IsSeparator f C := by
    have := xs_compl (f := f) C
    have := xs_univ hf
    unfold Tight at t1 t2; unfold IsSeparator; linarith
  have := h C hsep (by simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]; exact Relation.ReflTransGen.refl)
  simpa [hC] using this

/-! ### Selection and optimality -/

theorem sel_ident52 (hf : PolyContract.IsRankFunction f) (Rm : Fin m → Fin m → Prop)
    (hR : ∀ a b, Rm a b ↔ SameComponent f a b) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : ∀ e, e ∈ S ↔ ¬ IC54.Top Rm w e) : IsIdentifying (baseP f) S := by
  classical
  rw [(theorem_5_1 f hf S).2]
  intro e
  set C := componentOf f e with hCdef
  have hmem : ∀ x, x ∈ C ↔ SameComponent f e x := by
    intro x; simp [hCdef, componentOf]
  have hone : (C \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_sdiff, hS, not_not, hmem] at ha hb
    have hab : Rm a b := (hR a b).2 (same_trans (same_symm ha.1) hb.1)
    have hba : Rm b a := (hR b a).2 (same_trans (same_symm hb.1) ha.1)
    have h1 := ha.2.2 b hab
    have h2' := hb.2.2 a hba
    push_neg at h1 h2'
    have heq : w a = w b := le_antisymm h2'.1 h1.1
    have := h1.2 heq
    have := h2'.2 heq.symm
    exact le_antisymm (by assumption) (by assumption)
  have := Finset.card_sdiff_add_card_inter C S
  rw [Finset.inter_comm] at this
  have : (C ∩ S).card = (S ∩ C).card := by rw [Finset.inter_comm]
  omega

theorem sel_opt52 (hf : PolyContract.IsRankFunction f) (Rm : Fin m → Fin m → Prop)
    (hR : ∀ a b, Rm a b ↔ SameComponent f a b) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : ∀ e, e ∈ S ↔ ¬ IC54.Top Rm w e)
    (S' : Finset (Fin m)) (hS' : IsIdentifying (baseP f) S') :
    ∑ e ∈ S, w e ≤ ∑ e ∈ S', w e := by
  classical
  have hrefl : ∀ x, Rm x x := fun x => (hR x x).2 (same_refl x)
  have h3 : ∀ x y z, Rm x y → Rm y z → Rm x z := fun x y z a b =>
    (hR x z).2 (same_trans ((hR x y).1 a) ((hR y z).1 b))
  have hT' : ∀ a b, a ∉ S' → b ∉ S' → SameComponent f a b → a = b := by
    intro a b ha hb hr
    have h51 := (theorem_5_1 f hf S').2.1 hS' a
    set C := componentOf f a with hCdef
    have hmem : ∀ x, x ∈ C ↔ SameComponent f a x := by
      intro x; simp [hCdef, componentOf]
    have hone : (C \ S').card ≤ 1 := by
      have := Finset.card_sdiff_add_card_inter C S'
      have : (C ∩ S').card = (S' ∩ C).card := by rw [Finset.inter_comm]
      omega
    exact Finset.card_le_one.1 hone a (by simp [hmem, ha, same_refl])
      b (by rw [Finset.mem_sdiff, hmem]; exact ⟨hr, hb⟩)
  set T := Finset.univ.filter (IC54.Top Rm w) with hT
  set T' := Finset.univ \ S' with hT'def
  have hST : S = Finset.univ \ T := by ext e; simp [hS, hT]
  have hsum : ∀ U : Finset (Fin m), ∑ e ∈ Finset.univ \ U, w e = ∑ e, w e - ∑ e ∈ U, w e := by
    intro U; rw [eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.subset_univ U)]
  have hS'eq : S' = Finset.univ \ T' := by simp [hT'def]
  rw [hST, hS'eq, hsum, hsum]
  suffices h : ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e by linarith
  choose rep hrep using fun e => IC54.exists_rep Rm w e (hrefl e)
  set P := T'.filter (fun e => 0 < w e) with hP
  have step1 : ∑ e ∈ T', w e ≤ ∑ e ∈ P, w e := by
    rw [← Finset.sum_filter_add_sum_filter_not T' (fun e => 0 < w e)]
    have : ∑ e ∈ T'.filter (fun e => ¬ 0 < w e), w e ≤ 0 :=
      Finset.sum_nonpos (fun e he => by simp only [Finset.mem_filter] at he; linarith [he.2])
    linarith
  have step2 : ∑ e ∈ P, w e ≤ ∑ e ∈ P, w (rep e) :=
    Finset.sum_le_sum (fun e _ => ((hrep e).2 e (hrefl e)).1)
  have hinj : Set.InjOn rep P := by
    intro a ha b hb hab
    simp only [hP, hT'def, Finset.coe_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at ha hb
    have ra := (hR _ _).1 (hrep a).1
    have rb := (hR _ _).1 (hrep b).1
    rw [hab] at ra
    exact hT' a b ha.1 hb.1 (same_trans ra (same_symm rb))
  have step3 : ∑ e ∈ P, w (rep e) = ∑ e ∈ P.image rep, w e := (Finset.sum_image hinj).symm
  have hsub : P.image rep ⊆ T := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hr
    simp only [hP, Finset.mem_filter] at he
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨lt_of_lt_of_le he.2 ((hrep e).2 e (hrefl e)).1, fun y hy => ?_⟩
    have := (hrep e).2 y (h3 _ _ _ (hrep e).1 hy)
    push_neg
    exact ⟨this.1, fun h => this.2 h.symm⟩
  have step4 : ∑ e ∈ P.image rep, w e ≤ ∑ e ∈ T, w e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => by
      simp only [hT, Finset.mem_filter] at he; exact he.2.1.le)
  linarith

end IC52

end

-- ===== Solutions/ICBlk.lean =====
section

set_option autoImplicit false

/-! Cheap reasoning about straight-line blocks: frame lemmas by induction on the instruction list. -/

namespace ICRAM
open IdentifyControl

/-- the instruction does not write index cell `x` -/
def NKeep (x : ℕ) : Instr → Prop
  | .nconst i _ => i ≠ x
  | .nadd i _ _ => i ≠ x
  | .nsub i _ _ => i ≠ x
  | .nload i _ => i ≠ x
  | .nstore _ _ => False
  | _ => True

/-- the instruction does not write real cells -/
def RKeep : Instr → Prop
  | .nconst .. => True
  | .nadd .. => True
  | .nsub .. => True
  | .nload .. => True
  | .nstore .. => True
  | _ => False

end ICRAM

namespace ICRAM
open IdentifyControl

end ICRAM

end

-- ===== Solutions/IC52V1.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: the greedy base phase -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P IC52

variable {m : ℕ} (w : Fin m → ℝ) (f : Finset (Fin m) → ℝ)

lemma qry_val (s : Mem) (Q : Finset (Fin m))
    (hQ : ∀ e : Fin m, e.val ∈ List.ofFn (fun t : Fin (s.N 13) => s.N (s.N 6 + t)) ↔ e ∈ Q) :
    (eff (valueOracle f) (.oracle 2 6 13) s).R 2 = f Q := by
  simp only [eff, Function.update_self, valueOracle]
  congr 1; ext e; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; exact hQ e

lemma xb1 (O : Oracle) (s : Mem) (q i : ℕ) (h6 : s.N 6 = q) (h13 : s.N 13 = i) (h16 : s.N 16 = i)
    (h3 : s.N 3 = 1) (hq : 20 ≤ q) :
    (runB O [.nadd 14 6 13, .nstore 14 16, .nadd 13 13 3] s).N (q + i) = i ∧
    (runB O [.nadd 14 6 13, .nstore 14 16, .nadd 13 13 3] s).N 13 = i + 1 ∧
    (∀ x, x ≠ 13 → x ≠ 14 → x ≠ q + i → (runB O [.nadd 14 6 13, .nstore 14 16, .nadd 13 13 3] s).N x
      = s.N x) ∧ (runB O [.nadd 14 6 13, .nstore 14 16, .nadd 13 13 3] s).R = s.R := by
  refine ⟨?_, ?_, fun x a b c => ?_, by simp [runB, eff]⟩ <;>
    simp only [runB, eff, Function.update_apply, h6, h13, h16, h3] <;> split_ifs <;> omega

lemma xb3 (O : Oracle) (s : Mem) (i : ℕ) (h16 : s.N 16 = i) (h3 : s.N 3 = 1) (h0 : s.R 0 = 0) :
    (runB O [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0, .nadd 16 16 3] s).R
      (8 + i) = s.R 2 - s.R 4 ∧
    (runB O [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0, .nadd 16 16 3] s).R
      4 = s.R 2 ∧
    (∀ y, y ≠ 4 → y ≠ 5 → y ≠ 8 + i →
      (runB O [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0, .nadd 16 16 3]
        s).R y = s.R y) ∧
    (runB O [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0, .nadd 16 16 3] s).N
      16 = i + 1 ∧
    (∀ x, x ≠ 16 → x ≠ 20 →
      (runB O [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0, .nadd 16 16 3]
        s).N x = s.N x) := by
  refine ⟨?_, ?_, fun y a b c => ?_, ?_, fun x a b => ?_⟩ <;>
    simp only [runB, eff, Function.update_apply, h16, h3, h0] <;> split_ifs <;> first | omega | simp_all

/-- the invariant of the greedy-base loop -/
structure XI (s0 : Mem) (i : ℕ) (s : Mem) : Prop where
  lay : Lay w s
  n16 : s.N 16 = i
  n13 : s.N 13 = i
  qb : ∀ j < i, s.N (40 + m + j) = j
  r4 : s.R 4 = f (Lp (i))
  xv : ∀ e : Fin m, e.val < i → s.R (8 + e.val) = xg f e
  fN : ∀ x, x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 20 → (x < 40 + m ∨ 40 + m + m ≤ x) → s.N x = s0.N x

theorem xbody_spec (s0 : Mem) (i : ℕ) (hi : i < m) (s : Mem) (hX : XI w f s0 i s) :
    ∃ s' t, Exec (valueOracle f) 2 3 xBody s s' t ∧ XI w f s0 (i + 1) s' ∧ t ≤ 10 := by
  set O := valueOracle f
  have hL := hX.lay
  have e1 := exec_block O 2 3 [.nadd 14 6 13, .nstore 14 16, .nadd 13 13 3] (by simp [Plain]) s
  set s1 := runB O [.nadd 14 6 13, .nstore 14 16, .nadd 13 13 3] s with hs1
  obtain ⟨a1, a2, a3, a4⟩ := xb1 O s (40 + m) i hL.qb hX.n13 hX.n16 hL.z1 (by omega)
  have e2 := Exec.ins (O := O) (a := 2) (b := 3) (.oracle 2 6 13) s1 trivial
  set s2 := eff O (.oracle 2 6 13) s1 with hs2
  have q6 : s1.N 6 = 40 + m := by rw [a3 6 (by omega) (by omega) (by omega), hL.qb]
  have hR2 : s2.R 2 = f (Lp (i + 1)) := by
    apply qry_val
    intro e
    simp only [List.mem_ofFn, q6, Lp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      have ht2 : t.val < i + 1 := a2 ▸ t.2
      have : s1.N (40 + m + t.val) = t.val := by
        by_cases htv : t.val = i
        · rw [htv]; exact a1
        · rw [a3 _ (by omega) (by omega) (by omega), hX.qb t.val (by omega)]
      omega
    · intro he
      refine ⟨⟨e.val, by rw [a2]; exact he⟩, ?_⟩
      by_cases hev : e.val = i
      · simp only; rw [hev]; exact a1
      · simp only; rw [a3 _ (by omega) (by omega) (by omega), hX.qb e.val (by omega)]
  have s2N : s2.N = s1.N := by simp [hs2, eff]
  have s2R : ∀ y, y ≠ 2 → s2.R y = s1.R y := fun y hy => by
    simp only [hs2, eff]; rw [Function.update_of_ne hy]
  have e3 := exec_block O 2 3 [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0,
    .nadd 16 16 3] (by simp [Plain]) s2
  obtain ⟨b1, b2, b3, b4, b5⟩ := xb3 O s2 i (by rw [s2N, a3 16 (by omega) (by omega) (by omega),
    hX.n16]) (by rw [s2N, a3 3 (by omega) (by omega) (by omega), hL.z1])
    (by rw [s2R 0 (by omega), a4, hL.r0])
  set s3 := runB O [.nconst 20 8, .nadd 20 20 16, .rsub 5 2 4, .rstore 20 5, .radd 4 2 0,
    .nadd 16 16 3] s2 with hs3
  have N3 : ∀ x, x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 20 → x ≠ 40 + m + i → s3.N x = s.N x :=
    fun x a b c d g => by rw [b5 x c d, s2N, a3 x a b g]
  have R3 : ∀ y, (y ≤ 1 ∨ m + 8 ≤ y) → s3.R y = s.R y := fun y hy => by
    rw [b3 y (by omega) (by omega) (by omega), s2R y (by omega), a4]
  refine ⟨s3, _, exec_seqs3 e1 e2 e3, ⟨lay_keep w hL (fun x h1 h2 => N3 x (by omega) (by omega)
      (by omega) (by omega) (by omega)) R3, b4, ?_, fun j hj => ?_, ?_, fun e he => ?_,
      fun x a b c d g => ?_⟩, by simp⟩
  · rw [b5 13 (by omega) (by omega), s2N, a2]
  · rw [b5 _ (by omega) (by omega), s2N]
    by_cases hji : j = i
    · rw [hji]; exact a1
    · rw [a3 _ (by omega) (by omega) (by omega), hX.qb j (by omega)]
  · rw [b2, hR2]
  · by_cases hei : e.val = i
    · rw [hei, b1, hR2, s2R 4 (by omega), a4, hX.r4, xg, hei]
    · rw [b3 _ (by omega) (by omega) (by omega), s2R _ (by omega), a4, hX.xv e (by omega)]
  · rw [N3 x a b c d (by omega), hX.fN x a b c d g]

theorem xP_spec (s : Mem) (hL : Lay w s) (hf0 : f ∅ = 0) :
    ∃ s' t, Exec (valueOracle f) 2 3 xP s s' t ∧ Lay w s' ∧
      (∀ e : Fin m, s'.R (8 + e.val) = xg f e) ∧
      (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 20 → (x < 40 + m ∨ 40 + m + m ≤ x) → s'.N x = s.N x) ∧
      t ≤ m * 12 + 5 := by
  set O := valueOracle f
  have e0 := exec_block O 2 3 [.nconst 13 0, .nconst 16 0, .rconst 4 0] (by simp [Plain]) s
  set s0 := runB O [.nconst 13 0, .nconst 16 0, .rconst 4 0] s with hs0
  have N0 : ∀ x, x ≠ 13 → x ≠ 16 → s0.N x = s.N x := fun x a b => by
    simp [hs0, runB, eff, Function.update_apply, a, b]
  have R0 : ∀ y, y ≠ 4 → s0.R y = s.R y := fun y a => by
    simp [hs0, runB, eff, Function.update_apply, a]
  have hX0 : XI w f s 0 s0 := ⟨lay_keep w hL (fun x _ _ => N0 x (by omega) (by omega))
      (fun y hy => R0 y (by omega)), by simp [hs0, runB, eff], by simp [hs0, runB, eff],
    fun j hj => absurd hj (by omega), by simp [hs0, runB, eff, lp_zero, hf0],
    fun e he => absurd he (by omega), fun x a _ c _ _ => N0 x a c⟩
  obtain ⟨s', t, e, hX, ht⟩ := for_rule O 2 3 16 4 xBody 0 m 10 (XI w f s)
    (fun i v h => by rw [h.lay.z0, h.lay.z1]; omega)
    (fun i v h => by rw [h.n16]; simp) (fun i v h => by rw [h.lay.hm]; simp)
    (fun i v hi h => xbody_spec w f s i hi v h) 0 s0 (by omega) hX0
  exact ⟨s', _, exec_seqs2 e0 e, hX.lay, fun e => hX.xv e e.2, hX.fN, by simp at ht ⊢; omega⟩

end IC52P

end

-- ===== Solutions/IC52V2.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: the sum loop and the flag loop -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P IC52

variable {m : ℕ} (w : Fin m → ℝ) (f : Finset (Fin m) → ℝ)

/-- the set encoded by the flags `BF` -/
noncomputable def Dset (s : Mem) : Finset (Fin m) :=
  open Classical in Finset.univ.filter (fun e => 0 < s.N (40 + e.val))

lemma sum_step (P : Fin m → Prop) [DecidablePred P] (g : Fin m → ℝ) (v : ℕ) (hv : v < m) :
    ∑ e ∈ Finset.univ.filter (fun e => P e ∧ e.val < v + 1), g e =
      ∑ e ∈ Finset.univ.filter (fun e => P e ∧ e.val < v), g e +
        (if P ⟨v, hv⟩ then g ⟨v, hv⟩ else 0) := by
  by_cases hp : P ⟨v, hv⟩
  · rw [if_pos hp, show Finset.univ.filter (fun e => P e ∧ e.val < v + 1) =
      insert ⟨v, hv⟩ (Finset.univ.filter (fun e => P e ∧ e.val < v)) by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : e.val = v
          · exact Or.inl h
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (h | ⟨h1, h2⟩)
          · refine ⟨?_, by omega⟩
            rw [show e = ⟨v, hv⟩ from Fin.ext h]; exact hp
          · exact ⟨h1, by omega⟩]
    rw [Finset.sum_insert (by simp), add_comm]
  · rw [if_neg hp, add_zero]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h
      exact hp (by rw [show (⟨v, hv⟩ : Fin m) = e from Fin.ext (show v = e.val by omega)]; exact h1)
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

lemma addx_eff (O : Oracle) (z : Mem) (v : ℕ) (h12 : z.N 12 = v) :
    (runB O [.nconst 20 8, .nadd 20 20 12, .rload 5 20, .radd 3 3 5] z).R 3 = z.R 3 + z.R (8 + v) ∧
    (∀ y, y ≠ 3 → y ≠ 5 → (runB O [.nconst 20 8, .nadd 20 20 12, .rload 5 20, .radd 3 3 5] z).R y
      = z.R y) ∧
    (∀ x, x ≠ 20 → (runB O [.nconst 20 8, .nadd 20 20 12, .rload 5 20, .radd 3 3 5] z).N x = z.N x) := by
  refine ⟨?_, fun y a b => ?_, fun x a => ?_⟩ <;>
    simp only [runB, eff, Function.update_apply, h12] <;> split_ifs <;> first | omega | rfl | simp_all

structure SI (s0 : Mem) (X : ℕ) (v : ℕ) (z : Mem) : Prop where
  n12 : z.N 12 = v
  r3 : z.R 3 = ∑ e ∈ Finset.univ.filter (fun e : Fin m => 0 < s0.N (40 + e.val) ∧ e.val ≠ X ∧
    e.val < v), xg f e
  fN : ∀ x, x ≠ 12 → x ≠ 14 → x ≠ 15 → x ≠ 20 → z.N x = s0.N x
  fR : ∀ y, y ≠ 3 → y ≠ 5 → z.R y = s0.R y

theorem sumBody_spec (O : Oracle) (s0 : Mem) (hL : Lay w s0) (X : ℕ) (h10 : s0.N 10 = X)
    (hx : ∀ e : Fin m, s0.R (8 + e.val) = xg f e) (v : ℕ) (hv : v < m) (z : Mem)
    (hS : SI (m := m) f s0 X v z) :
    ∃ z' t, Exec O 2 3 (seqs [block [.nadd 14 5 12, .nload 15 14],
      iteN 2 15 (iteN 12 10 addx (iteN 10 12 addx skip)) skip, na 12 12 3]) z z' t ∧
      SI (m := m) f s0 X (v + 1) z' ∧ t ≤ 14 := by
  have z2 : z.N 2 = 0 := by rw [hS.fN 2 (by omega) (by omega) (by omega) (by omega), hL.z0]
  have z3 : z.N 3 = 1 := by rw [hS.fN 3 (by omega) (by omega) (by omega) (by omega), hL.z1]
  have z5 : z.N 5 = 40 := by rw [hS.fN 5 (by omega) (by omega) (by omega) (by omega), hL.bf]
  have z10 : z.N 10 = X := by rw [hS.fN 10 (by omega) (by omega) (by omega) (by omega), h10]
  have ea := exec_block O 2 3 [.nadd 14 5 12, .nload 15 14] (by simp [Plain]) z
  set za := runB O [.nadd 14 5 12, .nload 15 14] z with hza
  have aN : ∀ x, x ≠ 14 → x ≠ 15 → za.N x = z.N x := fun x a b => by
    simp only [hza, runB, eff]; rw [Function.update_of_ne b, Function.update_of_ne a]
  have aR : za.R = z.R := by simp [hza, runB, eff]
  have a15 : za.N 15 = s0.N (40 + v) := by
    simp only [hza, runB, eff]
    rw [Function.update_self, Function.update_self, z5, hS.n12, Function.update_of_ne (by omega),
      hS.fN _ (by omega) (by omega) (by omega) (by omega)]
  have a2 : za.N 2 = 0 := by rw [aN 2 (by omega) (by omega), z2]
  have a3 : za.N 3 = 1 := by rw [aN 3 (by omega) (by omega), z3]
  have a10 : za.N 10 = X := by rw [aN 10 (by omega) (by omega), z10]
  have a12 : za.N 12 = v := by rw [aN 12 (by omega) (by omega), hS.n12]
  -- the conditional addition
  have hmid : ∃ zb tb, Exec O 2 3 (iteN 2 15 (iteN 12 10 addx (iteN 10 12 addx skip)) skip) za zb tb ∧
      zb.R 3 = za.R 3 + (if 0 < s0.N (40 + v) ∧ v ≠ X then xg f ⟨v, hv⟩ else 0) ∧
      (∀ y, y ≠ 3 → y ≠ 5 → zb.R y = za.R y) ∧ (∀ x, x ≠ 20 → zb.N x = za.N x) ∧ tb ≤ 10 := by
    have eadd := exec_block O 2 3 [.nconst 20 8, .nadd 20 20 12, .rload 5 20, .radd 3 3 5]
      (by simp [Plain]) za
    obtain ⟨d1, d2, d3⟩ := addx_eff O za v a12
    have hxv : za.R (8 + v) = xg f ⟨v, hv⟩ := by rw [aR, hS.fR _ (by omega) (by omega)]; exact hx ⟨v, hv⟩
    have p23 : (runB O [.nconst 20 8, .nadd 20 20 12, .rload 5 20, .radd 3 3 5] za).N 2 <
        (runB O [.nconst 20 8, .nadd 20 20 12, .rload 5 20, .radd 3 3 5] za).N 3 := by
      rw [d3 2 (by omega), d3 3 (by omega), a2, a3]; omega
    have q23 : za.N 2 < za.N 3 := by rw [a2, a3]; omega
    by_cases hb : 0 < s0.N (40 + v)
    · by_cases hvx : v ≠ X
      · rw [if_pos ⟨hb, hvx⟩]
        rcases Nat.lt_or_gt_of_ne hvx with hlt | hgt
        · exact ⟨_, _, Exec.iteN_t 2 15 _ _ za _ _ (by rw [a2, a15]; exact hb)
            (Exec.iteN_t 12 10 _ _ za _ _ (by rw [a12, a10]; exact hlt) eadd),
            by rw [d1, hxv], d2, d3, by simp⟩
        · exact ⟨_, _, Exec.iteN_t 2 15 _ _ za _ _ (by rw [a2, a15]; exact hb)
            (Exec.iteN_f 12 10 _ _ za _ _ (by rw [a12, a10]; omega)
              (Exec.iteN_t 10 12 _ _ za _ _ (by rw [a12, a10]; exact hgt) eadd) p23),
            by rw [d1, hxv], d2, d3, by simp⟩
      · push_neg at hvx
        rw [if_neg (fun h => h.2 hvx), add_zero]
        exact ⟨_, _, Exec.iteN_t 2 15 _ _ za _ _ (by rw [a2, a15]; exact hb)
          (Exec.iteN_f 12 10 _ _ za _ _ (by rw [a12, a10]; omega)
            (Exec.iteN_f 10 12 _ _ za _ _ (by rw [a12, a10]; omega) (Exec.skip _) q23) q23),
          rfl, fun _ _ _ => rfl, fun _ _ => rfl, by simp⟩
    · rw [if_neg (fun h => hb h.1), add_zero]
      exact ⟨_, _, Exec.iteN_f 2 15 _ _ za _ _ (by rw [a2, a15]; exact hb) (Exec.skip _) q23,
        rfl, fun _ _ _ => rfl, fun _ _ => rfl, by simp⟩
  obtain ⟨zb, tb, eb, b3, bR, bN, htb⟩ := hmid
  have ec := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 12 12 3) zb trivial
  set zc := eff O (.nadd 12 12 3) zb with hzc
  have cN : ∀ x, x ≠ 12 → zc.N x = zb.N x := fun x a => by
    simp only [hzc, eff]; rw [Function.update_of_ne a]
  have cR : zc.R = zb.R := by simp [hzc, eff]
  refine ⟨zc, _, exec_seqs3 ea eb ec, ⟨?_, ?_, fun x a b c d => ?_, fun y a b => ?_⟩, by simp only [List.length_cons, List.length_nil]; omega⟩
  · simp only [hzc, eff, Function.update_self]
    rw [bN 12 (by omega), bN 3 (by omega), a12, a3]
  · rw [cR, b3, aR, hS.r3]
    have := sum_step (m := m) (fun e => 0 < s0.N (40 + e.val) ∧ e.val ≠ X) (xg f) v hv
    simp only [and_assoc] at this
    rw [this]
  · rw [cN x a, bN x d, aN x b c, hS.fN x a b c d]
  · rw [cR, bR y a b, aR, hS.fR y a b]

theorem sumP_spec (O : Oracle) (s : Mem) (hL : Lay w s) (X : ℕ) (h10 : s.N 10 = X)
    (hx : ∀ e : Fin m, s.R (8 + e.val) = xg f e) :
    ∃ s' t, Exec O 2 3 sumP s s' t ∧
      s'.R 3 = xs f ((Dset s).filter (fun e => e.val ≠ X)) ∧
      (∀ x, x ≠ 12 → x ≠ 14 → x ≠ 15 → x ≠ 20 → s'.N x = s.N x) ∧
      (∀ y, y ≠ 3 → y ≠ 5 → s'.R y = s.R y) ∧ t ≤ m * 16 + 4 := by
  have e0 := exec_block O 2 3 [.rconst 3 0, .nconst 12 0] (by simp [Plain]) s
  set s0 := runB O [.rconst 3 0, .nconst 12 0] s with hs0
  have N0 : ∀ x, x ≠ 12 → s0.N x = s.N x := fun x a => by
    simp only [hs0, runB, eff]; rw [Function.update_of_ne a]
  have R0 : ∀ y, y ≠ 3 → s0.R y = s.R y := fun y a => by
    simp only [hs0, runB, eff]; rw [Function.update_of_ne a]
  obtain ⟨s', t, e, hS, ht⟩ := for_rule O 2 3 12 4 _ 0 m 14 (SI (m := m) f s X)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega), h.fN 3 (by omega) (by omega)
        (by omega) (by omega), hL.z0, hL.z1]; omega)
    (fun i v h => by rw [h.n12]; simp)
    (fun i v h => by rw [h.fN 4 (by omega) (by omega) (by omega) (by omega), hL.hm]; simp)
    (fun i v hi h => sumBody_spec w f O s hL X h10 hx i hi v h) 0 s0 (by omega)
    ⟨by simp [hs0, runB, eff], by simp [hs0, runB, eff], fun x a _ _ _ => N0 x a,
      fun y a _ => R0 y a⟩
  refine ⟨s', _, exec_seqs2 e0 e, ?_, hS.fN, hS.fR, by simp at ht ⊢; omega⟩
  rw [hS.r3, xs]
  congr 1; ext e
  simp [Dset]

end IC52P

end

-- ===== Solutions/IC52V3.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: the flag loop `D := {0, …, K}` -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P IC52

variable {m : ℕ} (w : Fin m → ℝ)

lemma nst14 (O : Oracle) (z : Mem) (k a : ℕ) (h : z.N 14 = a) :
    (∀ x, x ≠ a → (eff O (.nstore 14 k) z).N x = z.N x) ∧ (eff O (.nstore 14 k) z).N a = z.N k ∧
      (eff O (.nstore 14 k) z).R = z.R := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩ <;> simp [eff, h, Function.update_apply] <;> intro h' <;> omega

structure FI (s0 : Mem) (K v : ℕ) (z : Mem) : Prop where
  n17 : z.N 17 = v
  fl : ∀ u, u < v → z.N (40 + u) = if u ≤ K then 1 else 0
  fN : ∀ x, x ≠ 14 → x ≠ 17 → (x < 40 ∨ 40 + v ≤ x) → z.N x = s0.N x
  fR : z.R = s0.R

theorem flagBody_spec (O : Oracle) (s0 : Mem) (hL : Lay w s0) (K : ℕ) (h16 : s0.N 16 = K)
    (v : ℕ) (hv : v < m) (z : Mem) (hF : FI s0 K v z) :
    ∃ z' t, Exec O 2 3 (seqs [block [.nadd 14 5 17], iteN 16 17 (nst 14 2) (nst 14 3), na 17 17 3])
      z z' t ∧ FI s0 K (v + 1) z' ∧ t ≤ 6 := by
  have z2 : z.N 2 = 0 := by rw [hF.fN 2 (by omega) (by omega) (by omega), hL.z0]
  have z3 : z.N 3 = 1 := by rw [hF.fN 3 (by omega) (by omega) (by omega), hL.z1]
  have z5 : z.N 5 = 40 := by rw [hF.fN 5 (by omega) (by omega) (by omega), hL.bf]
  have z16 : z.N 16 = K := by rw [hF.fN 16 (by omega) (by omega) (by omega), h16]
  have ea := exec_block O 2 3 [.nadd 14 5 17] (by simp [Plain]) z
  set za := runB O [.nadd 14 5 17] z with hza
  have aN : ∀ x, x ≠ 14 → za.N x = z.N x := fun x a => by
    simp only [hza, runB, eff]; rw [Function.update_of_ne a]
  have aR : za.R = z.R := by simp [hza, runB, eff]
  have a14 : za.N 14 = 40 + v := by
    simp only [hza, runB, eff]; rw [Function.update_self, z5, hF.n17]
  have a2 : za.N 2 = 0 := by rw [aN 2 (by omega), z2]
  have a3 : za.N 3 = 1 := by rw [aN 3 (by omega), z3]
  have a16 : za.N 16 = K := by rw [aN 16 (by omega), z16]
  have a17 : za.N 17 = v := by rw [aN 17 (by omega), hF.n17]
  have hmid : ∃ zb tb, Exec O 2 3 (iteN 16 17 (nst 14 2) (nst 14 3)) za zb tb ∧
      (∀ x, x ≠ 40 + v → zb.N x = za.N x) ∧ zb.N (40 + v) = (if v ≤ K then 1 else 0) ∧
      zb.R = za.R ∧ tb ≤ 3 := by
    by_cases hk : K < v
    · obtain ⟨sN, sa, sR⟩ := nst14 O za 2 _ a14
      exact ⟨_, _, Exec.iteN_t 16 17 _ _ za _ _ (by rw [a16, a17]; exact hk) (Exec.ins _ za trivial),
        sN, by rw [sa, a2, if_neg (by omega)], sR, by omega⟩
    · obtain ⟨sN, sa, sR⟩ := nst14 O za 3 _ a14
      exact ⟨_, _, Exec.iteN_f 16 17 _ _ za _ _ (by rw [a16, a17]; exact hk) (Exec.ins _ za trivial)
        (by rw [sN 2 (by omega), sN 3 (by omega), a2, a3]; omega),
        sN, by rw [sa, a3, if_pos (by omega)], sR, by omega⟩
  obtain ⟨zb, tb, eb, bN, bv, bR, htb⟩ := hmid
  have ec := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 17 17 3) zb trivial
  set zc := eff O (.nadd 17 17 3) zb with hzc
  have cN : ∀ x, x ≠ 17 → zc.N x = zb.N x := fun x a => by
    simp only [hzc, eff]; rw [Function.update_of_ne a]
  have cR : zc.R = zb.R := by simp [hzc, eff]
  refine ⟨zc, _, exec_seqs3 ea eb ec, ⟨?_, fun u hu => ?_, fun x a b c => ?_, ?_⟩,
    by simp only [List.length_cons, List.length_nil]; omega⟩
  · simp only [hzc, eff, Function.update_self]
    rw [bN 17 (by omega), bN 3 (by omega), a17, a3]
  · rw [cN _ (by omega)]
    by_cases huv : u = v
    · subst huv; exact bv
    · rw [bN _ (by omega), aN _ (by omega), hF.fl u (by omega)]
  · rw [cN x b, bN x (by omega), aN x a, hF.fN x a b (by omega)]
  · rw [cR, bR, aR, hF.fR]

theorem flagP_spec (O : Oracle) (s : Mem) (hL : Lay w s) (K : ℕ) (h16 : s.N 16 = K) :
    ∃ s' t, Exec O 2 3 flagP s s' t ∧
      (∀ u, u < m → s'.N (40 + u) = if u ≤ K then 1 else 0) ∧
      (∀ x, x ≠ 14 → x ≠ 17 → (x < 40 ∨ 40 + m ≤ x) → s'.N x = s.N x) ∧
      s'.R = s.R ∧ t ≤ m * 8 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 17 0) s trivial
  set s0 := eff O (.nconst 17 0) s with hs0
  have N0 : ∀ x, x ≠ 17 → s0.N x = s.N x := fun x a => by
    simp only [hs0, eff]; rw [Function.update_of_ne a]
  obtain ⟨s', t, e, hF, ht⟩ := for_rule O 2 3 17 4 _ 0 m 6 (FI s K)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega), h.fN 3 (by omega) (by omega) (by omega),
        hL.z0, hL.z1]; omega)
    (fun i v h => by rw [h.n17]; simp)
    (fun i v h => by rw [h.fN 4 (by omega) (by omega) (by omega), hL.hm]; simp)
    (fun i v hi h => flagBody_spec w O s hL K h16 i hi v h) 0 s0 (by omega)
    ⟨by simp [hs0, eff], fun u hu => absurd hu (by omega), fun x a b _ => N0 x b,
      by simp [hs0, eff]⟩
  exact ⟨s', _, exec_seqs2 e0 e, hF.fl, fun x a b c => hF.fN x a b c, hF.fR,
    by simp at ht ⊢; omega⟩

lemma dset_flags (s : Mem) (K : ℕ) (h : ∀ u, u < m → s.N (40 + u) = if u ≤ K then 1 else 0) :
    Dset (m := m) s = Lp (K + 1) := by
  ext e
  simp only [Dset, Lp, Finset.mem_filter, Finset.mem_univ, true_and, h e.val e.2]
  split_ifs with h1 <;> simp <;> omega

end IC52P

end

-- ===== Solutions/IC52V4.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: one shrink step and the shrink loop -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P IC52

variable {m : ℕ} (w : Fin m → ℝ) (f : Finset (Fin m) → ℝ)

lemma exec_seqs6b {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 : Code} {s s1 s2 s3 s4 s5 s6 : Mem}
    {t1 t2 t3 t4 t5 t6 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6]) s s6 (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0)))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (exec_seq' h6 (Exec.skip _))))))

/-- invariant of the shrink loop for the element `K` -/
structure HI (s0 : Mem) (K c : ℕ) (z : Mem) : Prop where
  n16 : z.N 16 = K
  n19 : z.N 19 = c
  dset : Dset (m := m) z = shrink f K c
  fN : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 19 → x ≠ 20 →
    (x < 40 ∨ 40 + m + m ≤ x) → z.N x = s0.N x
  fR : ∀ y, y ≠ 2 → y ≠ 3 → y ≠ 5 → z.R y = s0.R y

lemma dset_filter (z : Mem) (X : ℕ) (hX : X < m) (h14 : z.N 14 = 40 + X) :
    Dset (m := m) (eff (valueOracle f) (.nstore 14 2) z) =
      (Dset (m := m) z).filter (fun e => e.val ≠ X) ∨ z.N 2 ≠ 0 := by
  by_cases h2 : z.N 2 = 0
  · left
    ext e
    simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, eff, h14, Function.update_apply]
    by_cases he : 40 + e.val = 40 + X
    · rw [if_pos he, h2]; simp; omega
    · rw [if_neg he]; simp; omega
  · exact Or.inr h2

theorem shrBody_spec (s0 : Mem) (hL0 : Lay w s0) (hx : ∀ e : Fin m, s0.R (8 + e.val) = xg f e)
    (K : ℕ) (hK : K < m) (c : ℕ) (hc : c < K) (z : Mem) (hH : HI f s0 K c z) :
    ∃ z' t, Exec (valueOracle f) 2 3 shrBody z z' t ∧ HI f s0 K (c + 1) z' ∧ t ≤ m * 33 + 17 := by
  set O := valueOracle f
  have hL : Lay w z := lay_keep w hL0 (fun x a b => hH.fN x (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    (fun y hy => hH.fR y (by omega) (by omega) (by omega))
  set X := K - 1 - c with hXd
  have hXm : X < m := by omega
  -- the index block
  have e1 := exec_block O 2 3 [.nsub 10 16 3, .nsub 10 10 19, .nadd 11 4 2] (by simp [Plain]) z
  set z1 := runB O [.nsub 10 16 3, .nsub 10 10 19, .nadd 11 4 2] z with hz1
  have N1 : ∀ x, x ≠ 10 → x ≠ 11 → z1.N x = z.N x := fun x a b => by
    simp only [hz1, runB, eff]
    rw [Function.update_of_ne b, Function.update_of_ne a, Function.update_of_ne a]
  have R1 : z1.R = z.R := by simp [hz1, runB, eff]
  have z10 : z1.N 10 = X := by
    simp only [hz1, runB, eff, Function.update_apply]
    simp [hH.n16, hL.z1, hH.n19, hXd]
  have z11 : z1.N 11 = m := by
    simp only [hz1, runB, eff]
    rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hL.hm, hL.z0]; simp
  have hL1 : Lay w z1 := lay_keep w hL (fun x a b => N1 x (by omega) (by omega)) (fun y _ => by rw [R1])
  have fl1 : ∀ v, z1.N (40 + v) = z.N (40 + v) := fun v => N1 _ (by omega) (by omega)
  -- build
  obtain ⟨z2, t2, e2, hL2, h13, hlist, fr2, R2, ht2⟩ := build_spec w O z1 hL1 X m z10 z11
  -- query
  have e3 := Exec.ins (O := O) (a := 2) (b := 3) (.oracle 2 6 13) z2 trivial
  set z3 := eff O (.oracle 2 6 13) z2 with hz3
  set Q := (Dset (m := m) z).filter (fun e => e.val ≠ X) with hQ
  have r32 : z3.R 2 = f Q := by
    apply qry_val
    intro e
    simp only [List.mem_ofFn, hL2.qb]
    have := hlist e.val
    constructor
    · rintro ⟨t, ht⟩
      have h := (this.1 ⟨t.val, t.2, ht⟩).2
      rcases h with ⟨h1, h2⟩ | h
      · simp only [hQ, Dset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [← fl1]; exact h1, h2⟩
      · exact absurd h (by omega)
    · intro he
      simp only [hQ, Dset, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨j, hj, hj2⟩ := this.2 ⟨e.2, Or.inl ⟨by rw [fl1]; exact he.1, he.2⟩⟩
      exact ⟨⟨j, hj⟩, hj2⟩
  have N3 : z3.N = z2.N := by simp [hz3, eff]
  have R3 : ∀ y, y ≠ 2 → z3.R y = z2.R y := fun y a => by
    simp only [hz3, eff]; rw [Function.update_of_ne a]
  have fr3 : ∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → (x < 40 + m ∨ 40 + m + m ≤ x) →
      z3.N x = z1.N x := fun x a b c d e => by rw [N3, fr2 x a b c d e]
  have hL3 : Lay w z3 := lay_keep w hL2 (fun x _ _ => by rw [N3])
    (fun y hy => R3 y (by rcases hy with hy | hy <;> omega))
  have z3_10 : z3.N 10 = X := by rw [fr3 10 (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)), z10]
  have hx3 : ∀ e : Fin m, z3.R (8 + e.val) = xg f e := fun e => by
    rw [R3 _ (by omega), R2, R1, hH.fR _ (by omega) (by omega) (by omega), hx e]
  have dset3 : Dset (m := m) z3 = Dset (m := m) z := by
    ext e; simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fr3 _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), fl1]
  -- sum
  obtain ⟨z4, t4, e4, r43, fN4, fR4, ht4⟩ := sumP_spec w f O z3 hL3 X z3_10 hx3
  rw [dset3] at r43
  have r42 : z4.R 2 = f Q := by rw [fR4 2 (by omega) (by omega), r32]
  have z4_2 : z4.N 2 = 0 := by rw [fN4 2 (by omega) (by omega) (by omega) (by omega), hL3.z0]
  have z4_3 : z4.N 3 = 1 := by rw [fN4 3 (by omega) (by omega) (by omega) (by omega), hL3.z1]
  have z4_5 : z4.N 5 = 40 := by rw [fN4 5 (by omega) (by omega) (by omega) (by omega), hL3.bf]
  have z4_10 : z4.N 10 = X := by rw [fN4 10 (by omega) (by omega) (by omega) (by omega), z3_10]
  have fl4 : ∀ v, v < m → z4.N (40 + v) = z.N (40 + v) := fun v hv => by
    rw [fN4 _ (by omega) (by omega) (by omega) (by omega), fr3 _ (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega)), fl1]
  have dset4 : Dset (m := m) z4 = Dset (m := m) z := by
    ext e; simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]; rw [fl4 _ e.2]
  -- the test
  have hmid : ∃ z5 t5, Exec O 2 3 (iteR 3 2 skip (block [.nadd 14 5 10, .nstore 14 2])) z4 z5 t5 ∧
      Dset (m := m) z5 = shrink f K (c + 1) ∧ z5.R = z4.R ∧
      (∀ x, x ≠ 14 → (x < 40 ∨ 40 + m ≤ x) → z5.N x = z4.N x) ∧ t5 ≤ 4 := by
    have hsh : shrink f K (c + 1) = if xs f Q < f Q then shrink f K c else Q := by
      rw [shrink, hQ, hH.dset]
    by_cases hlt : xs f Q < f Q
    · refine ⟨z4, _, Exec.iteR_t 3 2 _ _ z4 _ _ (by rw [r43, r42]; exact hlt) (Exec.skip _),
        by rw [hsh, if_pos hlt, dset4, hH.dset], rfl, fun _ _ _ => rfl, by omega⟩
    · have eb := exec_block O 2 3 [.nadd 14 5 10, .nstore 14 2] (by simp [Plain]) z4
      set z5 := runB O [.nadd 14 5 10, .nstore 14 2] z4 with hz5
      have ea := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 14 5 10) z4 trivial
      set za := eff O (.nadd 14 5 10) z4 with hza
      have a14 : za.N 14 = 40 + X := by simp only [hza, eff, Function.update_self, z4_5, z4_10]
      have a2 : za.N 2 = 0 := by simp only [hza, eff]; rw [Function.update_of_ne (by omega), z4_2]
      have h5 : z5 = eff O (.nstore 14 2) za := by simp [hz5, hza, runB]
      obtain ⟨sN, sa, sR⟩ := nst14 O za 2 _ a14
      have aN : ∀ x, x ≠ 14 → za.N x = z4.N x := fun x a => by
        simp only [hza, eff]; rw [Function.update_of_ne a]
      refine ⟨z5, _, Exec.iteR_f 3 2 _ _ z4 _ _ (by rw [r43, r42]; exact hlt) eb ?_, ?_, ?_,
        fun x a b => ?_, by simp⟩
      · rw [h5, sN 2 (by omega), sN 3 (by omega), a2, aN 3 (by omega), z4_3]; omega
      · rw [hsh, if_neg hlt, h5]
        rcases dset_filter f za X hXm a14 with h | h
        · rw [h]; congr 1
          ext e; simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [aN _ (by omega), fl4 _ e.2]
        · exact absurd a2 h
      · rw [h5, sR]; simp [hza, eff]
      · rw [h5, sN x (by omega), aN x a]
  obtain ⟨z5, t5, e5, d5, R5, N5, ht5⟩ := hmid
  have e6 := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 19 19 3) z5 trivial
  set z6 := eff O (.nadd 19 19 3) z5 with hz6
  have N6 : ∀ x, x ≠ 19 → z6.N x = z5.N x := fun x a => by
    simp only [hz6, eff]; rw [Function.update_of_ne a]
  have R6 : z6.R = z5.R := by simp [hz6, eff]
  -- the frame of `z6` relative to `z`
  have fr : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 19 → x ≠ 20 →
      (x < 40 ∨ 40 + m + m ≤ x) → z6.N x = z.N x := fun x a b c d e g h i j => by
    rw [N6 x h, N5 x e (by omega), fN4 x c e g i, fr3 x c d e g (by omega), N1 x a b]
  refine ⟨z6, _, exec_seqs6b e1 e2 e3 e4 e5 e6, ⟨?_, ?_, ?_, fun x a b c d e g h i j => ?_,
    fun y a b c => ?_⟩, ?_⟩
  · rw [fr 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)), hH.n16]
  · simp only [hz6, eff, Function.update_self]
    rw [N5 19 (by omega) (by omega), fN4 19 (by omega) (by omega) (by omega) (by omega),
      fr3 19 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      N1 19 (by omega) (by omega), hH.n19, N5 3 (by omega) (by omega), z4_3]
  · rw [← d5]; ext e; simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [N6 _ (by omega)]
  · rw [fr x a b c d e g h i j, hH.fN x a b c d e g h i j]
  · rw [R6, R5, fR4 y b c, R3 y a, R2, R1, hH.fR y a b c]
  · simp only [List.length_cons, List.length_nil] at *; omega

end IC52P

end

-- ===== Solutions/IC52V6.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: recording the row of `K` in the relation matrix -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P IC52

variable {m : ℕ} (w : Fin m → ℝ)

lemma half_eff (O : Oracle) (z : Mem) (i j A : ℕ) (hi : i ≠ 14) (hj : j ≠ 14)
    (hA : z.N 7 + z.N i + z.N j = A) (h3 : z.N 3 = 1) (hA14 : 14 < A) :
    (∀ x, x ≠ 14 → x ≠ A → (runB O [.nadd 14 7 i, .nadd 14 14 j, .nstore 14 3] z).N x = z.N x) ∧
    (runB O [.nadd 14 7 i, .nadd 14 14 j, .nstore 14 3] z).N A = 1 ∧
    (runB O [.nadd 14 7 i, .nadd 14 14 j, .nstore 14 3] z).R = z.R := by
  refine ⟨fun x a b => ?_, ?_, ?_⟩ <;>
    simp only [runB, eff, Function.update_apply] <;> split_ifs <;> omega

lemma setb_eff (O : Oracle) (z : Mem) (K v : ℕ) (h7 : z.N 7 = 40 + m + m) (h23 : z.N 23 = K * m)
    (h17 : z.N 17 = v) (h24 : z.N 24 = v * m) (h16 : z.N 16 = K) (h3 : z.N 3 = 1) :
    (∀ x, x ≠ 14 → x ≠ RMa m K v → x ≠ RMa m v K →
      (runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3, .nadd 14 7 24, .nadd 14 14 16,
        .nstore 14 3] z).N x = z.N x) ∧
    (runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3, .nadd 14 7 24, .nadd 14 14 16,
        .nstore 14 3] z).N (RMa m K v) = 1 ∧
    (runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3, .nadd 14 7 24, .nadd 14 14 16,
        .nstore 14 3] z).N (RMa m v K) = 1 ∧
    (runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3, .nadd 14 7 24, .nadd 14 14 16,
        .nstore 14 3] z).R = z.R := by
  have hsplit : runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3, .nadd 14 7 24, .nadd 14 14 16,
      .nstore 14 3] z = runB O [.nadd 14 7 24, .nadd 14 14 16, .nstore 14 3]
        (runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3] z) := rfl
  rw [hsplit]
  have rlo : ∀ a b, 40 + m + m ≤ RMa m a b := fun a b => by unfold RMa; omega
  obtain ⟨p1, p2, p3⟩ := half_eff O z 23 17 (RMa m K v) (by omega) (by omega)
    (by rw [h7, h23, h17]) h3 (by have := rlo K v; omega)
  set z1 := runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3] z
  have g : ∀ x, x < 40 → x ≠ 14 → z1.N x = z.N x := fun x hx h14 =>
    p1 x h14 (by have := rlo K v; omega)
  obtain ⟨q1, q2, q3⟩ := half_eff O z1 24 16 (RMa m v K) (by omega) (by omega)
    (by rw [g 7 (by omega) (by omega), g 24 (by omega) (by omega), g 16 (by omega) (by omega),
      h7, h24, h16]) (by rw [g 3 (by omega) (by omega), h3]) (by have := rlo v K; omega)
  refine ⟨fun x a b c => by rw [q1 x a c, p1 x a b], ?_, q2, by rw [q3, p3]⟩
  by_cases he : RMa m K v = RMa m v K
  · rw [he]; exact q2
  · rw [q1 _ (by have := rlo K v; omega) he, p2]

/-- invariant of the recording loop -/
structure RI (s0 : Mem) (K v : ℕ) (z : Mem) : Prop where
  n17 : z.N 17 = v
  n24 : z.N 24 = v * m
  rm : ∀ a < m, ∀ b < m, z.N (RMa m a b) =
    if (a = K ∧ b < v ∧ 0 < s0.N (40 + b)) ∨ (b = K ∧ a < v ∧ 0 < s0.N (40 + a)) then 1
    else s0.N (RMa m a b)
  fN : ∀ x, x ≠ 14 → x ≠ 15 → x ≠ 17 → x ≠ 24 → (x < 40 + m + m ∨ 40 + m + m + m * m ≤ x) →
    z.N x = s0.N x
  fR : z.R = s0.R

theorem recBody_spec (O : Oracle) (s0 : Mem) (hL : Lay w s0) (K : ℕ) (hK : K < m)
    (h16 : s0.N 16 = K) (h23 : s0.N 23 = K * m) (v : ℕ) (hv : v < m) (z : Mem)
    (hI : RI (m := m) s0 K v z) :
    ∃ z' t, Exec O 2 3 (seqs [block [.nadd 14 5 17, .nload 15 14], iteN 2 15 setBoth skip,
      block [.nadd 17 17 3, .nadd 24 24 4]]) z z' t ∧ RI (m := m) s0 K (v + 1) z' ∧ t ≤ 12 := by
  have fz : ∀ x, x < 40 + m + m → x ≠ 14 → x ≠ 15 → x ≠ 17 → x ≠ 24 → z.N x = s0.N x :=
    fun x hx a b c d => hI.fN x a b c d (Or.inl hx)
  have z2 : z.N 2 = 0 := by rw [fz 2 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z0]
  have z3 : z.N 3 = 1 := by rw [fz 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  have z4 : z.N 4 = m := by rw [fz 4 (by omega) (by omega) (by omega) (by omega) (by omega), hL.hm]
  have z5 : z.N 5 = 40 := by rw [fz 5 (by omega) (by omega) (by omega) (by omega) (by omega), hL.bf]
  have z7 : z.N 7 = 40 + m + m := by
    rw [fz 7 (by omega) (by omega) (by omega) (by omega) (by omega), hL.rm]
  have z16 : z.N 16 = K := by rw [fz 16 (by omega) (by omega) (by omega) (by omega) (by omega), h16]
  have z23 : z.N 23 = K * m := by
    rw [fz 23 (by omega) (by omega) (by omega) (by omega) (by omega), h23]
  have ea := exec_block O 2 3 [.nadd 14 5 17, .nload 15 14] (by simp [Plain]) z
  set za := runB O [.nadd 14 5 17, .nload 15 14] z with hza
  have aN : ∀ x, x ≠ 14 → x ≠ 15 → za.N x = z.N x := fun x a b => by
    simp only [hza, runB, eff]; rw [Function.update_of_ne b, Function.update_of_ne a]
  have aR : za.R = z.R := by simp [hza, runB, eff]
  have a15 : za.N 15 = s0.N (40 + v) := by
    simp only [hza, runB, eff]
    rw [Function.update_self, Function.update_self, z5, hI.n17, Function.update_of_ne (by omega),
      fz _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have a2 : za.N 2 = 0 := by rw [aN 2 (by omega) (by omega), z2]
  have a3 : za.N 3 = 1 := by rw [aN 3 (by omega) (by omega), z3]
  have hmid : ∃ zb tb, Exec O 2 3 (iteN 2 15 setBoth skip) za zb tb ∧
      (∀ x, x ≠ 14 → x ≠ RMa m K v → x ≠ RMa m v K → zb.N x = za.N x) ∧
      (0 < s0.N (40 + v) → zb.N (RMa m K v) = 1 ∧ zb.N (RMa m v K) = 1) ∧
      (¬ 0 < s0.N (40 + v) → zb = za) ∧ zb.R = za.R ∧ tb ≤ 7 := by
    by_cases hb : 0 < s0.N (40 + v)
    · obtain ⟨d1, d2, d3, d4⟩ := setb_eff O za K v (by rw [aN 7 (by omega) (by omega), z7])
        (by rw [aN 23 (by omega) (by omega), z23]) (by rw [aN 17 (by omega) (by omega), hI.n17])
        (by rw [aN 24 (by omega) (by omega), hI.n24]) (by rw [aN 16 (by omega) (by omega), z16]) a3
      exact ⟨_, _, Exec.iteN_t 2 15 _ _ za _ _ (by rw [a2, a15]; exact hb)
        (exec_block O 2 3 _ (by simp [Plain]) za), d1, fun _ => ⟨d2, d3⟩, fun h => absurd hb h, d4,
        by simp⟩
    · exact ⟨za, _, Exec.iteN_f 2 15 _ _ za _ _ (by rw [a2, a15]; exact hb) (Exec.skip _)
        (by rw [a2, a3]; omega), fun _ _ _ _ => rfl, fun h => absurd h hb, fun _ => rfl, rfl,
        by omega⟩
  obtain ⟨zb, tb, eb, bN, bset, bsk, bR, htb⟩ := hmid
  have ec := exec_block O 2 3 [.nadd 17 17 3, .nadd 24 24 4] (by simp [Plain]) zb
  set zc := runB O [.nadd 17 17 3, .nadd 24 24 4] zb with hzc
  have cN : ∀ x, x ≠ 17 → x ≠ 24 → zc.N x = zb.N x := fun x a b => by
    simp only [hzc, runB, eff]; rw [Function.update_of_ne b, Function.update_of_ne a]
  have cR : zc.R = zb.R := by simp [hzc, runB, eff]
  have rlo : ∀ a b, 40 + m + m ≤ RMa m a b := fun a b => by unfold RMa; omega
  have b_of : ∀ x, x ≠ 14 → x ≠ RMa m K v → x ≠ RMa m v K → x ≠ 15 → zb.N x = z.N x :=
    fun x a b c d => by rw [bN x a b c, aN x a d]
  refine ⟨zc, _, exec_seqs3 ea eb ec, ⟨?_, ?_, fun a ha b hb => ?_, fun x a b c d e => ?_, ?_⟩,
    by simp only [List.length_cons, List.length_nil]; omega⟩
  · simp only [hzc, runB, eff]
    rw [Function.update_of_ne (by omega), Function.update_self, b_of 17 (by omega)
      (by have := rlo K v; omega) (by have := rlo v K; omega) (by omega),
      b_of 3 (by omega) (by have := rlo K v; omega) (by have := rlo v K; omega) (by omega), hI.n17, z3]
  · simp only [hzc, runB, eff]
    rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      b_of 24 (by omega) (by have := rlo K v; omega) (by have := rlo v K; omega) (by omega),
      b_of 4 (by omega) (by have := rlo K v; omega) (by have := rlo v K; omega) (by omega),
      hI.n24, z4, Nat.succ_mul]
  · have hc : zc.N (RMa m a b) = zb.N (RMa m a b) :=
      cN _ (by have := rlo a b; omega) (by have := rlo a b; omega)
    rw [hc]
    have hcond : ∀ a b : ℕ, ¬ 0 < s0.N (40 + v) →
        (((a = K ∧ b < v + 1 ∧ 0 < s0.N (40 + b)) ∨ (b = K ∧ a < v + 1 ∧ 0 < s0.N (40 + a))) ↔
        ((a = K ∧ b < v ∧ 0 < s0.N (40 + b)) ∨ (b = K ∧ a < v ∧ 0 < s0.N (40 + a)))) := by
      intro a b hfl
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · refine Or.inl ⟨h1, ?_, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact h
          · exact absurd (h ▸ h3) hfl
        · refine Or.inr ⟨h1, ?_, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact h
          · exact absurd (h ▸ h3) hfl
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact Or.inl ⟨h1, by omega, h3⟩
        · exact Or.inr ⟨h1, by omega, h3⟩
    by_cases hfl : 0 < s0.N (40 + v)
    · by_cases hab : (a = K ∧ b = v) ∨ (a = v ∧ b = K)
      · rw [if_pos (by rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
                       · left; exact ⟨h1, by omega, h2 ▸ hfl⟩
                       · right; exact ⟨h2, by omega, h1 ▸ hfl⟩)]
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1 h2; exact (bset hfl).1
        · subst h1 h2; exact (bset hfl).2
      · have hne1 : RMa m a b ≠ RMa m K v := fun h => hab (Or.inl (rma_inj hb hv h))
        have hne2 : RMa m a b ≠ RMa m v K := fun h => hab (Or.inr (rma_inj hb hK h))
        rw [b_of _ (by have := rlo a b; omega) hne1 hne2 (by have := rlo a b; omega),
          hI.rm a ha b hb]
        push_neg at hab
        apply if_congr _ rfl rfl
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨h1, by have := hab.1 h1; omega, h3⟩
          · exact Or.inr ⟨h1, by have := hab.2; omega, h3⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨h1, by omega, h3⟩
          · exact Or.inr ⟨h1, by omega, h3⟩
    · rw [bsk hfl, aN _ (by have := rlo a b; omega) (by have := rlo a b; omega), hI.rm a ha b hb]
      exact (if_congr (hcond a b hfl) rfl rfl).symm
  · have hx := e
    rw [cN x c d]
    by_cases h1 : x = RMa m K v
    · exfalso; have := rlo K v; have := rma_hi (m := m) hK hv; omega
    by_cases h2 : x = RMa m v K
    · exfalso; have := rlo v K; have := rma_hi (m := m) hv hK; omega
    rw [b_of x a h1 h2 b, hI.fN x a b c d e]
  · rw [cR, bR, aR, hI.fR]

end IC52P

end

-- ===== Solutions/IC52V7.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: the record loop, the shrink loop and the dependence phase -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P IC52

variable {m : ℕ} (w : Fin m → ℝ) (f : Finset (Fin m) → ℝ)

theorem recP_spec (O : Oracle) (s : Mem) (hL : Lay w s) (K : ℕ) (hK : K < m)
    (h16 : s.N 16 = K) (h23 : s.N 23 = K * m) :
    ∃ s' t, Exec O 2 3 recP s s' t ∧ RI (m := m) s K m s' ∧ t ≤ m * 14 + 4 := by
  have e0 := exec_block O 2 3 [.nconst 17 0, .nconst 24 0] (by simp [Plain]) s
  set s0 := runB O [.nconst 17 0, .nconst 24 0] s with hs0
  have N0 : ∀ x, x ≠ 17 → x ≠ 24 → s0.N x = s.N x := fun x a b => by
    simp only [hs0, runB, eff]; rw [Function.update_of_ne b, Function.update_of_ne a]
  have rlo : ∀ a b, 40 + m + m ≤ RMa m a b := fun a b => by unfold RMa; omega
  obtain ⟨s', t, e, hI, ht⟩ := for_rule O 2 3 17 4 _ 0 m 12 (RI (m := m) s K)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
        h.fN 3 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.z0, hL.z1]
      omega)
    (fun i v h => by rw [h.n17]; simp)
    (fun i v h => by
      rw [h.fN 4 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.hm]; simp)
    (fun i v hi h => recBody_spec w O s hL K hK h16 h23 i hi v h) 0 s0 (by omega)
    ⟨by simp [hs0, runB, eff], by simp [hs0, runB, eff],
      fun a _ b _ => by
        rw [if_neg (by omega), N0 _ (by have := rlo a b; omega) (by have := rlo a b; omega)],
      fun x _ _ c d _ => N0 x c d, by simp [hs0, runB, eff]⟩
  exact ⟨s', _, exec_seqs2 e0 e, hI, by simp at ht ⊢; omega⟩

theorem shrLoop_spec (s0 : Mem) (hL0 : Lay w s0) (hx : ∀ e : Fin m, s0.R (8 + e.val) = xg f e)
    (K : ℕ) (hK : K < m) (z : Mem) (hH : HI f s0 K 0 z) :
    ∃ z' t, Exec (valueOracle f) 2 3 (whileN 19 16 shrBody) z z' t ∧ HI f s0 K K z' ∧
      t ≤ K * (m * 33 + 19) + 2 := by
  obtain ⟨z', t, e, hH', ht⟩ := for_rule (valueOracle f) 2 3 19 16 _ 0 K (m * 33 + 17)
    (HI f s0 K)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (Or.inl (by omega)), h.fN 3 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), hL0.z0, hL0.z1]; omega)
    (fun i v h => by rw [h.n19]; simp)
    (fun i v h => by rw [h.n16]; simp)
    (fun i v hi h => shrBody_spec w f s0 hL0 hx K hK i hi v h) 0 z (by omega) hH
  exact ⟨z', t, e, hH', by simp at ht; omega⟩

/-- invariant of the dependence phase -/
structure DI (K : ℕ) (z : Mem) : Prop where
  lay : Lay w z
  xv : ∀ e : Fin m, z.R (8 + e.val) = xg f e
  n16 : z.N 16 = K
  n23 : z.N 23 = K * m
  rm : ∀ a b : Fin m, z.N (RMa m a.val b.val) =
    if (a.val < K ∧ b ∈ Mk f a.val) ∨ (b.val < K ∧ a ∈ Mk f b.val) then 1 else 0

lemma shrink_zero (K : ℕ) : shrink f K 0 = Lp (m := m) (K + 1) := by rw [shrink]

lemma cond_step (M : ℕ → Finset (Fin m)) (K : ℕ) (a b : Fin m) :
    (if (a.val = K ∧ b.val < m ∧ b ∈ M K) ∨ (b.val = K ∧ a.val < m ∧ a ∈ M K) then (1 : ℕ)
      else if (a.val < K ∧ b ∈ M a.val) ∨ (b.val < K ∧ a ∈ M b.val) then 1 else 0) =
    if (a.val < K + 1 ∧ b ∈ M a.val) ∨ (b.val < K + 1 ∧ a ∈ M b.val) then 1 else 0 := by
  have key : ((a.val = K ∧ b.val < m ∧ b ∈ M K) ∨ (b.val = K ∧ a.val < m ∧ a ∈ M K)) ∨
      ((a.val < K ∧ b ∈ M a.val) ∨ (b.val < K ∧ a ∈ M b.val)) ↔
      (a.val < K + 1 ∧ b ∈ M a.val) ∨ (b.val < K + 1 ∧ a ∈ M b.val) := by
    constructor
    · rintro ((⟨h1, _, h3⟩ | ⟨h1, _, h3⟩) | (⟨h1, h3⟩ | ⟨h1, h3⟩))
      · exact Or.inl ⟨by omega, h1 ▸ h3⟩
      · exact Or.inr ⟨by omega, h1 ▸ h3⟩
      · exact Or.inl ⟨by omega, h3⟩
      · exact Or.inr ⟨by omega, h3⟩
    · rintro (⟨h1, h3⟩ | ⟨h1, h3⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact Or.inr (Or.inl ⟨h, h3⟩)
        · exact Or.inl (Or.inl ⟨h, b.2, h ▸ h3⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact Or.inr (Or.inr ⟨h, h3⟩)
        · exact Or.inl (Or.inr ⟨h, a.2, h ▸ h3⟩)
  by_cases h1 : (a.val = K ∧ b.val < m ∧ b ∈ M K) ∨ (b.val = K ∧ a.val < m ∧ a ∈ M K)
  · rw [if_pos h1, if_pos (key.1 (Or.inl h1))]
  · rw [if_neg h1]
    by_cases h2 : (a.val < K ∧ b ∈ M a.val) ∨ (b.val < K ∧ a ∈ M b.val)
    · rw [if_pos h2, if_pos (key.1 (Or.inr h2))]
    · rw [if_neg h2, if_neg (fun h => (key.2 h).elim h1 h2)]

theorem depBody_spec (K : ℕ) (hK : K < m) (z : Mem) (hD : DI w f K z) :
    ∃ z' t, Exec (valueOracle f) 2 3 depBody z z' t ∧ DI w f (K + 1) z' ∧
      t ≤ m * (m * 33 + 41) + 12 := by
  set O := valueOracle f
  have rlo : ∀ a b, 40 + m + m ≤ RMa m a b := fun a b => by unfold RMa; omega
  have hL := hD.lay
  -- flags
  obtain ⟨z1, t1, e1, fl1, fN1, fR1, ht1⟩ := flagP_spec w O z hL K hD.n16
  have hL1 : Lay w z1 := lay_keep w hL (fun x a b => fN1 x (by omega) (by omega) (Or.inl (by omega)))
    (fun y _ => by rw [fR1])
  -- c := 0
  have e2 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 19 0) z1 trivial
  set z2 := eff O (.nconst 19 0) z1 with hz2
  have N2 : ∀ x, x ≠ 19 → z2.N x = z1.N x := fun x a => by
    simp only [hz2, eff]; rw [Function.update_of_ne a]
  have R2 : z2.R = z1.R := by simp [hz2, eff]
  have hL2 : Lay w z2 := lay_keep w hL1 (fun x a b => N2 x (by omega)) (fun y _ => by rw [R2])
  have hx2 : ∀ e : Fin m, z2.R (8 + e.val) = xg f e := fun e => by rw [R2, fR1, hD.xv]
  have z2_16 : z2.N 16 = K := by
    rw [N2 16 (by omega), fN1 16 (by omega) (by omega) (Or.inl (by omega)), hD.n16]
  have H0 : HI f z2 K 0 z2 := ⟨z2_16, by simp [hz2, eff], by
    rw [shrink_zero, ← dset_flags z2 K (fun u hu => by rw [N2 _ (by omega), fl1 u hu])],
    fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  -- shrink loop
  obtain ⟨z3, t3, e3, H3, ht3⟩ := shrLoop_spec w f z2 hL2 hx2 K hK z2 H0
  have f3 : ∀ x, x < 40 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 19 →
      x ≠ 20 → z3.N x = z2.N x := fun x hx a b c d e g h i =>
    H3.fN x a b c d e g h i (Or.inl hx)
  have hL3 : Lay w z3 := lay_keep w hL2 (fun x a b => f3 x (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun y hy => H3.fR y (by omega) (by omega) (by omega))
  have z3_23 : z3.N 23 = K * m := by
    rw [f3 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), N2 23 (by omega), fN1 23 (by omega) (by omega) (Or.inl (by omega)),
      hD.n23]
  have rm3 : ∀ a b, z3.N (RMa m a b) = z.N (RMa m a b) := fun a b => by
    have := rlo a b
    rw [H3.fN _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega)), N2 _ (by omega), fN1 _ (by omega) (by omega) (Or.inr (by omega))]
  have mk3 : ∀ b : Fin m, 0 < z3.N (40 + b.val) ↔ b ∈ Mk f K := fun b => by
    have := H3.dset
    rw [Mk, ← this]; simp [Dset]
  -- record
  obtain ⟨z4, t4, e4, I4, ht4⟩ := recP_spec w O z3 hL3 K hK H3.n16 z3_23
  have hL4 : Lay w z4 := lay_keep w hL3 (fun x a b => I4.fN x (by omega) (by omega) (by omega)
    (by omega) (Or.inl (by omega))) (fun y _ => by rw [I4.fR])
  -- increments
  have e5 := exec_block O 2 3 [.nadd 16 16 3, .nadd 23 23 4] (by simp [Plain]) z4
  set z5 := runB O [.nadd 16 16 3, .nadd 23 23 4] z4 with hz5
  have N5 : ∀ x, x ≠ 16 → x ≠ 23 → z5.N x = z4.N x := fun x a b => by
    simp only [hz5, runB, eff]; rw [Function.update_of_ne b, Function.update_of_ne a]
  have R5 : z5.R = z4.R := by simp [hz5, runB, eff]
  have z4N : ∀ x, x < 40 → x ≠ 14 → x ≠ 15 → x ≠ 17 → x ≠ 24 → z4.N x = z3.N x :=
    fun x hx a b c d => I4.fN x a b c d (Or.inl (by omega))
  refine ⟨z5, _, exec_seqs5 e1 e2 e3 e4 e5, ⟨?_, fun e => ?_, ?_, ?_, fun a b => ?_⟩, ?_⟩
  · exact lay_keep w hL4 (fun x a b => N5 x (by omega) (by omega)) (fun y _ => by rw [R5])
  · rw [R5, I4.fR, H3.fR _ (by omega) (by omega) (by omega), hx2]
  · simp only [hz5, runB, eff]
    rw [Function.update_of_ne (by omega), Function.update_self, z4N 16 (by omega) (by omega)
      (by omega) (by omega) (by omega), z4N 3 (by omega) (by omega) (by omega) (by omega) (by omega),
      H3.n16, hL3.z1]
  · simp only [hz5, runB, eff, Function.update_self,
      Function.update_of_ne (show (4:ℕ) ≠ 16 by omega), Function.update_of_ne (show (23:ℕ) ≠ 16 by omega)]
    rw [z4N 23 (by omega) (by omega)
      (by omega) (by omega) (by omega), z4N 4 (by omega) (by omega) (by omega) (by omega) (by omega),
      z3_23, hL3.hm, Nat.succ_mul]
  · rw [N5 _ (by have := rlo a.val b.val; omega) (by have := rlo a.val b.val; omega),
      I4.rm a.val a.2 b.val b.2, rm3, hD.rm a b]
    simp only [mk3]
    exact cond_step (Mk f) K a b
  · simp only [List.length_cons, List.length_nil] at *
    have : K * (m * 33 + 19) ≤ m * (m * 33 + 19) := Nat.mul_le_mul_right _ (le_of_lt hK)
    nlinarith

theorem depP_spec (s : Mem) (hL : Lay w s) (hx : ∀ e : Fin m, s.R (8 + e.val) = xg f e)
    (hz : ∀ a b : Fin m, s.N (RMa m a.val b.val) = 0) :
    ∃ s' t, Exec (valueOracle f) 2 3 depP s s' t ∧ DI w f m s' ∧
      t ≤ m * (m * (m * 33 + 41) + 14) + 4 := by
  set O := valueOracle f
  have e0 := exec_block O 2 3 [.nconst 16 0, .nconst 23 0] (by simp [Plain]) s
  set s0 := runB O [.nconst 16 0, .nconst 23 0] s with hs0
  have N0 : ∀ x, x ≠ 16 → x ≠ 23 → s0.N x = s.N x := fun x a b => by
    simp only [hs0, runB, eff]; rw [Function.update_of_ne b, Function.update_of_ne a]
  have R0 : s0.R = s.R := by simp [hs0, runB, eff]
  have rlo : ∀ a b, 40 + m + m ≤ RMa m a b := fun a b => by unfold RMa; omega
  obtain ⟨s', t, e, hD, ht⟩ := for_rule O 2 3 16 4 _ 0 m (m * (m * 33 + 41) + 12) (DI w f)
    (fun i v h => by rw [h.lay.z0, h.lay.z1]; omega)
    (fun i v h => by rw [h.n16]; simp)
    (fun i v h => by rw [h.lay.hm]; simp)
    (fun i v hi h => depBody_spec w f i hi v h) 0 s0 (by omega)
    ⟨lay_keep w hL (fun x a b => N0 x (by omega) (by omega)) (fun y _ => by rw [R0]),
      fun e => by rw [R0, hx], by simp [hs0, runB, eff], by simp [hs0, runB, eff],
      fun a b => by
        rw [N0 _ (by have := rlo a.val b.val; omega) (by have := rlo a.val b.val; omega), hz]
        simp⟩
  rw [Nat.sub_zero, show m * (m * 33 + 41) + 12 + 2 = m * (m * 33 + 41) + 14 by ring] at ht
  exact ⟨s', _, exec_seqs2 e0 e, hD, by simp only [List.length_cons, List.length_nil]; omega⟩

end IC52P

end

-- ===== Solutions/IC52Main.lean =====
section

set_option autoImplicit false

/-! # Corollary 5.2: the main theorem -/

namespace IC52P
open IdentifyControl ICRAM Code IC61P IC54P IC52

lemma time52 (m : ℕ) :
    (10 * m + 25) + ((m * 12 + 5) + ((m * (m * (m * 33 + 41) + 14) + 4) +
      (((2 * (m * m) + 1) * (m * (m * (m * 24 + 7) + 7) + 7) + 3) + ((m * (m * 16 + 15) + 4) +
      ((m * 6 + 92) + 0))))) ≤ m ^ 100000 + 100000 := by
  set Y := m + 1 with hY
  have a1 : 0 < Y := by omega
  have c1 : m ≤ Y := by omega
  have c2 : m * m ≤ Y * Y := Nat.mul_le_mul c1 c1
  have c3 : m * (m * m) ≤ Y * (Y * Y) := Nat.mul_le_mul c1 c2
  have c4 : m * (m * (m * m)) ≤ Y * (Y * (Y * Y)) := Nat.mul_le_mul c1 c3
  have c5 : m * (m * (m * (m * m))) ≤ Y * (Y * (Y * (Y * Y))) := Nat.mul_le_mul c1 c4
  have b1 : Y ≤ Y * Y := Nat.le_mul_of_pos_left Y a1
  have b2 : Y * Y ≤ Y * (Y * Y) := Nat.le_mul_of_pos_left _ a1
  have b3 : Y * (Y * Y) ≤ Y * (Y * (Y * Y)) := Nat.le_mul_of_pos_left _ a1
  have b4 : Y * (Y * (Y * Y)) ≤ Y * (Y * (Y * (Y * Y))) := Nat.le_mul_of_pos_left _ a1
  have e : (10 * m + 25) + ((m * 12 + 5) + ((m * (m * (m * 33 + 41) + 14) + 4) +
      (((2 * (m * m) + 1) * (m * (m * (m * 24 + 7) + 7) + 7) + 3) + ((m * (m * 16 + 15) + 4) +
      ((m * 6 + 92) + 0))))) = 48 * (m * (m * (m * (m * m)))) + 14 * (m * (m * (m * m))) +
      71 * (m * (m * m)) + 78 * (m * m) + 64 * m + 140 := by ring
  have step2 : 48 * (m * (m * (m * (m * m)))) + 14 * (m * (m * (m * m))) +
      71 * (m * (m * m)) + 78 * (m * m) + 64 * m + 140 ≤ 1000 * (Y * (Y * (Y * (Y * Y)))) := by
    omega
  have step3 : 1000 * (Y * (Y * (Y * (Y * Y)))) ≤ m ^ 100000 + 100000 := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have hy : Y ≤ 2 := by omega
      have : Y * (Y * (Y * (Y * Y))) ≤ 2 * (2 * (2 * (2 * 2))) :=
        Nat.mul_le_mul hy (Nat.mul_le_mul hy (Nat.mul_le_mul hy (Nat.mul_le_mul hy hy)))
      omega
    · have hYm : Y ≤ m ^ 2 := by
        have : 2 * m ≤ m * m := Nat.mul_le_mul_right m h
        rw [pow_two]; omega
      have a0 : Y * (Y * (Y * (Y * Y))) ≤ m ^ 2 * (m ^ 2 * (m ^ 2 * (m ^ 2 * m ^ 2))) :=
        Nat.mul_le_mul hYm (Nat.mul_le_mul hYm (Nat.mul_le_mul hYm (Nat.mul_le_mul hYm hYm)))
      have a2 : 2 ^ 10 ≤ m ^ 10 := Nat.pow_le_pow_left h 10
      have c : 1000 * (Y * (Y * (Y * (Y * Y)))) ≤
          m ^ 10 * (m ^ 2 * (m ^ 2 * (m ^ 2 * (m ^ 2 * m ^ 2)))) :=
        Nat.mul_le_mul (by norm_num at a2; omega) a0
      have e2 : m ^ 10 * (m ^ 2 * (m ^ 2 * (m ^ 2 * (m ^ 2 * m ^ 2)))) = m ^ 20 := by ring
      have a3 : m ^ 20 ≤ m ^ 100000 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  omega

theorem main52 : ∃ (P : Program) (c : ℕ), ∀ (m : ℕ) (f : Finset (Fin m) → ℝ),
      PolyContract.IsRankFunction f → ∀ w : Fin m → ℝ,
        HaltsWithin P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) ∧
        IsIdentifying (baseP f)
          (outputSet P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying (baseP f) S' →
          ∑ e ∈ outputSet P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) m,
              w e ≤ ∑ e ∈ S', w e := by
  refine ⟨IC52P.P, 100000, fun m f hf w => ?_⟩
  set O := valueOracle f
  obtain ⟨s1, t1, e1, hL1, hz1, ht1⟩ := pro_spec w O
  obtain ⟨s2, t2, e2, hL2, hx2, hfr2, ht2⟩ := xP_spec w f s1 hL1 hf.2.1
  obtain ⟨s3, t3, e3, hD3, ht3⟩ := depP_spec w f s2 hL2 hx2 (fun a b => by
    have := rma_lo (m := m) a.val b.val
    rw [hfr2 _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)), hz1 _ (by omega)])
  have hL3 := hD3.lay
  have hle3 : ∀ a < m, ∀ b < m, s3.N (RMa m a b) ≤ 1 := fun a ha b hb => by
    have := hD3.rm ⟨a, ha⟩ ⟨b, hb⟩
    rw [this]; split_ifs <;> omega
  have hpos3 : ∀ a b : Fin m, 0 < s3.N (RMa m a.val b.val) ↔ Adj f a b := fun a b => by
    rw [hD3.rm a b]
    by_cases hc : (a.val < m ∧ b ∈ Mk f a.val) ∨ (b.val < m ∧ a ∈ Mk f b.val)
    · rw [if_pos hc]
      simp only [zero_lt_one, true_iff, Adj]
      rcases hc with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
    · rw [if_neg hc]
      simp only [lt_irrefl, false_iff, Adj]
      rintro (h | h)
      · exact hc (Or.inr ⟨b.2, h⟩)
      · exact hc (Or.inl ⟨a.2, h⟩)
  set B := Bset m s3 with hBdef
  have hS3 : Sound2 (Adj f) B s3 := fun a b h =>
    Relation.ReflTransGen.single ((hpos3 a b).1 h)
  have hBa3 : Base2 (Adj f) B s3 := by
    intro a b h
    rcases h with rfl | h
    · exact (hpos3 a a).2 (Or.inl (mk_self hf a))
    · exact (hpos3 a b).2 h
  obtain ⟨s4, t4, e4, hL4, _, _, hS4, hBa4, hT4, _, ht4⟩ :=
    closP_spec2 w O (Adj f) B s3 hL3 hle3 hS3 hBa3 rfl
  set Rr : Fin m → Fin m → Prop := fun a b => 0 < s4.N (RMa m a.val b.val) with hRr
  have h2 : ∀ x y, Relation.ReflTransGen (Adj f) x y → Rr x y := by
    intro x y h
    induction h with
    | refl => exact hBa4 x x (Or.inl rfl)
    | @tail c d _ hcd ih => exact hT4 x.val x.2 d.val d.2 c.val c.2 ih (hBa4 c d (Or.inr hcd))
  have hR : ∀ a b, Rr a b ↔ SameComponent f a b := fun a b =>
    ⟨fun h => rt_same hf (hS4 a b h), fun h => h2 a b (same_rt hf h)⟩
  obtain ⟨s5, t5, e5, hL5, hOB5, ht5⟩ := selP_spec w O s4 hL4 Rr (fun a b => Iff.rfl)
  obtain ⟨s6, t6, e6, hout6, ht6⟩ := IC54P.epi_g O m (40 + m + m + m * m) s5 hL5.z0 hL5.z1 hL5.hm
    hL5.ob (by omega)
  have ex : Exec O 2 3 IC52P.prog (mem0 w) s6 (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0)))))) :=
    exec_seqs6b e1 e2 e3 e4 e5 e6
  have hT : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0))))) ≤ m ^ 100000 + 100000 := by
    have := time52 m
    omega
  obtain ⟨hH, hN⟩ := run_program O 2 3 IC52P.prog (weightInput w).1 (weightInput w).2 s6 _ _ ex hT
  set S := outputSet IC52P.P O (weightInput w).1 (weightInput w).2 (m ^ 100000 + 100000) m with hSdef
  have hS : ∀ e, e ∈ S ↔ ¬ IC54.Top Rr w e := by
    intro e
    rw [hSdef]
    simp only [outputSet, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold IC52P.P; rw [hN, hout6 e.1 e.2]
    rw [← (hOB5 e).2]
    exact ⟨fun h => Nat.pos_of_ne_zero h, fun h => Nat.pos_iff_ne_zero.1 h⟩
  exact ⟨hH, sel_ident52 hf Rr hR w S hS, fun S' hS' => sel_opt52 hf Rr hR w S hS S' hS'⟩

end IC52P

end

open IdentifyControl

theorem solution :
    ∃ (P : Program) (c : ℕ), ∀ (m : ℕ) (f : Finset (Fin m) → ℝ),
      PolyContract.IsRankFunction f → ∀ w : Fin m → ℝ,
        HaltsWithin P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) ∧
        IsIdentifying (baseP f)
          (outputSet P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying (baseP f) S' →
          ∑ e ∈ outputSet P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) m,
              w e ≤ ∑ e ∈ S', w e :=
  IC52P.main52
