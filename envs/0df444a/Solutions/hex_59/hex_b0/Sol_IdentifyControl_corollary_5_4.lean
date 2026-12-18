-- Prove2me | solution 1 for IdentifyControl.corollary_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:35:07.818483+00:00
-- url     : https://prove2.me/submissions/59c8f763-6506-4af9-a2b0-633c2c0f4d82

import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Theorems.hex_98.hex_01.Thm_IdentifyControl_theorem_5_3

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

/-- number of ordered pairs `i < j` from a finite set of naturals -/
lemma card_lt_pairs (s : Finset ℕ) :
    ((s ×ˢ s).filter (fun p : ℕ × ℕ => p.1 < p.2)).card = s.card.choose 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hsplit : ((insert a s ×ˢ insert a s).filter (fun p : ℕ × ℕ => p.1 < p.2)) =
        ((s ×ˢ s).filter (fun p : ℕ × ℕ => p.1 < p.2)) ∪ s.image (fun x => (x, a)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx | hx, hy | hy⟩, hxy⟩
        · omega
        · subst hx; exact absurd (ha y hy) (by omega)
        · subst hy; exact Or.inr ⟨x, hx, rfl, rfl⟩
        · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
      · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨z, hz, rfl, rfl⟩)
        · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
        · exact ⟨⟨Or.inr hz, Or.inl rfl⟩, ha z hz⟩
    have hdisj : Disjoint ((s ×ˢ s).filter (fun p : ℕ × ℕ => p.1 < p.2)) (s.image (fun x => (x, a))) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq] at h1 h2
      obtain ⟨z, _, _, rfl⟩ := h2
      exact has h1.1.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun x y h => by simpa using h),
      Finset.card_insert_of_notMem has, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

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

lemma vec_inj {x y : Fin I.m → Bool} (h : vec I x = vec I y) : x = y := by
  funext e
  have := congrFun h e
  unfold vec at this
  cases hx : x e <;> cases hy : y e <;> simp_all

lemma vec_ne {x y : Fin I.m → Bool} (e : Fin I.m) : vec I x e ≠ vec I y e ↔ x e ≠ y e := by
  unfold vec; cases x e <;> cases y e <;> simp

lemma row_mem {k : ℕ} (hk : k < I.X.length) : row I k ∈ I.X := by
  unfold row; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

lemma exists_row {x : Fin I.m → Bool} (hx : x ∈ I.X) : ∃ k < I.X.length, row I k = x := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact ⟨k, hk, by unfold row; rw [List.getD_eq_getElem _ _ hk]⟩

lemma exists_first (k : ℕ) : ∃ i ≤ k, First I i ∧ row I i = row I k := by
  classical
  have hex : ∃ i, row I i = row I k := ⟨k, rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex rfl, fun k' hk' h => Nat.find_min hex hk' ?_, Nat.find_spec hex⟩
  rw [h]; exact Nat.find_spec hex

lemma first_eq {i j : ℕ} (hi : First I i) (hj : First I j) (h : row I i = row I j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (hj i hij)
  · rfl
  · exact absurd h.symm (hi j hij)

/-- the first occurrences -/
def Dset : Finset ℕ := (Finset.range I.X.length).filter (First I)

lemma card_Dset : (Dset I).card = I.card := by
  unfold ExplicitInst.card
  have himg : (Dset I).image (row I) = I.X.toFinset := by
    ext x
    simp only [Finset.mem_image, Dset, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨k, ⟨hk, _⟩, rfl⟩; exact row_mem I hk
    · intro hx
      obtain ⟨k, hk, rfl⟩ := exists_row I hx
      obtain ⟨i, hik, hi, hr⟩ := exists_first I k
      exact ⟨i, ⟨by omega, hi⟩, hr⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Dset, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
  exact first_eq I hi.2 hj.2 h

theorem card_Upairs : (Upairs I).card = I.card.choose 2 := by
  rw [← card_Dset, ← card_lt_pairs]
  congr 1
  ext ⟨i, j⟩
  simp only [Upairs, Dset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  tauto

lemma upair_ne {p : ℕ × ℕ} (hp : p ∈ Upairs I) : row I p.1 ≠ row I p.2 := by
  simp only [Upairs, Finset.mem_filter] at hp
  exact hp.2.2.2 p.1 hp.2.1

theorem upair_cov (p : ℕ × ℕ) (hp : p ∈ Upairs I) : ∃ e, p ∈ Tset I e := by
  have hne := upair_ne I hp
  obtain ⟨e, he⟩ : ∃ e, row I p.1 e ≠ row I p.2 e := by
    by_contra h; push_neg at h; exact hne (funext h)
  refine ⟨e, ?_⟩
  simp only [Upairs, Tset, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, he⟩

theorem ident_iff (S : Finset (Fin I.m)) :
    IsIdentifying I.toSet S ↔ ∀ p ∈ Upairs I, ∃ e ∈ S, p ∈ Tset I e := by
  constructor
  · intro hS p hp
    have hne := upair_ne I hp
    have hp' := hp
    simp only [Upairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
    obtain ⟨e, he, hd⟩ := hS (vec I (row I p.1)) ⟨_, row_mem I hp'.1.1, rfl⟩
      (vec I (row I p.2)) ⟨_, row_mem I hp'.1.2, rfl⟩ (fun h => hne (vec_inj I h))
    refine ⟨e, he, ?_⟩
    simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨hp'.1, (vec_ne I e).1 hd⟩
  · rintro hS x ⟨a, ha, rfl⟩ x' ⟨b, hb, rfl⟩ hne
    obtain ⟨ka, hka, rfl⟩ := exists_row I ha
    obtain ⟨kb, hkb, rfl⟩ := exists_row I hb
    obtain ⟨i, hi, hfi, hri⟩ := exists_first I ka
    obtain ⟨j, hj, hfj, hrj⟩ := exists_first I kb
    have hrne : row I i ≠ row I j := by
      rw [hri, hrj]; intro h; exact hne (by rw [h])
    have hij : i ≠ j := fun h => hrne (by rw [h])
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨e, he, hT⟩ := hS (i, j) (by
        simp only [Upairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hlt, hfi, hfj⟩)
      simp only [Tset, Finset.mem_filter] at hT
      refine ⟨e, he, ?_⟩
      show vec I (row I ka) e ≠ vec I (row I kb) e
      rw [vec_ne, ← hri, ← hrj]; exact hT.2
    · obtain ⟨e, he, hT⟩ := hS (j, i) (by
        simp only [Upairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hlt, hfj, hfi⟩)
      simp only [Tset, Finset.mem_filter] at hT
      refine ⟨e, he, ?_⟩
      show vec I (row I ka) e ≠ vec I (row I kb) e
      rw [vec_ne, ← hri, ← hrj]; exact fun h => hT.2 h.symm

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

lemma bitv_le (I : ExplicitInst) (k e : ℕ) : bitv I k e ≤ 1 := by
  unfold bitv; split_ifs <;> omega

section flat
variable {m : ℕ}

def fl (x : Fin m → Bool) : List ℕ := List.ofFn fun e => if x e then 1 else 0

lemma fl_len (x : Fin m → Bool) : (fl x).length = m := by simp [fl]

lemma flat_len (X : List (Fin m → Bool)) : (X.flatMap fl).length = X.length * m := by
  induction X with
  | nil => simp
  | cons x X ih => simp [List.flatMap_cons, fl_len, ih]; ring

lemma flat_get (X : List (Fin m → Bool)) (k e : ℕ) (hk : k < X.length) (he : e < m) :
    (X.flatMap fl).getD (k * m + e) 0 = if (X.getD k (fun _ => false)) ⟨e, he⟩ then 1 else 0 := by
  induction X generalizing k with
  | nil => simp at hk
  | cons x X ih =>
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [zero_mul, zero_add, List.getD_append _ _ _ _ (by rw [fl_len]; exact he)]
      simp [fl, List.getD_eq_getElem?_getD, he]
    · rw [List.getD_append_right _ _ _ _ (by rw [fl_len]; nlinarith), fl_len,
        show (k + 1) * m + e - m = k * m + e by rw [Nat.add_mul, one_mul]; omega,
        ih k (by simpa using hk)]
      simp

lemma flat_le (X : List (Fin m → Bool)) (a : ℕ) : (X.flatMap fl).getD a 0 ≤ 1 := by
  induction X generalizing a with
  | nil => simp
  | cons x X ih =>
    rw [List.flatMap_cons]
    by_cases ha : a < (fl x).length
    · rw [List.getD_append _ _ _ _ ha]
      rw [fl_len] at ha
      simp only [fl, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [ha, dite_true, Option.getD_some]; split_ifs <;> omega
    · rw [List.getD_append_right _ _ _ _ (by omega)]; exact ih _

end flat

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

lemma nIn_eq : (explicitInput I w).1 = [I.m, I.X.length] ++ I.X.flatMap fl := rfl

lemma mem0_N0 : (mem0 I w).N 0 = I.m := by simp [mem0, nIn_eq]
lemma mem0_N1 : (mem0 I w).N 1 = I.X.length := by simp [mem0, nIn_eq]

lemma mem0_hi (a : ℕ) : (mem0 I w).N (a + 2) = (I.X.flatMap fl).getD a 0 := by
  simp only [mem0, nIn_eq]
  rw [List.getD_append_right _ _ _ _ (by simp)]; simp

lemma mem0_le (a : ℕ) (ha : 2 ≤ a) : (mem0 I w).N a ≤ 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  rw [mem0_hi]; exact flat_le _ _

lemma mem0_bit (k e : ℕ) (hk : k < I.X.length) (he : e < I.m) :
    (mem0 I w).N (k * I.m + e + 2) = bitv I k e := by
  rw [mem0_hi, flat_get _ _ _ hk he]
  simp [bitv, he, row]

lemma mem0_R (e : ℕ) (he : e < I.m) : (mem0 I w).R e = w ⟨e, he⟩ := by
  simp [mem0, explicitInput, vecList, List.getD_eq_getElem?_getD, he]

/-! ## Fold -/

lemma runB_append (O : Oracle) (l l' : List Instr) (s : Mem) :
    runB O (l ++ l') s = runB O l' (runB O l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp [runB, ih]

lemma foldl_congr (cs : List ℕ) (f g : ℕ → ℕ) (h : ∀ c ∈ cs, f c = g c) (v : ℕ) :
    cs.foldl (fun v c => 2 * v + f c) v = cs.foldl (fun v c => 2 * v + g c) v := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [h c (List.mem_cons_self ..)]
    exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) _

lemma runB_foldI (O : Oracle) (cs : List ℕ) (h1 : 1 ∉ cs) (s : Mem) :
    runB O (foldI cs) s =
      ⟨s.R, Function.update s.N 1 (cs.foldl (fun v c => 2 * v + s.N c) (s.N 1))⟩ := by
  induction cs generalizing s with
  | nil => cases s; simp [foldI, runB]
  | cons c cs ih =>
    have hc1 : c ≠ 1 := fun h => h1 (h ▸ List.mem_cons_self ..)
    have h1' : 1 ∉ cs := fun h => h1 (List.mem_cons_of_mem _ h)
    have : foldI (c :: cs) = [.nadd 1 1 1, .nadd 1 1 c] ++ foldI cs := by
      simp [foldI]
    set s1 := runB O [.nadd 1 1 1, .nadd 1 1 c] s with hs1
    have hR : s1.R = s.R := by simp [hs1, runB, eff]
    have hN1 : s1.N 1 = 2 * s.N 1 + s.N c := by
      simp [hs1, runB, eff, Function.update_apply, hc1]; ring
    have hNx : ∀ x, x ≠ 1 → s1.N x = s.N x := by
      intro x hx; simp [hs1, runB, eff, Function.update_apply, hx]
    rw [this, runB_append, ← hs1, ih h1', hR]
    congr 1
    ext x
    by_cases hx : x = 1
    · subst hx
      simp only [Function.update_self, List.foldl_cons, hN1]
      exact foldl_congr cs _ _ (fun c' hc' => hNx c' (fun h => h1' (h ▸ hc'))) _
    · rw [Function.update_of_ne hx, Function.update_of_ne hx, hNx x hx]

lemma foldl_val (cs : List ℕ) (g : ℕ → ℕ) (v : ℕ) :
    cs.foldl (fun v c => 2 * v + g c) v = 2 ^ cs.length * v + cs.foldl (fun v c => 2 * v + g c) 0 := by
  induction cs generalizing v with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (2 * 0 + g c)]; ring

lemma foldl_lt (cs : List ℕ) (g : ℕ → ℕ) (hg : ∀ c ∈ cs, g c ≤ 1) :
    cs.foldl (fun v c => 2 * v + g c) 0 < 2 ^ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton cs c ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      pow_succ]
    have := ih (fun c' hc' => hg c' (List.mem_append_left _ hc'))
    have := hg c (List.mem_append_right _ (List.mem_singleton_self _))
    omega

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

lemma plain_all {l : List Instr} (h : ∀ x ∈ l, Plain x) : ∀ x ∈ l, Plain x := h

lemma regs_mem {c : ℕ} : c ∈ regs ↔ 2 ≤ c ∧ c ≤ 28 := by
  simp only [regs, List.mem_range'_1]; omega

lemma foldI_plain (cs : List ℕ) : ∀ x ∈ foldI cs, Plain x := by
  intro x hx
  simp only [foldI, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
  obtain ⟨c, _, rfl | rfl⟩ := hx <;> trivial

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- the folded value of the register bits -/
noncomputable def rv : ℕ := regs.foldl (fun v c => 2 * v + (mem0 I w).N c) 0

lemma rv_lt : rv I w < 134217728 := by
  have := foldl_lt regs (mem0 I w).N (fun c hc => mem0_le I w c (regs_mem.1 hc).1)
  simpa [rv, regs] using this

lemma body_dec (O : Oracle) (s : Mem) :
    (runB O [.nsub 1 1 17, .nadd 5 5 3] s).R = s.R ∧
    (runB O [.nsub 1 1 17, .nadd 5 5 3] s).N 1 = s.N 1 - s.N 17 ∧
    (runB O [.nsub 1 1 17, .nadd 5 5 3] s).N 5 = s.N 5 + s.N 3 ∧
    ∀ x, x ≠ 1 → x ≠ 5 → (runB O [.nsub 1 1 17, .nadd 5 5 3] s).N x = s.N x := by
  refine ⟨by simp [runB, eff], by simp [runB, eff], by simp [runB, eff], fun x h1 h5 => ?_⟩
  simp [runB, eff, Function.update_apply, h1, h5]

theorem pro1_spec (O : Oracle) : ∃ s' t, Exec O 2 3 pro1 (mem0 I w) s' t ∧
    s'.N 0 = I.m ∧ s'.N 2 = 0 ∧ s'.N 3 = 1 ∧ s'.N 4 = I.m ∧ s'.N 5 = I.X.length ∧
    s'.N 1 = rv I w ∧ (∀ x, 29 ≤ x → s'.N x = (mem0 I w).N x) ∧ s'.R = (mem0 I w).R ∧
    t ≤ 4 * I.X.length + 70 := by
  set s0 := mem0 I w with hs0
  set L := I.X.length
  have h1reg : 1 ∉ regs := fun h => by have := regs_mem.1 h; omega
  -- fold
  have e1 := exec_block O 2 3 (foldI regs) (foldI_plain _) s0
  rw [runB_foldI O regs h1reg s0] at e1
  set s1 : Mem := ⟨s0.R, Function.update s0.N 1 (regs.foldl (fun v c => 2 * v + s0.N c) (s0.N 1))⟩
    with hs1
  have hV : regs.foldl (fun v c => 2 * v + s0.N c) (s0.N 1) = 134217728 * L + rv I w := by
    rw [foldl_val, hs0, mem0_N1]; simp [rv, regs, L]
  -- constants
  set l2 : List Instr := [.nconst 2 0, .nconst 3 1, .nadd 4 0 2, .nconst 5 0, .nconst 17 134217728,
    .nconst 18 134217727] with hl2
  have e2 := exec_block O 2 3 l2 (by simp [hl2, Plain]) s1
  set s2 := runB O l2 s1 with hs2
  have hs2R : s2.R = s0.R := by simp [hs2, hl2, runB, eff, hs1]
  have hs2N : ∀ x, s2.N x = if x = 2 then 0 else if x = 3 then 1 else if x = 4 then I.m else
      if x = 5 then 0 else if x = 17 then 134217728 else if x = 18 then 134217727 else
      if x = 1 then 134217728 * L + rv I w else s0.N x := by
    intro x
    simp only [hs2, hl2, runB, eff, hs1, Function.update_apply]
    rw [hV]
    split_ifs <;> simp_all [hs0, mem0_N0]
  -- decode loop
  have hrv := rv_lt I w
  let Inv : Mem → Prop := fun s => s.R = s0.R ∧ s.N 2 = 0 ∧ s.N 3 = 1 ∧ s.N 17 = 134217728 ∧
    s.N 18 = 134217727 ∧ s.N 5 ≤ L ∧ s.N 1 + 134217728 * s.N 5 = 134217728 * L + rv I w ∧
    (∀ x, x ≠ 1 → x ≠ 5 → s.N x = s2.N x)
  have hI2 : Inv s2 := by
    refine ⟨hs2R, ?_, ?_, ?_, ?_, ?_, ?_, fun x _ _ => rfl⟩ <;> simp [hs2N]
  obtain ⟨s3, t3, e3, hI3, hn3, ht3⟩ := while_rule O 2 3 18 1 (block [.nsub 1 1 17, .nadd 5 5 3]) 2
    Inv (fun s => L - s.N 5) (fun s h => by rw [h.2.1, h.2.2.1]; omega)
    (fun s h hc => by
      obtain ⟨hR, h2, h3, h17, h18, h5, hsum, hfr⟩ := h
      obtain ⟨b1, b2, b3, b4⟩ := body_dec O s
      rw [h18] at hc
      refine ⟨runB O [.nsub 1 1 17, .nadd 5 5 3] s, 2,
        exec_block O 2 3 _ (by simp [Plain]) s, ⟨by rw [b1, hR], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
        le_refl _⟩
      · rw [b4 2 (by omega) (by omega), h2]
      · rw [b4 3 (by omega) (by omega), h3]
      · rw [b4 17 (by omega) (by omega), h17]
      · rw [b4 18 (by omega) (by omega), h18]
      · rw [b3, h3]; omega
      · rw [b2, b3, h17, h3]; omega
      · intro x hx1 hx5; rw [b4 x hx1 hx5, hfr x hx1 hx5]
      · show L - (runB O [.nsub 1 1 17, .nadd 5 5 3] s).N 5 < L - s.N 5
        rw [b3, h3]; omega) s2 hI2
  obtain ⟨hR3, h23, h33, h173, h183, h53, hsum3, hfr3⟩ := hI3
  have hn3' : ¬ 134217727 < s3.N 1 := by rwa [h183] at hn3
  refine ⟨s3, _, exec_seqs3 e1 e2 e3, ?_, h23, h33, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr3 0 (by omega) (by omega), hs2N]; simp [hs0, mem0_N0]
  · rw [hfr3 4 (by omega) (by omega), hs2N]; simp
  · omega
  · omega
  · intro x hx
    rw [hfr3 x (by omega) (by omega), hs2N]
    simp only [show x ≠ 2 by omega, show x ≠ 3 by omega, show x ≠ 4 by omega, show x ≠ 5 by omega,
      show x ≠ 17 by omega, show x ≠ 18 by omega, show x ≠ 1 by omega, if_false]
  · rw [hR3, hs0]
  · simp only [List.length, l2, foldI, regs] at ht3 ⊢
    simp at ht3 ⊢
    omega

end IC61P

end

-- ===== Solutions/IC61V3.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

/-- base of the bit region -/
def XBv (m L : ℕ) : ℕ := L * m + 29 + m + L

lemma body_mul (O : Oracle) (s : Mem) :
    (runB O [.nadd 19 19 4, .nadd 11 11 3] s).R = s.R ∧
    (runB O [.nadd 19 19 4, .nadd 11 11 3] s).N 19 = s.N 19 + s.N 4 ∧
    (runB O [.nadd 19 19 4, .nadd 11 11 3] s).N 11 = s.N 11 + s.N 3 ∧
    ∀ x, x ≠ 19 → x ≠ 11 → (runB O [.nadd 19 19 4, .nadd 11 11 3] s).N x = s.N x := by
  refine ⟨by simp [runB, eff], by simp [runB, eff], by simp [runB, eff], fun x h1 h5 => ?_⟩
  simp [runB, eff, Function.update_apply, h1, h5]

theorem pro2_spec (O : Oracle) (s : Mem) (m L : ℕ) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1)
    (h4 : s.N 4 = m) (h5 : s.N 5 = L) :
    ∃ s' t, Exec O 2 3 pro2 s s' t ∧ s'.R = s.R ∧ s'.N 6 = XBv m L ∧
      s'.N 7 = XBv m L + L * m ∧ s'.N 8 = XBv m L + L * m + L ∧
      s'.N 9 = XBv m L + L * m + L + m ∧ s'.N 10 = m + 8 ∧ s'.N 19 = L * m ∧
      (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 17 → x ≠ 19 → s'.N x = s.N x) ∧
      t ≤ 4 * L + 20 := by
  set l1 : List Instr := [.nconst 19 0, .nconst 11 0] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s
  set s1 := runB O l1 s with hs1
  have hs1N : ∀ x, s1.N x = if x = 11 then 0 else if x = 19 then 0 else s.N x := by
    intro x; simp only [hs1, hl1, runB, eff, Function.update_apply]
  have hs1R : s1.R = s.R := by simp [hs1, hl1, runB, eff]
  let Inv : ℕ → Mem → Prop := fun k s' => s'.R = s.R ∧ s'.N 11 = k ∧ s'.N 19 = k * m ∧
    ∀ x, x ≠ 11 → x ≠ 19 → s'.N x = s.N x
  have hI1 : Inv 0 s1 := ⟨hs1R, by simp [hs1N], by simp [hs1N], fun x a b => by simp [hs1N, a, b]⟩
  obtain ⟨s2, t2, e2, hI2, ht2⟩ := for_rule O 2 3 11 5 (block [.nadd 19 19 4, .nadd 11 11 3]) 0 L 2
    Inv (fun k s' h => by rw [h.2.2.2 2 (by omega) (by omega), h.2.2.2 3 (by omega) (by omega), h2, h3]; omega)
    (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.2.2.2 5 (by omega) (by omega), h5]; simp)
    (fun k s' _ h => by
      obtain ⟨hR, h11, h19, hfr⟩ := h
      obtain ⟨b1, b2, b3, b4⟩ := body_mul O s'
      refine ⟨_, 2, exec_block O 2 3 _ (by simp [Plain]) s', ⟨by rw [b1, hR], ?_, ?_, ?_⟩, le_refl _⟩
      · rw [b3, h11, hfr 3 (by omega) (by omega), h3]
      · rw [b2, h19, hfr 4 (by omega) (by omega), h4]; ring
      · intro x a b; rw [b4 x b a, hfr x a b]) 0 s1 (by omega) hI1
  obtain ⟨hR2, h112, h192, hfr2⟩ := hI2
  set l3 : List Instr := [.nconst 17 29, .nadd 6 19 17, .nadd 6 6 4, .nadd 6 6 5, .nadd 7 6 19,
    .nadd 8 7 5, .nadd 9 8 4, .nconst 17 8, .nadd 10 4 17] with hl3
  have e3 := exec_block O 2 3 l3 (by simp [hl3, Plain]) s2
  have h42 : s2.N 4 = m := by rw [hfr2 4 (by omega) (by omega), h4]
  have h52 : s2.N 5 = L := by rw [hfr2 5 (by omega) (by omega), h5]
  refine ⟨runB O l3 s2, _, exec_seqs3 e1 e2 e3, by simp [hl3, runB, eff, hR2], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [hl3, runB, eff, Function.update_apply, h42, h52, h192, XBv]
  · simp [hl3, runB, eff, Function.update_apply, h42, h52, h192, XBv]; try ring
  · simp [hl3, runB, eff, Function.update_apply, h42, h52, h192, XBv]; try ring
  · simp [hl3, runB, eff, Function.update_apply, h42, h52, h192, XBv]; try ring
  · simp [hl3, runB, eff, Function.update_apply, h42, h52, h192, XBv]
  · simp [hl3, runB, eff, Function.update_apply, h42, h52, h192, XBv]
  · intro x a b c d e f g h
    simp [hl3, runB, eff, Function.update_apply, a, b, c, d, e, g, h]
    rw [hfr2 x f h]
  · simp [hl1, hl3] at ht2 ⊢; omega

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

lemma body_copy (O : Oracle) (s : Mem) (hI : 29 ≤ s.N 11) (hJ : 29 ≤ s.N 12) :
    (runB O [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3] s).R = s.R ∧
    (runB O [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3] s).N 11 = s.N 11 + s.N 3 ∧
    (runB O [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3] s).N 12 = s.N 12 + s.N 3 ∧
    (runB O [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3] s).N (s.N 12) =
      s.N (s.N 11) ∧
    ∀ x, x ≠ 11 → x ≠ 12 → x ≠ 20 → x ≠ s.N 12 →
      (runB O [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3] s).N x = s.N x := by
  have h12 : s.N 12 ≠ 20 := by omega
  have h12' : s.N 12 ≠ 11 := by omega
  have h12'' : s.N 12 ≠ 12 := by omega
  have g1 : (11 : ℕ) ≠ s.N 12 := by omega
  have g2 : (12 : ℕ) ≠ s.N 12 := by omega
  have g3 : (3 : ℕ) ≠ s.N 12 := by omega
  have g4 : (20 : ℕ) ≠ s.N 12 := by omega
  refine ⟨by simp [runB, eff], ?_, ?_, ?_, ?_⟩
  · simp [runB, eff, Function.update_apply, g1, g3]
  · simp [runB, eff, Function.update_apply, g2, g3]
  · simp [runB, eff, Function.update_apply, h12, h12', h12'']
  · intro x a b c d
    simp [runB, eff, Function.update_apply, a, b, c, d, h12, g1, g2, g3, g4]

theorem pro3_spec (O : Oracle) (s : Mem) (XB Lm : ℕ) (orig : ℕ → ℕ) (h2 : s.N 2 = 0)
    (h3 : s.N 3 = 1) (h6 : s.N 6 = XB) (h19 : s.N 19 = Lm) (hXB : Lm + 29 ≤ XB)
    (horig : ∀ x, 29 ≤ x → x < XB → s.N x = orig x) :
    ∃ s' t, Exec O 2 3 pro3 s s' t ∧ s'.R = s.R ∧
      (∀ a, 29 ≤ a → a < Lm + 2 → s'.N (XB + a - 2) = orig a) ∧
      (∀ x, x < XB + 27 → x ≠ 11 → x ≠ 12 → x ≠ 17 → x ≠ 18 → x ≠ 20 → s'.N x = s.N x) ∧
      t ≤ 6 * Lm + 10 := by
  set l1 : List Instr := [.nconst 17 2, .nadd 18 19 17, .nconst 11 29, .nconst 17 27, .nadd 12 6 17]
    with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s
  set s1 := runB O l1 s with hs1
  have hs1N : ∀ x, s1.N x = if x = 12 then XB + 27 else if x = 17 then 27 else if x = 11 then 29
      else if x = 18 then Lm + 2 else s.N x := by
    intro x; simp only [hs1, hl1, runB, eff, Function.update_apply]
    split_ifs <;> simp_all
  have hs1R : s1.R = s.R := by simp [hs1, hl1, runB, eff]
  let Inv : ℕ → Mem → Prop := fun k s' => s'.R = s.R ∧ s'.N 11 = 29 + k ∧ s'.N 12 = XB + 27 + k ∧
    (∀ a, 29 ≤ a → a < 29 + k → s'.N (XB + a - 2) = orig a) ∧
    (∀ x, x < XB + 27 → x ≠ 11 → x ≠ 12 → x ≠ 17 → x ≠ 18 → x ≠ 20 → s'.N x = s.N x) ∧
    s'.N 18 = Lm + 2 ∧ s'.N 2 = 0 ∧ s'.N 3 = 1
  have hI0 : Inv 0 s1 := by
    refine ⟨hs1R, by simp [hs1N], by simp [hs1N], fun a h1 h2 => by omega, fun x _ a b c d _ => ?_,
      by simp [hs1N], by simp [hs1N, h2], by simp [hs1N, h3]⟩
    simp [hs1N, a, b, c, d]
  have hbody : ∀ k s', k < Lm + 2 - 29 → Inv k s' → ∃ s1 t1,
      Exec O 2 3 (block [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3]) s' s1 t1 ∧
        Inv (k + 1) s1 ∧ t1 ≤ 4 := by
    intro k s' hk h
    obtain ⟨hR, h11, h12, hcp, hfr, h18, h2', h3'⟩ := h
    obtain ⟨b1, b2, b3, b4, b5⟩ := body_copy O s' (by omega) (by omega)
    refine ⟨_, 4, exec_block O 2 3 _ (by simp [Plain]) s', ⟨by rw [b1, hR], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      le_refl _⟩
    · rw [b2, h11, h3']; omega
    · rw [b3, h12, h3']; omega
    · intro a ha1 ha2
      rcases Nat.lt_or_ge a (29 + k) with hlt | hge
      · rw [b5 _ (by omega) (by omega) (by omega) (by omega), hcp a ha1 hlt]
      · have ha : a = 29 + k := by omega
        subst ha
        rw [show XB + (29 + k) - 2 = s'.N 12 by omega, b4, h11,
          hfr (29 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact horig _ (by omega) (by omega)
    · intro x hx a b c d e
      rw [b5 x a b e (by omega), hfr x hx a b c d e]
    · rw [b5 18 (by omega) (by omega) (by omega) (by omega), h18]
    · rw [b5 2 (by omega) (by omega) (by omega) (by omega), h2']
    · rw [b5 3 (by omega) (by omega) (by omega) (by omega), h3']
  by_cases hsmall : Lm + 2 ≤ 29
  · refine ⟨s1, _, exec_seqs2 e1 (Exec.wh_x 11 18 _ s1 (by rw [hs1N, hs1N]; simp; omega)
      (by rw [hs1N, hs1N]; simp [h2, h3])), hs1R, fun a h1 h2 => by omega, fun x hx a b c d e => ?_, ?_⟩
    · simp [hs1N, a, b, c, d]
    · simp [hl1]
  · obtain ⟨s2, t2, e2, hI2, ht2⟩ := for_rule O 2 3 11 18 _ 29 (Lm + 2 - 29) 4 Inv
      (fun k s' h => by rw [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]; omega)
      (fun k s' h => h.2.1) (fun k s' h => by rw [h.2.2.2.2.2.1]; omega) hbody 0 s1 (by omega) hI0
    obtain ⟨hR2, _, _, hcp2, hfr2, _⟩ := hI2
    refine ⟨s2, _, exec_seqs2 e1 e2, hR2, fun a h1 h2 => hcp2 a h1 (by omega), hfr2, ?_⟩
    simp [hl1] at ht2 ⊢
    have : (Lm - 27) * 6 ≤ Lm * 6 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega

/-! ## Extraction of the folded bits -/

lemma ext1_spec (O : Oracle) (s : Mem) (c n XB r b : ℕ) (hb : b ≤ 1) (hr : r < 2 ^ n)
    (h1 : s.N 1 = 2 ^ n * b + r) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h6 : s.N 6 = XB) (hc : 2 ≤ c)
    (hXB : 29 ≤ XB) :
    ∃ s' t, Exec O 2 3 (ext1 c n) s s' t ∧ s'.R = s.R ∧ s'.N 1 = r ∧ s'.N (XB + c - 2) = b ∧
      (∀ x, x ≠ 1 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ XB + c - 2 → s'.N x = s.N x) ∧ t ≤ 7 := by
  set l1 : List Instr := [.nconst 17 (2 ^ n), .nconst 18 (2 ^ n - 1), .nconst 19 (c - 2), .nadd 19 19 6]
    with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s
  set s1 := runB O l1 s with hs1
  have hR1 : s1.R = s.R := by simp [hs1, hl1, runB, eff]
  have h17 : s1.N 17 = 2 ^ n := by simp [hs1, hl1, runB, eff]
  have h18 : s1.N 18 = 2 ^ n - 1 := by simp [hs1, hl1, runB, eff]
  have h19 : s1.N 19 = XB + c - 2 := by simp [hs1, hl1, runB, eff, h6]; omega
  have hfr1 : ∀ x, x ≠ 17 → x ≠ 18 → x ≠ 19 → s1.N x = s.N x := by
    intro x a b c; simp [hs1, hl1, runB, eff, Function.update_apply, a, b, c]
  have hA : XB + c - 2 ≠ 1 ∧ XB + c - 2 ≠ 17 ∧ XB + c - 2 ≠ 18 ∧ XB + c - 2 ≠ 19 ∧ XB + c - 2 ≠ 2 ∧
      XB + c - 2 ≠ 3 := by omega
  have h11 : s1.N 1 = 2 ^ n * b + r := by rw [hfr1 1 (by omega) (by omega) (by omega), h1]
  have h21 : s1.N 2 = 0 := by rw [hfr1 2 (by omega) (by omega) (by omega), h2]
  have h31 : s1.N 3 = 1 := by rw [hfr1 3 (by omega) (by omega) (by omega), h3]
  have hpow : 0 < 2 ^ n := by positivity
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · -- bit 0
    have hcond : ¬ s1.N 18 < s1.N 1 := by rw [h18, h11]; omega
    have e2 := exec_block O 2 3 [.nstore 19 2] (by simp [Plain]) s1
    set s2 := runB O [.nstore 19 2] s1 with hs2
    have h2N : ∀ x, s2.N x = if x = XB + c - 2 then 0 else s1.N x := by
      intro x; simp only [hs2, runB, eff, Function.update_apply, h19, h21]
    refine ⟨s2, _, exec_seqs2 e1 (Exec.iteN_f 18 1 _ _ s1 s2 _ hcond e2 (by rw [h2N, h2N, if_neg (Ne.symm hA.2.2.2.2.1), if_neg (Ne.symm hA.2.2.2.2.2), h21, h31]; omega)),
      by simp [hs2, runB, eff, hR1], ?_, by rw [h2N]; simp, ?_, ?_⟩
    · rw [h2N, if_neg hA.1.symm, h11]; simp
    · intro x a b c d e; rw [h2N, if_neg e, hfr1 x b c d]
    · simp [hl1]
  · -- bit 1
    have hcond : s1.N 18 < s1.N 1 := by rw [h18, h11]; omega
    have e2 := exec_block O 2 3 [.nsub 1 1 17, .nstore 19 3] (by simp [Plain]) s1
    set s2 := runB O [.nsub 1 1 17, .nstore 19 3] s1 with hs2
    have h2N : ∀ x, s2.N x = if x = XB + c - 2 then 1 else if x = 1 then r else s1.N x := by
      intro x
      have g1 : (19 : ℕ) ≠ 1 := by omega
      have g2 : (3 : ℕ) ≠ 1 := by omega
      simp only [hs2, runB, eff, Function.update_apply, g1, g2, if_false, h19, h31, h11, h17]
      split_ifs with hx1 hx2 <;> first | rfl | omega
    refine ⟨s2, _, exec_seqs2 e1 (Exec.iteN_t 18 1 _ _ s1 s2 _ hcond e2),
      by simp [hs2, runB, eff, hR1], ?_, by rw [h2N]; simp, ?_, ?_⟩
    · rw [h2N, if_neg hA.1.symm]; simp
    · intro x a b c d e; rw [h2N, if_neg e, if_neg a, hfr1 x b c d]
    · simp [hl1]

theorem ext_spec (O : Oracle) (XB : ℕ) (g : ℕ → ℕ) (hg : ∀ c, g c ≤ 1) (hXB : 29 ≤ XB) :
    ∀ n, n ≤ 27 → ∀ s : Mem, s.N 1 = (List.range' (29 - n) n).foldl (fun v c => 2 * v + g c) 0 →
      s.N 2 = 0 → s.N 3 = 1 → s.N 6 = XB →
      ∃ s' t, Exec O 2 3 (seqs ((List.range' (29 - n) n).map (fun c => ext1 c (28 - c)))) s s' t ∧
        s'.R = s.R ∧ s'.N 1 = 0 ∧
        (∀ c, 29 - n ≤ c → c < 29 → s'.N (XB + c - 2) = g c) ∧
        (∀ x, x ≠ 1 → x ≠ 17 → x ≠ 18 → x ≠ 19 → (x < XB + 27 - n ∨ XB + 27 ≤ x) → s'.N x = s.N x) ∧
        t ≤ 7 * n := by
  intro n
  induction n with
  | zero =>
    intro _ s h1 _ _ _
    refine ⟨s, 0, Exec.skip s, rfl, by simpa using h1, fun c h1 h2 => by omega, fun x _ _ _ _ _ => rfl,
      le_refl _⟩
  | succ n ih =>
    intro hn s h1 h2 h3 h6
    have hr : List.range' (29 - (n + 1)) (n + 1) = (28 - n) :: List.range' (29 - n) n := by
      rw [show 29 - (n + 1) = 28 - n by omega, List.range'_succ, show 28 - n + 1 = 29 - n by omega]
    rw [hr, List.foldl_cons, foldl_val, List.length_range'] at h1
    have hrlt := foldl_lt (List.range' (29 - n) n) g (fun c _ => hg c)
    rw [List.length_range'] at hrlt
    obtain ⟨s1, t1, e1, hR1, h11, hb1, hfr1, ht1⟩ := ext1_spec O s (28 - n) (28 - (28 - n)) XB
      ((List.range' (29 - n) n).foldl (fun v c => 2 * v + g c) 0) (g (28 - n)) (hg _)
      (by rw [show 28 - (28 - n) = n by omega]; exact hrlt)
      (by rw [show 28 - (28 - n) = n by omega, h1]; ring) h2 h3 h6 (by omega) hXB
    obtain ⟨s', t', e', hR', h1', hg', hfr', ht'⟩ := ih (by omega) s1 h11
      (by rw [hfr1 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2])
      (by rw [hfr1 3 (by omega) (by omega) (by omega) (by omega) (by omega), h3])
      (by rw [hfr1 6 (by omega) (by omega) (by omega) (by omega) (by omega), h6])
    refine ⟨s', t1 + t', ?_, by rw [hR', hR1], h1', ?_, ?_, by omega⟩
    · rw [hr, List.map_cons]; exact exec_seq' e1 e'
    · intro c hc1 hc2
      rcases Nat.lt_or_ge c (29 - n) with hlt | hge
      · have hc : c = 28 - n := by omega
        subst hc
        rw [hfr' _ (by omega) (by omega) (by omega) (by omega) (by omega), hb1]
      · exact hg' c hge hc2
    · intro x a b c d e
      rw [hfr' x a b c d (by omega), hfr1 x a b c d (by omega)]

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

lemma km_lt {k e m L : ℕ} (hk : k < L) (he : e < m) : k * m + e < L * m := by
  have : (k + 1) * m ≤ L * m := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, one_mul] at this; omega

lemma exec_seqs5 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 : Code} {s s1 s2 s3 s4 s5 : Mem}
    {t1 t2 t3 t4 t5 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5) :
    Exec O a b (seqs [c1, c2, c3, c4, c5]) s s5 (t1 + (t2 + (t3 + (t4 + (t5 + 0))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (Exec.skip _)))))

theorem prologue_spec (O : Oracle) : ∃ s' t,
    Exec O 2 3 (seqs [pro1, pro2, pro3, pro4, pro5]) (mem0 I w) s' t ∧ Lay I w s' ∧
      t ≤ 6 * (I.X.length * I.m) + 8 * I.X.length + 6 * I.m + 310 := by
  obtain ⟨s1, t1, e1, h01, h21, h31, h41, h51, h11, hhi1, hR1, ht1⟩ := pro1_spec I w O
  obtain ⟨s2, t2, e2, hR2, h62, h72, h82, h92, h102, h192, hfr2, ht2⟩ :=
    pro2_spec O s1 I.m I.X.length h21 h31 h41 h51
  have g2 : ∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 17 → x ≠ 19 →
      s2.N x = s1.N x := hfr2
  have hXB : I.X.length * I.m + 29 ≤ XBv I.m I.X.length := by unfold XBv; omega
  obtain ⟨s3, t3, e3, hR3, hcp3, hfr3, ht3⟩ := pro3_spec O s2 (XBv I.m I.X.length)
    (I.X.length * I.m) (mem0 I w).N
    (by rw [g2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h21])
    (by rw [g2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h31])
    h62 h192 hXB
    (fun x hx _ => by
      rw [g2 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hhi1 x hx])
  have g3 : ∀ x, x < XBv I.m I.X.length + 27 → x ≠ 11 → x ≠ 12 → x ≠ 17 → x ≠ 18 → x ≠ 20 →
      s3.N x = s2.N x := hfr3
  have hreg : ∀ x, x ≤ 10 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → s3.N x = s1.N x := by
    intro x hx a b c d e
    rw [g3 x (by unfold XBv; omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      g2 x a b c d e (by omega) (by omega) (by omega)]
  have hbase : ∀ x, 6 ≤ x → x ≤ 10 → s3.N x = s2.N x := fun x h1 h2 =>
    g3 x (by unfold XBv; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h13 : s3.N 1 = rv I w := by
    rw [hreg 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h11]
  set g : ℕ → ℕ := fun c => if 2 ≤ c then (mem0 I w).N c else 0 with hg
  have hgle : ∀ c, g c ≤ 1 := by
    intro c; simp only [hg]; split_ifs with h
    · exact mem0_le I w c h
    · omega
  have hrv : rv I w = (List.range' (29 - 27) 27).foldl (fun v c => 2 * v + g c) 0 :=
    foldl_congr regs _ _ (fun c hc => by
      have := (regs_mem.1 hc).1; simp only [hg, if_pos this]) 0
  obtain ⟨s4, t4, e4, hR4, h14, hg4, hfr4, ht4⟩ := ext_spec O (XBv I.m I.X.length) g hgle
    (by unfold XBv; omega) 27 (le_refl _) s3 (by rw [h13, hrv])
    (by rw [hreg 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h21])
    (by rw [hreg 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h31])
    (by rw [hbase 6 (by omega) (by omega), h62])
  have g4 : ∀ x, x ≠ 1 → x ≠ 17 → x ≠ 18 → x ≠ 19 →
      (x < XBv I.m I.X.length + 27 - 27 ∨ XBv I.m I.X.length + 27 ≤ x) → s4.N x = s3.N x := hfr4
  have hs4 : ∀ x, 2 ≤ x → x ≤ 10 → s4.N x = s2.N x := by
    intro x h1 h2
    rw [g4 x (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold XBv; omega)),
      g3 x (by unfold XBv; omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have h24 : s4.N 2 = 0 := by
    rw [hs4 2 (by omega) (by omega), g2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h21]
  have h34 : s4.N 3 = 1 := by
    rw [hs4 3 (by omega) (by omega), g2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h31]
  have h44 : s4.N 4 = I.m := by
    rw [hs4 4 (by omega) (by omega), g2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h41]
  have h54 : s4.N 5 = I.X.length := by
    rw [hs4 5 (by omega) (by omega), g2 5 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h51]
  obtain ⟨s5, t5, e5, hw5, hr05, hr15, hfr5, ht5⟩ := pro5_spec O s4 I.m h24 h34 h44
    (by rw [hs4 10 (by omega) (by omega), h102])
  have g5 : ∀ x, x ≠ 11 → x ≠ 17 → s5.N x = s4.N x := hfr5
  refine ⟨s5, _, exec_seqs5 e1 e2 e3 e4 e5, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr05, hr15⟩, ?_⟩
  · rw [g5 2 (by omega) (by omega), h24]
  · rw [g5 3 (by omega) (by omega), h34]
  · rw [g5 4 (by omega) (by omega), h44]
  · rw [g5 5 (by omega) (by omega), h54]
  · rw [g5 6 (by omega) (by omega), hs4 6 (by omega) (by omega), h62]
  · rw [g5 7 (by omega) (by omega), hs4 7 (by omega) (by omega), h72]
  · rw [g5 8 (by omega) (by omega), hs4 8 (by omega) (by omega), h82]
  · rw [g5 9 (by omega) (by omega), hs4 9 (by omega) (by omega), h92]
  · rw [g5 10 (by omega) (by omega), hs4 10 (by omega) (by omega), h102]
  · intro k hk e he
    have hlt := km_lt hk he
    have hX := hXB
    rw [g5 _ (by omega) (by omega), ← mem0_bit I w k e hk he]
    rcases Nat.lt_or_ge (k * I.m + e + 2) 29 with hs | hb
    · have := hg4 (k * I.m + e + 2) (by omega) hs
      rw [show XBv I.m I.X.length + (k * I.m + e + 2) - 2 = XBv I.m I.X.length + k * I.m + e by omega]
        at this
      rw [this]; simp only [hg]; rw [if_pos (by omega)]
    · rw [g4 _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))]
      have := hcp3 (k * I.m + e + 2) hb (by omega)
      rwa [show XBv I.m I.X.length + (k * I.m + e + 2) - 2 = XBv I.m I.X.length + k * I.m + e by omega]
        at this
  · intro e he
    rw [hw5 e he, hR4, hR3, hR2, hR1, mem0_R I w e he]
  · omega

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

lemma lay_keep (I : ExplicitInst) (w : Fin I.m → ℝ) {s s' : Mem} (h : Lay I w s)
    (hN : ∀ x, ProtN I x → s'.N x = s.N x)
    (hR : ∀ y, (y ≤ 1 ∨ I.m + 8 ≤ y) → s'.R y = s.R y) : Lay I w s' := by
  have p : ∀ x, 2 ≤ x → x ≤ 10 → s'.N x = s.N x := fun x a b => hN x (Or.inl ⟨a, b⟩)
  refine ⟨by rw [p 2 (by omega) (by omega), h.z0], by rw [p 3 (by omega) (by omega), h.z1],
    by rw [p 4 (by omega) (by omega), h.hm], by rw [p 5 (by omega) (by omega), h.hL],
    by rw [p 6 (by omega) (by omega), h.xb], by rw [p 7 (by omega) (by omega), h.fb],
    by rw [p 8 (by omega) (by omega), h.cb], by rw [p 9 (by omega) (by omega), h.cvb],
    by rw [p 10 (by omega) (by omega), h.rb], fun k hk e he => ?_, fun e he => ?_,
    by rw [hR 0 (by omega), h.r0], by rw [hR 1 (by omega), h.r1]⟩
  · rw [hN _ (Or.inr ⟨by omega, by have := km_lt hk he; omega⟩), h.bits k hk e he]
  · rw [hR _ (Or.inr (by omega)), h.wt e he]

lemma bitv_ne_iff (I : ExplicitInst) (i k : ℕ) :
    row I k ≠ row I i ↔ ∃ e < I.m, bitv I i e ≠ bitv I k e := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    apply h; funext e
    have := hc e.1 e.2
    simp only [bitv, e.2, dite_true] at this
    cases h1 : row I k e <;> cases h2 : row I i e <;> simp_all
  · rintro ⟨e, he, hne⟩ h
    apply hne; simp [bitv, he, h]

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- one comparison step -/
lemma cmpE_spec (O : Oracle) (s : Mem) (hL : Lay I w s) (i k e : ℕ) (hi : i < I.X.length)
    (hk : k < I.X.length) (he : e < I.m) (h14 : s.N 14 = XBv I.m I.X.length + i * I.m)
    (h28 : s.N 28 = XBv I.m I.X.length + k * I.m) (h13 : s.N 13 = e) :
    ∃ s' t, Exec O 2 3 cmpE s s' t ∧ s'.N 13 = e + 1 ∧
      s'.N 23 = (if bitv I i e ≠ bitv I k e then 1 else s.N 23) ∧
      (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 23 → s'.N x = s.N x) ∧ s'.R = s.R ∧ t ≤ 9 := by
  set l1 : List Instr := [.nadd 17 14 13, .nload 20 17, .nadd 17 28 13, .nload 21 17] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s
  set s1 := runB O l1 s with hs1
  have hbi := hL.bits i hi e he
  have hbk := hL.bits k hk e he
  have h20 : s1.N 20 = bitv I i e := by
    simp [hs1, hl1, runB, eff, Function.update_apply, h14, h13]
    rw [show XBv I.m I.X.length + i * I.m + e = XBv I.m I.X.length + i * I.m + e from rfl]
    have : XBv I.m I.X.length + i * I.m + e ≠ 17 := by unfold XBv; omega
    simp [this, hbi]
  have h21 : s1.N 21 = bitv I k e := by
    have g1 : XBv I.m I.X.length + k * I.m + e ≠ 17 := by unfold XBv; omega
    have g2 : XBv I.m I.X.length + k * I.m + e ≠ 20 := by unfold XBv; omega
    simp [hs1, hl1, runB, eff, Function.update_apply, h28, h13, g1, g2, hbk]
  have hfr1 : ∀ x, x ≠ 17 → x ≠ 20 → x ≠ 21 → s1.N x = s.N x := by
    intro x a b c; simp [hs1, hl1, runB, eff, Function.update_apply, a, b, c]
  have hR1 : s1.R = s.R := by simp [hs1, hl1, runB, eff]
  have h2' : s1.N 2 = 0 := by rw [hfr1 2 (by omega) (by omega) (by omega), hL.z0]
  have h3' : s1.N 3 = 1 := by rw [hfr1 3 (by omega) (by omega) (by omega), hL.z1]
  have h13' : s1.N 13 = e := by rw [hfr1 13 (by omega) (by omega) (by omega), h13]
  have hbl1 := bitv_le I i e
  have hbl2 := bitv_le I k e
  -- the conditional
  have hite : ∃ s2 t2, Exec O 2 3 (iteN 20 21 (nc 23 1) (iteN 21 20 (nc 23 1) skip)) s1 s2 t2 ∧
      s2.N 23 = (if bitv I i e ≠ bitv I k e then 1 else s.N 23) ∧
      (∀ x, x ≠ 23 → s2.N x = s1.N x) ∧ s2.R = s1.R ∧ t2 ≤ 4 := by
    by_cases hlt : s1.N 20 < s1.N 21
    · refine ⟨eff O (.nconst 23 1) s1, 2, Exec.iteN_t _ _ _ _ _ _ _ hlt (Exec.ins (.nconst 23 1) _ trivial),
        by simp [eff]; rw [h20, h21] at hlt; omega, fun x hx => by simp [eff, hx], by simp [eff],
        by omega⟩
    · by_cases hgt : s1.N 21 < s1.N 20
      · refine ⟨eff O (.nconst 23 1) s1, _, Exec.iteN_f _ _ _ _ _ _ _ hlt
          (Exec.iteN_t _ _ _ _ _ _ _ hgt (Exec.ins (.nconst 23 1) _ trivial)) (by simp [eff, h2', h3']),
          by simp [eff]; rw [h20, h21] at hgt; omega, fun x hx => by simp [eff, hx], by simp [eff],
          by omega⟩
      · refine ⟨s1, 4, Exec.iteN_f _ _ _ _ _ _ _ hlt
          (Exec.iteN_f _ _ _ _ _ _ _ hgt (Exec.skip _) (by rw [h2', h3']; omega)) (by rw [h2', h3']; omega),
          ?_, fun x _ => rfl, rfl, le_refl _⟩
        rw [h20, h21] at hlt hgt
        rw [if_neg (by omega), hfr1 23 (by omega) (by omega) (by omega)]
  obtain ⟨s2, t2, e2, h23, hfr2, hR2, ht2⟩ := hite
  have e3 := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 13 13 3) s2 trivial
  refine ⟨_, _, exec_seqs3 e1 e2 e3, ?_, ?_, ?_, ?_, ?_⟩
  · show Function.update s2.N 13 (s2.N 13 + s2.N 3) 13 = e + 1
    rw [Function.update_self, hfr2 13 (by omega), hfr2 3 (by omega), h13', h3']
  · show Function.update s2.N 13 (s2.N 13 + s2.N 3) 23 = _
    rw [Function.update_of_ne (by omega)]; exact h23
  · intro x a b c d f
    show Function.update s2.N 13 (s2.N 13 + s2.N 3) x = _
    rw [Function.update_of_ne a, hfr2 x f, hfr1 x b c d]
  · show s2.R = s.R
    rw [hR2, hR1]
  · simp [hl1]; omega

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

lemma qset (s : Mem) (P : ℕ → Prop) (h6 : s.N 6 = 40 + m)
    (hlist : ∀ v, (∃ j < s.N 13, s.N (40 + m + j) = v) ↔ (v < m ∧ P v)) :
    {e : Fin m | e.val ∈ List.ofFn (fun t : Fin (s.N 13) => s.N (s.N 6 + t))} = {e | P e.val} := by
  ext e
  simp only [Set.mem_setOf_eq, List.mem_ofFn, h6]
  constructor
  · rintro ⟨t, ht⟩; exact ((hlist e.val).1 ⟨t.1, t.2, ht⟩).2
  · intro hp
    obtain ⟨j, hj, hjv⟩ := (hlist e.val).2 ⟨e.2, hp⟩
    exact ⟨⟨j, hj⟩, hjv⟩

lemma query_R2 (M : Matroid (Fin m)) (s : Mem) (Q : Set (Fin m))
    (hQ : {e : Fin m | e.val ∈ List.ofFn (fun t : Fin (s.N 13) => s.N (s.N 6 + t))} = Q) :
    (M.Indep Q → (eff (indepOracle M) (.oracle 2 6 13) s).R 2 = 1) ∧
    (¬ M.Indep Q → (eff (indepOracle M) (.oracle 2 6 13) s).R 2 = 0) := by
  constructor
  · intro h; simp only [eff, Function.update_self, indepOracle]; rw [hQ]; simp [h]
  · intro h; simp only [eff, Function.update_self, indepOracle]; rw [hQ]; simp [h]

lemma isBase_of_insert (M : Matroid (Fin m)) (B : Set (Fin m)) (hI : M.Indep B)
    (h : ∀ e, e ∉ B → ¬ M.Indep (insert e B)) : M.IsBase B := by
  refine hI.isBase_of_maximal (fun J hJ hBJ => ?_)
  by_contra hne
  obtain ⟨e, heJ, heB⟩ := Set.exists_of_ssubset (HasSubset.Subset.ssubset_of_ne hBJ hne)
  exact h e heB (hJ.subset (Set.insert_subset heJ hBJ))

def Bset (m : ℕ) (s : Mem) : Set (Fin m) := {e | 0 < s.N (40 + e.val)}

theorem basis_spec (M : Matroid (Fin m)) (hE : M.E = Set.univ) (s : Mem) (hL : Lay w s)
    (hz : ∀ x, 40 ≤ x → s.N x = 0) :
    ∃ s' t, Exec (indepOracle M) 2 3 basisP s s' t ∧ Lay w s' ∧ M.IsBase (Bset m s') ∧
      (∀ v < m, s'.N (40 + v) ≤ 1) ∧ (∀ x, 40 + m + m ≤ x → s'.N x = s.N x) ∧
      t ≤ m * (m * 17 + 14) + 3 := by
  set O := indepOracle M
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by simp [hs0, eff, Function.update_apply, hx]
  have hL0 : Lay w s0 := lay_keep w hL (fun x a b => hN0 x (by omega)) (fun y _ => by simp [hs0, eff])
  let Inv : ℕ → Mem → Prop := fun k s' => Lay w s' ∧ s'.N 18 = k ∧
    (∀ v, v < k → s'.N (40 + v) ≤ 1) ∧ (∀ v, k ≤ v → v < m → s'.N (40 + v) = 0) ∧
    M.Indep (Bset m s') ∧ (∀ e : Fin m, e.val < k → s'.N (40 + e.val) = 0 → ¬ M.Indep (insert e (Bset m s'))) ∧
    (∀ x, 40 + m + m ≤ x → s'.N x = s.N x)
  have hI0 : Inv 0 s0 := by
    have hB0 : Bset m s0 = ∅ := by
      ext e; simp [Bset, hN0 _ (show 40 + e.val ≠ 18 by omega), hz _ (show 40 ≤ 40 + e.val by omega)]
    refine ⟨hL0, by simp [hs0, eff], fun v hv => by omega, fun v _ _ => ?_, by rw [hB0]; exact M.empty_indep,
      fun e he => by omega, fun x hx => hN0 x (by omega)⟩
    rw [hN0 _ (by omega), hz _ (by omega)]
  obtain ⟨s1, t1, e1, ⟨hL1, _, h01, hz1, hind, hmax, hfr1⟩, ht1⟩ :=
    for_rule O 2 3 18 4 (seqs [block [.nadd 10 4 2, .nadd 11 18 2], build, query,
      iteR 0 2 (block [.nadd 14 5 18, .nstore 14 3]) skip, na 18 18 3]) 0 m (m * 17 + 12) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun k s' hk ⟨hLk, h18, h01, hzk, hindk, hmaxk, hfrk⟩ => by
      have ea := exec_block O 2 3 [.nadd 10 4 2, .nadd 11 18 2] (by simp [Plain]) s'
      set sa := runB O [.nadd 10 4 2, .nadd 11 18 2] s' with hsa
      have hNa : ∀ x, x ≠ 10 → x ≠ 11 → sa.N x = s'.N x := by
        intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
      have hLa : Lay w sa := lay_keep w hLk (fun x a b => hNa x (by omega) (by omega))
        (fun y _ => by simp [hsa, runB, eff])
      obtain ⟨sb, tb, eb, hLb, _, hlist, hfrb, hRb, htb⟩ := build_spec w O sa hLa m k
        (by simp [hsa, runB, eff, Function.update_apply, hLk.hm, hLk.z0])
        (by simp [hsa, runB, eff, Function.update_apply, h18, hLk.z0])
      have ec := Exec.ins (O := O) (a := 2) (b := 3) (.oracle 2 6 13) sb trivial
      set sc := eff O (.oracle 2 6 13) sb with hsc
      have hQ : {e : Fin m | e.val ∈ List.ofFn (fun t : Fin (sb.N 13) => sb.N (sb.N 6 + t))} =
          insert ⟨k, hk⟩ (Bset m s') := by
        rw [qset sb _ hLb.qb hlist]
        ext e
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Bset, Fin.ext_iff]
        rw [hNa _ (by omega) (by omega)]
        constructor
        · rintro (⟨h, _⟩ | h)
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl ⟨h, by omega⟩
      have hR2 := query_R2 M sb _ hQ
      have hNc : ∀ x, sc.N x = sb.N x := fun x => by simp [hsc, eff]
      have hLc : Lay w sc := lay_keep w hLb (fun x _ _ => hNc x) (fun y hy => by
        simp only [hsc, eff]; rw [Function.update_of_ne (by omega)])
      have hb : ∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 10 → x ≠ 11 →
          (x < 40 + m ∨ 40 + m + m ≤ x) → sc.N x = s'.N x := fun x a b c d f g h => by
        rw [hNc, hfrb x a b c d h, hNa x f g]
      have h18c : sc.N 18 = k := by
        rw [hb 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), h18]
      have hzc : sc.N 2 < sc.N 3 := by rw [hLc.z0, hLc.z1]; omega
      have hBc : Bset m sc = Bset m s' := by
        ext e; simp only [Bset, Set.mem_setOf_eq]
        rw [hb _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
      by_cases hind : M.Indep (insert ⟨k, hk⟩ (Bset m s'))
      · have hlt : sc.R 0 < sc.R 2 := by rw [hsc, hR2.1 hind, ← hsc, hLc.r0]; norm_num
        have ed := exec_block O 2 3 [.nadd 14 5 18, .nstore 14 3] (by simp [Plain]) sc
        set sd := runB O [.nadd 14 5 18, .nstore 14 3] sc with hsd
        have q1 : 40 + k ≠ 14 := by omega
        have hNd : ∀ x, x ≠ 14 → x ≠ 40 + k → sd.N x = sc.N x := by
          intro x a b; simp [hsd, runB, eff, Function.update_apply, a, hLc.bf, h18c]
          intro h; exact absurd h b
        have hdk : sd.N (40 + k) = 1 := by
          simp [hsd, runB, eff, Function.update_apply, hLc.bf, h18c]; exact hLc.z1
        have hLd : Lay w sd := lay_keep w hLc (fun x a b => hNd x (by omega) (by omega))
          (fun y _ => by simp [hsd, runB, eff])
        have ee := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 18 18 3) sd trivial
        set se := eff O (.nadd 18 18 3) sd with hse
        have hNe : ∀ x, x ≠ 18 → se.N x = sd.N x := fun x hx => by simp [hse, eff, Function.update_apply, hx]
        have hcell : ∀ v, v < m → v ≠ k → se.N (40 + v) = s'.N (40 + v) := fun v hv hvk => by
          rw [hNe _ (by omega), hNd _ (by omega) (by omega), hb _ (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (Or.inl (by omega))]
        have hBe : Bset m se = insert ⟨k, hk⟩ (Bset m s') := by
          ext e; simp only [Bset, Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]
          by_cases hek : e.val = k
          · rw [hek, hNe _ (by omega), hdk]; simp
          · rw [hcell e.val e.2 hek]; simp [hek]
        refine ⟨se, _, exec_seqs5 ea eb ec (Exec.iteR_t _ _ _ _ _ _ _ hlt ed) ee,
          ⟨lay_keep w hLd (fun x a b => hNe x (by omega)) (fun y _ => by simp [hse, eff]), ?_,
            fun v hv => ?_, fun v hv hvm => ?_, by rw [hBe]; exact hind, fun e he hez => ?_,
            fun x hx => ?_⟩, ?_⟩
        · simp [hse, eff, hNd 18 (by omega) (by omega), h18c, hNd 3 (by omega) (by omega), hLc.z1]
        · by_cases hvk : v = k
          · rw [hvk, hNe _ (by omega), hdk]
          · rw [hcell v (by omega) hvk]; exact h01 v (by omega)
        · rw [hcell v hvm (by omega)]; exact hzk v (by omega) hvm
        · rw [hBe]
          have hek : e.val ≠ k := by
            intro h; have := hez; rw [h, hNe _ (by omega), hdk] at this; omega
          rw [hcell e.val e.2 hek] at hez
          intro hi
          exact hmaxk e (by omega) hez (hi.subset (Set.insert_subset_insert (Set.subset_insert _ _)))
        · rw [hNe _ (by omega), hNd _ (by omega) (by omega), hb _ (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (Or.inr hx), hfrk x hx]
        · simp; omega
      · have hlt : ¬ sc.R 0 < sc.R 2 := by rw [hsc, hR2.2 hind, ← hsc, hLc.r0]; norm_num
        have ee := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 18 18 3) sc trivial
        set se := eff O (.nadd 18 18 3) sc with hse
        have hNe : ∀ x, x ≠ 18 → se.N x = sc.N x := fun x hx => by simp [hse, eff, Function.update_apply, hx]
        have hcell : ∀ v, v < m → se.N (40 + v) = s'.N (40 + v) := fun v hv => by
          rw [hNe _ (by omega), hb _ (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (Or.inl (by omega))]
        have hBe : Bset m se = Bset m s' := by
          ext e; simp only [Bset, Set.mem_setOf_eq]; rw [hcell e.val e.2]
        refine ⟨se, _, exec_seqs5 ea eb ec (Exec.iteR_f _ _ _ _ _ _ _ hlt (Exec.skip _) hzc) ee,
          ⟨lay_keep w hLc (fun x a b => hNe x (by omega)) (fun y _ => by simp [hse, eff]), ?_,
            fun v hv => ?_, fun v hv hvm => ?_, by rw [hBe]; exact hindk, fun e he hez => ?_,
            fun x hx => ?_⟩, ?_⟩
        · simp [hse, eff, h18c, hLc.z1]
        · by_cases hvk : v = k
          · rw [hvk, hcell k hk, hzk k le_rfl hk]; omega
          · rw [hcell v (by omega)]; exact h01 v (by omega)
        · rw [hcell v hvm]; exact hzk v (by omega) hvm
        · rw [hBe]
          rw [hcell e.val e.2] at hez
          by_cases hek : e.val = k
          · have : e = ⟨k, hk⟩ := Fin.ext hek
            rw [this]; exact hind
          · exact hmaxk e (by omega) hez
        · rw [hNe _ (by omega), hb _ (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (Or.inr hx), hfrk x hx]
        · simp; omega) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, hL1, isBase_of_insert M _ hind (fun e he => ?_), fun v hv => h01 v hv,
    hfr1, ?_⟩
  · have : s1.N (40 + e.val) = 0 := by
      simp only [Bset, Set.mem_setOf_eq, not_lt, Nat.le_zero] at he; exact he
    exact hmax e e.2 this
  · simp at ht1 ⊢; nlinarith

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

lemma trans_aux : ∀ n, ∀ C₁ C₂ : Set α, (C₁ ∪ C₂).ncard = n → M.IsCircuit C₁ → M.IsCircuit C₂ →
    (C₁ ∩ C₂).Nonempty → ∀ x ∈ C₁, ∀ z ∈ C₂, ∃ C, M.IsCircuit C ∧ x ∈ C ∧ z ∈ C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C₁ C₂ hn hC₁ hC₂ ⟨y, hy₁, hy₂⟩ x hx z hz
  by_cases hx₂ : x ∈ C₂
  · exact ⟨C₂, hC₂, hx₂, hz⟩
  by_cases hz₁ : z ∈ C₁
  · exact ⟨C₁, hC₁, hx, hz₁⟩
  obtain ⟨C₃, hC₃s, hC₃, hzC₃⟩ := hC₂.strong_elimination hC₁ hy₂ hy₁ hz hz₁
  obtain ⟨C₄, hC₄s, hC₄, hxC₄⟩ := hC₁.strong_elimination hC₂ hy₁ hy₂ hx hx₂
  by_cases hx₃ : x ∈ C₃
  · exact ⟨C₃, hC₃, hx₃, hzC₃⟩
  by_cases hz₄ : z ∈ C₄
  · exact ⟨C₄, hC₄, hxC₄, hz₄⟩
  have hfin : (C₁ ∪ C₂).Finite := toFinite _
  by_cases h34 : (C₄ ∩ C₃).Nonempty
  · have hsub : C₄ ∪ C₃ ⊆ (C₁ ∪ C₂) \ {y} := union_subset (hC₄s.trans (by
        rw [union_comm])) (hC₃s.trans (by rw [union_comm]))
    have hlt : (C₄ ∪ C₃).ncard < n := by
      rw [← hn]
      calc (C₄ ∪ C₃).ncard ≤ ((C₁ ∪ C₂) \ {y}).ncard := ncard_le_ncard hsub (hfin.subset sdiff_subset)
        _ < (C₁ ∪ C₂).ncard := ncard_diff_singleton_lt_of_mem (Or.inl hy₁) hfin
    exact ih _ hlt C₄ C₃ rfl hC₄ hC₃ h34 x hxC₄ z hzC₃
  · rw [not_nonempty_iff_eq_empty] at h34
    -- `C₃ ⊄ C₂`
    have hu : ∃ u ∈ C₃, u ∉ C₂ := by
      by_contra hcon; push_neg at hcon
      have := hC₃.eq_of_subset_isCircuit hC₂ hcon
      have hyC₃ : y ∉ C₃ := fun h => ((hC₃s h).2 rfl)
      exact hyC₃ (this ▸ hy₂)
    obtain ⟨u, hu₃, hu₂⟩ := hu
    have hu₁ : u ∈ C₁ := by
      have := (hC₃s hu₃).1; rcases this with h | h
      · exact absurd h hu₂
      · exact h
    have hv : ∃ v ∈ C₄, v ∉ C₁ := by
      by_contra hcon; push_neg at hcon
      have := hC₄.eq_of_subset_isCircuit hC₁ hcon
      have hyC₄ : y ∉ C₄ := fun h => ((hC₄s h).2 rfl)
      exact hyC₄ (this ▸ hy₁)
    obtain ⟨v, hv₄, hv₁⟩ := hv
    have hv₂ : v ∈ C₂ := by
      have := (hC₄s hv₄).1; rcases this with h | h
      · exact absurd h hv₁
      · exact h
    have hv₃ : v ∉ C₃ := fun h => by
      have : v ∈ C₄ ∩ C₃ := ⟨hv₄, h⟩; rw [h34] at this; exact this
    have hsub : C₁ ∪ C₃ ⊆ (C₁ ∪ C₂) \ {v} := by
      intro a ha
      rcases ha with ha | ha
      · exact ⟨Or.inl ha, fun h => hv₁ (h ▸ ha)⟩
      · exact ⟨(hC₃s ha).1.symm, fun h => hv₃ (h ▸ ha)⟩
    have hlt : (C₁ ∪ C₃).ncard < n := by
      rw [← hn]
      calc (C₁ ∪ C₃).ncard ≤ ((C₁ ∪ C₂) \ {v}).ncard := ncard_le_ncard hsub (hfin.subset sdiff_subset)
        _ < (C₁ ∪ C₂).ncard := ncard_diff_singleton_lt_of_mem (Or.inr hv₂) hfin
    exact ih _ hlt C₁ C₃ rfl hC₁ hC₃ ⟨u, hu₁, hu₃⟩ x hx z hzC₃

lemma rel_refl (e : α) : Rel M e e := Or.inl rfl

lemma rel_symm {e f : α} (h : Rel M e f) : Rel M f e := by
  rcases h with rfl | ⟨C, hC, he, hf⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨C, hC, hf, he⟩

lemma rel_trans {e f g : α} (h₁ : Rel M e f) (h₂ : Rel M f g) : Rel M e g := by
  rcases h₁ with rfl | ⟨C₁, hC₁, he, hf₁⟩
  · exact h₂
  rcases h₂ with rfl | ⟨C₂, hC₂, hf₂, hg⟩
  · exact Or.inr ⟨C₁, hC₁, he, hf₁⟩
  exact Or.inr (trans_aux M _ C₁ C₂ rfl hC₁ hC₂ ⟨f, hf₁, hf₂⟩ e he g hg)

/-- adjacency in the fundamental graph of the base `B` -/
def adjB (B : Set α) (x y : α) : Prop := x ∈ B ∧ y ∉ B ∧ M.Indep (insert y B \ {x})

def Gr (B : Set α) (x y : α) : Prop := adjB M B x y ∨ adjB M B y x

lemma rel_of_adjB {B : Set α} (hB : M.IsBase B) (hE : M.E = univ) {x y : α} (h : adjB M B x y) :
    Rel M x y := by
  obtain ⟨hx, hy, hi⟩ := h
  have hyE : y ∈ M.E := by rw [hE]; trivial
  have hC := hB.fundCircuit_isCircuit hyE hy
  have hcl : y ∈ M.closure B := by rw [hB.closure_eq]; exact hyE
  have hxC : x ∈ M.fundCircuit y B := (hB.indep.mem_fundCircuit_iff hcl hy).2 hi
  exact Or.inr ⟨_, hC, hxC, M.mem_fundCircuit y B⟩

lemma rel_of_reach {B : Set α} (hB : M.IsBase B) (hE : M.E = univ) {x y : α}
    (h : Relation.ReflTransGen (Gr M B) x y) : Rel M x y := by
  induction h with
  | refl => exact rel_refl M x
  | tail _ hbc ih =>
    refine rel_trans M ih ?_
    rcases hbc with h | h
    · exact rel_of_adjB M hB hE h
    · exact rel_symm M (rel_of_adjB M hB hE h)

lemma gr_symm (B : Set α) : Symmetric (Gr M B) := fun _ _ h => h.symm

lemma rt_symm (B : Set α) {a b : α} (h : Relation.ReflTransGen (Gr M B) a b) :
    Relation.ReflTransGen (Gr M B) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (gr_symm M B hbc)).trans ih

/-- every circuit lies in one component of the fundamental graph -/
lemma circuit_reach {B : Set α} (hB : M.IsBase B) (hE : M.E = univ) :
    ∀ n, ∀ C : Set α, (C \ B).ncard = n → M.IsCircuit C → ∃ f ∈ C, ∀ z ∈ C,
      Relation.ReflTransGen (Gr M B) f z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hn hC
  have hnot : ¬ C ⊆ B := fun h => hC.not_indep (hB.indep.subset h)
  obtain ⟨f, hfC, hfB⟩ := not_subset.1 hnot
  have hfE : f ∈ M.E := by rw [hE]; trivial
  have hcl : f ∈ M.closure B := by rw [hB.closure_eq]; exact hfE
  set Cf := M.fundCircuit f B with hCf
  have hCfc : M.IsCircuit Cf := hB.fundCircuit_isCircuit hfE hfB
  have hCf_reach : ∀ u ∈ Cf, Relation.ReflTransGen (Gr M B) f u := by
    intro u hu
    by_cases huf : u = f
    · rw [huf]
    · have huB : u ∈ B := by
        have := M.fundCircuit_subset_insert f B hu
        rcases this with h | h
        · exact absurd h huf
        · exact h
      have hi := (hB.indep.mem_fundCircuit_iff hcl hfB).1 hu
      exact Relation.ReflTransGen.single (Or.inr ⟨huB, hfB, hi⟩)
  refine ⟨f, hfC, fun z hz => ?_⟩
  by_cases hzf : z ∈ Cf
  · exact hCf_reach z hzf
  obtain ⟨C₃, hC₃s, hC₃, hzC₃⟩ := hC.strong_elimination hCfc hfC (M.mem_fundCircuit f B) hz hzf
  have hfin : (C \ B).Finite := toFinite _
  have hsub : C₃ \ B ⊆ (C \ B) \ {f} := by
    intro a ⟨ha3, haB⟩
    have h1 := hC₃s ha3
    refine ⟨⟨?_, haB⟩, h1.2⟩
    rcases h1.1 with h | h
    · exact h
    · have := M.fundCircuit_subset_insert f B h
      rcases this with h' | h'
      · exact absurd h' h1.2
      · exact absurd h' haB
  have hlt : (C₃ \ B).ncard < n := by
    rw [← hn]
    calc (C₃ \ B).ncard ≤ ((C \ B) \ {f}).ncard := ncard_le_ncard hsub (hfin.subset sdiff_subset)
      _ < (C \ B).ncard := ncard_diff_singleton_lt_of_mem ⟨hfC, hfB⟩ hfin
  obtain ⟨g, hg, hgall⟩ := ih _ hlt C₃ rfl hC₃
  -- `C₃` meets `Cf \ {f}`
  have hmeet : ∃ u ∈ C₃, u ∈ Cf := by
    by_contra hcon; push_neg at hcon
    have hss : C₃ ⊆ C := fun a ha => by
      rcases (hC₃s ha).1 with h | h
      · exact h
      · exact absurd h (hcon a ha)
    have := hC₃.eq_of_subset_isCircuit hC hss
    have hfC₃ : f ∉ C₃ := fun h => (hC₃s h).2 rfl
    exact hfC₃ (this ▸ hfC)
  obtain ⟨u, hu₃, huf⟩ := hmeet
  have hsymm := gr_symm M B
  have h1 : Relation.ReflTransGen (Gr M B) u z :=
    (rt_symm M B (hgall u hu₃)).trans (hgall z hzC₃)
  exact (hCf_reach u huf).trans h1

lemma circuit_reach' {B : Set α} (hB : M.IsBase B) (hE : M.E = univ) {C : Set α}
    (hC : M.IsCircuit C) {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    Relation.ReflTransGen (Gr M B) x y := by
  obtain ⟨f, _, hf⟩ := circuit_reach M hB hE _ C rfl hC
  exact (rt_symm M B (hf x hx)).trans (hf y hy)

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

lemma want_succ (B : Set (Fin m)) (i j a b : ℕ) (hj : j < m) (ha : a < m) (hb : b < m) :
    want M B (i * m + j + 1) a b ↔ want M B (i * m + j) a b ∨
      (a = i ∧ b = j ∧ (i = j ∨ adjN M B i j)) ∨ (a = j ∧ b = i ∧ adjN M B i j) := by
  unfold want
  rw [plt hj hb, plt hj ha]
  constructor
  · rintro (⟨h1, h2 | ⟨rfl, rfl⟩⟩ | ⟨h1, h2 | ⟨rfl, rfl⟩⟩ | ⟨h1, h2 | ⟨rfl, rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl h1⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr h1⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (Or.inr ⟨rfl, rfl, h1⟩)
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨rfl, rfl, h | h⟩ | ⟨rfl, rfl, h⟩)
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inr (Or.inl ⟨h1, Or.inl h2⟩)
    · exact Or.inr (Or.inr ⟨h1, Or.inl h2⟩)
    · exact Or.inl ⟨h, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨h, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨h, Or.inr ⟨rfl, rfl⟩⟩)

/-- one step of the matrix invariant, given the cell values after the step -/
lemma rminv_step (B : Set (Fin m)) (i j : ℕ) (hi : i < m) (hj : j < m) (s s' : Mem)
    (h : RMInv M B (i * m + j) s)
    (hnew : ∀ a < m, ∀ b < m, ((a = i ∧ b = j ∧ (i = j ∨ adjN M B i j)) ∨ (a = j ∧ b = i ∧ adjN M B i j)) →
      s'.N (RMa m a b) = 1)
    (hold : ∀ a < m, ∀ b < m, ¬ ((a = i ∧ b = j ∧ (i = j ∨ adjN M B i j)) ∨ (a = j ∧ b = i ∧ adjN M B i j)) →
      s'.N (RMa m a b) = s.N (RMa m a b)) :
    RMInv M B (i * m + j + 1) s' := by
  intro a ha b hb
  rw [want_succ M B i j a b hj ha hb]
  by_cases hc : (a = i ∧ b = j ∧ (i = j ∨ adjN M B i j)) ∨ (a = j ∧ b = i ∧ adjN M B i j)
  · rw [hnew a ha b hb hc]; exact ⟨le_refl _, ⟨fun _ => Or.inr hc, fun _ => by omega⟩⟩
  · rw [hold a ha b hb hc]
    obtain ⟨h1, h2⟩ := h a ha b hb
    refine ⟨h1, ⟨fun hp => Or.inl (h2.1 hp), fun hp => ?_⟩⟩
    rcases hp with hp | hp
    · exact h2.2 hp
    · exact absurd hp hc

/-- addresses of distinct cells differ -/
lemma rma_ne {a b a' b' : ℕ} (hb : b < m) (hb' : b' < m) (h : ¬ (a = a' ∧ b = b')) :
    RMa m a b ≠ RMa m a' b' := by
  intro he
  have : a' * m + b' = a * m + b := by unfold RMa at he; omega
  obtain ⟨h1, h2⟩ := pinj hb hb' this
  exact h ⟨h1.symm, h2.symm⟩


lemma setBoth_N (O : Oracle) (s : Mem) (A1 A2 : ℕ) (h1 : s.N 7 + s.N 23 + s.N 17 = A1)
    (h2 : s.N 7 + s.N 24 + s.N 16 = A2) (hA1 : 40 ≤ A1) (hA2 : 40 ≤ A2) (x : ℕ) (hx : x ≠ 14) :
    (runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3, .nadd 14 7 24, .nadd 14 14 16, .nstore 14 3] s).N x =
      if x = A1 ∨ x = A2 then s.N 3 else s.N x := by
  simp [runB, eff, Function.update_apply]
  split_ifs <;> omega

lemma diag_N (O : Oracle) (s : Mem) (A1 : ℕ) (h1 : s.N 7 + s.N 23 + s.N 17 = A1)
    (hA1 : 40 ≤ A1) (x : ℕ) (hx : x ≠ 14) :
    (runB O [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3] s).N x =
      if x = A1 then s.N 3 else s.N x := by
  simp [runB, eff, Function.update_apply]
  split_ifs <;> omega

theorem offd_spec (s : Mem) (hL : Lay w s) (B : Set (Fin m)) (hB : Bset m s = B)
    (i j : ℕ) (hi : i < m) (hj : j < m) (hij : i ≠ j) (h16 : s.N 16 = i) (h17 : s.N 17 = j)
    (h23 : s.N 23 = i * m) (h24 : s.N 24 = j * m) :
    ∃ s' t, Exec (indepOracle M) 2 3 offd s s' t ∧ Lay w s' ∧
      (adjN M B i j → s'.N (RMa m i j) = 1 ∧ s'.N (RMa m j i) = 1) ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 20 →
        (x < 40 + m ∨ 40 + m + m ≤ x) →
        (adjN M B i j → x ≠ RMa m i j ∧ x ≠ RMa m j i) → s'.N x = s.N x) ∧ t ≤ m * 17 + 30 := by
  set O := indepOracle M
  have ea := exec_block O 2 3 [.nadd 14 5 16, .nload 15 14, .nadd 14 5 17, .nload 20 14]
    (by simp [Plain]) s
  set sa := runB O [.nadd 14 5 16, .nload 15 14, .nadd 14 5 17, .nload 20 14] s with hsa
  have hNa : ∀ x, x ≠ 14 → x ≠ 15 → x ≠ 20 → sa.N x = s.N x := by
    intro x a b c; simp [hsa, runB, eff, Function.update_apply, a, b, c]
  have q1 : 40 + i ≠ 14 := by omega
  have q2 : 40 + j ≠ 14 := by omega
  have q3 : 40 + j ≠ 15 := by omega
  have h15 : sa.N 15 = s.N (40 + i) := by
    simp [hsa, runB, eff, Function.update_apply, hL.bf, h16, q1]
  have h20 : sa.N 20 = s.N (40 + j) := by
    simp [hsa, runB, eff, Function.update_apply, hL.bf, h17, q2, q3]
  have hLa : Lay w sa := lay_keep w hL (fun x a b => hNa x (by omega) (by omega) (by omega))
    (fun y _ => by simp [hsa, runB, eff])
  have hzA : sa.N 2 < sa.N 3 := by rw [hLa.z0, hLa.z1]; omega
  have hBi : adjN M B i j → 0 < s.N (40 + i) ∧ ¬ 0 < s.N (40 + j) ∧
      M.Indep (insert ⟨j, hj⟩ B \ {⟨i, hi⟩}) := by
    rintro ⟨ha, hb, hx, hy, hI⟩
    rw [← hB] at hx hy
    exact ⟨hx, hy, hI⟩
  by_cases c1 : 0 < s.N (40 + i)
  swap
  · refine ⟨sa, _, exec_seqs2 ea (Exec.iteN_f _ _ _ _ _ _ _ (by rw [hLa.z0, h15]; exact c1)
      (Exec.skip sa) hzA), hLa, fun h => absurd (hBi h).1 c1,
      fun x a b c d f g h _ _ => hNa x f g h, by simp⟩
  by_cases c2 : 0 < s.N (40 + j)
  · refine ⟨sa, _, exec_seqs2 ea (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, h15]; exact c1)
      (Exec.iteN_t _ _ _ _ _ _ _ (by rw [hLa.z0, h20]; exact c2) (Exec.skip sa))), hLa,
      fun h => absurd c2 (hBi h).2.1, fun x a b c d f g h _ _ => hNa x f g h, by simp⟩
  have eb := exec_block O 2 3 [.nadd 10 16 2, .nadd 11 17 2] (by simp [Plain]) sa
  set sb := runB O [.nadd 10 16 2, .nadd 11 17 2] sa with hsb
  have hNb : ∀ x, x ≠ 10 → x ≠ 11 → sb.N x = sa.N x := by
    intro x a b; simp [hsb, runB, eff, Function.update_apply, a, b]
  have hLb : Lay w sb := lay_keep w hLa (fun x a b => hNb x (by omega) (by omega))
    (fun y _ => by simp [hsb, runB, eff])
  obtain ⟨sc, tc, ec, hLc, _, hlist, hfrc, hRc, htc⟩ := build_spec w O sb hLb i j
    (by simp [hsb, runB, eff, Function.update_apply, hNa 16 (by omega) (by omega) (by omega), h16, hLa.z0])
    (by simp [hsb, runB, eff, Function.update_apply, hNa 17 (by omega) (by omega) (by omega), h17, hLa.z0])
  have hQ : {e : Fin m | e.val ∈ List.ofFn (fun t : Fin (sc.N 13) => sc.N (sc.N 6 + t))} =
      insert ⟨j, hj⟩ B \ {⟨i, hi⟩} := by
    rw [qset sc _ hLc.qb hlist, ← hB]
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, Bset,
      Fin.ext_iff, Fin.val_mk]
    rw [hNb _ (by omega) (by omega), hNa _ (by omega) (by omega) (by omega)]
    constructor
    · rintro (⟨h, h'⟩ | h)
      · exact ⟨Or.inr h, h'⟩
      · exact ⟨Or.inl h, by omega⟩
    · rintro ⟨h | h, h'⟩
      · exact Or.inr h
      · exact Or.inl ⟨h, h'⟩
  have hR2 := query_R2 M sc _ hQ
  have ed := Exec.ins (O := O) (a := 2) (b := 3) (.oracle 2 6 13) sc trivial
  set sd := eff O (.oracle 2 6 13) sc with hsd
  have hNd : ∀ x, sd.N x = sc.N x := fun x => by simp [hsd, eff]
  have hLd : Lay w sd := lay_keep w hLc (fun x _ _ => hNd x) (fun y hy => by
    simp only [hsd, eff]; rw [Function.update_of_ne (by omega)])
  have hcd : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 20 →
      (x < 40 + m ∨ 40 + m + m ≤ x) → sd.N x = s.N x := fun x a b c d f g h k => by
    rw [hNd, hfrc x c d f g k, hNb x a b, hNa x f g h]
  have hzd : sd.N 2 < sd.N 3 := by rw [hLd.z0, hLd.z1]; omega
  have hc1 : sa.N 2 < sa.N 15 := by rw [hLa.z0, h15]; exact c1
  have hc2 : ¬ sa.N 2 < sa.N 20 := by rw [hLa.z0, h20]; exact c2
  by_cases hind : M.Indep (insert ⟨j, hj⟩ B \ {⟨i, hi⟩})
  · have hlt : sd.R 0 < sd.R 2 := by rw [hsd, hR2.1 hind, ← hsd, hLd.r0]; norm_num
    set L6 : List Instr := [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3, .nadd 14 7 24,
      .nadd 14 14 16, .nstore 14 3] with hL6
    have ee := exec_block O 2 3 L6 (by simp [hL6, Plain]) sd
    set se := runB O L6 sd with hse
    have v7 : sd.N 7 = 40 + m + m := hLd.rm
    have v23 : sd.N 23 = i * m := by
      rw [hcd 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)), h23]
    have v24 : sd.N 24 = j * m := by
      rw [hcd 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)), h24]
    have v16 : sd.N 16 = i := by
      rw [hcd 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)), h16]
    have v17 : sd.N 17 = j := by
      rw [hcd 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)), h17]
    have hNe := setBoth_N O sd (RMa m i j) (RMa m j i) (by rw [v7, v23, v17])
      (by rw [v7, v24, v16]) (by unfold RMa; omega) (by unfold RMa; omega)
    have hRe : se.R = sd.R := by simp [hse, hL6, runB, eff]
    have hLe : Lay w se := lay_keep w hLd (fun x a b => by
        rw [hse, hNe x (by omega)]; rw [if_neg (by unfold RMa; omega)])
      (fun y _ => by rw [hRe])
    refine ⟨se, _, exec_seqs2 ea (Exec.iteN_t _ _ _ _ _ _ _ hc1 (Exec.iteN_f _ _ _ _ _ _ _ hc2
      (exec_seqs4 eb ec ed (Exec.iteR_t _ _ _ _ _ _ _ hlt ee)) (by rw [hLe.z0, hLe.z1]; omega))),
      hLe, fun _ => ⟨?_, ?_⟩, fun x a b c d f g h k hx => ?_, ?_⟩
    · rw [hse, hNe _ (by unfold RMa; omega), if_pos (Or.inl rfl), hLd.z1]
    · rw [hse, hNe _ (by unfold RMa; omega), if_pos (Or.inr rfl), hLd.z1]
    · have hadj : adjN M B i j := ⟨hi, hj, by rw [← hB]; exact c1, by rw [← hB]; exact c2,
        hind⟩
      obtain ⟨n1, n2⟩ := hx hadj
      rw [hse, hNe x f, if_neg (by tauto), hcd x a b c d f g h k]
    · simp [hL6] at htc ⊢; omega
  · have hlt : ¬ sd.R 0 < sd.R 2 := by rw [hsd, hR2.2 hind, ← hsd, hLd.r0]; norm_num
    refine ⟨sd, _, exec_seqs2 ea (Exec.iteN_t _ _ _ _ _ _ _ hc1 (Exec.iteN_f _ _ _ _ _ _ _ hc2
      (exec_seqs4 eb ec ed (Exec.iteR_f _ _ _ _ _ _ _ hlt (Exec.skip sd) hzd)) hzd)),
      hLd, fun h => absurd (hBi h).2.2 hind, fun x a b c d f g h k _ => hcd x a b c d f g h k, ?_⟩
    simp at htc ⊢; omega


lemma rma_lo (a b : ℕ) : 40 + m + m ≤ RMa m a b := by unfold RMa; omega
lemma rma_hi {a b : ℕ} (ha : a < m) (hb : b < m) : RMa m a b < 40 + m + m + m * m := by
  have := pmlt ha hb; unfold RMa; omega

theorem adjBody_spec (s : Mem) (hL : Lay w s) (B : Set (Fin m)) (hB : Bset m s = B)
    (i j : ℕ) (hi : i < m) (hj : j < m) (h16 : s.N 16 = i) (h17 : s.N 17 = j)
    (h23 : s.N 23 = i * m) (h24 : s.N 24 = j * m) (hinv : RMInv M B (i * m + j) s) :
    ∃ s' t, Exec (indepOracle M) 2 3 adjBody s s' t ∧ Lay w s' ∧ RMInv M B (i * m + j + 1) s' ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 20 →
        (x < 40 + m ∨ 40 + m + m + m * m ≤ x) → s'.N x = s.N x) ∧ t ≤ m * 17 + 34 := by
  set O := indepOracle M
  have hoff : i ≠ j → ∃ s' t, Exec O 2 3 offd s s' t ∧ Lay w s' ∧ RMInv M B (i * m + j + 1) s' ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 20 →
        (x < 40 + m ∨ 40 + m + m + m * m ≤ x) → s'.N x = s.N x) ∧ t ≤ m * 17 + 30 := by
    intro hij
    obtain ⟨s', t, he, hL', hset, hfr, ht⟩ := offd_spec w M s hL B hB i j hi hj hij h16 h17 h23 h24
    refine ⟨s', t, he, hL', rminv_step M B i j hi hj s s' hinv ?_ ?_, ?_, ht⟩
    · intro a ha b hb hc
      rcases hc with ⟨rfl, rfl, h | h⟩ | ⟨rfl, rfl, h⟩
      · exact absurd h hij
      · exact (hset h).1
      · exact (hset h).2
    · intro a ha b hb hc
      have hlo := rma_lo (m := m) a b
      exact hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr hlo) (fun h => ⟨rma_ne hb hj (fun ⟨p, q⟩ => hc (Or.inl ⟨p, q, Or.inr h⟩)),
          rma_ne hb hi (fun ⟨p, q⟩ => hc (Or.inr ⟨p, q, h⟩))⟩)
    · intro x a b c d f g h k
      have l1 := rma_lo (m := m) i j
      have l2 := rma_lo (m := m) j i
      have u1 := rma_hi hi hj
      have u2 := rma_hi hj hi
      exact hfr x a b c d f g h (k.imp_right (fun k' => by omega))
        (fun _ => by constructor <;> omega)
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨s', t, he, hL', hI', hfr, ht⟩ := hoff (by omega)
    exact ⟨s', _, Exec.iteN_t _ _ _ _ _ _ _ (by rw [h16, h17]; exact hij) he, hL', hI', hfr,
      by omega⟩
  · have hz : s.N 2 < s.N 3 := by rw [hL.z0, hL.z1]; omega
    set L3 : List Instr := [.nadd 14 7 23, .nadd 14 14 17, .nstore 14 3] with hL3
    have ee := exec_block O 2 3 L3 (by simp [hL3, Plain]) s
    set se := runB O L3 s with hse
    have hNe := diag_N O s (RMa m i i) (by rw [hL.rm, h23, h17]) (by unfold RMa; omega)
    have hRe : se.R = s.R := by simp [hse, hL3, runB, eff]
    have hLe : Lay w se := lay_keep w hL (fun x a b => by
        rw [hse, hNe x (by omega)]; rw [if_neg (by unfold RMa; omega)])
      (fun y _ => by rw [hRe])
    refine ⟨se, _, Exec.iteN_f _ _ _ _ _ _ _ (by rw [h16, h17]; omega)
      (Exec.iteN_f _ _ _ _ _ _ _ (by rw [h16, h17]; omega) ee (by rw [hLe.z0, hLe.z1]; omega))
      (by rw [hLe.z0, hLe.z1]; omega), hLe, rminv_step M B i i hi hi s se hinv ?_ ?_, ?_, ?_⟩
    · intro a ha b hb hc
      have hab : a = i ∧ b = i := by rcases hc with ⟨p, q, _⟩ | ⟨p, q, _⟩ <;> exact ⟨p, q⟩
      obtain ⟨rfl, rfl⟩ := hab
      rw [hse, hNe _ (by unfold RMa; omega), if_pos rfl, hL.z1]
    · intro a ha b hb hc
      have hne : RMa m a b ≠ RMa m i i := rma_ne hb hi (fun ⟨p, q⟩ => hc (Or.inl ⟨p, q, Or.inl rfl⟩))
      rw [hse, hNe _ (by unfold RMa; omega), if_neg hne]
    · intro x a b c d f g h k
      have l1 := rma_lo (m := m) i i
      have u1 := rma_hi hi hi
      rw [hse, hNe x f, if_neg (by omega)]
    · simp [hL3]
  · obtain ⟨s', t, he, hL', hI', hfr, ht⟩ := hoff (by omega)
    exact ⟨s', _, Exec.iteN_f _ _ _ _ _ _ _ (by rw [h16, h17]; omega)
      (Exec.iteN_t _ _ _ _ _ _ _ (by rw [h16, h17]; exact hij) he) (by rw [hL'.z0, hL'.z1]; omega),
      hL', hI', hfr, by omega⟩

def FrA (m x : ℕ) : Prop := x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 15 ∧ x ≠ 16 ∧
  x ≠ 17 ∧ x ≠ 20 ∧ x ≠ 23 ∧ x ≠ 24 ∧ (x < 40 + m ∨ 40 + m + m + m * m ≤ x)

lemma bset_eq {s s' : Mem} (h : ∀ x, FrA m x → s'.N x = s.N x) : Bset m s' = Bset m s := by
  ext e; simp only [Bset, Set.mem_setOf_eq]
  rw [h _ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, Or.inl (by omega)⟩]

theorem adjRow_spec (s0 s : Mem) (hL : Lay w s) (B : Set (Fin m)) (hB : Bset m s = B)
    (i : ℕ) (hi : i < m) (h16 : s.N 16 = i) (h23 : s.N 23 = i * m) (hinv : RMInv M B (i * m) s)
    (hfr : ∀ x, FrA m x → s.N x = s0.N x) :
    ∃ s' t, Exec (indepOracle M) 2 3 (seqs [block [.nconst 17 0, .nconst 24 0],
      whileN 17 4 (seqs [adjBody, block [.nadd 17 17 3, .nadd 24 24 4]]),
      block [.nadd 16 16 3, .nadd 23 23 4]]) s s' t ∧
      Lay w s' ∧ s'.N 16 = i + 1 ∧ s'.N 23 = (i + 1) * m ∧ RMInv M B ((i + 1) * m) s' ∧
      Bset m s' = B ∧ (∀ x, FrA m x → s'.N x = s0.N x) ∧ t ≤ m * (m * 17 + 38) + 6 := by
  set O := indepOracle M
  have ea := exec_block O 2 3 [.nconst 17 0, .nconst 24 0] (by simp [Plain]) s
  set sa := runB O [.nconst 17 0, .nconst 24 0] s with hsa
  have hNa : ∀ x, x ≠ 17 → x ≠ 24 → sa.N x = s.N x := by
    intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
  have hLa : Lay w sa := lay_keep w hL (fun x a b => hNa x (by omega) (by omega))
    (fun y _ => by simp [hsa, runB, eff])
  let Inv : ℕ → Mem → Prop := fun k s' => Lay w s' ∧ s'.N 16 = i ∧ s'.N 23 = i * m ∧
    s'.N 17 = k ∧ s'.N 24 = k * m ∧ RMInv M B (i * m + k) s' ∧ Bset m s' = B ∧
    (∀ x, FrA m x → s'.N x = s0.N x)
  have hI0 : Inv 0 sa := by
    refine ⟨hLa, by rw [hNa 16 (by omega) (by omega), h16], by rw [hNa 23 (by omega) (by omega), h23],
      by simp [hsa, runB, eff], by simp [hsa, runB, eff], ?_, ?_, ?_⟩
    · intro a ha b hb
      rw [hNa _ (by unfold RMa; omega) (by unfold RMa; omega)]; simpa using hinv a ha b hb
    · rw [← hB]; exact bset_eq (fun x hx => hNa x hx.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.2.1)
    · intro x hx; rw [hNa x hx.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.2.1, hfr x hx]
  obtain ⟨s1, t1, e1, ⟨hL1, h16', h23', h17', h24', hinv1, hB1, hfr1⟩, ht1⟩ :=
    for_rule O 2 3 17 4 (seqs [adjBody, block [.nadd 17 17 3, .nadd 24 24 4]]) 0 m (m * 17 + 36) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.2.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun k s' hk ⟨hLk, h16k, h23k, h17k, h24k, hinvk, hBk, hfrk⟩ => by
      obtain ⟨sb, tb, eb, hLb, hinvb, hfrb, htb⟩ :=
        adjBody_spec w M s' hLk B hBk i k hi hk h16k h17k h23k h24k hinvk
      have ec := exec_block O 2 3 [.nadd 17 17 3, .nadd 24 24 4] (by simp [Plain]) sb
      set sc := runB O [.nadd 17 17 3, .nadd 24 24 4] sb with hsc
      have hNc : ∀ x, x ≠ 17 → x ≠ 24 → sc.N x = sb.N x := by
        intro x a b; simp [hsc, runB, eff, Function.update_apply, a, b]
      have hLc : Lay w sc := lay_keep w hLb (fun x a b => hNc x (by omega) (by omega))
        (fun y _ => by simp [hsc, runB, eff])
      have hfrc : ∀ x, FrA m x → sc.N x = s0.N x := by
        intro x hx
        obtain ⟨a, b, c, d, f, g, h, k', l, n, o, p⟩ := hx
        rw [hNc x k' o, hfrb x a b c d f g l p, hfrk x ⟨a, b, c, d, f, g, h, k', l, n, o, p⟩]
      refine ⟨sc, _, exec_seqs2 eb ec, ⟨hLc, ?_, ?_, ?_, ?_, ?_, ?_, hfrc⟩, ?_⟩
      · rw [hNc 16 (by omega) (by omega), hfrb 16 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (Or.inl (by omega)), h16k]
      · rw [hNc 23 (by omega) (by omega), hfrb 23 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (Or.inl (by omega)), h23k]
      · simp [hsc, runB, eff, Function.update_apply, hLb.z1,
          hfrb 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (Or.inl (by omega)), h17k]
      · simp [hsc, runB, eff, Function.update_apply, hLb.hm,
          hfrb 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (Or.inl (by omega)), h24k]; ring
      · intro a ha b hb
        rw [hNc _ (by unfold RMa; omega) (by unfold RMa; omega), ← Nat.add_assoc]
        exact hinvb a ha b hb
      · rw [← hBk]; exact bset_eq (fun x hx => by rw [hfrc x hx, hfrk x hx])
      · simp; omega) 0 sa (by omega) hI0
  have ed := exec_block O 2 3 [.nadd 16 16 3, .nadd 23 23 4] (by simp [Plain]) s1
  set sd := runB O [.nadd 16 16 3, .nadd 23 23 4] s1 with hsd
  have hNd : ∀ x, x ≠ 16 → x ≠ 23 → sd.N x = s1.N x := by
    intro x a b; simp [hsd, runB, eff, Function.update_apply, a, b]
  have hLd : Lay w sd := lay_keep w hL1 (fun x a b => hNd x (by omega) (by omega))
    (fun y _ => by simp [hsd, runB, eff])
  have hfrd : ∀ x, FrA m x → sd.N x = s0.N x := fun x hx => by
    rw [hNd x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.1, hfr1 x hx]
  refine ⟨sd, _, exec_seqs3 ea e1 ed, hLd, ?_, ?_, ?_, ?_, hfrd, ?_⟩
  · simp [hsd, runB, eff, Function.update_apply, hL1.z1, h16']
  · simp [hsd, runB, eff, Function.update_apply, hL1.hm, h23']; ring
  · intro a ha b hb
    rw [hNd _ (by unfold RMa; omega) (by unfold RMa; omega), show (i + 1) * m = i * m + m by ring]
    exact hinv1 a ha b hb
  · rw [← hB1]; exact bset_eq (fun x hx => by rw [hfrd x hx, hfr1 x hx])
  · simp at ht1 ⊢; nlinarith


lemma want_full (B : Set (Fin m)) {a b : ℕ} (ha : a < m) (hb : b < m) :
    want M B (m * m) a b ↔ a = b ∨ adjN M B a b ∨ adjN M B b a := by
  have h1 := pmlt ha hb
  have h2 := pmlt hb ha
  unfold want
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr (Or.inl ⟨h, h1⟩)
    · exact Or.inr (Or.inr ⟨h, h2⟩)

theorem adjP_spec (s : Mem) (hL : Lay w s) (B : Set (Fin m)) (hB : Bset m s = B)
    (hz : ∀ a < m, ∀ b < m, s.N (RMa m a b) = 0) :
    ∃ s' t, Exec (indepOracle M) 2 3 adjP s s' t ∧ Lay w s' ∧ Bset m s' = B ∧
      (∀ a < m, ∀ b < m, s'.N (RMa m a b) ≤ 1 ∧
        (0 < s'.N (RMa m a b) ↔ a = b ∨ adjN M B a b ∨ adjN M B b a)) ∧
      (∀ x, FrA m x → s'.N x = s.N x) ∧ t ≤ m * (m * (m * 17 + 38) + 8) + 4 := by
  set O := indepOracle M
  have ea := exec_block O 2 3 [.nconst 16 0, .nconst 23 0] (by simp [Plain]) s
  set sa := runB O [.nconst 16 0, .nconst 23 0] s with hsa
  have hNa : ∀ x, x ≠ 16 → x ≠ 23 → sa.N x = s.N x := by
    intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
  have hLa : Lay w sa := lay_keep w hL (fun x a b => hNa x (by omega) (by omega))
    (fun y _ => by simp [hsa, runB, eff])
  let Inv : ℕ → Mem → Prop := fun i s' => Lay w s' ∧ s'.N 16 = i ∧ s'.N 23 = i * m ∧
    RMInv M B (i * m) s' ∧ Bset m s' = B ∧ (∀ x, FrA m x → s'.N x = s.N x)
  have hI0 : Inv 0 sa := by
    refine ⟨hLa, by simp [hsa, runB, eff], by simp [hsa, runB, eff], ?_, ?_, ?_⟩
    · intro a ha b hb
      rw [hNa _ (by unfold RMa; omega) (by unfold RMa; omega), hz a ha b hb]
      simp [want]
    · rw [← hB]; exact bset_eq (fun x hx => hNa x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.1)
    · intro x hx; exact hNa x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s1, t1, e1, ⟨hL1, _, _, hinv1, hB1, hfr1⟩, ht1⟩ :=
    for_rule O 2 3 16 4 (seqs [block [.nconst 17 0, .nconst 24 0],
      whileN 17 4 (seqs [adjBody, block [.nadd 17 17 3, .nadd 24 24 4]]),
      block [.nadd 16 16 3, .nadd 23 23 4]]) 0 m (m * (m * 17 + 38) + 6) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun k s' hk ⟨hLk, h16k, h23k, hinvk, hBk, hfrk⟩ => by
      obtain ⟨sb, tb, eb, hLb, h16b, h23b, hinvb, hBb, hfrb, htb⟩ :=
        adjRow_spec w M s s' hLk B hBk k hk h16k h23k hinvk hfrk
      exact ⟨sb, tb, eb, ⟨hLb, h16b, h23b, hinvb, hBb, hfrb⟩, htb⟩) 0 sa (by omega) hI0
  refine ⟨s1, _, exec_seqs2 ea e1, hL1, hB1, fun a ha b hb => ?_, hfr1, ?_⟩
  · obtain ⟨h1, h2⟩ := hinv1 a ha b hb
    exact ⟨h1, h2.trans (want_full M B ha hb)⟩
  · simp at ht1 ⊢; nlinarith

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

theorem tri_spec (B : Set (Fin m)) (s0 s : Mem) (i j k : ℕ) (hi : i < m) (hj : j < m) (hk : k < m)
    (h17 : s.N 17 = j) (h18 : s.N 18 = k) (h23 : s.N 23 = i * m) (h25 : s.N 25 = k * m)
    (hP : PI w M B s0 s ((i * m + j) * m + k)) :
    ∃ s' t, Exec (indepOracle M) 2 3 tri s s' t ∧ PI w M B s0 s' ((i * m + j) * m + k + 1) ∧
      LocT (m := m) s s' ∧ t ≤ 20 := by
  set O := indepOracle M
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
      PI w M B s0 sa ((i * m + j) * m + k + 1) := by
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


lemma pi_keep (B : Set (Fin m)) {s0 s s' : Mem} {p : ℕ} (hP : PI w M B s0 s p)
    (hN : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 23 → x ≠ 25 → s'.N x = s.N x) (hR : s'.R = s.R) :
    PI w M B s0 s' p := by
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

abbrev kBody : Code := seqs [tri, block [.nadd 18 18 3, .nadd 25 25 4]]
abbrev jBody : Code := seqs [block [.nconst 18 0, .nconst 25 0], whileN 18 4 kBody, na 17 17 3]
abbrev iBody : Code := seqs [nc 17 0, whileN 17 4 jBody, block [.nadd 16 16 3, .nadd 23 23 4]]

theorem jBody_spec (B : Set (Fin m)) (s0 s : Mem) (i j : ℕ) (hi : i < m) (hj : j < m)
    (h16 : s.N 16 = i) (h17 : s.N 17 = j) (h23 : s.N 23 = i * m)
    (hP : PI w M B s0 s ((i * m + j) * m)) :
    ∃ s' t, Exec (indepOracle M) 2 3 jBody s s' t ∧ PI w M B s0 s' ((i * m + (j + 1)) * m) ∧
      s'.N 16 = i ∧ s'.N 17 = j + 1 ∧ s'.N 23 = i * m ∧ t ≤ m * 24 + 5 := by
  set O := indepOracle M
  have ea := exec_block O 2 3 [.nconst 18 0, .nconst 25 0] (by simp [Plain]) s
  set sa := runB O [.nconst 18 0, .nconst 25 0] s with hsa
  have hNa : ∀ x, x ≠ 18 → x ≠ 25 → sa.N x = s.N x := by
    intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun k s' => PI w M B s0 s' ((i * m + j) * m + k) ∧
    s'.N 16 = i ∧ s'.N 17 = j ∧ s'.N 23 = i * m ∧ s'.N 18 = k ∧ s'.N 25 = k * m
  have hI0 : Inv 0 sa := ⟨pi_keep w M B hP (fun x _ _ c _ d => hNa x c d) (by simp [hsa, runB, eff]),
    by rw [hNa 16 (by omega) (by omega), h16], by rw [hNa 17 (by omega) (by omega), h17],
    by rw [hNa 23 (by omega) (by omega), h23], by simp [hsa, runB, eff], by simp [hsa, runB, eff]⟩
  obtain ⟨s1, t1, e1, ⟨hP1, h161, h171, h231, _, _⟩, ht1⟩ :=
    for_rule O 2 3 18 4 kBody 0 m 22 Inv
    (fun k s' h => by rw [h.1.lay.z0, h.1.lay.z1]; omega) (fun k s' h => by rw [h.2.2.2.2.1]; simp)
    (fun k s' h => by rw [h.1.lay.hm]; simp)
    (fun k s' hk ⟨hPk, h16k, h17k, h23k, h18k, h25k⟩ => by
      obtain ⟨sb, tb, eb, hPb, locb, htb⟩ := tri_spec w M B s0 s' i j k hi hj hk h17k h18k h23k h25k hPk
      have ec := exec_block O 2 3 [.nadd 18 18 3, .nadd 25 25 4] (by simp [Plain]) sb
      set sc := runB O [.nadd 18 18 3, .nadd 25 25 4] sb with hsc
      have hNc : ∀ x, x ≠ 18 → x ≠ 25 → sc.N x = sb.N x := by
        intro x a b; simp [hsc, runB, eff, Function.update_apply, a, b]
      have lb : ∀ x, x = 3 ∨ x = 4 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 23 ∨ x = 25 → sb.N x = s'.N x :=
        fun x hx => locb x (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      refine ⟨sc, _, exec_seqs2 eb ec, ⟨pi_keep w M B hPb (fun x _ _ c _ d => hNc x c d)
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
    rw [e]; exact pi_keep w M B hP1 (fun x _ b _ _ _ => hNb x b) (by simp [hsb, eff])
  · simp at ht1 ⊢; omega

theorem iBody_spec (B : Set (Fin m)) (s0 s : Mem) (i : ℕ) (hi : i < m)
    (h16 : s.N 16 = i) (h23 : s.N 23 = i * m) (hP : PI w M B s0 s ((i * m + 0) * m)) :
    ∃ s' t, Exec (indepOracle M) 2 3 iBody s s' t ∧ PI w M B s0 s' (((i + 1) * m + 0) * m) ∧
      s'.N 16 = i + 1 ∧ s'.N 23 = (i + 1) * m ∧ t ≤ m * (m * 24 + 7) + 5 := by
  set O := indepOracle M
  have ea := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 17 0) s trivial
  set sa := eff O (.nconst 17 0) s with hsa
  have hNa : ∀ x, x ≠ 17 → sa.N x = s.N x := fun x hx => by
    simp [hsa, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j s' => PI w M B s0 s' ((i * m + j) * m) ∧
    s'.N 16 = i ∧ s'.N 17 = j ∧ s'.N 23 = i * m
  have hI0 : Inv 0 sa := ⟨pi_keep w M B hP (fun x _ b _ _ _ => hNa x b) (by simp [hsa, eff]),
    by rw [hNa 16 (by omega), h16], by simp [hsa, eff], by rw [hNa 23 (by omega), h23]⟩
  obtain ⟨s1, t1, e1, ⟨hP1, h161, _, h231⟩, ht1⟩ :=
    for_rule O 2 3 17 4 jBody 0 m (m * 24 + 5) Inv
    (fun k s' h => by rw [h.1.lay.z0, h.1.lay.z1]; omega) (fun k s' h => by rw [h.2.2.1]; simp)
    (fun k s' h => by rw [h.1.lay.hm]; simp)
    (fun j s' hj ⟨hPj, h16j, h17j, h23j⟩ => by
      obtain ⟨sb, tb, eb, hPb, h16b, h17b, h23b, htb⟩ :=
        jBody_spec w M B s0 s' i j hi hj h16j h17j h23j hPj
      exact ⟨sb, tb, eb, ⟨hPb, h16b, h17b, h23b⟩, htb⟩) 0 sa (by omega) hI0
  have eb := exec_block O 2 3 [.nadd 16 16 3, .nadd 23 23 4] (by simp [Plain]) s1
  set sb := runB O [.nadd 16 16 3, .nadd 23 23 4] s1 with hsb
  have hNb : ∀ x, x ≠ 16 → x ≠ 23 → sb.N x = s1.N x := by
    intro x a b; simp [hsb, runB, eff, Function.update_apply, a, b]
  refine ⟨sb, _, exec_seqs3 ea e1 eb, ?_, by simp [hsb, runB, eff, Function.update_apply, h161,
    hP1.lay.z1], by simp [hsb, runB, eff, Function.update_apply, h231, hP1.lay.hm]; ring, ?_⟩
  · have e : ((i + 1) * m + 0) * m = (i * m + m) * m := by ring
    rw [e]; exact pi_keep w M B hP1 (fun x a _ _ b _ => hNb x a b) (by simp [hsb, runB, eff])
  · simp at ht1 ⊢; nlinarith

theorem pass_spec (B : Set (Fin m)) (s : Mem) (hP : PI w M B s s 0) :
    ∃ s' t, Exec (indepOracle M) 2 3 pass s s' t ∧ PI w M B s s' (m * m * m) ∧
      t ≤ m * (m * (m * 24 + 7) + 7) + 4 := by
  set O := indepOracle M
  have ea := exec_block O 2 3 [.nconst 16 0, .nconst 23 0] (by simp [Plain]) s
  set sa := runB O [.nconst 16 0, .nconst 23 0] s with hsa
  have hNa : ∀ x, x ≠ 16 → x ≠ 23 → sa.N x = s.N x := by
    intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun i s' => PI w M B s s' ((i * m + 0) * m) ∧
    s'.N 16 = i ∧ s'.N 23 = i * m
  have hP0 : PI w M B s sa 0 := pi_keep w M B hP (fun x a _ _ b _ => hNa x a b)
      (by simp [hsa, runB, eff])
  have hI0 : Inv 0 sa := ⟨by simpa using hP0, by simp [hsa, runB, eff], by simp [hsa, runB, eff]⟩
  obtain ⟨s1, t1, e1, ⟨hP1, _, _⟩, ht1⟩ :=
    for_rule O 2 3 16 4 iBody 0 m (m * (m * 24 + 7) + 5) Inv
    (fun k s' h => by rw [h.1.lay.z0, h.1.lay.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.lay.hm]; simp)
    (fun i s' hi ⟨hPi, h16i, h23i⟩ => by
      obtain ⟨sb, tb, eb, hPb, h16b, h23b, htb⟩ := iBody_spec w M B s s' i hi h16i h23i hPi
      exact ⟨sb, tb, eb, ⟨hPb, h16b, h23b⟩, htb⟩) 0 sa (by omega) hI0
  refine ⟨s1, _, exec_seqs2 ea e1, by simpa using hP1, ?_⟩
  simp at ht1 ⊢; nlinarith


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

theorem closP_spec (B : Set (Fin m)) (s : Mem) (hL : Lay w s) (hle : ∀ a < m, ∀ b < m, s.N (RMa m a b) ≤ 1)
    (hS : Sound M B s) (hBa : Base M B s) (hB : Bset m s = B) :
    ∃ s' t, Exec (indepOracle M) 2 3 closP s s' t ∧ Lay w s' ∧ Bset m s' = B ∧
      (∀ a < m, ∀ b < m, s'.N (RMa m a b) ≤ 1) ∧ Sound M B s' ∧ Base M B s' ∧ TransC m s' ∧
      (∀ x, FrC m x → s'.N x = s.N x) ∧
      t ≤ (2 * (m * m) + 1) * (m * (m * (m * 24 + 7) + 7) + 7) + 3 := by
  set O := indepOracle M
  have ea := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 19 1) s trivial
  set sa := eff O (.nconst 19 1) s with hsa
  have hNa : ∀ x, x ≠ 19 → sa.N x = s.N x := fun x hx => by
    simp [hsa, eff, Function.update_apply, hx]
  have hca : ∀ a b, sa.N (RMa m a b) = s.N (RMa m a b) := fun a b => by
    have := rma_lo (m := m) a b; exact hNa _ (by omega)
  have hLa : Lay w sa := lay_keep w hL (fun x a b => hNa x (by omega)) (fun y _ => by simp [hsa, eff])
  have h19a : sa.N 19 = 1 := by simp [hsa, eff]
  have hCa : CI w M B s sa := ⟨hLa, fun a ha b hb => by rw [hca]; exact hle a ha b hb,
    fun a b h => hS a b (by rw [← hca]; exact h), fun a b h => by rw [hca]; exact hBa a b h,
    by rw [← hB]; ext e; simp only [Bset, Set.mem_setOf_eq]; rw [hNa _ (by omega)],
    Or.inr h19a, fun h => by omega, fun x hx => hNa x hx.2.2.2.2.2.1⟩
  obtain ⟨s1, t1, e1, hC1, hn1, ht1⟩ :=
    while_rule O 2 3 2 19 (seqs [nc 19 0, pass]) (m * (m * (m * 24 + 7) + 7) + 5) (CI w M B s)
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
      have hPb : PI w M B sb sb 0 := ⟨lay_keep w hC.lay (fun x a b => hNb x (by omega))
          (fun y _ => by simp [hsb, eff]), fun a ha b hb => by rw [hcb]; exact hC.le1 a ha b hb,
        fun a ha b hb h => h, fun a b h => hC.sound a b (by rw [← hcb]; exact h), Or.inl h19b,
        fun _ a ha b hb => rfl, fun _ a ha b hb c hc h => by omega, fun h => by omega,
        by rw [← hC.bset]; ext e; simp only [Bset, Set.mem_setOf_eq]; rw [hNb _ (by omega)],
        fun x _ => rfl⟩
      obtain ⟨sc, tc, ec, hPc, htc⟩ := pass_spec w M B sb hPb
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

-- ===== Solutions/IC54S.lean =====
section

set_option autoImplicit false

namespace IC54
open IdentifyControl Set

variable {m : ℕ} (M : Matroid (Fin m))

/-- the elements left out of the output: positive weight and lexicographically best in their class -/
def Top (Rm : Fin m → Fin m → Prop) (w : Fin m → ℝ) (e : Fin m) : Prop :=
  0 < w e ∧ ∀ y, Rm e y → ¬ (w e < w y ∨ (w e = w y ∧ y < e))

theorem sel_ident (hE : M.E = univ) {B : Set (Fin m)} (hB : M.IsBase B) (Rm : Fin m → Fin m → Prop)
    (h2 : ∀ x y, Relation.ReflTransGen (Gr M B) x y → Rm x y) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : ∀ e, e ∈ S ↔ ¬ Top Rm w e) : IsIdentifying (basesX M) S := by
  classical
  rw [(theorem_5_3 M hE S).2]
  intro C hC
  have hone : (C \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_sdiff, hS, not_not] at ha hb
    have hab := h2 a b (circuit_reach' M hB hE hC (by exact_mod_cast ha.1) (by exact_mod_cast hb.1))
    have hba := h2 b a (circuit_reach' M hB hE hC (by exact_mod_cast hb.1) (by exact_mod_cast ha.1))
    have h1 := ha.2.2 b hab
    have h2' := hb.2.2 a hba
    push_neg at h1 h2'
    have heq : w a = w b := le_antisymm h2'.1 h1.1
    have := h1.2 heq
    have := h2'.2 heq.symm
    exact le_antisymm (by assumption) (by assumption)
  have := Finset.card_sdiff_add_card_inter C S
  rw [Finset.inter_comm] at this
  omega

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

theorem sel_opt (hE : M.E = univ) {B : Set (Fin m)} (hB : M.IsBase B) (Rm : Fin m → Fin m → Prop)
    (h1 : ∀ x y, Rm x y → Rel M x y)
    (h2 : ∀ x y, Relation.ReflTransGen (Gr M B) x y → Rm x y)
    (h3 : ∀ x y z, Rm x y → Rm y z → Rm x z) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : ∀ e, e ∈ S ↔ ¬ Top Rm w e)
    (S' : Finset (Fin m)) (hS' : IsIdentifying (basesX M) S') :
    ∑ e ∈ S, w e ≤ ∑ e ∈ S', w e := by
  classical
  have hrefl : ∀ x, Rm x x := fun x => h2 x x Relation.ReflTransGen.refl
  -- two distinct elements outside `S'` are never in a common circuit
  have hT' : ∀ a b, a ∉ S' → b ∉ S' → Rel M a b → a = b := by
    intro a b ha hb hr
    rcases hr with h | ⟨C, hC, haC, hbC⟩
    · exact h
    have hfin : C.Finite := toFinite C
    have hCC : ((hfin.toFinset : Finset (Fin m)) : Set (Fin m)) = C := by simp
    have h53 := (theorem_5_3 M hE S').2.1 hS' hfin.toFinset (by rw [hCC]; exact hC)
    have hone : (hfin.toFinset \ S').card ≤ 1 := by
      have := Finset.card_sdiff_add_card_inter hfin.toFinset S'
      rw [Finset.inter_comm] at this; omega
    exact Finset.card_le_one.1 hone a (by simp [haC, ha]) b (by simp [hbC, hb])
  set T := Finset.univ.filter (Top Rm w) with hT
  set T' := Finset.univ \ S' with hT'def
  have hST : S = Finset.univ \ T := by ext e; simp [hS, hT]
  have hsum : ∀ U : Finset (Fin m), ∑ e ∈ Finset.univ \ U, w e = ∑ e, w e - ∑ e ∈ U, w e := by
    intro U; rw [eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.subset_univ U)]
  have hS'eq : S' = Finset.univ \ T' := by simp [hT'def]
  rw [hST, hS'eq, hsum, hsum]
  suffices h : ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e by linarith
  choose rep hrep using fun e => exists_rep Rm w e (hrefl e)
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
    have ra := h1 _ _ (hrep a).1
    have rb := h1 _ _ (hrep b).1
    rw [hab] at ra
    exact hT' a b ha.1 hb.1 (rel_trans M ra (rel_symm M rb))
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

-- ===== Solutions/IC54Main.lean =====
section

set_option autoImplicit false

namespace IC54P
open IdentifyControl ICRAM Code IC61P IC54

lemma exec_seqs6 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 : Code} {s s1 s2 s3 s4 s5 s6 : Mem}
    {t1 t2 t3 t4 t5 t6 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6]) s s6 (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0)))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (exec_seq' h6 (Exec.skip _))))))

lemma time54 (m : ℕ) :
    (10 * m + 25) + (m * (m * 17 + 14) + 3) + (m * (m * (m * 17 + 38) + 8) + 4) +
      ((2 * (m * m) + 1) * (m * (m * (m * 24 + 7) + 7) + 7) + 3) + (m * (m * 16 + 15) + 4) +
      (m * 6 + 92) ≤ m ^ 100000 + 100000 := by
  set Y := m + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have step1 : (10 * m + 25) + (m * (m * 17 + 14) + 3) + (m * (m * (m * 17 + 38) + 8) + 4) +
      ((2 * (m * m) + 1) * (m * (m * (m * 24 + 7) + 7) + 7) + 3) + (m * (m * 16 + 15) + 4) +
      (m * 6 + 92) ≤ (10 * Y + 25) + (Y * (Y * 17 + 14) + 3) + (Y * (Y * (Y * 17 + 38) + 8) + 4) +
      ((2 * (Y * Y) + 1) * (Y * (Y * (Y * 24 + 7) + 7) + 7) + 3) + (Y * (Y * 16 + 15) + 4) +
      (Y * 6 + 92) := by
    have : m ≤ Y := by omega
    gcongr
  have p2 : Y ≤ Y ^ 2 := by nlinarith
  have p3 : Y ^ 2 ≤ Y ^ 3 := by nlinarith
  have p4 : Y ^ 3 ≤ Y ^ 4 := by nlinarith
  have p5 : Y ^ 4 ≤ Y ^ 5 := by nlinarith
  have step2 : (10 * Y + 25) + (Y * (Y * 17 + 14) + 3) + (Y * (Y * (Y * 17 + 38) + 8) + 4) +
      ((2 * (Y * Y) + 1) * (Y * (Y * (Y * 24 + 7) + 7) + 7) + 3) + (Y * (Y * 16 + 15) + 4) +
      (Y * 6 + 92) ≤ 1000 * Y ^ 5 := by
    ring_nf; nlinarith
  have step3 : 1000 * Y ^ 5 ≤ m ^ 100000 + 100000 := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : Y ≤ 2 := by omega
      have : Y ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left this 5
      norm_num at this; omega
    · have hYm : Y ≤ m ^ 2 := by rw [hY]; nlinarith
      have a0 : Y ^ 5 ≤ (m ^ 2) ^ 5 := Nat.pow_le_pow_left hYm 5
      have a1 : 2 ^ 10 ≤ m ^ 10 := Nat.pow_le_pow_left h 10
      have b : 1000 ≤ m ^ 10 := by norm_num at a1; omega
      have c : 1000 * Y ^ 5 ≤ m ^ 10 * (m ^ 2) ^ 5 := Nat.mul_le_mul b a0
      rw [← pow_mul, ← pow_add] at c
      norm_num at c
      have a2 : m ^ 20 ≤ m ^ 100000 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  omega

theorem main54 : ∃ (P : Program) (c : ℕ), ∀ (m : ℕ) (M : Matroid (Fin m)), M.E = Set.univ →
      ∀ w : Fin m → ℝ,
        HaltsWithin P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) ∧
        IsIdentifying (basesX M)
          (outputSet P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying (basesX M) S' →
          ∑ e ∈ outputSet P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) m,
              w e ≤ ∑ e ∈ S', w e := by
  refine ⟨P, 100000, fun m M hE w => ?_⟩
  set O := indepOracle M
  obtain ⟨s1, t1, e1, hL1, hz1, ht1⟩ := pro_spec w O
  obtain ⟨s2, t2, e2, hL2, hB2, _, hfr2, ht2⟩ := basis_spec w M hE s1 hL1 hz1
  set B := Bset m s2 with hBdef
  obtain ⟨s3, t3, e3, hL3, hB3, hc3, hfr3, ht3⟩ := adjP_spec w M s2 hL2 B rfl (fun a ha b hb => by
    have := rma_lo (m := m) a b
    rw [hfr2 _ this, hz1 _ (by omega)])
  have hS3 : Sound M B s3 := by
    intro a b h
    rcases ((hc3 a.val a.2 b.val b.2).2).1 h with h' | ⟨_, _, h'⟩ | ⟨_, _, h'⟩
    · have : a = b := Fin.ext h'; subst this; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl h')
    · exact Relation.ReflTransGen.single (Or.inr h')
  have hBa3 : Base M B s3 := by
    intro a b h
    apply ((hc3 a.val a.2 b.val b.2).2).2
    rcases h with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨a.2, b.2, h⟩)
    · exact Or.inr (Or.inr ⟨b.2, a.2, h⟩)
  obtain ⟨s4, t4, e4, hL4, _, _, hS4, hBa4, hT4, _, ht4⟩ :=
    closP_spec w M B s3 hL3 (fun a ha b hb => (hc3 a ha b hb).1) hS3 hBa3 hB3
  set Rr : Fin m → Fin m → Prop := fun a b => 0 < s4.N (RMa m a.val b.val) with hRr
  obtain ⟨s5, t5, e5, hL5, hOB5, ht5⟩ := selP_spec w O s4 hL4 Rr (fun a b => Iff.rfl)
  obtain ⟨s6, t6, e6, hout6, ht6⟩ := epi_g O m (40 + m + m + m * m) s5 hL5.z0 hL5.z1 hL5.hm hL5.ob
    (by omega)
  have ex : Exec O 2 3 prog (mem0 w) s6 (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0)))))) :=
    exec_seqs6 e1 e2 e3 e4 e5 e6
  have hT : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0))))) ≤ m ^ 100000 + 100000 := by
    have := time54 m
    omega
  obtain ⟨hH, hN⟩ := run_program O 2 3 prog (weightInput w).1 (weightInput w).2 s6 _ _ ex hT
  set S := outputSet P O (weightInput w).1 (weightInput w).2 (m ^ 100000 + 100000) m with hSdef
  have hS : ∀ e, e ∈ S ↔ ¬ IC54.Top Rr w e := by
    intro e
    rw [hSdef]
    simp only [outputSet, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold P; rw [hN, hout6 e.1 e.2]
    rw [← (hOB5 e).2]
    exact ⟨fun h => Nat.pos_of_ne_zero h, fun h => Nat.pos_iff_ne_zero.1 h⟩
  have h2 : ∀ x y, Relation.ReflTransGen (Gr M B) x y → Rr x y := by
    intro x y h
    induction h with
    | refl => exact hBa4 x x (Or.inl rfl)
    | @tail b c _ hbc ih => exact hT4 x.val x.2 c.val c.2 b.val b.2 ih (hBa4 b c (Or.inr hbc))
  have h1 : ∀ x y, Rr x y → Rel M x y := fun x y h => rel_of_reach M hB2 hE (hS4 x y h)
  have h3 : ∀ x y z, Rr x y → Rr y z → Rr x z := fun x y z hxy hyz =>
    hT4 x.val x.2 z.val z.2 y.val y.2 hxy hyz
  exact ⟨hH, sel_ident M hE hB2 Rr h2 w S hS, fun S' hS' => sel_opt M hE hB2 Rr h1 h2 h3 w S hS S' hS'⟩

end IC54P

end

open IdentifyControl

theorem solution :
    ∃ (P : Program) (c : ℕ), ∀ (m : ℕ) (M : Matroid (Fin m)), M.E = Set.univ →
      ∀ w : Fin m → ℝ,
        HaltsWithin P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) ∧
        IsIdentifying (basesX M)
          (outputSet P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying (basesX M) S' →
          ∑ e ∈ outputSet P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) m,
              w e ≤ ∑ e ∈ S', w e :=
  IC54P.main54
