-- Prove2me | solution 1 for IdentifyControl.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:47.532765+00:00
-- url     : https://prove2.me/submissions/9493b54e-5a86-4ac8-81e7-1ea9fc30a86f

import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs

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

-- ===== Solutions/IC61V8.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- the comparison loop: `DF := [rows i and k differ]` -/
lemma cmpLoop_spec (O : Oracle) (s : Mem) (hL : Lay I w s) (i k : ℕ) (hi : i < I.X.length)
    (hk : k < I.X.length) (h14 : s.N 14 = XBv I.m I.X.length + i * I.m)
    (h28 : s.N 28 = XBv I.m I.X.length + k * I.m) (h13 : s.N 13 = 0) (h23 : s.N 23 = 0) :
    ∃ s' t, Exec O 2 3 (whileN 13 4 cmpE) s s' t ∧ Lay I w s' ∧
      s'.N 23 = (if row I k ≠ row I i then 1 else 0) ∧
      (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 23 → s'.N x = s.N x) ∧ s'.R = s.R ∧
      t ≤ I.m * 11 + 2 := by
  let Inv : ℕ → Mem → Prop := fun e s' => Lay I w s' ∧ s'.N 13 = e ∧
    s'.N 23 = (if ∃ e' < e, bitv I i e' ≠ bitv I k e' then 1 else 0) ∧
    (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 23 → s'.N x = s.N x) ∧ s'.R = s.R
  have hI0 : Inv 0 s := ⟨hL, h13, by rw [h23]; simp, fun _ _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨s', t, e, ⟨hL', _, h23', hfr', hR'⟩, ht⟩ := for_rule O 2 3 13 4 cmpE 0 I.m 9 Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun e s' he ⟨hL1, h13', h23', hfr, hR⟩ => by
      obtain ⟨s2, t2, ex, h13'', h23'', hfr2, hR2, ht2⟩ := cmpE_spec I w O s' hL1 i k e hi hk he
        (by rw [hfr 14 (by omega) (by omega) (by omega) (by omega) (by omega), h14])
        (by rw [hfr 28 (by omega) (by omega) (by omega) (by omega) (by omega), h28]) h13'
      refine ⟨s2, t2, ex, ⟨lay_keep I w hL1 (fun x hx => hfr2 x ?_ ?_ ?_ ?_ ?_) (fun y _ => by rw [hR2]),
        h13'', ?_, fun x a b c d f => by rw [hfr2 x a b c d f, hfr x a b c d f], by rw [hR2, hR]⟩, ht2⟩
      · rcases hx with ⟨_, _⟩ | ⟨h1, _⟩ <;> [omega; (unfold XBv at h1; omega)]
      · rcases hx with ⟨_, _⟩ | ⟨h1, _⟩ <;> [omega; (unfold XBv at h1; omega)]
      · rcases hx with ⟨_, _⟩ | ⟨h1, _⟩ <;> [omega; (unfold XBv at h1; omega)]
      · rcases hx with ⟨_, _⟩ | ⟨h1, _⟩ <;> [omega; (unfold XBv at h1; omega)]
      · rcases hx with ⟨_, _⟩ | ⟨h1, _⟩ <;> [omega; (unfold XBv at h1; omega)]
      · rw [h23'', h23']
        by_cases hd : bitv I i e ≠ bitv I k e
        · rw [if_pos hd, if_pos ⟨e, by omega, hd⟩]
        · rw [if_neg hd]
          congr 1
          apply propext
          constructor
          · rintro ⟨e', he', h'⟩; exact ⟨e', by omega, h'⟩
          · rintro ⟨e', he', h'⟩
            rcases Nat.lt_or_ge e' e with hlt | hge
            · exact ⟨e', hlt, h'⟩
            · have : e' = e := by omega
              subst this; exact absurd h' hd) 0 s (by omega) hI0
  refine ⟨s', t, e, hL', ?_, hfr', hR', by omega⟩
  rw [h23']
  congr 1
  exact propext (bitv_ne_iff I i k).symm

lemma notprot_reg (I : ExplicitInst) (x : ℕ) (h1 : 11 ≤ x) (h2 : x ≤ 28) : ¬ ProtN I x := by
  rintro (⟨_, _⟩ | ⟨h, _⟩)
  · omega
  · unfold XBv at h; omega

/-- the middle loop: `FL := [row i is a first occurrence]` -/
lemma midLoop_spec (O : Oracle) (s : Mem) (hL : Lay I w s) (i : ℕ) (hi : i < I.X.length)
    (h11 : s.N 11 = i) (h14 : s.N 14 = XBv I.m I.X.length + i * I.m) (h22 : s.N 22 = 1)
    (h27 : s.N 27 = 0) (h28 : s.N 28 = XBv I.m I.X.length) :
    ∃ s' t, Exec O 2 3 (whileN 27 11 (seqs [
      block [.nconst 23 0, .nconst 13 0],
      whileN 13 4 cmpE,
      iteN 23 3 (nc 22 0) skip,
      block [.nadd 27 27 3, .nadd 28 28 4]])) s s' t ∧ Lay I w s' ∧
      s'.N 22 = (if First I i then 1 else 0) ∧
      (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 27 → x ≠ 28 →
        s'.N x = s.N x) ∧ s'.R = s.R ∧ t ≤ i * (I.m * 11 + 10) + 2 := by
  let Inv : ℕ → Mem → Prop := fun k s' => Lay I w s' ∧ s'.N 27 = k ∧
    s'.N 28 = XBv I.m I.X.length + k * I.m ∧
    s'.N 22 = (if ∀ k' < k, row I k' ≠ row I i then 1 else 0) ∧
    (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 27 → x ≠ 28 →
        s'.N x = s.N x) ∧ s'.R = s.R
  have hI0 : Inv 0 s := ⟨hL, h27, by rw [h28]; simp, by rw [h22]; simp, fun _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨s', t, e, ⟨hL', _, _, h22', hfr', hR'⟩, ht⟩ := for_rule O 2 3 27 11 _ 0 i (I.m * 11 + 8) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.2.2.2.2.1 11 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h11]; simp)
    (fun k s' hk ⟨hL1, h27', h28', h22', hfr, hR⟩ => by
      -- block 1
      have e1 := exec_block O 2 3 [.nconst 23 0, .nconst 13 0] (by simp [Plain]) s'
      set s1 := runB O [.nconst 23 0, .nconst 13 0] s' with hs1
      have hN1 : ∀ x, x ≠ 13 → x ≠ 23 → s1.N x = s'.N x := by
        intro x a b; simp [hs1, runB, eff, Function.update_apply, a, b]
      have hL2 : Lay I w s1 := lay_keep I w hL1 (fun x hx => hN1 x
        (fun h => notprot_reg I x (by omega) (by omega) hx) (fun h => notprot_reg I x (by omega) (by omega) hx))
        (fun y _ => by simp [hs1, runB, eff])
      have hfrs : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 27 → x ≠ 28 →
          s1.N x = s.N x := fun x a b c d f g h j => by rw [hN1 x a g, hfr x a b c d f g h j]
      obtain ⟨s2, t2, e2, hL3, h232, hfr2, hR2, ht2⟩ := cmpLoop_spec I w O s1 hL2 i k hi (by omega)
        (by rw [hfrs 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), h14])
        (by rw [hN1 28 (by omega) (by omega), h28'])
        (by simp [hs1, runB, eff]) (by simp [hs1, runB, eff])
      have h232' : s2.N 2 = 0 := hL3.z0
      have h332 : s2.N 3 = 1 := hL3.z1
      -- the test
      have hite : ∃ s3 t3, Exec O 2 3 (iteN 23 3 (nc 22 0) skip) s2 s3 t3 ∧
          s3.N 22 = (if ∀ k' < k + 1, row I k' ≠ row I i then 1 else 0) ∧
          (∀ x, x ≠ 22 → s3.N x = s2.N x) ∧ s3.R = s2.R ∧ t3 ≤ 2 := by
        have h222 : s2.N 22 = (if ∀ k' < k, row I k' ≠ row I i then 1 else 0) := by
          rw [hfr2 22 (by omega) (by omega) (by omega) (by omega) (by omega), hN1 22 (by omega) (by omega),
            h22']
        by_cases hr : row I k ≠ row I i
        · have hc : ¬ s2.N 23 < s2.N 3 := by rw [h232, if_pos hr, h332]; omega
          refine ⟨s2, 2, Exec.iteN_f _ _ _ _ _ _ _ hc (Exec.skip _) (by rw [h232', h332]; omega),
            ?_, fun _ _ => rfl, rfl, le_refl _⟩
          rw [h222]
          congr 1; apply propext; constructor
          · intro h k' hk'
            rcases Nat.lt_or_ge k' k with hlt | hge
            · exact h k' hlt
            · have : k' = k := by omega
              subst this; exact hr
          · intro h k' hk'; exact h k' (by omega)
        · have hc : s2.N 23 < s2.N 3 := by rw [h232, if_neg hr, h332]; omega
          refine ⟨eff O (.nconst 22 0) s2, 2, Exec.iteN_t _ _ _ _ _ _ _ hc (Exec.ins (.nconst 22 0) _ trivial),
            ?_, fun x hx => by simp [eff, hx], by simp [eff], le_refl _⟩
          simp only [eff, Function.update_self]
          rw [if_neg]; push_neg; exact ⟨k, by omega, by push_neg at hr; exact hr⟩
      obtain ⟨s3, t3, e3, h223, hfr3, hR3, ht3⟩ := hite
      have e4 := exec_block O 2 3 [.nadd 27 27 3, .nadd 28 28 4] (by simp [Plain]) s3
      set s4 := runB O [.nadd 27 27 3, .nadd 28 28 4] s3 with hs4
      have hN4 : ∀ x, x ≠ 27 → x ≠ 28 → s4.N x = s3.N x := by
        intro x a b; simp [hs4, runB, eff, Function.update_apply, a, b]
      have hall : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 27 → x ≠ 28 →
          s4.N x = s'.N x := fun x a b c d f g h j => by
        rw [hN4 x h j, hfr3 x f, hfr2 x a b c d g, hN1 x a g]
      have h3s : s3.N 3 = 1 := by rw [hfr3 3 (by omega), h332]
      have h4s : s3.N 4 = I.m := by rw [hfr3 4 (by omega), hL3.hm]
      have h27s : s3.N 27 = k := by
        rw [hfr3 27 (by omega), hfr2 27 (by omega) (by omega) (by omega) (by omega) (by omega),
          hN1 27 (by omega) (by omega), h27']
      have h28s : s3.N 28 = XBv I.m I.X.length + k * I.m := by
        rw [hfr3 28 (by omega), hfr2 28 (by omega) (by omega) (by omega) (by omega) (by omega),
          hN1 28 (by omega) (by omega), h28']
      refine ⟨s4, _, exec_seqs4 e1 e2 e3 e4, ⟨lay_keep I w hL1 (fun x hx => hall x
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx)) (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx)) (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx)) (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx)) (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx)))
        (fun y _ => by simp [hs4, runB, eff, hR3, hR2, hs1]), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [hs4, runB, eff, h27s, h3s]
      · simp [hs4, runB, eff, Function.update_apply, h28s, h4s]; ring
      · rw [hN4 22 (by omega) (by omega), h223]
      · intro x a b c d f g h j; rw [hall x a b c d f g h j, hfr x a b c d f g h j]
      · simp [hs4, runB, eff, hR3, hR2, hs1, hR]
      · simp; omega) 0 s (by omega) hI0
  refine ⟨s', t, e, hL', ?_, hfr', hR', by omega⟩
  rw [h22']; rfl

/-- the registers written by `firstP` -/
def WF (x : ℕ) : Prop := x = 11 ∨ x = 13 ∨ x = 14 ∨ x = 17 ∨ x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 23 ∨
  x = 27 ∨ x = 28

theorem firstP_spec (O : Oracle) (s : Mem) (hL : Lay I w s) :
    ∃ s' t, Exec O 2 3 firstP s s' t ∧ Lay I w s' ∧
      (∀ i < I.X.length, s'.N (XBv I.m I.X.length + I.X.length * I.m + i) =
        if First I i then 1 else 0) ∧
      (∀ x, ¬ WF x → (x < XBv I.m I.X.length + I.X.length * I.m ∨
        XBv I.m I.X.length + I.X.length * I.m + I.X.length ≤ x) → s'.N x = s.N x) ∧
      s'.R = s.R ∧ t ≤ I.X.length * (I.X.length * (I.m * 11 + 10) + 11) + 4 := by
  set FB := XBv I.m I.X.length + I.X.length * I.m with hFB
  have e0 := exec_block O 2 3 [.nconst 11 0, .nadd 14 6 2] (by simp [Plain]) s
  set s0 := runB O [.nconst 11 0, .nadd 14 6 2] s with hs0
  have hN0 : ∀ x, x ≠ 11 → x ≠ 14 → s0.N x = s.N x := by
    intro x a b; simp [hs0, runB, eff, Function.update_apply, a, b]
  have hL0 : Lay I w s0 := lay_keep I w hL (fun x hx => hN0 x
    (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
    (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))) (fun y _ => by simp [hs0, runB, eff])
  let Inv : ℕ → Mem → Prop := fun i s' => Lay I w s' ∧ s'.N 11 = i ∧
    s'.N 14 = XBv I.m I.X.length + i * I.m ∧
    (∀ i' < i, s'.N (FB + i') = if First I i' then 1 else 0) ∧
    (∀ x, ¬ WF x → (x < FB ∨ FB + I.X.length ≤ x) → s'.N x = s.N x) ∧ s'.R = s.R
  have hI0 : Inv 0 s0 := by
    refine ⟨hL0, by simp [hs0, runB, eff], by simp [hs0, runB, eff, Function.update_apply, hL.xb, hL.z0],
      fun i' h => by omega, fun x hx _ => hN0 x (fun h => hx (Or.inl h))
        (fun h => hx (Or.inr (Or.inr (Or.inl h)))), by simp [hs0, runB, eff]⟩
  obtain ⟨s', t, e, ⟨hL', _, _, hF', hfr', hR'⟩, ht⟩ := for_rule O 2 3 11 5 _ 0 I.X.length
    (I.X.length * (I.m * 11 + 10) + 9) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hL]; simp)
    (fun i s' hi ⟨hL1, h11, h14, hF, hfr, hR⟩ => by
      have e1 := exec_block O 2 3 [.nconst 22 1, .nconst 27 0, .nadd 28 6 2] (by simp [Plain]) s'
      set s1 := runB O [.nconst 22 1, .nconst 27 0, .nadd 28 6 2] s' with hs1
      have hN1 : ∀ x, x ≠ 22 → x ≠ 27 → x ≠ 28 → s1.N x = s'.N x := by
        intro x a b c; simp [hs1, runB, eff, Function.update_apply, a, b, c]
      have hL2 : Lay I w s1 := lay_keep I w hL1 (fun x hx => hN1 x
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))) (fun y _ => by simp [hs1, runB, eff])
      obtain ⟨s2, t2, e2, hL3, h222, hfr2, hR2, ht2⟩ := midLoop_spec I w O s1 hL2 i hi
        (by rw [hN1 11 (by omega) (by omega) (by omega), h11])
        (by rw [hN1 14 (by omega) (by omega) (by omega), h14])
        (by simp [hs1, runB, eff]) (by simp [hs1, runB, eff, Function.update_apply])
        (by simp [hs1, runB, eff, Function.update_apply, hL1.xb, hL1.z0])
      have hm2 : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 27 → x ≠ 28 →
          s2.N x = s'.N x := fun x a b c d f g h j => by rw [hfr2 x a b c d f g h j, hN1 x f h j]
      have h112 : s2.N 11 = i := by
        rw [hm2 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h11]
      have h142 : s2.N 14 = XBv I.m I.X.length + i * I.m := by
        rw [hm2 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h14]
      have hFBa : FB + i ≠ 11 ∧ FB + i ≠ 14 ∧ FB + i ≠ 17 ∧ FB + i ≠ 3 := by
        rw [hFB]; unfold XBv; omega
      have hb29 : 29 ≤ FB + i := by rw [hFB]; unfold XBv; omega
      have q1 : FB + i ≠ 4 := by omega
      have q2 : FB + i ≠ 7 := by omega
      have q3 : FB + i ≠ 22 := by omega
      have q4 : FB + i ≠ 11 := by omega
      have q5 : FB + i ≠ 14 := by omega
      have q6 : FB + i ≠ 3 := by omega
      have q7 : FB + i ≠ 17 := by omega
      have e3 := exec_block O 2 3 [.nadd 17 7 11, .nstore 17 22, .nadd 11 11 3, .nadd 14 14 4]
        (by simp [Plain]) s2
      set s3 := runB O [.nadd 17 7 11, .nstore 17 22, .nadd 11 11 3, .nadd 14 14 4] s2 with hs3
      have h7 : s2.N 7 = FB := hL3.fb
      have hN3 : ∀ x, x ≠ 11 → x ≠ 14 → x ≠ 17 → x ≠ FB + i → s3.N x = s2.N x := by
        intro x a b c d
        simp [hs3, runB, eff, Function.update_apply, a, b, c, h7, h112, Ne.symm d, d, q1, q4, q5, q6,
          Ne.symm q1, Ne.symm q4, Ne.symm q5, Ne.symm q6]
      have h3FB : s3.N (FB + i) = if First I i then 1 else 0 := by
        simp [hs3, runB, eff, Function.update_apply, h7, h112, h222, q1, q2, q3, q4, q5, q6, q7,
          Ne.symm q1, Ne.symm q2, Ne.symm q3, Ne.symm q4, Ne.symm q5, Ne.symm q6, Ne.symm q7]
      refine ⟨s3, _, exec_seqs3 e1 e2 e3, ⟨lay_keep I w hL3 (fun x hx => hN3 x
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => by rcases hx with ⟨_, _⟩ | ⟨_, h2⟩ <;> [omega; (rw [h, hFB] at h2; omega)]))
        (fun y _ => by simp [hs3, runB, eff]), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [hs3, runB, eff, Function.update_apply, h112, hL3.z1, h7, q4, q6, Ne.symm q4, Ne.symm q6]
      · simp [hs3, runB, eff, Function.update_apply, h142, hL3.hm, h7, h112, q1, q5, Ne.symm q1,
          Ne.symm q5]; ring
      · intro i' hi'
        rcases Nat.lt_or_ge i' i with hlt | hge
        · rw [hN3 _ (by rw [hFB]; unfold XBv; omega) (by rw [hFB]; unfold XBv; omega)
            (by rw [hFB]; unfold XBv; omega) (by omega),
            hm2 _ (by rw [hFB]; unfold XBv; omega) (by rw [hFB]; unfold XBv; omega)
            (by rw [hFB]; unfold XBv; omega) (by rw [hFB]; unfold XBv; omega)
            (by rw [hFB]; unfold XBv; omega) (by rw [hFB]; unfold XBv; omega)
            (by rw [hFB]; unfold XBv; omega) (by rw [hFB]; unfold XBv; omega), hF i' hlt]
        · have : i' = i := by omega
          subst this; exact h3FB
      · intro x hx hr
        simp only [WF, not_or] at hx
        rw [hN3 x hx.1 hx.2.2.1 hx.2.2.2.1 (by omega), hm2 x hx.2.1 hx.2.2.2.1 hx.2.2.2.2.1
          hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2,
          hfr x (by simp only [WF, not_or]; exact hx) hr]
      · simp [hs3, runB, eff, hR2, hs1, hR]
      · have : i * (I.m * 11 + 10) ≤ I.X.length * (I.m * 11 + 10) := Nat.mul_le_mul_right _ (by omega)
        simp only [List.length_cons, List.length_nil]; omega) 0 s0 (by omega) hI0
  refine ⟨s', _, exec_seqs2 e0 e, hL', hF', fun x hx hr => hfr' x hx hr, by simp [hR', hs0, runB, eff], ?_⟩
  have : I.X.length * (I.X.length * (I.m * 11 + 10) + 9 + 2) =
      I.X.length * (I.X.length * (I.m * 11 + 10) + 11) := by ring
  simp only [List.length_cons, List.length_nil, Nat.sub_zero] at ht ⊢; omega

end IC61P

end

-- ===== Solutions/IC61V9.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

abbrev FBv : ℕ := XBv I.m I.X.length + I.X.length * I.m
abbrev CBv : ℕ := FBv I + I.X.length
abbrev CVBv : ℕ := CBv I + I.m

def Uf (i j : ℕ) : ℕ := if i < j ∧ First I i ∧ First I j then 1 else 0

lemma ij_lt {i j L : ℕ} (hi : i < L) (hj : j < L) : i * L + j < L * L := km_lt hi hj

/-- one store of the uncovered-pair initialisation -/
lemma uncStore_spec (O : Oracle) (s : Mem) (i j fi fj : ℕ) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1)
    (h11 : s.N 11 = i) (h12 : s.N 12 = j) (h20 : s.N 20 = fi) (h21 : s.N 21 = fj) (q : ℕ)
    (h16 : s.N 16 = q) (hq : 29 ≤ q) :
    ∃ s' t, Exec O 2 3 (iteN 11 12 (iteN 2 20 (iteN 2 21 (nst 16 3) (nst 16 2)) (nst 16 2)) (nst 16 2))
      s s' t ∧ s'.N q = (if i < j ∧ 0 < fi ∧ 0 < fj then 1 else 0) ∧
      (∀ x, x ≠ q → s'.N x = s.N x) ∧ s'.R = s.R ∧ t ≤ 6 := by
  have st : ∀ c : ℕ, (c = 2 ∨ c = 3) → (eff O (.nstore 16 c) s).N q = s.N c ∧
      (∀ x, x ≠ q → (eff O (.nstore 16 c) s).N x = s.N x) ∧ (eff O (.nstore 16 c) s).R = s.R ∧
      (eff O (.nstore 16 c) s).N 2 = 0 ∧ (eff O (.nstore 16 c) s).N 3 = 1 := by
    intro c hc
    refine ⟨by simp [eff, h16], fun x hx => by simp [eff, h16, hx], by simp [eff], ?_, ?_⟩
    · simp [eff, h16, Function.update_apply]; rw [if_neg (by omega), h2]
    · simp [eff, h16, Function.update_apply]; rw [if_neg (by omega), h3]
  obtain ⟨a2, b2, c2, d2, f2⟩ := st 2 (Or.inl rfl)
  obtain ⟨a3, b3, c3, d3, f3⟩ := st 3 (Or.inr rfl)
  have E2 := Exec.ins (O := O) (a := 2) (b := 3) (.nstore 16 2) s trivial
  have E3 := Exec.ins (O := O) (a := 2) (b := 3) (.nstore 16 3) s trivial
  by_cases hij : s.N 11 < s.N 12
  · by_cases hfi : s.N 2 < s.N 20
    · by_cases hfj : s.N 2 < s.N 21
      · refine ⟨_, _, Exec.iteN_t _ _ _ _ _ _ _ hij (Exec.iteN_t _ _ _ _ _ _ _ hfi
          (Exec.iteN_t _ _ _ _ _ _ _ hfj E3)), ?_, b3, c3, by omega⟩
        rw [a3, h3, if_pos]; rw [h11, h12, h20, h21, h2] at *; exact ⟨hij, hfi, hfj⟩
      · refine ⟨_, _, Exec.iteN_t _ _ _ _ _ _ _ hij (Exec.iteN_t _ _ _ _ _ _ _ hfi
          (Exec.iteN_f _ _ _ _ _ _ _ hfj E2 (by rw [d2, f2]; omega))), ?_, b2, c2, by omega⟩
        rw [a2, h2, if_neg]; rw [h21, h2] at hfj; omega
    · refine ⟨_, _, Exec.iteN_t _ _ _ _ _ _ _ hij
        (Exec.iteN_f _ _ _ _ _ _ _ hfi E2 (by rw [d2, f2]; omega)), ?_, b2, c2, by omega⟩
      rw [a2, h2, if_neg]; rw [h20, h2] at hfi; omega
  · refine ⟨_, _, Exec.iteN_f _ _ _ _ _ _ _ hij E2 (by rw [d2, f2]; omega), ?_, b2, c2, by omega⟩
    rw [a2, h2, if_neg]; rw [h11, h12] at hij; omega

lemma notprot_big (x : ℕ) (hx : CVBv I ≤ x) : ¬ ProtN I x := by
  unfold CVBv CBv FBv XBv at hx
  rintro (⟨_, _⟩ | ⟨_, h⟩)
  · omega
  · unfold XBv at h; omega

lemma notprot_cb (x : ℕ) (hx : CBv I ≤ x) : ¬ ProtN I x := by
  unfold CBv FBv XBv at hx
  rintro (⟨_, _⟩ | ⟨_, h⟩)
  · omega
  · unfold XBv at h; omega

/-- inner loop of the initialisation (row `i`) -/
lemma uncRow_spec (O : Oracle) (s : Mem) (hL : Lay I w s)
    (hF : ∀ i < I.X.length, s.N (FBv I + i) = if First I i then 1 else 0)
    (i : ℕ) (hi : i < I.X.length) (h11 : s.N 11 = i) (h12 : s.N 12 = 0)
    (h16 : s.N 16 = CVBv I + i * I.X.length) (h20 : s.N 20 = if First I i then 1 else 0) :
    ∃ s' t, Exec O 2 3 (whileN 12 5 (seqs [
      block [.nadd 17 7 12, .nload 21 17],
      iteN 11 12 (iteN 2 20 (iteN 2 21 (nst 16 3) (nst 16 2)) (nst 16 2)) (nst 16 2),
      block [.nadd 12 12 3, .nadd 16 16 3]])) s s' t ∧ Lay I w s' ∧
      (∀ j < I.X.length, s'.N (CVBv I + i * I.X.length + j) = Uf I i j) ∧
      s'.N 16 = CVBv I + i * I.X.length + I.X.length ∧
      (∀ x, x ≠ 12 → x ≠ 16 → x ≠ 17 → x ≠ 21 →
        (x < CVBv I + i * I.X.length ∨ CVBv I + i * I.X.length + I.X.length ≤ x) → s'.N x = s.N x) ∧
      s'.R = s.R ∧ t ≤ I.X.length * 12 + 2 := by
  set L := I.X.length with hLdef
  set Q0 := CVBv I + i * L with hQ0
  have hQ0b : CVBv I ≤ Q0 := by omega
  have hrow : i * L + L ≤ L * L := by
    have := Nat.mul_le_mul_right L (show i + 1 ≤ L by omega); rw [Nat.add_mul, one_mul] at this; exact this
  let Inv : ℕ → Mem → Prop := fun j s' => Lay I w s' ∧ s'.N 12 = j ∧ s'.N 16 = Q0 + j ∧
    (∀ j' < j, s'.N (Q0 + j') = Uf I i j') ∧
    (∀ x, x ≠ 12 → x ≠ 16 → x ≠ 17 → x ≠ 21 → (x < Q0 ∨ Q0 + j ≤ x) → s'.N x = s.N x) ∧ s'.R = s.R
  have hI0 : Inv 0 s := ⟨hL, h12, by rw [h16]; rfl, fun j' h => by omega, fun _ _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨s', t, e, ⟨hL', _, h16', hU', hfr', hR'⟩, ht⟩ := for_rule O 2 3 12 5 _ 0 L 10 Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hL]; simp [L])
    (fun j s' hj ⟨hL1, h12', h16', hU, hfr⟩ => by
      have hfr1 : ∀ x, x ≠ 12 → x ≠ 16 → x ≠ 17 → x ≠ 21 → (x < Q0 ∨ Q0 + j ≤ x) → s'.N x = s.N x :=
        hfr.1
      have hR1 : s'.R = s.R := hfr.2
      -- load F[j]
      have e1 := exec_block O 2 3 [.nadd 17 7 12, .nload 21 17] (by simp [Plain]) s'
      set s1 := runB O [.nadd 17 7 12, .nload 21 17] s' with hs1
      have hFj : s'.N (FBv I + j) = if First I j then 1 else 0 := by
        rw [hfr1 _ (by unfold FBv XBv; omega) (by unfold FBv XBv; omega) (by unfold FBv XBv; omega)
          (by unfold FBv XBv; omega) (Or.inl (by rw [hQ0]; unfold CVBv CBv; omega)), hF j hj]
      have h7 : s'.N 7 = FBv I := hL1.fb
      have hne : FBv I + j ≠ 17 := by unfold FBv XBv; omega
      have h21 : s1.N 21 = if First I j then 1 else 0 := by
        simp [hs1, runB, eff, Function.update_apply, h7, h12', hne, hFj]
      have hN1 : ∀ x, x ≠ 17 → x ≠ 21 → s1.N x = s'.N x := by
        intro x a b; simp [hs1, runB, eff, Function.update_apply, a, b]
      have hg : ∀ x, x ≠ 12 → x ≠ 16 → x ≠ 17 → x ≠ 21 → (x < Q0 ∨ Q0 + j ≤ x) → s1.N x = s.N x :=
        fun x a b c d f => by rw [hN1 x c d, hfr1 x a b c d f]
      obtain ⟨s2, t2, e2, hq2, hfr2, hR2, ht2⟩ := uncStore_spec O s1 i j
        (if First I i then 1 else 0) (if First I j then 1 else 0)
        (by rw [hN1 2 (by omega) (by omega), hL1.z0]) (by rw [hN1 3 (by omega) (by omega), hL1.z1])
        (by rw [hg 11 (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold CVBv CBv FBv XBv at hQ0b; omega)), h11])
        (by rw [hN1 12 (by omega) (by omega), h12'])
        (by rw [hg 20 (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold CVBv CBv FBv XBv at hQ0b; omega)), h20])
        h21 (Q0 + j) (by rw [hN1 16 (by omega) (by omega), h16'])
        (by unfold CVBv CBv FBv XBv at hQ0b; omega)
      have e3 := exec_block O 2 3 [.nadd 12 12 3, .nadd 16 16 3] (by simp [Plain]) s2
      set s3 := runB O [.nadd 12 12 3, .nadd 16 16 3] s2 with hs3
      have hN3 : ∀ x, x ≠ 12 → x ≠ 16 → s3.N x = s2.N x := by
        intro x a b; simp [hs3, runB, eff, Function.update_apply, a, b]
      have hq : Q0 + j ≠ 12 ∧ Q0 + j ≠ 16 ∧ Q0 + j ≠ 17 ∧ Q0 + j ≠ 21 ∧ Q0 + j ≠ 3 := by
        unfold CVBv CBv FBv XBv at hQ0b; omega
      have h3' : s2.N 3 = 1 := by
        rw [hfr2 3 (by omega), hN1 3 (by omega) (by omega), hL1.z1]
      refine ⟨s3, _, exec_seqs3 e1 e2 e3, ⟨lay_keep I w hL1 (fun x hx => ?_) (fun y _ => ?_), ?_, ?_, ?_,
        ?_, ?_⟩, ?_⟩
      · have hxq : x ≠ Q0 + j := fun h => notprot_big I x (by rw [h]; omega) hx
        rw [hN3 x (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
          (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx)), hfr2 x hxq,
          hN1 x (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
          (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))]
      · simp [hs3, runB, eff, hR2, hs1]
      · simp [hs3, runB, eff, Function.update_apply]
        rw [hfr2 12 (by omega), hfr2 3 (by omega), hN1 12 (by omega) (by omega), hN1 3 (by omega) (by omega),
          h12', hL1.z1]
      · simp [hs3, runB, eff, Function.update_apply]
        rw [hfr2 16 (by omega), hfr2 3 (by omega), hN1 16 (by omega) (by omega), hN1 3 (by omega) (by omega),
          h16', hL1.z1]; ring
      · intro j' hj'
        rcases Nat.lt_or_ge j' j with hlt | hge
        · rw [hN3 _ (by unfold CVBv CBv FBv XBv at hQ0b; omega) (by unfold CVBv CBv FBv XBv at hQ0b; omega),
            hfr2 _ (by omega), hN1 _ (by unfold CVBv CBv FBv XBv at hQ0b; omega)
            (by unfold CVBv CBv FBv XBv at hQ0b; omega), hU j' hlt]
        · have : j' = j := by omega
          subst this
          rw [hN3 _ hq.1 hq.2.1, hq2]
          unfold Uf
          congr 1
          apply propext
          constructor
          · rintro ⟨a, b, c⟩; refine ⟨a, ?_, ?_⟩
            · by_contra h; rw [if_neg h] at b; omega
            · by_contra h; rw [if_neg h] at c; omega
          · rintro ⟨a, b, c⟩; exact ⟨a, by rw [if_pos b]; omega, by rw [if_pos c]; omega⟩
      · intro x a b c d f
        have hxq : x ≠ Q0 + j := by omega
        rw [hN3 x a b, hfr2 x hxq, hN1 x c d, hfr1 x a b c d (by omega)]
      · simp [hs3, runB, eff, hR2, hs1, hR1]
      · simp; omega) 0 s (by omega) hI0
  refine ⟨s', t, e, hL', fun j hj => hU' j hj, h16', fun x a b c d f => hfr' x a b c d (by omega), hR', by
    simp at ht; omega⟩

lemma np (x r : ℕ) (h1 : 11 ≤ r) (h2 : r ≤ 28) (hx : ProtN I x) : x ≠ r := fun h =>
  notprot_reg I r h1 h2 (h ▸ hx)

theorem uncP_spec (O : Oracle) (s : Mem) (hL : Lay I w s)
    (hF : ∀ i < I.X.length, s.N (FBv I + i) = if First I i then 1 else 0) :
    ∃ s' t, Exec O 2 3 uncP s s' t ∧ Lay I w s' ∧
      (∀ i < I.X.length, ∀ j < I.X.length, s'.N (CVBv I + i * I.X.length + j) = Uf I i j) ∧
      (∀ e < I.m, s'.N (CBv I + e) = 0) ∧ s'.R = s.R ∧
      t ≤ I.X.length * (I.X.length * 12 + 8) + I.m * 5 + 8 := by
  set L := I.X.length with hLdef
  have e0 := exec_block O 2 3 [.nconst 11 0, .nadd 16 9 2] (by simp [Plain]) s
  set s0 := runB O [.nconst 11 0, .nadd 16 9 2] s with hs0
  have hN0 : ∀ x, x ≠ 11 → x ≠ 16 → s0.N x = s.N x := by
    intro x a b; simp [hs0, runB, eff, Function.update_apply, a, b]
  have hL0 : Lay I w s0 := lay_keep I w hL (fun x hx => hN0 x
    (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
    (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))) (fun y _ => by simp [hs0, runB, eff])
  let Inv : ℕ → Mem → Prop := fun i s' => Lay I w s' ∧ s'.N 11 = i ∧ s'.N 16 = CVBv I + i * L ∧
    (∀ i' < i, ∀ j < L, s'.N (CVBv I + i' * L + j) = Uf I i' j) ∧
    (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 16 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x < CVBv I → s'.N x = s.N x) ∧
    s'.R = s.R
  have hI0 : Inv 0 s0 := by
    refine ⟨hL0, by simp [hs0, runB, eff], ?_, fun i' h => by omega,
      fun x a b c d f g _ => hN0 x a c, by simp [hs0, runB, eff]⟩
    simp [hs0, runB, eff, Function.update_apply, hL.cvb, hL.z0]
  obtain ⟨s1, t1, e1, ⟨hL1, _, _, hU1, hfr1, hR1⟩, ht1⟩ := for_rule O 2 3 11 5 _ 0 L (L * 12 + 6) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hL]; simp [L])
    (fun i s' hi ⟨hLi, h11, h16, hU, hfr, hR⟩ => by
      have ea := exec_block O 2 3 [.nconst 12 0, .nadd 17 7 11, .nload 20 17] (by simp [Plain]) s'
      set sa := runB O [.nconst 12 0, .nadd 17 7 11, .nload 20 17] s' with hsa
      have hFi : s'.N (FBv I + i) = if First I i then 1 else 0 := by
        rw [hfr _ (by unfold FBv XBv; omega) (by unfold FBv XBv; omega) (by unfold FBv XBv; omega)
          (by unfold FBv XBv; omega) (by unfold FBv XBv; omega) (by unfold FBv XBv; omega)
          (by unfold CVBv CBv; omega), hF i hi]
      have h7 : s'.N 7 = FBv I := hLi.fb
      have hne1 : FBv I + i ≠ 12 := by unfold FBv XBv; omega
      have hne2 : FBv I + i ≠ 17 := by unfold FBv XBv; omega
      have hNa : ∀ x, x ≠ 12 → x ≠ 17 → x ≠ 20 → sa.N x = s'.N x := by
        intro x a b c; simp [hsa, runB, eff, Function.update_apply, a, b, c]
      have hLa : Lay I w sa := lay_keep I w hLi (fun x hx => hNa x
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))
        (fun h => notprot_reg I x (by omega) (by omega) (h ▸ hx))) (fun y _ => by simp [hsa, runB, eff])
      have hFa : ∀ j < L, sa.N (FBv I + j) = if First I j then 1 else 0 := by
        intro j hj
        rw [hNa _ (by unfold FBv XBv; omega) (by unfold FBv XBv; omega) (by unfold FBv XBv; omega),
          hfr _ (by unfold FBv XBv; omega) (by unfold FBv XBv; omega) (by unfold FBv XBv; omega)
          (by unfold FBv XBv; omega) (by unfold FBv XBv; omega) (by unfold FBv XBv; omega)
          (by unfold CVBv CBv; omega), hF j hj]
      obtain ⟨sb, tb, eb, hLb, hUb, h16b, hfrb, hRb, htb⟩ := uncRow_spec I w O sa hLa hFa i hi
        (by rw [hNa 11 (by omega) (by omega) (by omega), h11]) (by simp [hsa, runB, eff])
        (by rw [hNa 16 (by omega) (by omega) (by omega), h16])
        (by simp [hsa, runB, eff, Function.update_apply, h7, h11, hne1, hne2, hFi])
      have ec := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 11 11 3) sb trivial
      have hrow : i * L + L ≤ L * L := by
        have := Nat.mul_le_mul_right L (show i + 1 ≤ L by omega); rw [Nat.add_mul, one_mul] at this
        exact this
      refine ⟨eff O (.nadd 11 11 3) sb, _, exec_seqs3 ea eb ec, ⟨lay_keep I w hLb (fun x hx => ?_)
        (fun y _ => by simp [eff]), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [eff]; rw [Function.update_of_ne (np I x 11 (by norm_num) (by norm_num) hx)]
      · simp only [eff, Function.update_self]
        rw [hfrb 11 (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold CVBv CBv FBv XBv; omega)),
          hfrb 3 (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold CVBv CBv FBv XBv; omega)),
          hNa 11 (by omega) (by omega) (by omega), hNa 3 (by omega) (by omega) (by omega), h11, hLi.z1]
      · simp only [eff]; rw [Function.update_of_ne (by omega), h16b]; ring
      · intro i' hi' j hj
        simp only [eff]
        rw [Function.update_of_ne (by unfold CVBv CBv FBv XBv; omega)]
        rcases Nat.lt_or_ge i' i with hlt | hge
        · have hlt2 : i' * L + j < i * L := by
            have := Nat.mul_le_mul_right L (show i' + 1 ≤ i by omega); rw [Nat.add_mul, one_mul] at this
            omega
          rw [hfrb (CVBv I + i' * L + j) (by unfold CVBv CBv FBv XBv; omega) (by unfold CVBv CBv FBv XBv; omega)
            (by unfold CVBv CBv FBv XBv; omega) (by unfold CVBv CBv FBv XBv; omega) (Or.inl (by rw [← hLdef]; omega)),
            hNa _ (by unfold CVBv CBv FBv XBv; omega) (by unfold CVBv CBv FBv XBv; omega)
            (by unfold CVBv CBv FBv XBv; omega), hU i' hlt j hj]
        · have : i' = i := by omega
          subst this; exact hUb j hj
      · intro x a b c d f g hx
        simp only [eff]; rw [Function.update_of_ne a]
        rw [hfrb x b c d g (Or.inl (by omega)), hNa x b d f, hfr x a b c d f g hx]
      · simp [eff, hRb, hsa, runB, hR]
      · simp; omega) 0 s0 (by omega) hI0
  -- clear the chosen flags
  have ec := exec_block O 2 3 [.nconst 13 0] (by simp [Plain]) s1
  set s2 := runB O [.nconst 13 0] s1 with hs2
  have hL2 : Lay I w s2 := lay_keep I w hL1 (fun x hx => by
    simp only [hs2, runB, eff, List.foldl]; rw [Function.update_of_ne (np I x 13 (by norm_num) (by norm_num) hx)])
    (fun y _ => by simp [hs2, runB, eff])
  let Inv2 : ℕ → Mem → Prop := fun e s' => Lay I w s' ∧ s'.N 13 = e ∧
    (∀ e' < e, s'.N (CBv I + e') = 0) ∧
    (∀ x, x ≠ 13 → x ≠ 17 → (x < CBv I ∨ CBv I + I.m ≤ x) → s'.N x = s1.N x) ∧ s'.R = s.R
  have hJ0 : Inv2 0 s2 := ⟨hL2, by simp [hs2, runB, eff], fun e h => by omega,
    fun x a _ _ => by simp [hs2, runB, eff, a], by simp [hs2, runB, eff, hR1]⟩
  obtain ⟨s3, t3, e3, ⟨hL3, _, hC3, hfr3, hR3⟩, ht3⟩ := for_rule O 2 3 13 4 _ 0 I.m 3 Inv2
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun e s' he ⟨hLe, h13, hC, hfr, hR⟩ => by
      have ex := exec_block O 2 3 [.nadd 17 8 13, .nstore 17 2, .nadd 13 13 3] (by simp [Plain]) s'
      set sx := runB O [.nadd 17 8 13, .nstore 17 2, .nadd 13 13 3] s' with hsx
      have h8 : s'.N 8 = CBv I := hLe.cb
      have q1 : CBv I + e ≠ 13 := by unfold CBv FBv XBv; omega
      have q2 : CBv I + e ≠ 17 := by unfold CBv FBv XBv; omega
      have q3 : CBv I + e ≠ 3 := by unfold CBv FBv XBv; omega
      have q4 : CBv I + e ≠ 2 := by unfold CBv FBv XBv; omega
      have hNx : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ CBv I + e → sx.N x = s'.N x := by
        intro x a b c
        simp [hsx, runB, eff, Function.update_apply, a, b, c, h8, h13]
      refine ⟨sx, _, ex, ⟨lay_keep I w hLe (fun x hx => hNx x (np I x 13 (by norm_num) (by norm_num) hx)
        (np I x 17 (by norm_num) (by norm_num) hx) (fun h => notprot_cb I x (by omega) hx))
        (fun y _ => by simp [hsx, runB, eff]), ?_, ?_, ?_, ?_⟩, by simp⟩
      · simp [hsx, runB, eff, Function.update_apply, h8, h13, q1.symm, q3.symm, hLe.z1]
      · intro e' he'
        rcases Nat.lt_or_ge e' e with hlt | hge
        · rw [hNx _ (by unfold CBv FBv XBv; omega) (by unfold CBv FBv XBv; omega) (by omega), hC e' hlt]
        · have : e' = e := by omega
          subst this
          simp [hsx, runB, eff, Function.update_apply, h8, h13, q1, q2.symm, q4.symm, hLe.z0]
      · intro x a b c; rw [hNx x a b (by omega), hfr x a b c]
      · simp [hsx, runB, eff, hR]) 0 s2 (by omega) hJ0
  refine ⟨s3, _, exec_seqs4 e0 e1 ec e3, hL3, fun i hi j hj => ?_, fun e he => hC3 e he, hR3, ?_⟩
  · rw [hfr3 _ (by unfold CVBv CBv FBv XBv; omega) (by unfold CVBv CBv FBv XBv; omega)
      (Or.inr (by unfold CVBv; omega)), hU1 i hi j hj]
  · have h1 : L * (L * 12 + 6 + 2) = L * (L * 12 + 8) := by ring
    simp at ht1 ht3 ⊢; omega

end IC61P

end

-- ===== Solutions/IC61V10.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- cells not written by the pair-pass bookkeeping -/
def OutW (x : ℕ) : Prop := x < 11 ∨ x = 13 ∨ x = 18 ∨ x = 19 ∨ 21 < x

/-- hypotheses on the action of a pair pass -/
structure PassHyp (O : Oracle) (c : ℕ) (act : Code) (P : ℕ → Mem → Prop) : Prop where
  stab : ∀ k s s', P k s → (∀ x, 29 ≤ x → s'.N x = s.N x) → s'.R = s.R → P k s'
  act : ∀ i < I.X.length, ∀ j < I.X.length, ∀ s, Lay I w s → s.N 16 = CVBv I + i * I.X.length + j →
    P (i * I.X.length + j) s → 0 < s.N (CVBv I + i * I.X.length + j) → bitv I i c ≠ bitv I j c →
    ∃ s' t, Exec O 2 3 act s s' t ∧ t ≤ 1 ∧ Lay I w s' ∧ (∀ x < CVBv I, s'.N x = s.N x) ∧
      P (i * I.X.length + j + 1) s'
  skip : ∀ i < I.X.length, ∀ j < I.X.length, ∀ s, P (i * I.X.length + j) s →
    ¬ (0 < s.N (CVBv I + i * I.X.length + j) ∧ bitv I i c ≠ bitv I j c) →
    P (i * I.X.length + j + 1) s

lemma mid_spec (O : Oracle) (c col : ℕ) (act : Code) (P : ℕ → Mem → Prop) (H : PassHyp I w O c act P)
    (s : Mem) (hL : Lay I w s) (i j : ℕ) (hi : i < I.X.length) (hj : j < I.X.length) (hc : c < I.m)
    (hcol : col = 13 ∨ col = 26) (hcv : s.N col = c)
    (h14 : s.N 14 = XBv I.m I.X.length + i * I.m) (h15 : s.N 15 = XBv I.m I.X.length + j * I.m)
    (h16 : s.N 16 = CVBv I + i * I.X.length + j)
    (h20 : s.N 20 = s.N (CVBv I + i * I.X.length + j)) (hP : P (i * I.X.length + j) s) :
    ∃ s' t, Exec O 2 3 (iteN 2 20 (seqs [
        block [.nadd 17 14 col, .nload 20 17, .nadd 17 15 col, .nload 21 17],
        iteN 20 21 act (iteN 21 20 act skip)]) skip) s s' t ∧ Lay I w s' ∧
      P (i * I.X.length + j + 1) s' ∧
      (∀ x < CVBv I, x ≠ 17 → x ≠ 20 → x ≠ 21 → s'.N x = s.N x) ∧ t ≤ 9 := by
  set L := I.X.length with hLdef
  have hQb : CVBv I + i * L + j < CVBv I + L * L := by have := ij_lt hi hj; omega
  have hz : s.N 2 < s.N 3 := by rw [hL.z0, hL.z1]; omega
  by_cases hf : s.N 2 < s.N 20
  · have eb := exec_block O 2 3 [.nadd 17 14 col, .nload 20 17, .nadd 17 15 col, .nload 21 17]
      (by simp [Plain]) s
    set sb := runB O [.nadd 17 14 col, .nload 20 17, .nadd 17 15 col, .nload 21 17] s with hsb
    have hbi := hL.bits i hi c hc
    have hbj := hL.bits j hj c hc
    have hki := km_lt hi hc
    have hkj := km_lt hj hc
    have c1 : col ≠ 17 := by omega
    have c2 : col ≠ 20 := by omega
    have p1 : XBv I.m L + i * I.m + c ≠ 17 := by unfold XBv; omega
    have p2 : XBv I.m L + i * I.m + c ≠ 20 := by unfold XBv; omega
    have p3 : XBv I.m L + j * I.m + c ≠ 17 := by unfold XBv; omega
    have p4 : XBv I.m L + j * I.m + c ≠ 20 := by unfold XBv; omega
    have hb20 : sb.N 20 = bitv I i c := by
      simp [hsb, runB, eff, Function.update_apply, h14, hcv, p1]; exact hbi
    have hb21 : sb.N 21 = bitv I j c := by
      simp [hsb, runB, eff, Function.update_apply, h15, hcv, c1, c2, p3, p4]; exact hbj
    have hNb : ∀ x, x ≠ 17 → x ≠ 20 → x ≠ 21 → sb.N x = s.N x := by
      intro x a b d; simp [hsb, runB, eff, Function.update_apply, a, b, d]
    have hRb : sb.R = s.R := by simp [hsb, runB, eff]
    have hLb : Lay I w sb := lay_keep I w hL (fun x hx => hNb x (np I x 17 (by norm_num) (by norm_num) hx)
      (np I x 20 (by norm_num) (by norm_num) hx) (np I x 21 (by norm_num) (by norm_num) hx))
      (fun y _ => by rw [hRb])
    have hPb : P (i * L + j) sb := H.stab _ _ _ hP (fun x hx => hNb x (by omega) (by omega) (by omega)) hRb
    have hQv : sb.N (CVBv I + i * L + j) = s.N 20 := by
      rw [hNb _ (by unfold CVBv CBv FBv XBv; omega) (by unfold CVBv CBv FBv XBv; omega)
        (by unfold CVBv CBv FBv XBv; omega), h20]
    have h16b : sb.N 16 = CVBv I + i * L + j := by rw [hNb 16 (by omega) (by omega) (by omega), h16]
    have hpos : 0 < sb.N (CVBv I + i * L + j) := by rw [hQv]; rw [hL.z0] at hf; exact hf
    have hzb : sb.N 2 < sb.N 3 := by rw [hLb.z0, hLb.z1]; omega
    by_cases hlt : sb.N 20 < sb.N 21
    · obtain ⟨sa, ta, ea, hta, hLa, hfra, hPa⟩ := H.act i hi j hj sb hLb h16b hPb hpos
        (by rw [← hb20, ← hb21]; omega)
      refine ⟨sa, _, Exec.iteN_t _ _ _ _ _ _ _ hf (exec_seq' eb (exec_seq'
        (Exec.iteN_t _ _ _ _ _ _ _ hlt ea) (Exec.skip _))), hLa, hPa, fun x hx a b d => by
          rw [hfra x hx, hNb x a b d], by simp; omega⟩
    · by_cases hgt : sb.N 21 < sb.N 20
      · obtain ⟨sa, ta, ea, hta, hLa, hfra, hPa⟩ := H.act i hi j hj sb hLb h16b hPb hpos
          (by rw [← hb20, ← hb21]; omega)
        have hza : sa.N 2 < sa.N 3 := by rw [hLa.z0, hLa.z1]; omega
        refine ⟨sa, _, Exec.iteN_t _ _ _ _ _ _ _ hf (exec_seq' eb (exec_seq'
          (Exec.iteN_f _ _ _ _ _ _ _ hlt (Exec.iteN_t _ _ _ _ _ _ _ hgt ea) hza) (Exec.skip _))),
          hLa, hPa, fun x hx a b d => by rw [hfra x hx, hNb x a b d], by simp; omega⟩
      · refine ⟨sb, _, Exec.iteN_t _ _ _ _ _ _ _ hf (exec_seq' eb (exec_seq'
          (Exec.iteN_f _ _ _ _ _ _ _ hlt (Exec.iteN_f _ _ _ _ _ _ _ hgt (Exec.skip _) hzb) hzb)
          (Exec.skip _))), hLb, H.skip i hi j hj sb hPb (by rw [← hb20, ← hb21]; omega),
          fun x hx a b d => hNb x a b d, by simp⟩
  · refine ⟨s, _, Exec.iteN_f _ _ _ _ _ _ _ hf (Exec.skip _) hz, hL,
      H.skip i hi j hj s hP (by rw [← h20]; rw [hL.z0] at hf; omega), fun x _ _ _ _ => rfl, by simp⟩


lemma outw_col {col : ℕ} (h : col = 13 ∨ col = 26) : OutW col := by unfold OutW; omega

lemma row_spec (O : Oracle) (c col : ℕ) (act : Code) (P : ℕ → Mem → Prop) (H : PassHyp I w O c act P)
    (hc : c < I.m) (hcol : col = 13 ∨ col = 26) (s0 : Mem) (hcv : s0.N col = c)
    (i : ℕ) (hi : i < I.X.length) (s : Mem) (hL : Lay I w s) (h11 : s.N 11 = i) (h12 : s.N 12 = 0)
    (h14 : s.N 14 = XBv I.m I.X.length + i * I.m) (h15 : s.N 15 = XBv I.m I.X.length)
    (h16 : s.N 16 = CVBv I + i * I.X.length) (hP : P (i * I.X.length) s)
    (hfr : ∀ x < CVBv I, OutW x → s.N x = s0.N x) :
    ∃ s' t, Exec O 2 3 (whileN 12 5 (seqs [nl 20 16,
        iteN 2 20 (seqs [
          block [.nadd 17 14 col, .nload 20 17, .nadd 17 15 col, .nload 21 17],
          iteN 20 21 act (iteN 21 20 act skip)]) skip,
        block [.nadd 12 12 3, .nadd 15 15 4, .nadd 16 16 3]])) s s' t ∧
      Lay I w s' ∧ s'.N 11 = i ∧ s'.N 14 = XBv I.m I.X.length + i * I.m ∧
      s'.N 16 = CVBv I + i * I.X.length + I.X.length ∧ P (i * I.X.length + I.X.length) s' ∧
      (∀ x < CVBv I, OutW x → s'.N x = s0.N x) ∧ t ≤ I.X.length * 15 + 2 := by
  set L := I.X.length with hLdef
  let Inv : ℕ → Mem → Prop := fun j s' => Lay I w s' ∧ s'.N 12 = j ∧
    s'.N 15 = XBv I.m L + j * I.m ∧ s'.N 16 = CVBv I + i * L + j ∧ P (i * L + j) s' ∧
    (∀ x < CVBv I, OutW x → s'.N x = s0.N x) ∧ s'.N 11 = i ∧ s'.N 14 = XBv I.m L + i * I.m
  have hI0 : Inv 0 s := ⟨hL, h12, by rw [h15]; simp, by rw [h16]; rfl, hP, hfr, h11, h14⟩
  obtain ⟨s', t, e, ⟨hL', _, _, h16', hP', hfr', h11', h14'⟩, ht⟩ :=
    for_rule O 2 3 12 5 _ 0 L 13 Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hL]; simp [L])
    (fun j s' hj ⟨hL1, h12', h15', h16', hP1, hfr1, h11', h14'⟩ => by
      have ea := Exec.ins (O := O) (a := 2) (b := 3) (.nload 20 16) s' trivial
      set sa := eff O (.nload 20 16) s' with hsa
      have hNa : ∀ x, x ≠ 20 → sa.N x = s'.N x := fun x hx => by
        simp [hsa, eff, Function.update_apply, hx]
      have hLa : Lay I w sa := lay_keep I w hL1
        (fun x hx => hNa x (np I x 20 (by norm_num) (by norm_num) hx)) (fun y _ => by simp [hsa, eff])
      have hcva : sa.N col = c := by
        rw [hNa col (by omega), hfr1 col (by unfold CVBv CBv FBv XBv; omega) (outw_col hcol), hcv]
      have h20a : sa.N 20 = sa.N (CVBv I + i * L + j) := by
        rw [hNa (CVBv I + i * L + j) (by unfold CVBv CBv FBv XBv; omega)]
        show Function.update s'.N 20 (s'.N (s'.N 16)) 20 = _
        rw [Function.update_self, h16']
      obtain ⟨sb, tb, eb, hLb, hPb, hfrb, htb⟩ := mid_spec I w O c col act P H sa hLa i j hi hj hc hcol
        hcva (by rw [hNa 14 (by omega), h14']) (by rw [hNa 15 (by omega), h15'])
        (by rw [hNa 16 (by omega), h16']) h20a
        (H.stab _ _ _ hP1 (fun x hx => hNa x (by omega)) (by simp [hsa, eff]))
      have ec := exec_block O 2 3 [.nadd 12 12 3, .nadd 15 15 4, .nadd 16 16 3] (by simp [Plain]) sb
      set sc := runB O [.nadd 12 12 3, .nadd 15 15 4, .nadd 16 16 3] sb with hsc
      have hNc : ∀ x, x ≠ 12 → x ≠ 15 → x ≠ 16 → sc.N x = sb.N x := by
        intro x a b d; simp [hsc, runB, eff, Function.update_apply, a, b, d]
      have hRc : sc.R = sb.R := by simp [hsc, runB, eff]
      have g : ∀ x < CVBv I, x ≠ 17 → x ≠ 20 → x ≠ 21 → sb.N x = s'.N x := fun x a b d f => by
        rw [hfrb x a b d f, hNa x d]
      have hcv0 : CVBv I ≥ 29 := by unfold CVBv CBv FBv XBv; omega
      refine ⟨sc, _, exec_seqs3 ea eb ec, ⟨lay_keep I w hLb (fun x hx => hNc x
        (np I x 12 (by norm_num) (by norm_num) hx) (np I x 15 (by norm_num) (by norm_num) hx)
        (np I x 16 (by norm_num) (by norm_num) hx)) (fun y _ => by rw [hRc]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [hsc, runB, eff, Function.update_apply]
        rw [g 12 (by omega) (by omega) (by omega) (by omega), g 3 (by omega) (by omega) (by omega) (by omega),
          h12', hL1.z1]
      · simp [hsc, runB, eff, Function.update_apply]
        rw [g 15 (by omega) (by omega) (by omega) (by omega), g 4 (by omega) (by omega) (by omega) (by omega),
          h15', hL1.hm]; ring
      · simp [hsc, runB, eff, Function.update_apply]
        rw [g 16 (by omega) (by omega) (by omega) (by omega), g 3 (by omega) (by omega) (by omega) (by omega),
          h16', hL1.z1]; ring
      · rw [show i * L + (j + 1) = i * L + j + 1 by ring]
        exact H.stab _ _ _ hPb (fun x hx => hNc x (by omega) (by omega) (by omega)) hRc
      · intro x hx hw
        unfold OutW at hw
        rw [hNc x (by omega) (by omega) (by omega), g x hx (by omega) (by omega) (by omega),
          hfr1 x hx (by unfold OutW; omega)]
      · rw [hNc 11 (by omega) (by omega) (by omega), g 11 (by omega) (by omega) (by omega) (by omega), h11']
      · rw [hNc 14 (by omega) (by omega) (by omega), g 14 (by omega) (by omega) (by omega) (by omega), h14']
      · simp; omega) 0 s (by omega) hI0
  exact ⟨s', t, e, hL', h11', h14', h16', hP', hfr', by simp at ht; omega⟩

theorem pairPass_spec (O : Oracle) (c col : ℕ) (act : Code) (P : ℕ → Mem → Prop)
    (H : PassHyp I w O c act P) (hc : c < I.m) (hcol : col = 13 ∨ col = 26)
    (s : Mem) (hL : Lay I w s) (hcv : s.N col = c) (hP : P 0 s) :
    ∃ s' t, Exec O 2 3 (pairPass col act) s s' t ∧ Lay I w s' ∧
      P (I.X.length * I.X.length) s' ∧ (∀ x < CVBv I, OutW x → s'.N x = s.N x) ∧
      t ≤ I.X.length * (I.X.length * 15 + 8) + 5 := by
  set L := I.X.length with hLdef
  have e0 := exec_block O 2 3 [.nconst 11 0, .nadd 14 6 2, .nadd 16 9 2] (by simp [Plain]) s
  set s0 := runB O [.nconst 11 0, .nadd 14 6 2, .nadd 16 9 2] s with hs0
  have hN0 : ∀ x, x ≠ 11 → x ≠ 14 → x ≠ 16 → s0.N x = s.N x := by
    intro x a b d; simp [hs0, runB, eff, Function.update_apply, a, b, d]
  have hR0 : s0.R = s.R := by simp [hs0, runB, eff]
  have hL0 : Lay I w s0 := lay_keep I w hL (fun x hx => hN0 x
    (np I x 11 (by norm_num) (by norm_num) hx) (np I x 14 (by norm_num) (by norm_num) hx)
    (np I x 16 (by norm_num) (by norm_num) hx)) (fun y _ => by rw [hR0])
  let Inv : ℕ → Mem → Prop := fun i s' => Lay I w s' ∧ s'.N 11 = i ∧
    s'.N 14 = XBv I.m L + i * I.m ∧ s'.N 16 = CVBv I + i * L ∧ P (i * L) s' ∧
    (∀ x < CVBv I, OutW x → s'.N x = s.N x)
  have hI0 : Inv 0 s0 := by
    refine ⟨hL0, by simp [hs0, runB, eff], ?_, ?_, ?_, ?_⟩
    · simp [hs0, runB, eff, Function.update_apply, hL.xb, hL.z0]; rfl
    · simp [hs0, runB, eff, Function.update_apply, hL.cvb, hL.z0]
    · simpa using H.stab _ _ _ hP (fun x hx => hN0 x (by omega) (by omega) (by omega)) hR0
    · intro x hx hw; unfold OutW at hw; exact hN0 x (by omega) (by omega) (by omega)
  obtain ⟨s1, t1, e1, ⟨hL1, _, _, _, hP1, hfr1⟩, ht1⟩ := for_rule O 2 3 11 5 _ 0 L (L * 15 + 6) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.1]; simp)
    (fun k s' h => by rw [h.1.hL]; simp [L])
    (fun i s' hi ⟨hLi, h11, h14, h16, hPi, hfri⟩ => by
      have ea := exec_block O 2 3 [.nconst 12 0, .nadd 15 6 2] (by simp [Plain]) s'
      set sa := runB O [.nconst 12 0, .nadd 15 6 2] s' with hsa
      have hNa : ∀ x, x ≠ 12 → x ≠ 15 → sa.N x = s'.N x := by
        intro x a b; simp [hsa, runB, eff, Function.update_apply, a, b]
      have hRa : sa.R = s'.R := by simp [hsa, runB, eff]
      have hLa : Lay I w sa := lay_keep I w hLi (fun x hx => hNa x
        (np I x 12 (by norm_num) (by norm_num) hx) (np I x 15 (by norm_num) (by norm_num) hx))
        (fun y _ => by rw [hRa])
      obtain ⟨sb, tb, eb, hLb, h11b, h14b, h16b, hPb, hfrb, htb⟩ := row_spec I w O c col act P H hc hcol
        s hcv i hi sa hLa (by rw [hNa 11 (by omega) (by omega), h11]) (by simp [hsa, runB, eff])
        (by rw [hNa 14 (by omega) (by omega), h14])
        (by simp [hsa, runB, eff, Function.update_apply, hLi.xb, hLi.z0])
        (by rw [hNa 16 (by omega) (by omega), h16])
        (H.stab _ _ _ hPi (fun x hx => hNa x (by omega) (by omega)) hRa)
        (fun x hx hw => by unfold OutW at hw; rw [hNa x (by omega) (by omega), hfri x hx (by unfold OutW; omega)])
      have ec := exec_block O 2 3 [.nadd 11 11 3, .nadd 14 14 4] (by simp [Plain]) sb
      set sc := runB O [.nadd 11 11 3, .nadd 14 14 4] sb with hsc
      have hNc : ∀ x, x ≠ 11 → x ≠ 14 → sc.N x = sb.N x := by
        intro x a b; simp [hsc, runB, eff, Function.update_apply, a, b]
      have hRc : sc.R = sb.R := by simp [hsc, runB, eff]
      refine ⟨sc, _, exec_seqs3 ea eb ec, ⟨lay_keep I w hLb (fun x hx => hNc x
        (np I x 11 (by norm_num) (by norm_num) hx) (np I x 14 (by norm_num) (by norm_num) hx))
        (fun y _ => by rw [hRc]), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [hsc, runB, eff, Function.update_apply]; rw [h11b, hLb.z1]
      · simp [hsc, runB, eff, Function.update_apply]; rw [h14b, hLb.hm]; ring
      · rw [hNc 16 (by omega) (by omega), h16b]; ring
      · rw [show (i + 1) * L = i * L + L by ring]
        exact H.stab _ _ _ hPb (fun x hx => hNc x (by omega) (by omega)) hRc
      · intro x hx hw
        have hw' := hw; unfold OutW at hw'
        rw [hNc x (by omega) (by omega), hfrb x hx hw]
      · simp; omega) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, hL1, hP1, hfr1, ?_⟩
  have h1 : L * (L * 15 + 6 + 2) = L * (L * 15 + 8) := by ring
  simp at ht1 ⊢; omega

end IC61P

end

-- ===== Solutions/IC61V11.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- the uncovered-pair flags encode `A` -/
def Enc (A : Finset (ℕ × ℕ)) (s : Mem) : Prop :=
  ∀ i < I.X.length, ∀ j < I.X.length, s.N (CVBv I + i * I.X.length + j) = if (i, j) ∈ A then 1 else 0

lemma pair_inj {L i j i' j' : ℕ} (hj : j < L) (hj' : j' < L) (h : i' * L + j' = i * L + j) :
    i' = i ∧ j' = j := by
  have hL : 0 < L := by omega
  have h1 : (i' * L + j') / L = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj']; simp
  have h2 : (i * L + j) / L = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj]; simp
  have hi : i' = i := by rw [← h1, ← h2, h]
  subst hi; omega

lemma lt_succ_pair {L i j i' j' : ℕ} (hj : j < L) (hj' : j' < L) :
    i' * L + j' < i * L + j + 1 ↔ i' * L + j' < i * L + j ∨ (i' = i ∧ j' = j) := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (i' * L + j') (i * L + j) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (pair_inj hj hj' (by omega))
  · rintro (h | ⟨rfl, rfl⟩) <;> omega

lemma card_filter_succ {L : ℕ} (S : Finset (ℕ × ℕ)) (hS : ∀ q ∈ S, q.1 < L ∧ q.2 < L) (i j : ℕ)
    (hj : j < L) :
    (S.filter (fun q => q.1 * L + q.2 < i * L + j + 1)).card =
      (S.filter (fun q => q.1 * L + q.2 < i * L + j)).card + if (i, j) ∈ S then 1 else 0 := by
  split_ifs with h
  · have : S.filter (fun q => q.1 * L + q.2 < i * L + j + 1) =
        insert (i, j) (S.filter (fun q => q.1 * L + q.2 < i * L + j)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨hq, hlt⟩
        rcases (lt_succ_pair hj (hS _ hq).2).1 hlt with h1 | h1
        · exact Or.inr ⟨hq, h1⟩
        · exact Or.inl h1
      · rintro (⟨rfl, rfl⟩ | ⟨hq, h1⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨hq, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · simp only [add_zero]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, hlt⟩
      rcases (lt_succ_pair hj (hS _ hq).2).1 hlt with h1 | ⟨rfl, rfl⟩
      · exact ⟨hq, h1⟩
      · exact absurd hq h
    · rintro ⟨hq, h1⟩; exact ⟨hq, by omega⟩

lemma filter_all {L : ℕ} (S : Finset (ℕ × ℕ)) (hS : ∀ q ∈ S, q.1 < L ∧ q.2 < L) :
    S.filter (fun q => q.1 * L + q.2 < L * L) = S := by
  apply Finset.filter_true_of_mem
  intro q hq; exact ij_lt (hS q hq).1 (hS q hq).2

lemma mem_T_iff (i j e : ℕ) (he : e < I.m) (hi : i < I.X.length) (hj : j < I.X.length) :
    (i, j) ∈ Tset I ⟨e, he⟩ ↔ bitv I i e ≠ bitv I j e := by
  simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, bitv, he, dite_true]
  cases row I i ⟨e, he⟩ <;> cases row I j ⟨e, he⟩ <;> simp [hi, hj]

theorem count_spec (O : Oracle) (A : Finset (ℕ × ℕ))
    (hA : ∀ q ∈ A, q.1 < I.X.length ∧ q.2 < I.X.length) (e : ℕ) (he : e < I.m)
    (s : Mem) (hL : Lay I w s) (hE : Enc I A s) (h13 : s.N 13 = e) (hR2 : s.R 2 = 0) :
    ∃ s' t, Exec O 2 3 (pairPass 13 (ins (.radd 2 2 1))) s s' t ∧ Lay I w s' ∧
      s'.R 2 = ((A ∩ Tset I ⟨e, he⟩).card : ℝ) ∧ (∀ y, y ≠ 2 → s'.R y = s.R y) ∧
      (∀ x, 29 ≤ x → s'.N x = s.N x) ∧ (∀ x < CVBv I, OutW x → s'.N x = s.N x) ∧
      t ≤ I.X.length * (I.X.length * 15 + 8) + 5 := by
  set L := I.X.length with hLdef
  set T := Tset I ⟨e, he⟩ with hT
  have hS : ∀ q ∈ A ∩ T, q.1 < L ∧ q.2 < L := fun q hq => hA q (Finset.mem_inter.1 hq).1
  let P : ℕ → Mem → Prop := fun k s' =>
    s'.R 2 = (((A ∩ T).filter (fun q => q.1 * L + q.2 < k)).card : ℝ) ∧
    (∀ x, 29 ≤ x → s'.N x = s.N x) ∧ (∀ y, y ≠ 2 → s'.R y = s.R y)
  have hcv : CVBv I ≥ 29 := by unfold CVBv CBv FBv XBv; omega
  have H : PassHyp I w O e (ins (.radd 2 2 1)) P := {
    stab := fun k s1 s2 ⟨a, b, c⟩ hN hR => ⟨by rw [hR]; exact a, fun x hx => by rw [hN x hx, b x hx],
      fun y hy => by rw [hR]; exact c y hy⟩
    act := fun i hi j hj s1 hL1 _ ⟨a, b, c⟩ hpos hbit => by
      have hmem : (i, j) ∈ A ∩ T := by
        rw [Finset.mem_inter]; constructor
        · rw [b _ (by omega), hE i hi j hj] at hpos
          by_contra h; rw [if_neg h] at hpos; omega
        · exact (mem_T_iff I i j e he hi hj).2 hbit
      refine ⟨eff O (.radd 2 2 1) s1, 1, Exec.ins _ _ trivial, le_refl _,
        lay_keep I w hL1 (fun x _ => rfl) (fun y hy => ?_), fun x _ => rfl, ?_, ?_, ?_⟩
      · simp only [eff]; rw [Function.update_of_ne (by omega)]
      · simp only [eff, Function.update_self]
        rw [a, hL1.r1, card_filter_succ _ hS i j hj, if_pos hmem]; push_cast; ring
      · intro x hx; exact b x hx
      · intro y hy; simp only [eff]; rw [Function.update_of_ne hy]; exact c y hy
    skip := fun i hi j hj s1 ⟨a, b, c⟩ hn => by
      have hmem : (i, j) ∉ A ∩ T := fun h => hn ⟨by
        rw [b _ (by omega), hE i hi j hj, if_pos (Finset.mem_inter.1 h).1]; omega,
        (mem_T_iff I i j e he hi hj).1 (Finset.mem_inter.1 h).2⟩
      exact ⟨by rw [a, card_filter_succ _ hS i j hj, if_neg hmem]; simp; rfl, b, c⟩ }
  obtain ⟨s', t, ex, hL', hP', hfr, ht⟩ := pairPass_spec I w O e 13 _ P H he (Or.inl rfl) s hL h13
    ⟨by rw [hR2]; simp, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨s', t, ex, hL', ?_, hP'.2.2, hP'.2.1, hfr, ht⟩
  rw [hP'.1, filter_all _ hS]


theorem clear_spec (O : Oracle) (A : Finset (ℕ × ℕ)) (b : ℕ) (hb : b < I.m)
    (s : Mem) (hL : Lay I w s) (hE : Enc I A s) (h26 : s.N 26 = b) :
    ∃ s' t, Exec O 2 3 (pairPass 26 (nst 16 2)) s s' t ∧ Lay I w s' ∧
      Enc I (A \ Tset I ⟨b, hb⟩) s' ∧
      (∀ x, 29 ≤ x → (x < CVBv I ∨ CVBv I + I.X.length * I.X.length ≤ x) → s'.N x = s.N x) ∧
      s'.R = s.R ∧ (∀ x < CVBv I, OutW x → s'.N x = s.N x) ∧
      t ≤ I.X.length * (I.X.length * 15 + 8) + 5 := by
  set T := Tset I ⟨b, hb⟩ with hT
  have hcv : CVBv I ≥ 29 := by unfold CVBv CBv FBv XBv; omega
  let P : ℕ → Mem → Prop := fun k s' =>
    (∀ i < I.X.length, ∀ j < I.X.length, s'.N (CVBv I + i * I.X.length + j) =
      if (i, j) ∈ A ∧ ¬ ((i, j) ∈ T ∧ i * I.X.length + j < k) then 1 else 0) ∧
    (∀ x, 29 ≤ x → (x < CVBv I ∨ CVBv I + I.X.length * I.X.length ≤ x) → s'.N x = s.N x) ∧ s'.R = s.R
  have key : ∀ i j i' j' : ℕ, j < I.X.length → j' < I.X.length → ¬ (i' = i ∧ j' = j) →
      (i' * I.X.length + j' < i * I.X.length + j + 1 ↔ i' * I.X.length + j' < i * I.X.length + j) := by
    intro i j i' j' hj hj' hne
    rw [lt_succ_pair hj hj']; constructor
    · rintro (h | h); exact h; exact absurd h hne
    · exact Or.inl
  have H : PassHyp I w O b (nst 16 2) P := {
    stab := fun k s1 s2 ⟨a, c, d⟩ hN hR => ⟨fun i hi j hj => by
        rw [hN _ (by omega), a i hi j hj], fun x hx h => by rw [hN x hx, c x hx h], by rw [hR, d]⟩
    act := fun i hi j hj s1 hL1 h16 ⟨a, c, d⟩ hpos hbit => by
      have hTm : (i, j) ∈ T := (mem_T_iff I i j b hb hi hj).2 hbit
      have hQ := ij_lt hi hj
      have hne : ∀ x, x ≠ CVBv I + i * I.X.length + j → (eff O (.nstore 16 2) s1).N x = s1.N x := by
        intro x hx; simp only [eff]; rw [h16, Function.update_of_ne hx]
      refine ⟨eff O (.nstore 16 2) s1, 1, Exec.ins _ _ trivial, le_refl _,
        lay_keep I w hL1 (fun x hx => hne x (fun h => notprot_big I x (by omega) hx)) (fun y _ => rfl),
        fun x hx => hne x (by omega), ⟨fun i' hi' j' hj' => ?_, fun x hx h => ?_, by simp [eff, d]⟩⟩
      · by_cases hij : i' = i ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := hij
          simp only [eff]; rw [h16, Function.update_self, hL1.z0, if_neg (fun h => h.2 ⟨hTm, by omega⟩)]
        · have hq : CVBv I + i' * I.X.length + j' ≠ CVBv I + i * I.X.length + j := fun h =>
            hij (pair_inj hj hj' (by omega))
          rw [hne _ hq, a i' hi' j' hj']
          simp only [key i j i' j' hj hj' hij]
      · rw [hne x (by omega), c x hx h]
    skip := fun i hi j hj s1 ⟨a, c, d⟩ hn => by
      refine ⟨fun i' hi' j' hj' => ?_, c, d⟩
      by_cases hij : i' = i ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := hij
        rw [a i' hi' j' hj']
        by_cases hA : (i', j') ∈ A
        · have hTn : (i', j') ∉ T := fun h => hn ⟨by rw [a i' hi' j' hj', if_pos ⟨hA, by omega⟩]; omega,
            (mem_T_iff I i' j' b hb hi' hj').1 h⟩
          rw [if_pos ⟨hA, by omega⟩, if_pos ⟨hA, fun h => hTn h.1⟩]
        · rw [if_neg (fun h => hA h.1), if_neg (fun h => hA h.1)]
      · rw [a i' hi' j' hj']
        simp only [key i j i' j' hj hj' hij] }
  obtain ⟨s', t, ex, hL', ⟨hU, hfr, hR⟩, hfr2, ht⟩ := pairPass_spec I w O b 26 _ P H hb (Or.inr rfl)
    s hL h26 ⟨fun i hi j hj => by rw [hE i hi j hj]; simp, fun _ _ _ => rfl, rfl⟩
  refine ⟨s', t, ex, hL', fun i hi j hj => ?_, hfr, hR, hfr2, ht⟩
  rw [hU i hi j hj]
  have := ij_lt hi hj
  simp only [Finset.mem_sdiff]
  congr 1
  apply propext; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h, this⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.1⟩

end IC61P

end

-- ===== Solutions/IC61V12.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- the scan invariant: best element so far -/
def Best (A : Finset (ℕ × ℕ)) (k : ℕ) (s : Mem) : Prop :=
  (s.N 25 = 0 ∧ ∀ f : Fin I.m, f.1 < k → (A ∩ Tset I f).card = 0) ∨
  (s.N 25 = 1 ∧ ∃ b : Fin I.m, s.N 26 = b.1 ∧ b.1 < k ∧ 0 < (A ∩ Tset I b).card ∧
     s.R 3 = (A ∩ Tset I b).card ∧ s.R 4 = w b ∧
     ∀ f : Fin I.m, f.1 < k → 0 < (A ∩ Tset I f).card →
       w b * (A ∩ Tset I f).card ≤ w f * (A ∩ Tset I b).card)

lemma take_spec (O : Oracle) (s : Mem) :
    let s' := runB O [.nadd 26 13 2, .radd 3 2 0, .radd 4 5 0] s
    s'.N 26 = s.N 13 + s.N 2 ∧ s'.R 3 = s.R 2 + s.R 0 ∧ s'.R 4 = s.R 5 + s.R 0 ∧
      (∀ x, x ≠ 26 → s'.N x = s.N x) ∧ (∀ y, y ≠ 3 → y ≠ 4 → s'.R y = s.R y) := by
  intro s'
  refine ⟨by simp [s', runB, eff], by simp [s', runB, eff, Function.update_apply],
    by simp [s', runB, eff, Function.update_apply], fun x hx => by simp [s', runB, eff, Function.update_apply, hx],
    fun y a b => by simp [s', runB, eff, Function.update_apply, a, b]⟩

lemma decide_spec (O : Oracle) (A : Finset (ℕ × ℕ)) (s : Mem) (hL : Lay I w s) (k : ℕ) (hk : k < I.m)
    (h13 : s.N 13 = k) (hc : s.R 2 = ((A ∩ Tset I ⟨k, hk⟩).card : ℝ)) (hB : Best I w A k s) :
    ∃ s' t, Exec O 2 3 (iteR 0 2 (seqs [block [.nadd 17 10 13, .rload 5 17],
      iteN 25 3 (seqs [takeBest, nc 25 1])
        (seqs [block [.rmul 6 5 3, .rmul 7 4 2], iteR 6 7 takeBest skip])]) skip) s s' t ∧
      Lay I w s' ∧ Best I w A (k + 1) s' ∧
      (∀ x, x ≠ 17 → x ≠ 25 → x ≠ 26 → s'.N x = s.N x) ∧ t ≤ 11 := by
  set c := (A ∩ Tset I ⟨k, hk⟩).card with hcdef
  have hz : s.N 2 < s.N 3 := by rw [hL.z0, hL.z1]; omega
  have fk : ∀ f : Fin I.m, f.1 < k + 1 → ¬ f.1 < k → f = ⟨k, hk⟩ := fun f a b => Fin.ext (by simp; omega)
  by_cases hpos : s.R 0 < s.R 2
  · have hc0 : 0 < c := by rw [hL.r0, hc] at hpos; exact_mod_cast hpos
    have e1 := exec_block O 2 3 [.nadd 17 10 13, .rload 5 17] (by simp [Plain]) s
    set s1 := runB O [.nadd 17 10 13, .rload 5 17] s with hs1
    have hN1 : ∀ x, x ≠ 17 → s1.N x = s.N x := by
      intro x a; simp [hs1, runB, eff, Function.update_apply, a]
    have hR1 : ∀ y, y ≠ 5 → s1.R y = s.R y := by
      intro y a; simp [hs1, runB, eff, Function.update_apply, a]
    have h5 : s1.R 5 = w ⟨k, hk⟩ := by
      simp [hs1, runB, eff, Function.update_apply, hL.rb, h13]; exact hL.wt k hk
    have hL1 : Lay I w s1 := lay_keep I w hL (fun x hx => hN1 x (np I x 17 (by norm_num) (by norm_num) hx))
      (fun y hy => hR1 y (by omega))
    have hz1 : s1.N 2 < s1.N 3 := by rw [hL1.z0, hL1.z1]; omega
    rcases hB with ⟨h25, hall⟩ | ⟨h25, b, h26, hbk, hbpos, hR3, hR4, hbB⟩
    · -- no best yet: take `k`
      have h25' : s1.N 25 < s1.N 3 := by rw [hN1 25 (by omega), h25, hL1.z1]; omega
      have e2 : Exec O 2 3 takeBest s1 _ 3 := exec_block O 2 3 _ (by simp [Plain]) s1
      obtain ⟨t26, t3, t4, tN, tR⟩ := take_spec O s1
      set s2 := runB O [.nadd 26 13 2, .radd 3 2 0, .radd 4 5 0] s1 with hs2
      have e3 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 25 1) s2 trivial
      set s3 := eff O (.nconst 25 1) s2 with hs3
      have hN3 : ∀ x, x ≠ 17 → x ≠ 25 → x ≠ 26 → s3.N x = s.N x := by
        intro x c a b; simp only [hs3, eff]; rw [Function.update_of_ne a, tN x b, hN1 x c]
      have hL3 : Lay I w s3 := lay_keep I w hL1 (fun x hx => by
          simp only [hs3, eff]; rw [Function.update_of_ne (np I x 25 (by norm_num) (by norm_num) hx),
            tN x (np I x 26 (by norm_num) (by norm_num) hx)])
        (fun y hy => by simp only [hs3, eff]; exact tR y (by omega) (by omega))
      refine ⟨s3, _, Exec.iteR_t _ _ _ _ _ _ _ hpos (exec_seqs2 e1
        (Exec.iteN_t _ _ _ _ _ _ _ h25' (exec_seqs2 e2 e3))), hL3, Or.inr ⟨by simp [hs3, eff], ⟨k, hk⟩,
        ?_, by simp, hc0, ?_, ?_, ?_⟩, fun x a b d => ?_, by simp⟩
      · simp only [hs3, eff]; rw [Function.update_of_ne (by omega), t26, hN1 13 (by omega),
          hN1 2 (by omega), h13, hL.z0]; simp
      · simp only [hs3, eff]; rw [t3, hR1 2 (by omega), hR1 0 (by omega), hc, hL.r0, add_zero]
      · simp only [hs3, eff]; rw [t4, h5, hR1 0 (by omega), hL.r0, add_zero]
      · intro f hf hfpos
        by_cases hfk : f.1 < k
        · exact absurd (hall f hfk) (by omega)
        · rw [fk f hf hfk]
      · rw [hN3 x a b d]
    · have h25' : ¬ s1.N 25 < s1.N 3 := by rw [hN1 25 (by omega), h25, hL1.z1]; omega
      have hcb : (0 : ℝ) < (A ∩ Tset I b).card := by exact_mod_cast hbpos
      have e2 := exec_block O 2 3 [.rmul 6 5 3, .rmul 7 4 2] (by simp [Plain]) s1
      set s2 := runB O [.rmul 6 5 3, .rmul 7 4 2] s1 with hs2
      have hN2 : ∀ x, s2.N x = s1.N x := by intro x; simp [hs2, runB, eff]
      have hR2 : ∀ y, y ≠ 6 → y ≠ 7 → s2.R y = s1.R y := by
        intro y a d; simp [hs2, runB, eff, Function.update_apply, a, d]
      have h6 : s2.R 6 = w ⟨k, hk⟩ * (A ∩ Tset I b).card := by
        simp [hs2, runB, eff, Function.update_apply]; rw [h5, hR1 3 (by omega), hR3]
      have h7 : s2.R 7 = w b * c := by
        simp [hs2, runB, eff, Function.update_apply]; rw [hR1 4 (by omega), hR1 2 (by omega), hR4, hc]
      have hL2 : Lay I w s2 := lay_keep I w hL1 (fun x _ => hN2 x) (fun y hy => hR2 y (by omega) (by omega))
      have hz2 : s2.N 2 < s2.N 3 := by rw [hL2.z0, hL2.z1]; omega
      by_cases hlt : s2.R 6 < s2.R 7
      · have e3 : Exec O 2 3 takeBest s2 _ 3 := exec_block O 2 3 _ (by simp [Plain]) s2
        obtain ⟨t26, t3, t4, tN, tR⟩ := take_spec O s2
        set s3 := runB O [.nadd 26 13 2, .radd 3 2 0, .radd 4 5 0] s2 with hs3
        have hL3 : Lay I w s3 := lay_keep I w hL2 (fun x hx => tN x (np I x 26 (by norm_num) (by norm_num) hx))
          (fun y hy => tR y (by omega) (by omega))
        have hz3 : s3.N 2 < s3.N 3 := by rw [hL3.z0, hL3.z1]; omega
        refine ⟨s3, _, Exec.iteR_t _ _ _ _ _ _ _ hpos (exec_seqs2 e1
          (Exec.iteN_f _ _ _ _ _ _ _ h25' (exec_seqs2 e2 (Exec.iteR_t _ _ _ _ _ _ _ hlt e3)) hz3)),
          hL3, Or.inr ⟨?_, ⟨k, hk⟩, ?_, by simp, hc0, ?_, ?_, ?_⟩, fun x a d f => ?_, by simp⟩
        · rw [tN 25 (by omega), hN2, hN1 25 (by omega), h25]
        · rw [t26, hN2, hN2, hN1 13 (by omega), hN1 2 (by omega), h13, hL.z0]; simp
        · rw [t3, hR2 2 (by omega) (by omega), hR2 0 (by omega) (by omega), hR1 2 (by omega),
            hR1 0 (by omega), hc, hL.r0, add_zero]
        · rw [t4, hR2 5 (by omega) (by omega), hR2 0 (by omega) (by omega), h5, hR1 0 (by omega),
            hL.r0, add_zero]
        · intro f hf hfpos
          by_cases hfk : f.1 < k
          · have hold := hbB f hfk hfpos
            rw [h6, h7] at hlt
            have hcf : (0 : ℝ) ≤ (A ∩ Tset I f).card := by positivity
            have hcR : (0 : ℝ) ≤ c := by positivity
            have h1 := mul_le_mul_of_nonneg_right hlt.le hcf
            have h2 := mul_le_mul_of_nonneg_left hold hcR
            have : ((A ∩ Tset I b).card : ℝ) * (w ⟨k, hk⟩ * (A ∩ Tset I f).card) ≤
                ((A ∩ Tset I b).card : ℝ) * (w f * c) := by linarith
            exact le_of_mul_le_mul_left this hcb
          · rw [fk f hf hfk]
        · rw [tN x f, hN2, hN1 x a]
      · refine ⟨s2, _, Exec.iteR_t _ _ _ _ _ _ _ hpos (exec_seqs2 e1
          (Exec.iteN_f _ _ _ _ _ _ _ h25' (exec_seqs2 e2 (Exec.iteR_f _ _ _ _ _ _ _ hlt (Exec.skip _) hz2))
            hz2)), hL2, Or.inr ⟨?_, b, ?_, by omega, hbpos, ?_, ?_, ?_⟩, fun x a d f => ?_, by simp⟩
        · rw [hN2, hN1 25 (by omega), h25]
        · rw [hN2, hN1 26 (by omega), h26]
        · rw [hR2 3 (by omega) (by omega), hR1 3 (by omega), hR3]
        · rw [hR2 4 (by omega) (by omega), hR1 4 (by omega), hR4]
        · intro f hf hfpos
          by_cases hfk : f.1 < k
          · exact hbB f hfk hfpos
          · rw [fk f hf hfk]; rw [h6, h7] at hlt; push_neg at hlt; linarith
        · rw [hN2, hN1 x a]
  · -- nothing to cover with `k`
    have hc0 : c = 0 := by
      rw [hL.r0, hc] at hpos; push_neg at hpos; exact_mod_cast le_antisymm hpos (by positivity)
    refine ⟨s, _, Exec.iteR_f _ _ _ _ _ _ _ hpos (Exec.skip _) hz, hL, ?_, fun _ _ _ _ => rfl, by simp⟩
    rcases hB with ⟨h25, hall⟩ | ⟨h25, b, h26, hbk, hbpos, hR3, hR4, hbB⟩
    · refine Or.inl ⟨h25, fun f hf => ?_⟩
      by_cases hfk : f.1 < k
      · exact hall f hfk
      · rw [fk f hf hfk]; exact hc0
    · refine Or.inr ⟨h25, b, h26, by omega, hbpos, hR3, hR4, fun f hf hfpos => ?_⟩
      by_cases hfk : f.1 < k
      · exact hbB f hfk hfpos
      · rw [fk f hf hfk] at hfpos; omega


lemma best_congr (A : Finset (ℕ × ℕ)) (k : ℕ) {s s' : Mem} (h25 : s'.N 25 = s.N 25)
    (h26 : s'.N 26 = s.N 26) (h3 : s'.R 3 = s.R 3) (h4 : s'.R 4 = s.R 4) (h : Best I w A k s) :
    Best I w A k s' := by
  unfold Best at *; rw [h25, h26, h3, h4]; exact h

theorem scan_spec (O : Oracle) (A : Finset (ℕ × ℕ))
    (hA : ∀ q ∈ A, q.1 < I.X.length ∧ q.2 < I.X.length) (s : Mem) (hL : Lay I w s) (hE : Enc I A s) :
    ∃ s' t, Exec O 2 3 scan s s' t ∧ Lay I w s' ∧ Enc I A s' ∧ Best I w A I.m s' ∧
      (∀ x, (x < 11 ∨ 21 < x) → x ≠ 25 → x ≠ 26 → s'.N x = s.N x) ∧
      t ≤ I.m * (I.X.length * (I.X.length * 15 + 8) + 20) + 4 := by
  have hcv : CVBv I ≥ 29 := by unfold CVBv CBv FBv XBv; omega
  have e0 := exec_block O 2 3 [.nconst 25 0, .nconst 13 0] (by simp [Plain]) s
  set s0 := runB O [.nconst 25 0, .nconst 13 0] s with hs0
  have hN0 : ∀ x, x ≠ 25 → x ≠ 13 → s0.N x = s.N x := by
    intro x a b; simp [hs0, runB, eff, Function.update_apply, a, b]
  have hL0 : Lay I w s0 := lay_keep I w hL (fun x hx => hN0 x (np I x 25 (by norm_num) (by norm_num) hx)
    (np I x 13 (by norm_num) (by norm_num) hx)) (fun y _ => by simp [hs0, runB, eff])
  let Inv : ℕ → Mem → Prop := fun k s' => Lay I w s' ∧ Enc I A s' ∧ s'.N 13 = k ∧ Best I w A k s' ∧
    (∀ x, (x < 11 ∨ 21 < x) → x ≠ 25 → x ≠ 26 → s'.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨hL0, fun i hi j hj => by rw [hN0 _ (by omega) (by omega), hE i hi j hj],
    by simp [hs0, runB, eff], Or.inl ⟨by simp [hs0, runB, eff, Function.update_apply], fun f hf => by omega⟩,
    fun x a b d => hN0 x b (by omega)⟩
  obtain ⟨s1, t1, e1, ⟨hL1, hE1, _, hB1, hfr1⟩, ht1⟩ :=
    for_rule O 2 3 13 4 _ 0 I.m (I.X.length * (I.X.length * 15 + 8) + 18) Inv
    (fun k s' h => by rw [h.1.z0, h.1.z1]; omega) (fun k s' h => by rw [h.2.2.1]; simp)
    (fun k s' h => by rw [h.1.hm]; simp)
    (fun k s' hk ⟨hLk, hEk, h13, hBk, hfrk⟩ => by
      have ea := Exec.ins (O := O) (a := 2) (b := 3) (.rconst 2 0) s' trivial
      set sa := eff O (.rconst 2 0) s' with hsa
      have hNa : ∀ x, sa.N x = s'.N x := fun x => by simp [hsa, eff]
      have hRa : ∀ y, y ≠ 2 → sa.R y = s'.R y := fun y hy => by simp [hsa, eff, Function.update_apply, hy]
      have hLa : Lay I w sa := lay_keep I w hLk (fun x _ => hNa x) (fun y hy => hRa y (by omega))
      obtain ⟨sb, tb, eb, hLb, hcb, hRb, hNb, hfrb, htb⟩ := count_spec I w O A hA k hk sa hLa
        (fun i hi j hj => by rw [hNa, hEk i hi j hj]) (by rw [hNa, h13]) (by simp [hsa, eff])
      have o13 : OutW 13 := by unfold OutW; omega
      have o25 : OutW 25 := by unfold OutW; omega
      have o26 : OutW 26 := by unfold OutW; omega
      have hBb : Best I w A k sb := best_congr I w A k
        (by rw [hfrb 25 (by omega) o25, hNa]) (by rw [hfrb 26 (by omega) o26, hNa])
        (by rw [hRb 3 (by omega), hRa 3 (by omega)]) (by rw [hRb 4 (by omega), hRa 4 (by omega)]) hBk
      have h13b : sb.N 13 = k := by rw [hfrb 13 (by omega) o13, hNa, h13]
      obtain ⟨sc, tc, ec, hLc, hBc, hNc, htc⟩ := decide_spec I w O A sb hLb k hk h13b hcb hBb
      have ed := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 13 13 3) sc trivial
      set sd := eff O (.nadd 13 13 3) sc with hsd
      have hNd : ∀ x, x ≠ 13 → sd.N x = sc.N x := fun x hx => by
        simp [hsd, eff, Function.update_apply, hx]
      have hLd : Lay I w sd := lay_keep I w hLc (fun x hx => hNd x (np I x 13 (by norm_num) (by norm_num) hx))
        (fun y _ => by simp [hsd, eff])
      refine ⟨sd, _, exec_seqs4 ea eb ec ed, ⟨hLd, fun i hi j hj => ?_, ?_, ?_, fun x hx a d => ?_⟩, ?_⟩
      · have := ij_lt hi hj
        rw [hNd _ (by omega), hNc _ (by omega) (by omega) (by omega), hNb _ (by omega), hNa, hEk i hi j hj]
      · simp only [hsd, eff, Function.update_self]
        rw [hNc 13 (by omega) (by omega) (by omega), hNc 3 (by omega) (by omega) (by omega), h13b, hLb.z1]
      · exact best_congr I w A (k + 1) (hNd 25 (by omega)) (hNd 26 (by omega)) (by simp [hsd, eff])
          (by simp [hsd, eff]) hBc
      · have hx13 : x ≠ 13 := by omega
        have hw : OutW x := by unfold OutW; omega
        by_cases hlt : x < CVBv I
        · rw [hNd x hx13, hNc x (by omega) a d, hfrb x hlt hw, hNa, hfrk x hx a d]
        · rw [hNd x hx13, hNc x (by omega) a d, hNb x (by omega), hNa, hfrk x hx a d]
      · simp; omega) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, hL1, hE1, hB1, hfr1, ?_⟩
  have h1 : I.m * (I.X.length * (I.X.length * 15 + 8) + 18 + 2) =
    I.m * (I.X.length * (I.X.length * 15 + 8) + 20) := by ring
  simp at ht1 ⊢; omega

end IC61P

end

-- ===== Solutions/IC61G.lean =====
section

set_option autoImplicit false

namespace IC61

/-- harmonic numbers as reals -/
noncomputable def Hr (n : ℕ) : ℝ := ((harmonic n : ℚ) : ℝ)

lemma Hr_succ (n : ℕ) : Hr (n + 1) = Hr n + 1 / ((n : ℝ) + 1) := by
  simp [Hr, harmonic_succ]

lemma Hr_nonneg (n : ℕ) : 0 ≤ Hr n := by
  induction n with
  | zero => simp [Hr]
  | succ n ih => rw [Hr_succ]; positivity

lemma Hr_mono {a b : ℕ} (h : a ≤ b) : Hr a ≤ Hr b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · rw [Hr_succ]; have := ih (by omega); have : (0 : ℝ) ≤ 1 / ((b : ℝ) + 1) := by positivity
      linarith

/-- `d / a ≤ H(a) - H(a - d)` for `0 < a` and `d ≤ a`. -/
lemma Hr_diff (a d : ℕ) (ha : 0 < a) (hd : d ≤ a) : (d : ℝ) / a ≤ Hr a - Hr (a - d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    have hsplit : Hr (a - d) = Hr (a - (d + 1)) + 1 / (((a - (d + 1) : ℕ) : ℝ) + 1) := by
      rw [← Hr_succ]; congr 1; omega
    have hpos : (0 : ℝ) < ((a - (d + 1) : ℕ) : ℝ) + 1 := by positivity
    have hle : ((a - (d + 1) : ℕ) : ℝ) + 1 ≤ a := by
      have : a - (d + 1) + 1 ≤ a := by omega
      exact_mod_cast this
    have h1 : 1 / (a : ℝ) ≤ 1 / (((a - (d + 1) : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le hpos hle
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have : ((d + 1 : ℕ) : ℝ) / a = (d : ℝ) / a + 1 / a := by push_cast; ring
    rw [this]; linarith

variable {U E : Type} [DecidableEq U] [DecidableEq E]

/-- The greedy run of weighted set cover: from the uncovered set `A`, pick an element with
positive coverage minimizing `w e / |A ∩ T e|`, until nothing more can be covered. -/
inductive Run (T : E → Finset U) (w : E → ℝ) : Finset U → List E → Prop
  | stop (A : Finset U) : (∀ e, A ∩ T e = ∅) → Run T w A []
  | pick (A : Finset U) (e : E) (es : List E) : 0 < (A ∩ T e).card →
      (∀ f, 0 < (A ∩ T f).card → w e * (A ∩ T f).card ≤ w f * (A ∩ T e).card) →
      Run T w (A \ T e) es → Run T w A (e :: es)

/-- the potential `Φ(A) = Σ_{f ∈ S'} w_f H(|A ∩ T_f|)` -/
noncomputable def Phi (T : E → Finset U) (w : E → ℝ) (S' : Finset E) (A : Finset U) : ℝ :=
  ∑ f ∈ S', w f * Hr (A ∩ T f).card

lemma Phi_nonneg (T : E → Finset U) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S' : Finset E) (A : Finset U) :
    0 ≤ Phi T w S' A :=
  Finset.sum_nonneg (fun f _ => mul_nonneg (hw f) (Hr_nonneg _))

/-- one greedy step pays at most the drop of the potential -/
lemma step_bound (T : E → Finset U) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S' : Finset E) (A : Finset U)
    (hcov : ∀ u ∈ A, ∃ f ∈ S', u ∈ T f) (e : E) (hpos : 0 < (A ∩ T e).card)
    (hmin : ∀ f, 0 < (A ∩ T f).card → w e * (A ∩ T f).card ≤ w f * (A ∩ T e).card) :
    w e ≤ Phi T w S' A - Phi T w S' (A \ T e) := by
  set n := (A ∩ T e).card with hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hpos
  -- per-term lower bound
  have hterm : ∀ f ∈ S', w e / n * ((A ∩ T e ∩ T f).card : ℝ) ≤
      w f * Hr (A ∩ T f).card - w f * Hr ((A \ T e) ∩ T f).card := by
    intro f _
    set a := (A ∩ T f).card with ha
    set d := (A ∩ T e ∩ T f).card with hd
    have hsplit : ((A \ T e) ∩ T f).card = a - d := by
      have h1 : (A ∩ T f) = ((A \ T e) ∩ T f) ∪ (A ∩ T e ∩ T f) := by
        ext u; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto
      have h2 : Disjoint ((A \ T e) ∩ T f) (A ∩ T e ∩ T f) := by
        rw [Finset.disjoint_left]; intro u hu hu'
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hu hu'; exact hu.1.2 hu'.1.2
      have := Finset.card_union_of_disjoint h2
      rw [← h1] at this; omega
    rw [hsplit]
    have hda : d ≤ a := Finset.card_le_card (by
      intro u; simp only [Finset.mem_inter]; tauto)
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · have : d = 0 := by omega
      rw [this, h0]; simp
    · have hHd := Hr_diff a d hapos hda
      have hmf := hmin f hapos
      have haR : (0 : ℝ) < a := by exact_mod_cast hapos
      have hdR : (0 : ℝ) ≤ d := by positivity
      -- w e / n ≤ w f / a
      have hr : w e / n ≤ w f / a := by
        rw [div_le_div_iff₀ hnR haR]; linarith
      calc w e / n * d ≤ w f / a * d := mul_le_mul_of_nonneg_right hr hdR
        _ = w f * (d / a) := by ring
        _ ≤ w f * (Hr a - Hr (a - d)) := mul_le_mul_of_nonneg_left hHd (hw f)
        _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  -- covering: n ≤ Σ_{f ∈ S'} |A ∩ T e ∩ T f|
  have hcount : (n : ℝ) ≤ ∑ f ∈ S', ((A ∩ T e ∩ T f).card : ℝ) := by
    have : (A ∩ T e) ⊆ S'.biUnion (fun f => A ∩ T e ∩ T f) := by
      intro u hu
      obtain ⟨f, hf, huf⟩ := hcov u (Finset.mem_inter.1 hu).1
      exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_inter.2 ⟨hu, huf⟩⟩
    have h1 := (Finset.card_le_card this).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hwe : 0 ≤ w e / n := div_nonneg (hw e) hnR.le
  calc w e = w e / n * n := by field_simp
    _ ≤ w e / n * ∑ f ∈ S', ((A ∩ T e ∩ T f).card : ℝ) := mul_le_mul_of_nonneg_left hcount hwe
    _ ≤ _ := hsum

/-- the greedy total is at most the initial potential -/
theorem run_bound (T : E → Finset U) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S' : Finset E) :
    ∀ (A : Finset U) (es : List E), Run T w A es → (∀ u ∈ A, ∃ f ∈ S', u ∈ T f) →
      (es.map w).sum ≤ Phi T w S' A := by
  intro A es h
  induction h with
  | stop A _ => intro _; simpa using Phi_nonneg T w hw S' A
  | pick A e es hpos hmin _ ih =>
    intro hcov
    have h1 := step_bound T w hw S' A hcov e hpos hmin
    have h2 := ih (fun u hu => hcov u (Finset.mem_sdiff.1 hu).1)
    simp only [List.map_cons, List.sum_cons]; linarith

/-- the greedy output covers everything coverable -/
theorem run_cover (T : E → Finset U) (w : E → ℝ) :
    ∀ (A : Finset U) (es : List E), Run T w A es → ∀ u ∈ A, (∃ f, u ∈ T f) → ∃ e ∈ es, u ∈ T e := by
  intro A es h
  induction h with
  | stop A hA =>
    intro u hu ⟨f, hf⟩
    have := hA f
    have : u ∈ A ∩ T f := Finset.mem_inter.2 ⟨hu, hf⟩
    simp_all
  | pick A e es _ _ _ ih =>
    intro u hu hf
    by_cases hue : u ∈ T e
    · exact ⟨e, List.mem_cons_self .., hue⟩
    · obtain ⟨e', he', h'⟩ := ih u (Finset.mem_sdiff.2 ⟨hu, hue⟩) hf
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

/-- a greedy run never picks the same element twice -/
theorem run_nodup (T : E → Finset U) (w : E → ℝ) :
    ∀ (A : Finset U) (es : List E), Run T w A es → es.Nodup ∧ ∀ e ∈ es, 0 < (A ∩ T e).card := by
  intro A es h
  induction h with
  | stop A _ => simp
  | pick A e es hpos _ _ ih =>
    refine ⟨List.nodup_cons.2 ⟨fun he => ?_, ih.1⟩, ?_⟩
    · have := ih.2 e he
      have : (A \ T e) ∩ T e = ∅ := by ext u; simp
      simp_all
    · intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hpos
      · have := ih.2 f hf
        exact lt_of_lt_of_le this (Finset.card_le_card (by
          intro u; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto))

end IC61

end

-- ===== Solutions/IC61V13.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

/-- number of set uncovered-pair flags -/
def cntF (s : Mem) : ℕ :=
  ((Finset.range I.X.length ×ˢ Finset.range I.X.length).filter
    (fun q => s.N (CVBv I + q.1 * I.X.length + q.2) ≠ 0)).card

lemma enc_cnt (A : Finset (ℕ × ℕ)) (hA : ∀ q ∈ A, q.1 < I.X.length ∧ q.2 < I.X.length) (s : Mem)
    (hE : Enc I A s) : cntF I s = A.card := by
  unfold cntF; congr 1; ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi, hj⟩, h⟩; rw [hE i hi j hj] at h; by_contra hn; rw [if_neg hn] at h; exact h rfl
  · intro h; have := hA _ h; refine ⟨this, ?_⟩; rw [hE _ this.1 _ this.2, if_pos h]; simp

lemma uf_enc (s : Mem) (h : ∀ i < I.X.length, ∀ j < I.X.length, s.N (CVBv I + i * I.X.length + j) = Uf I i j) :
    Enc I (Upairs I) s := by
  intro i hi j hj; rw [h i hi j hj]; unfold Uf Upairs
  simp [hi, hj]

lemma upairs_range : ∀ q ∈ Upairs I, q.1 < I.X.length ∧ q.2 < I.X.length := by
  intro q hq; unfold Upairs at hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
  exact hq.1

/-- the greedy-loop invariant -/
def GInv (s : Mem) : Prop := Lay I w s ∧ ∃ (A : Finset (ℕ × ℕ)) (cs : List (Fin I.m)),
  (∀ q ∈ A, q.1 < I.X.length ∧ q.2 < I.X.length) ∧ Enc I A s ∧
  (∀ e : Fin I.m, s.N (CBv I + e.1) = if e ∈ cs then 1 else 0) ∧
  (∀ es, Run (Tset I) w A es → Run (Tset I) w (Upairs I) (cs ++ es)) ∧
  (s.N 24 = 0 ∨ (s.N 24 = 1 ∧ ∀ f, A ∩ Tset I f = ∅))

def gmu (s : Mem) : ℕ := cntF I s + if s.N 24 = 0 then 1 else 0

lemma greedy_body (O : Oracle) (s : Mem) (hG : GInv I w s) (h24 : s.N 24 < s.N 3) :
    ∃ s' t, Exec O 2 3 (seqs [scan, iteN 25 3 (nc 24 1)
      (seqs [block [.nadd 17 8 26, .nstore 17 3], pairPass 26 (nst 16 2)])]) s s' t ∧ GInv I w s' ∧
      gmu I s' < gmu I s ∧
      t ≤ I.m * (I.X.length * (I.X.length * 15 + 8) + 20) + 4 + (I.X.length * (I.X.length * 15 + 8) + 5) + 6 := by
  obtain ⟨hL, A, cs, hA, hE, hC, hRun, hgo⟩ := hG
  have h24' : s.N 24 = 0 := by rw [hL.z1] at h24; omega
  have hcv : CVBv I ≥ 29 := by unfold CVBv CBv FBv XBv; omega
  have hmu : gmu I s = A.card + 1 := by unfold gmu; rw [enc_cnt I A hA s hE, if_pos h24']
  obtain ⟨s1, t1, e1, hL1, hE1, hB1, hfr1, ht1⟩ := scan_spec I w O A hA s hL hE
  have hcbr : ∀ e : Fin I.m, 29 ≤ CBv I + e.1 ∧ CBv I + e.1 < CVBv I := fun e => by
    have := e.2; unfold CVBv CBv FBv XBv; omega
  have hC1 : ∀ e : Fin I.m, s1.N (CBv I + e.1) = s.N (CBv I + e.1) := fun e =>
    hfr1 _ (Or.inr (by have := hcbr e; omega)) (by have := hcbr e; omega) (by have := hcbr e; omega)
  have h241 : s1.N 24 = 0 := by rw [hfr1 24 (by omega) (by omega) (by omega), h24']
  rcases hB1 with ⟨h25, hall⟩ | ⟨h25, b, h26, _, hbpos, _, _, hbB⟩
  · have h25' : s1.N 25 < s1.N 3 := by rw [h25, hL1.z1]; omega
    have e2 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 24 1) s1 trivial
    set s2 := eff O (.nconst 24 1) s1 with hs2
    have hN2 : ∀ x, x ≠ 24 → s2.N x = s1.N x := fun x hx => by simp [hs2, eff, Function.update_apply, hx]
    have hE2 : Enc I A s2 := fun i hi j hj => by
      have := ij_lt hi hj; rw [hN2 _ (by omega), hE1 i hi j hj]
    refine ⟨s2, _, exec_seqs2 e1 (Exec.iteN_t _ _ _ _ _ _ _ h25' e2),
      ⟨lay_keep I w hL1 (fun x hx => hN2 x (np I x 24 (by norm_num) (by norm_num) hx))
        (fun y _ => by simp [hs2, eff]), A, cs, hA, hE2,
        fun e => by rw [hN2 _ (by have := hcbr e; omega), hC1, hC e], hRun,
        Or.inr ⟨by simp [hs2, eff], fun f => Finset.card_eq_zero.1 (hall f f.2)⟩⟩, ?_, ?_⟩
    · rw [hmu]; unfold gmu; rw [enc_cnt I A hA s2 hE2, if_neg (by simp [hs2, eff])]; omega
    · simp; omega
  · have h25' : ¬ s1.N 25 < s1.N 3 := by rw [h25, hL1.z1]; omega
    have e2 := exec_block O 2 3 [.nadd 17 8 26, .nstore 17 3] (by simp [Plain]) s1
    set s2 := runB O [.nadd 17 8 26, .nstore 17 3] s1 with hs2
    have hb := hcbr b
    have hN2 : ∀ x, x ≠ 17 → x ≠ CBv I + b.1 → s2.N x = s1.N x := by
      intro x a d; simp [hs2, runB, eff, Function.update_apply, a, hL1.cb, h26]
      intro h; exact absurd h d
    have h2b : s2.N (CBv I + b.1) = 1 := by
      have q : CBv I + b.1 ≠ 17 := by omega
      have q3 : (3 : ℕ) ≠ 17 := by omega
      simp [hs2, runB, eff, Function.update_apply, hL1.cb, h26, q3]; exact hL1.z1
    have hL2 : Lay I w s2 := lay_keep I w hL1 (fun x hx => hN2 x (np I x 17 (by norm_num) (by norm_num) hx)
      (fun h => notprot_cb I x (by omega) hx)) (fun y _ => by simp [hs2, runB, eff])
    have hE2 : Enc I A s2 := fun i hi j hj => by
      have := ij_lt hi hj; rw [hN2 _ (by omega) (by omega), hE1 i hi j hj]
    obtain ⟨s3, t3, e3, hL3, hE3, hfr3, _, hfr3', ht3⟩ := clear_spec I w O A b.1 b.2 s2 hL2 hE2
      (by rw [hN2 26 (by omega) (by omega), h26])
    have hz3 : s3.N 2 < s3.N 3 := by rw [hL3.z0, hL3.z1]; omega
    have hA3 : ∀ q ∈ A \ Tset I b, q.1 < I.X.length ∧ q.2 < I.X.length :=
      fun q hq => hA q (Finset.mem_sdiff.1 hq).1
    have h243 : s3.N 24 = 0 := by
      rw [hfr3' 24 (by omega) (by unfold OutW; omega), hN2 24 (by omega) (by omega), h241]
    have hcard : (A \ Tset I b).card < A.card := by
      have := Finset.card_sdiff_add_card_inter A (Tset I b); omega
    refine ⟨s3, _, exec_seqs2 e1 (Exec.iteN_f _ _ _ _ _ _ _ h25' (exec_seqs2 e2 e3) hz3),
      ⟨hL3, A \ Tset I b, cs ++ [b], hA3, hE3, fun e => ?_, fun es h => ?_, Or.inl h243⟩, ?_, ?_⟩
    · rw [hfr3 _ (by have := hcbr e; omega) (Or.inl (hcbr e).2)]
      by_cases heb : e = b
      · subst heb; rw [h2b, if_pos (by simp)]
      · have : CBv I + e.1 ≠ CBv I + b.1 := fun h => heb (Fin.ext (by omega))
        rw [hN2 _ (by have := hcbr e; omega) this, hC1, hC e]
        simp [heb]
    · have := hRun (b :: es) (Run.pick A b es hbpos (fun f hf => hbB f f.2 hf) h)
      simpa using this
    · rw [hmu]; unfold gmu; rw [enc_cnt I _ hA3 s3 hE3, if_pos h243]; omega
    · simp; omega

end IC61P

end

-- ===== Solutions/IC61V14.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

variable (I : ExplicitInst) (w : Fin I.m → ℝ)

abbrev GB : ℕ := I.m * (I.X.length * (I.X.length * 15 + 8) + 20) + 4 +
  (I.X.length * (I.X.length * 15 + 8) + 5) + 6

lemma cntF_le (s : Mem) : cntF I s ≤ I.X.length * I.X.length := by
  unfold cntF
  calc _ ≤ (Finset.range I.X.length ×ˢ Finset.range I.X.length).card := Finset.card_filter_le _ _
    _ = _ := by simp

theorem greedy_spec (O : Oracle) (s : Mem) (hL : Lay I w s)
    (hU : ∀ i < I.X.length, ∀ j < I.X.length, s.N (CVBv I + i * I.X.length + j) = Uf I i j)
    (hC : ∀ e < I.m, s.N (CBv I + e) = 0) :
    ∃ s' t, Exec O 2 3 greedy s s' t ∧ Lay I w s' ∧
      (∃ cs : List (Fin I.m), Run (Tset I) w (Upairs I) cs ∧
        ∀ e : Fin I.m, s'.N (CBv I + e.1) = if e ∈ cs then 1 else 0) ∧
      t ≤ (I.X.length * I.X.length + 1) * (GB I + 2) + 3 := by
  have hcv : CVBv I ≥ 29 := by unfold CVBv CBv FBv XBv; omega
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 24 0) s trivial
  set s0 := eff O (.nconst 24 0) s with hs0
  have hN0 : ∀ x, x ≠ 24 → s0.N x = s.N x := fun x hx => by simp [hs0, eff, Function.update_apply, hx]
  have hL0 : Lay I w s0 := lay_keep I w hL (fun x hx => hN0 x (np I x 24 (by norm_num) (by norm_num) hx))
    (fun y _ => by simp [hs0, eff])
  have hG0 : GInv I w s0 := ⟨hL0, Upairs I, [], upairs_range I,
    uf_enc I s0 (fun i hi j hj => by have := ij_lt hi hj; rw [hN0 _ (by omega), hU i hi j hj]),
    fun e => by have := e.2; rw [hN0 _ (by unfold CBv FBv XBv; omega), hC e.1 e.2]; simp,
    fun es h => by simpa using h, Or.inl (by simp [hs0, eff])⟩
  obtain ⟨s', t, e, ⟨hL', A, cs, hA, hE, hC', hRun, hgo⟩, hn, ht⟩ :=
    while_rule O 2 3 24 3 _ (GB I) (GInv I w) (gmu I)
      (fun s h => by rw [h.1.z0, h.1.z1]; omega) (fun s h h24 => greedy_body I w O s h h24) s0 hG0
  have hstop : ∀ f, A ∩ Tset I f = ∅ := by
    rcases hgo with h | h
    · rw [h, hL'.z1] at hn; omega
    · exact h.2
  refine ⟨s', _, exec_seqs2 e0 e, hL', ⟨cs, by simpa using hRun [] (Run.stop A hstop), hC'⟩, ?_⟩
  have hmu : gmu I s0 ≤ I.X.length * I.X.length + 1 := by
    unfold gmu; have := cntF_le I s0; split_ifs <;> omega
  have := Nat.mul_le_mul_right (GB I + 2) hmu
  simp; omega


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

lemma epiLoop_spec (O : Oracle) (s : Mem) (hL : Lay I w s) (h13 : s.N 13 = 29) :
    ∃ s' t, Exec O 2 3 (whileN 13 4 (block [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]))
      s s' t ∧ (∀ e, 29 ≤ e → e < I.m → s'.N e = s.N (CBv I + e)) ∧
      (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ I.m ≤ x) → s'.N x = s.N x) ∧ t ≤ I.m * 6 + 2 := by
  have hz : s.N 2 < s.N 3 := by rw [hL.z0, hL.z1]; omega
  have h8 : s.N 8 = CBv I := hL.cb
  have hCB : CBv I ≥ 29 + I.m := by unfold CBv FBv XBv; omega
  by_cases hm : I.m ≤ 29
  · exact ⟨s, 2, Exec.wh_x _ _ _ _ (by rw [h13, hL.hm]; omega) hz, fun e a b => by omega,
      fun _ _ _ _ _ => rfl, by omega⟩
  let Inv : ℕ → Mem → Prop := fun k s' => s'.N 13 = 29 + k ∧
    (∀ e, 29 ≤ e → e < 29 + k → s'.N e = s.N (CBv I + e)) ∧
    (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ 29 + k ≤ x) → s'.N x = s.N x)
  have hI0 : Inv 0 s := ⟨h13, fun e a b => by omega, fun _ _ _ _ _ => rfl⟩
  obtain ⟨s', t, ex, ⟨_, hv, hfr⟩, ht⟩ := for_rule O 2 3 13 4 _ 29 (I.m - 29) 4 Inv
    (fun k s' h => by
      rw [h.2.2 2 (by omega) (by omega) (by omega) (Or.inl (by omega)),
        h.2.2 3 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact hz)
    (fun k s' h => h.1)
    (fun k s' h => by rw [h.2.2 4 (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.hm]; omega)
    (fun k s' hk ⟨a, b, c⟩ => by
      have ex := exec_block O 2 3 [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]
        (by simp [Plain]) s'
      have g8 : s'.N 8 = CBv I := by rw [c 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), h8]
      have g3 : s'.N 3 = 1 := by rw [c 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.z1]
      have gv : s'.N (CBv I + (29 + k)) = s.N (CBv I + (29 + k)) :=
        c _ (by omega) (by omega) (by omega) (Or.inr (by omega))
      have q1 : 29 + k ≠ 13 := by omega
      have q2 : 29 + k ≠ 17 := by omega
      have q3 : 29 + k ≠ 20 := by omega
      have q4 : (3 : ℕ) ≠ 29 + k := by omega
      have q5 : CBv I + (29 + k) ≠ 17 := by omega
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
  have : (I.m - 29 - 0) * (4 + 2) + 2 ≤ I.m * 6 + 2 := by omega
  omega


theorem epi_spec (O : Oracle) (s : Mem) (hL : Lay I w s) :
    ∃ s' t, Exec O 2 3 epi s s' t ∧ (∀ e < I.m, s'.N e = s.N (CBv I + e)) ∧ t ≤ I.m * 6 + 92 := by
  have hCB : CBv I ≥ 29 + I.m := by unfold CBv FBv XBv; omega
  set C := CBv I with hC
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 13 29) s trivial
  set s0 := eff O (.nconst 13 29) s with hs0
  have hN0 : ∀ x, x ≠ 13 → s0.N x = s.N x := fun x hx => by simp [hs0, eff, Function.update_apply, hx]
  have hL0 : Lay I w s0 := lay_keep I w hL (fun x hx => hN0 x (np I x 13 (by norm_num) (by norm_num) hx))
    (fun y _ => by simp [hs0, eff])
  obtain ⟨s1, t1, e1, hv1, hfr1, ht1⟩ := epiLoop_spec I w O s0 hL0 (by simp [hs0, eff])
  have g : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ I.m ≤ x) → s1.N x = s.N x := fun x a b c d => by
    rw [hfr1 x a b c d, hN0 x a]
  have g8 : s1.N 8 = C := by rw [g 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.cb]
  have g3 : s1.N 3 = 1 := by rw [g 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.z1]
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

end IC61P

end

-- ===== Solutions/IC61T.lean =====
section

set_option autoImplicit false

namespace IC61P

lemma time_poly (L m : ℕ) :
    6 * (L * m) + 8 * L + 6 * m + 310 + (L * (L * (m * 11 + 10) + 11) + 4) +
      (L * (L * 12 + 8) + m * 5 + 8) +
      ((L * L + 1) * (m * (L * (L * 15 + 8) + 20) + 4 + (L * (L * 15 + 8) + 5) + 6 + 2) + 3) +
      (m * 6 + 92) ≤ ((L + 1) * (m + 1)) ^ 1000 + 1000 := by
  set X := (L + 1) * (m + 1) with hX
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hL : L ≤ X := by rw [hX]; nlinarith
  have hm : m ≤ X := by rw [hX]; nlinarith
  have step1 : 6 * (L * m) + 8 * L + 6 * m + 310 + (L * (L * (m * 11 + 10) + 11) + 4) +
      (L * (L * 12 + 8) + m * 5 + 8) +
      ((L * L + 1) * (m * (L * (L * 15 + 8) + 20) + 4 + (L * (L * 15 + 8) + 5) + 6 + 2) + 3) +
      (m * 6 + 92) ≤ 6 * (X * X) + 8 * X + 6 * X + 310 + (X * (X * (X * 11 + 10) + 11) + 4) +
      (X * (X * 12 + 8) + X * 5 + 8) +
      ((X * X + 1) * (X * (X * (X * 15 + 8) + 20) + 4 + (X * (X * 15 + 8) + 5) + 6 + 2) + 3) +
      (X * 6 + 92) := by gcongr
  have p2 : X ≤ X ^ 2 := by nlinarith
  have p3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have p4 : X ^ 3 ≤ X ^ 4 := by nlinarith
  have p5 : X ^ 4 ≤ X ^ 5 := by nlinarith
  have step2 : 6 * (X * X) + 8 * X + 6 * X + 310 + (X * (X * (X * 11 + 10) + 11) + 4) +
      (X * (X * 12 + 8) + X * 5 + 8) +
      ((X * X + 1) * (X * (X * (X * 15 + 8) + 20) + 4 + (X * (X * 15 + 8) + 5) + 6 + 2) + 3) +
      (X * 6 + 92) ≤ 700 * X ^ 5 := by
    ring_nf; nlinarith
  have step3 : 700 * X ^ 5 ≤ X ^ 1000 + 1000 := by
    rcases Nat.eq_or_lt_of_le hX1 with h | h
    · rw [← h]; norm_num
    · have h2 : 2 ≤ X := h
      have a1 : 2 ^ 10 ≤ X ^ 10 := Nat.pow_le_pow_left h2 10
      have a2 : X ^ 15 ≤ X ^ 1000 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have b : 700 ≤ X ^ 10 := by norm_num at a1; omega
      have c : 700 * X ^ 5 ≤ X ^ 10 * X ^ 5 := Nat.mul_le_mul_right _ b
      rw [← pow_add] at c
      norm_num at c
      omega
  omega

end IC61P

end

-- ===== Solutions/IC61H.lean =====
section

set_option autoImplicit false

namespace IC61

/-- `H_{n choose 2} ≤ 2 log n` for `n ≥ 2`. -/
theorem harm_choose (n : ℕ) (hn : 2 ≤ n) : ((harmonic (n.choose 2) : ℚ) : ℝ) ≤ 2 * Real.log n := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
  · have h : (harmonic (Nat.choose 2 2) : ℝ) = 1 := by norm_num [harmonic]
    rw [h]
    have := Real.log_two_gt_d9
    push_cast; linarith
  · have h : (harmonic (Nat.choose 3 2) : ℝ) = 11 / 6 := by
      norm_num [harmonic, Finset.sum_range_succ, Nat.choose]
    rw [h]
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; push_cast; linarith
    push_cast; linarith
  · set N := n.choose 2 with hN
    have hN2 : (N : ℝ) = n * (n - 1) / 2 := by
      rw [hN, Nat.cast_choose_two]
    have hN6 : 6 ≤ N := by
      rw [hN]
      calc 6 = Nat.choose 4 2 := by decide
        _ ≤ n.choose 2 := Nat.choose_le_choose 2 h4
    have hseq : Real.eulerMascheroniSeq' N < 2 / 3 :=
      lt_of_le_of_lt (Real.strictAnti_eulerMascheroniSeq'.antitone hN6)
        Real.eulerMascheroniSeq'_six_lt_two_thirds
    have hN0 : N ≠ 0 := by omega
    simp only [Real.eulerMascheroniSeq', hN0, if_false] at hseq
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast h4
    have hlogN : Real.log N ≤ 2 * Real.log n - Real.log 2 := by
      rw [hN2]
      have h1 : (n : ℝ) * (n - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
      calc Real.log ((n : ℝ) * (n - 1) / 2) ≤ Real.log ((n : ℝ) ^ 2 / 2) :=
            Real.log_le_log (by nlinarith) h1
        _ = 2 * Real.log n - Real.log 2 := by
            rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
    have := Real.log_two_gt_d9
    linarith

end IC61

end

-- ===== Solutions/IC61Main.lean =====
section

set_option autoImplicit false

namespace IC61P
open IdentifyControl ICRAM Code IC61

lemma exec_seqs_append {O : Oracle} {a b : ℕ} : ∀ (l1 l2 : List Code) {s s1 s2 : Mem} {t1 t2 : ℕ},
    Exec O a b (seqs l1) s s1 t1 → Exec O a b (seqs l2) s1 s2 t2 →
    Exec O a b (seqs (l1 ++ l2)) s s2 (t1 + t2) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 s s1 s2 t1 t2 h1 h2
    simp only [seqs] at h1
    cases h1; simpa using h2
  | cons c l ih =>
    intro l2 s s1 s2 t1 t2 h1 h2
    simp only [seqs] at h1
    cases h1 with
    | seq _ _ _ s' _ ta tb hc hl =>
      have := Exec.seq c (seqs (l ++ l2)) s s' s2 ta (tb + t2) hc (ih l2 hl h2)
      rw [← Nat.add_assoc] at this
      simpa [seqs] using this

theorem main61 : ∃ (P : Program) (c : ℕ), ∀ (I : ExplicitInst) (w : Fin I.m → ℝ), (∀ e, 0 ≤ w e) →
      HaltsWithin P noOracle (explicitInput I w).1 (explicitInput I w).2
          (((I.X.length + 1) * (I.m + 1)) ^ c + c) ∧
      IsIdentifying I.toSet (outputSet P noOracle (explicitInput I w).1 (explicitInput I w).2
          (((I.X.length + 1) * (I.m + 1)) ^ c + c) I.m) ∧
      ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
        ∑ e ∈ outputSet P noOracle (explicitInput I w).1 (explicitInput I w).2
            (((I.X.length + 1) * (I.m + 1)) ^ c + c) I.m, w e ≤
          2 * Real.log I.card * ∑ e ∈ S', w e := by
  refine ⟨P, 1000, fun I w hw => ?_⟩
  set O := noOracle
  obtain ⟨s1, t1, e1, hL1, ht1⟩ := prologue_spec I w O
  obtain ⟨s2, t2, e2, hL2, hF2, _, _, ht2⟩ := firstP_spec I w O s1 hL1
  obtain ⟨s3, t3, e3, hL3, hU3, hC3, _, ht3⟩ := uncP_spec I w O s2 hL2 hF2
  obtain ⟨s4, t4, e4, hL4, ⟨cs, hrun, hC4⟩, ht4⟩ := greedy_spec I w O s3 hL3 hU3 hC3
  obtain ⟨s5, t5, e5, hout, ht5⟩ := epi_spec I w O s4 hL4
  have ex : Exec O 2 3 prog (mem0 I w) s5 (t1 + (t2 + (t3 + (t4 + (t5 + 0))))) :=
    exec_seqs_append [pro1, pro2, pro3, pro4, pro5] [firstP, uncP, greedy, epi] e1
      (exec_seqs4 e2 e3 e4 e5)
  have hT : t1 + (t2 + (t3 + (t4 + (t5 + 0)))) ≤ ((I.X.length + 1) * (I.m + 1)) ^ 1000 + 1000 := by
    have := time_poly I.X.length I.m
    simp only [GB] at ht4
    omega
  obtain ⟨hH, hN⟩ := run_program O 2 3 prog (explicitInput I w).1 (explicitInput I w).2 s5 _ _ ex hT
  have hout' : outputSet P O (explicitInput I w).1 (explicitInput I w).2
      (((I.X.length + 1) * (I.m + 1)) ^ 1000 + 1000) I.m = cs.toFinset := by
    ext e
    simp only [outputSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    unfold P; rw [hN, hout e.1 e.2, hC4 e]
    split_ifs with h <;> simp [h]
  refine ⟨hH, ?_, ?_⟩
  · rw [hout', ident_iff]
    intro p hp
    obtain ⟨e, he, hpe⟩ := run_cover (Tset I) w (Upairs I) cs hrun p hp (upair_cov I p hp)
    exact ⟨e, List.mem_toFinset.2 he, hpe⟩
  · intro S' hS'
    rw [hout', List.sum_toFinset _ (run_nodup (Tset I) w _ _ hrun).1]
    have hcov := (ident_iff I S').1 hS'
    have hb := run_bound (Tset I) w hw S' (Upairs I) cs hrun hcov
    have hPhi : Phi (Tset I) w S' (Upairs I) ≤ Hr (I.card.choose 2) * ∑ e ∈ S', w e := by
      unfold Phi; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro f _
      rw [mul_comm (Hr _)]
      apply mul_le_mul_of_nonneg_left _ (hw f)
      apply Hr_mono
      rw [← card_Upairs I]; exact Finset.card_le_card Finset.inter_subset_left
    have hsum : 0 ≤ ∑ e ∈ S', w e := Finset.sum_nonneg (fun e _ => hw e)
    rcases Nat.lt_or_ge I.card 2 with hc | hc
    · have h0 : I.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt hc
      have hlog : Real.log I.card = 0 := by
        rcases (show I.card = 0 ∨ I.card = 1 by omega) with h | h <;> rw [h] <;> simp
      rw [h0] at hPhi
      simp only [Hr, harmonic_zero, Rat.cast_zero, zero_mul] at hPhi
      rw [hlog]; simp only [mul_zero, zero_mul]; linarith
    · have hH2 := harm_choose I.card hc
      have : Hr (I.card.choose 2) * ∑ e ∈ S', w e ≤ 2 * Real.log I.card * ∑ e ∈ S', w e :=
        mul_le_mul_of_nonneg_right hH2 hsum
      linarith

end IC61P

end

open IdentifyControl

theorem solution :
    ∃ (P : Program) (c : ℕ), ∀ (I : ExplicitInst) (w : Fin I.m → ℝ), (∀ e, 0 ≤ w e) →
      HaltsWithin P noOracle (explicitInput I w).1 (explicitInput I w).2
          (((I.X.length + 1) * (I.m + 1)) ^ c + c) ∧
      IsIdentifying I.toSet (outputSet P noOracle (explicitInput I w).1 (explicitInput I w).2
          (((I.X.length + 1) * (I.m + 1)) ^ c + c) I.m) ∧
      ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
        ∑ e ∈ outputSet P noOracle (explicitInput I w).1 (explicitInput I w).2
            (((I.X.length + 1) * (I.m + 1)) ^ c + c) I.m, w e ≤
          2 * Real.log I.card * ∑ e ∈ S', w e :=
  IC61P.main61
