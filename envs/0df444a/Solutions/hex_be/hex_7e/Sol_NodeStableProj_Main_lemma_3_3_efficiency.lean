-- Prove2me | solution 1 for NodeStableProj.Main.lemma_3_3_efficiency
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:20:35.446414+00:00
-- url     : https://prove2.me/submissions/cf92defb-bc7c-4ca7-aad9-db005e267ba3

import Mathlib
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent
import Definitions.hex_a7.hex_25.Def_NodeStableProj_Main_FastForward
import Definitions.hex_7a.hex_e6.Def_NodeStableProj_Main_Machine
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Theorems.hex_af.hex_e8.Thm_NodeStableProj_Main_lemma_B_1

section
/-! The program, and the abstract (tape-driven) algorithm that it computes. -/

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main

/-! ### The abstract algorithm -/

structure AS where
  e : ℕ → ℝ
  c : ℕ → ℕ
  f : ℕ → Bool
  s : ℕ → ℕ
  H : List (ℕ × ℕ)
  a : Bool
  bad : Bool

def AS.init : AS := ⟨fun _ => 0, fun _ => 0, fun _ => false, fun _ => 0, [], false, false⟩

noncomputable def p0val (τ ε η : ℝ) (c : ℕ) : ℝ :=
  if 0 ≤ τ + η - c then Real.exp (-((τ + η - c) * (ε / 4))) / 2
  else 1 - Real.exp ((τ + η - c) * (ε / 4)) / 2

noncomputable def qval (p : ℝ) (L : ℕ) : ℝ := 1 - Real.exp ((L : ℝ) * Real.log (1 - p))

def br (D Dh u a : ℕ) (b : Bool) (σ : AS) : AS :=
  if σ.f u then σ else
    { σ with
      c := Function.update σ.c u (σ.c u + a)
      f := Function.update σ.f u b
      bad := σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a)) }

noncomputable def gstep (D Dh : ℕ) (τ ε : ℝ) (u a L s' : ℕ) (x : ℝ) (σ : AS) : AS :=
  br D Dh u a (decide (x ≤ qval (p0val τ ε (σ.e u) (σ.c u + a)) L))
    { σ with s := Function.update σ.s u s' }

def pre (u v : ℕ) (σ : AS) : AS :=
  { σ with a := !σ.f u && !σ.f v
           H := if (!σ.f u && !σ.f v) then σ.H ++ [(u, v)] else σ.H }

def aval (σ : AS) : ℕ := if σ.a then 1 else 0

inductive AOp
  | eta (u : ℕ)
  | skip (u r : ℕ)
  | procA (u v : ℕ)
  | procB (v : ℕ)

def AOp.vtx : AOp → ℕ
  | .eta u => u
  | .skip u _ => u
  | .procA u _ => u
  | .procB v => v

def setEta (u : ℕ) (η : ℝ) (σ : AS) : AS :=
  { σ with e := Function.update σ.e u η, s := Function.update σ.s u 1 }

noncomputable def tstep (D Dh : ℕ) (τ ε : ℝ) : AOp → ℝ → AS → AS
  | .eta u, x, σ => setEta u (lapInv (2 / ε) x) σ
  | .skip u r, x, σ => gstep D Dh τ ε u 0 (r - σ.s u) r x σ
  | .procA u v, x, σ => gstep D Dh τ ε u (aval (pre u v σ)) 1 (σ.s u + 1) x (pre u v σ)
  | .procB v, x, σ => gstep D Dh τ ε v (aval σ) 1 (σ.s v + 1) x σ

noncomputable def trun (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) :
    List AOp → ℕ → AS → AS
  | [], _, σ => σ
  | o :: os, i, σ => trun D Dh τ ε t os (i + 1) (tstep D Dh τ ε o (t i) σ)

def edgeOps (p : ℕ × ℕ) : List AOp :=
  [.skip p.1 (p.2 - 1), .skip p.2 p.1, .procA p.1 p.2, .procB p.2]

def aops (n : ℕ) (l : List (ℕ × ℕ)) : List AOp :=
  (List.range' 1 n).map AOp.eta ++ (l.flatMap edgeOps ++
    (List.range' 1 n).map fun u => AOp.skip u n)

/-! ### The greedy fallback -/

def gstepG (Dh : ℕ) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (p : ℕ × ℕ) : (ℕ → ℕ) × List (ℕ × ℕ) :=
  if g.1 p.1 < Dh ∧ g.1 p.2 < Dh then
    (Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1), g.2 ++ [p])
  else g

def greedy (Dh : ℕ) (l : List (ℕ × ℕ)) : (ℕ → ℕ) × List (ℕ × ℕ) :=
  l.foldl (gstepG Dh) (fun _ => 0, [])

def toE (l : List (ℕ × ℕ)) : Finset (Sym2 ℕ) := (l.map fun p => s(p.1, p.2)).toFinset

def outE (Dh : ℕ) (l : List (ℕ × ℕ)) (σ : AS) : Finset (Sym2 ℕ) :=
  if σ.bad then toE (greedy Dh l).2 else toE σ.H

/-! ### The program

Pointers: 0 zero, 1 output base, 2 D, 3 D̂, 4 n, 5 m, 6/7/9/8 the constants 1/2/3/4,
10 vertex, 11 increment, 12 length, 13 new `s`, 14 bad, 15 add, 16-21 temporaries, 22 vertex loop,
23 edge pointer, 24 `u`, 25 `v`, 26 next output cell, 27 output count, 28 temporary, 29 `n+1`.
Reals: 0 zero, 1 ε, 2 one, 3 half, 4 τ, 5 ε/4, 6 2/ε, 7 draw.
Integer cells of vertex `u`: count `-4u`, flag `1-4u`, `s` `2-4u`, greedy degree `3-4u`;
real cell `u` holds `η_u`. -/

abbrev c_ (x : SmaleNinth.RAMInstr) : Instr := Instr.core x

noncomputable def gblock (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 16 0 21, .padd 17 16 6, .padd 18 16 7, .istore 18 13,
    .draw 7, .iload 19 16, .padd 19 19 11, .toReal 8 19, c_ (.load 9 10),
    c_ (.add 10 4 9), c_ (.sub 10 10 8), c_ (.mul 11 10 5), c_ (.sub 12 0 10),
    c_ (.jle 12 (pc + 19)),
    .exp 11 11, c_ (.mul 11 11 3), c_ (.sub 13 2 11), c_ (.pjle 0 0 (pc + 22)),
    c_ (.sub 11 0 11), .exp 11 11, c_ (.mul 13 11 3),
    c_ (.sub 11 2 13), .log 11 11, .toReal 14 12, c_ (.mul 11 14 11), .exp 11 11,
    c_ (.sub 15 2 11), .iload 20 17, c_ (.pjle 6 20 (pc + 39)),
    .istore 16 19, c_ (.sub 16 7 15), c_ (.jle 16 (pc + 36)),
    .istore 17 0, c_ (.pjle 3 19 (pc + 38)), c_ (.pjle 0 0 (pc + 39)),
    .istore 17 6, c_ (.pjle 2 19 (pc + 39)),
    c_ (.pset 14 1) ]

noncomputable def skipB (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 18 0 21, .padd 18 18 7, .iload 28 18, c_ (.pset 12 0),
    c_ (.pset 11 0), c_ (.pjle 13 28 (pc + 8)), .psub 12 13 28 ] ++ gblock (pc + 8)

noncomputable def procBk (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 18 0 21, .padd 18 18 7, .iload 13 18, c_ (.pinc 13),
    c_ (.pset 12 1), c_ (.pcopy 11 15) ] ++ gblock (pc + 7)

noncomputable def etaB (pc : ℕ) : List Instr :=
  [ .draw 7, c_ (.sub 16 3 7), c_ (.jle 16 (pc + 7)),
    c_ (.add 17 7 7), .log 17 17, c_ (.mul 11 6 17), c_ (.pjle 0 0 (pc + 12)),
    c_ (.sub 17 2 7), c_ (.add 17 17 17), .log 17 17, c_ (.mul 11 6 17), c_ (.sub 11 0 11),
    c_ (.store 22 11), .pmul 21 8 22, .psub 18 0 21, .padd 18 18 7, .istore 18 6 ]

noncomputable def etaLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 29 22 (pc + 20))] ++ (etaB (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)])

def addBk (pc : ℕ) : List Instr :=
  [ .pmul 21 8 24, .psub 16 0 21, .padd 17 16 6, .iload 20 17,
    .pmul 21 8 25, .psub 16 0 21, .padd 17 16 6, .iload 19 17,
    c_ (.pset 15 0), c_ (.pjle 6 20 (pc + 18)), c_ (.pjle 6 19 (pc + 18)),
    c_ (.pset 15 1), .istore 26 24, .padd 28 26 6, .istore 28 25, .padd 26 26 7,
    c_ (.pinc 27), .istore 1 27 ]

noncomputable def edgeBody (pc : ℕ) : List Instr :=
  [ .iload 24 23, .padd 28 23 6, .iload 25 28, c_ (.pcopy 10 24), .psub 13 25 6 ] ++
  (skipB (pc + 5) ++ ([ c_ (.pcopy 10 25), c_ (.pcopy 13 24) ] ++
  (skipB (pc + 54) ++ (addBk (pc + 101) ++ ([ c_ (.pcopy 10 24) ] ++
  (procBk (pc + 120) ++ ([ c_ (.pcopy 10 25) ] ++ procBk (pc + 167))))))))

noncomputable def edgeLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 1 23 (pc + 216))] ++ (edgeBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)])

noncomputable def finBody (pc : ℕ) : List Instr :=
  [ c_ (.pcopy 10 22), c_ (.pcopy 13 4) ] ++ skipB (pc + 2)

noncomputable def finLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 29 22 (pc + 52))] ++ (finBody (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)])

def greedyBody (pc : ℕ) : List Instr :=
  [ .iload 24 23, .padd 28 23 6, .iload 25 28,
    .pmul 21 8 24, .psub 16 9 21, .iload 20 16,
    .pmul 21 8 25, .psub 17 9 21, .iload 19 17,
    c_ (.pjle 3 20 (pc + 21)), c_ (.pjle 3 19 (pc + 21)),
    .istore 26 24, .padd 28 26 6, .istore 28 25, .padd 26 26 7, c_ (.pinc 27), .istore 1 27,
    c_ (.pinc 20), .istore 16 20, c_ (.pinc 19), .istore 17 19 ]

def greedyLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 1 23 (pc + 24))] ++ (greedyBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)])

noncomputable def prologue : List Instr :=
  [ c_ (.pset 6 1), c_ (.pset 7 2), c_ (.pset 9 3), c_ (.pset 8 4),
    .iload 2 0, .iload 3 6, .iload 4 7, .iload 5 9,
    c_ (.load 1 0), c_ (.const 2 1), c_ (.const 3 (1 / 2)),
    .padd 28 2 3, .toReal 4 28, c_ (.mul 4 4 3), c_ (.const 17 4), c_ (.div 5 1 17),
    c_ (.const 17 2), c_ (.div 6 17 1),
    .padd 1 8 4, .padd 1 1 5, .padd 1 1 5, .padd 26 1 6, .padd 29 4 6, c_ (.pset 22 1) ]

end NodeStableProj.Dev.Prog
end

section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

abbrev mk (pc : ℕ) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) (cur : ℕ) : State :=
  ⟨⟨pc, R, Pt, M⟩, I, cur, false⟩

def To (P : Program) (t : ℕ → unitInterval) (k : ℕ) (s : State) (Q : State → Prop) : Prop :=
  ∃ n ≤ k, Q ((step P t)^[n] s)

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma To.mono {k' : ℕ} (h : To P t k s Q) (hk : k ≤ k') : To P t k' s Q := by
  obtain ⟨n, hn, hq⟩ := h; exact ⟨n, hn.trans hk, hq⟩

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

def At (P : Program) (pc : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), P[pc + i]? = some code[i]

lemma At.left {a b : List Instr} (h : At P pc (a ++ b)) : At P pc a := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

lemma i_iload (h : P[pc]? = some (.iload d a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (I (Pt a))) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_istore (h : P[pc]? = some (.istore a b))
    (H : To P t k (mk (pc + 1) R Pt M (Function.update I (Pt a) (Pt b)) cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_padd (h : P[pc]? = some (.padd d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a + Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_psub (h : P[pc]? = some (.psub d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a - Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_pmul (h : P[pc]? = some (.pmul d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a * Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_toReal (h : P[pc]? = some (.toReal d q))
    (H : To P t k (mk (pc + 1) (Function.update R d (Pt q : ℝ)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_exp (h : P[pc]? = some (.exp d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.exp (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_log (h : P[pc]? = some (.log d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.log (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_draw (h : P[pc]? = some (.draw d))
    (H : To P t k (mk (pc + 1) (Function.update R d (t cur)) Pt M I (cur + 1)) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_const {v : ℝ} (h : P[pc]? = some (.core (.const d v)))
    (H : To P t k (mk (pc + 1) (Function.update R d v) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_add (h : P[pc]? = some (.core (.add d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a + R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_sub (h : P[pc]? = some (.core (.sub d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a - R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_mul (h : P[pc]? = some (.core (.mul d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a * R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_div (h : P[pc]? = some (.core (.div d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a / R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_load (h : P[pc]? = some (.core (.load d q)))
    (H : To P t k (mk (pc + 1) (Function.update R d (M (Pt q))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_store (h : P[pc]? = some (.core (.store q i)))
    (H : To P t k (mk (pc + 1) R Pt (Function.update M (Pt q) (R i)) I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pcopy (h : P[pc]? = some (.core (.pcopy q i)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt i)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pinc (h : P[pc]? = some (.core (.pinc q)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt q + 1)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_jle_t (h : P[pc]? = some (.core (.jle i tg))) (hc : R i ≤ 0)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_jle_f (h : P[pc]? = some (.core (.jle i tg))) (hc : ¬ R i ≤ 0)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_t (h : P[pc]? = some (.core (.pjle q i tg))) (hc : Pt q ≤ Pt i)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_f (h : P[pc]? = some (.core (.pjle q i tg))) (hc : ¬ Pt q ≤ Pt i)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

end

end NodeStableProj.Dev.Prog
end

section
/-! Verification of the program: exact simulation of the abstract algorithm. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

/-- Fixed data of a run. -/
structure Par where
  n : ℕ
  D : ℕ
  Dh : ℕ
  ε : ℝ
  τ : ℝ
  B : ℤ
  hB : 0 ≤ B
  I0 : ℤ → ℤ

structure Consts (G : Par) (R : ℕ → ℝ) (Pt : ℕ → ℤ) : Prop where
  r0 : R 0 = 0
  r2 : R 2 = 1
  r3 : R 3 = 1 / 2
  r4 : R 4 = G.τ
  r5 : R 5 = G.ε / 4
  r6 : R 6 = 2 / G.ε
  p0 : Pt 0 = 0
  p1 : Pt 1 = G.B
  p2 : Pt 2 = G.D
  p3 : Pt 3 = G.Dh
  p4 : Pt 4 = G.n
  p6 : Pt 6 = 1
  p7 : Pt 7 = 2
  p8 : Pt 8 = 4
  p9 : Pt 9 = 3
  p29 : Pt 29 = (G.n : ℤ) + 1

/-- The registers that hold the constants agree. -/
lemma Consts.congr {G : Par} {R R' : ℕ → ℝ} {Pt Pt' : ℕ → ℤ} (h : Consts G R Pt)
    (hR : ∀ r, r ≤ 6 → R' r = R r) (hP : ∀ r, r ≤ 9 ∨ r = 29 → Pt' r = Pt r) :
    Consts G R' Pt' := by
  constructor
  · rw [hR 0 (by omega)]; exact h.r0
  · rw [hR 2 (by omega)]; exact h.r2
  · rw [hR 3 (by omega)]; exact h.r3
  · rw [hR 4 (by omega)]; exact h.r4
  · rw [hR 5 (by omega)]; exact h.r5
  · rw [hR 6 (by omega)]; exact h.r6
  · rw [hP 0 (by omega)]; exact h.p0
  · rw [hP 1 (by omega)]; exact h.p1
  · rw [hP 2 (by omega)]; exact h.p2
  · rw [hP 3 (by omega)]; exact h.p3
  · rw [hP 4 (by omega)]; exact h.p4
  · rw [hP 6 (by omega)]; exact h.p6
  · rw [hP 7 (by omega)]; exact h.p7
  · rw [hP 8 (by omega)]; exact h.p8
  · rw [hP 9 (by omega)]; exact h.p9
  · rw [hP 29 (by omega)]; exact h.p29

/-- The output list `H` is laid out at the output base, input cells are unchanged. -/
structure OutOK (G : Par) (H : List (ℕ × ℕ)) (Pt : ℕ → ℤ) (I : ℤ → ℤ) : Prop where
  p26 : Pt 26 = G.B + 1 + 2 * H.length
  p27 : Pt 27 = H.length
  len : I G.B = H.length
  out : ∀ i (h : i < H.length),
    I (G.B + 1 + 2 * i) = (H[i]).1 ∧ I (G.B + 2 + 2 * i) = (H[i]).2
  inp : ∀ z, 0 ≤ z → z < G.B → I z = G.I0 z

lemma OutOK.congr {G : Par} {H : List (ℕ × ℕ)} {Pt Pt' : ℕ → ℤ} {I I' : ℤ → ℤ}
    (h : OutOK G H Pt I) (h26 : Pt' 26 = Pt 26) (h27 : Pt' 27 = Pt 27)
    (hI : ∀ z, 0 ≤ z → I' z = I z) : OutOK G H Pt' I' := by
  have hB := G.hB
  refine ⟨h26.trans h.p26, h27.trans h.p27, ?_, fun i hi => ?_, fun z hz hz' => ?_⟩
  · rw [hI _ hB]; exact h.len
  · rw [hI _ (by omega), hI _ (by omega)]; exact h.out i hi
  · rw [hI _ hz]; exact h.inp z hz hz'

structure Sim (G : Par) (σ : AS) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) :
    Prop where
  con : Consts G R Pt
  p14 : Pt 14 = if σ.bad then 1 else 0
  p15 : Pt 15 = if σ.a then 1 else 0
  me : ∀ u, 1 ≤ u → u ≤ G.n → M (u : ℤ) = σ.e u
  mc : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ)) = σ.c u
  mf : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 1) = if σ.f u then 1 else 0
  ms : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 2) = σ.s u
  md : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 3) = 0
  out : OutOK G σ.H Pt I

/-- The loop registers are preserved. -/
def Keep (Pt Pt' : ℕ → ℤ) : Prop := ∀ r, 22 ≤ r → r ≤ 25 → Pt' r = Pt r

lemma Keep.trans {a b c : ℕ → ℤ} (h : Keep a b) (h' : Keep b c) : Keep a c :=
  fun r h1 h2 => (h' r h1 h2).trans (h r h1 h2)

/-- The conclusion of an operation block: control at `pc'`, cursor `cur'`, state `σ'`. -/
def Post (G : Par) (σ' : AS) (pc' cur' : ℕ) (Pt : ℕ → ℤ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ Sim G σ' R' Pt' M' I' ∧ Keep Pt Pt'

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

/-- `p`-computation part of `gblock`. -/
lemma gblock_p (hP : At P pc (gblock pc)) (h0 : R 0 = 0) (h2 : R 2 = 1) (h3 : R 3 = 1 / 2)
    (c' : ℕ) (η : ℝ) (τ ε : ℝ) (h4 : R 4 = τ) (h5 : R 5 = ε / 4) (hM : M (Pt 10) = η)
    (h8 : R 8 = c') (k : ℕ) (Q : State → Prop)
    (H : ∀ R' : ℕ → ℝ, (∀ r, r ≤ 7 → R' r = R r) → R' 13 = p0val τ ε η c' →
      To P t k (mk (pc + 22) R' Pt M I cur) Q) :
    To P t (k + 13) (mk (pc + 9) R Pt M I cur) Q := by
  refine i_load (hP 9 (by simp [gblock])) ?_
  refine i_add (hP 10 (by simp [gblock])) ?_
  refine i_sub (hP 11 (by simp [gblock])) ?_
  refine i_mul (hP 12 (by simp [gblock])) ?_
  refine i_sub (hP 13 (by simp [gblock])) ?_
  by_cases hs : 0 ≤ τ + η - c'
  · refine i_jle_t (hP 14 (by simp [gblock])) ?_ ?_
    · simp [Function.update_apply, h0, h4, h8, hM]; linarith
    refine To.mono (k := k + 3) ?_ (by omega)
    refine i_sub (hP 19 (by simp [gblock])) ?_
    refine i_exp (hP 20 (by simp [gblock])) ?_
    refine i_mul (hP 21 (by simp [gblock])) ?_
    refine H _ ?_ ?_
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · unfold p0val
      rw [if_pos hs]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h3, h4, h5, h8, hM]
      rw [mul_one_div, zero_sub]
  · refine i_jle_f (hP 14 (by simp [gblock])) ?_ ?_
    · simp [Function.update_apply, h0, h4, h8, hM]
      push Not at hs; linarith
    refine To.mono (k := k + 4) ?_ (by omega)
    refine i_exp (hP 15 (by simp [gblock])) ?_
    refine i_mul (hP 16 (by simp [gblock])) ?_
    refine i_sub (hP 17 (by simp [gblock])) ?_
    refine i_pjle_t (hP 18 (by simp [gblock])) le_rfl ?_
    refine H _ ?_ ?_
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · unfold p0val
      rw [if_neg hs]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h2, h3, h4, h5, h8, hM]
      rw [mul_one_div]

lemma sim_vertex (hS : Sim G σ R Pt M I) (u : ℕ) (hu : 1 ≤ u) (c' s' : ℕ) (f' bad' : Bool)
    {R' : ℕ → ℝ} {Pt' : ℕ → ℤ} {I' : ℤ → ℤ}
    (hR : ∀ r, r ≤ 6 → R' r = R r)
    (hP : ∀ r, r ≤ 9 ∨ r = 29 ∨ r = 15 ∨ r = 26 ∨ r = 27 → Pt' r = Pt r)
    (h14 : Pt' 14 = if bad' then 1 else 0)
    (hI : ∀ z : ℤ, I' z = if z = -4 * (u : ℤ) then (c' : ℤ)
        else if z = -4 * (u : ℤ) + 1 then (if f' then 1 else 0)
        else if z = -4 * (u : ℤ) + 2 then (s' : ℤ) else I z) :
    Sim G (AS.mk σ.e (Function.update σ.c u c') (Function.update σ.f u f')
      (Function.update σ.s u s') σ.H σ.a bad') R' Pt' M I' := by
  refine ⟨hS.con.congr hR (fun r hr => hP r (by omega)), h14, ?_, hS.me, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 15 (by omega)]; exact hS.p15
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.mc w hw hwn]
      simp [h]
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_neg (by omega), if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.mf w hw hwn]
      simp [h]
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_neg (by omega), if_neg (by omega), if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.ms w hw hwn]
      simp [h]
  · intro w hw hwn
    rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hS.md w hw hwn
  · refine hS.out.congr (hP 26 (by omega)) (hP 27 (by omega)) (fun z hz => ?_)
    rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma gblock_spec (hP : At P pc (gblock pc)) (hS : Sim G σ R Pt M I) (u a L s' : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) (h11 : Pt 11 = a) (h12 : Pt 12 = L)
    (h13 : Pt 13 = s') :
    To P t 39 (mk pc R Pt M I cur)
      (Post G (gstep G.D G.Dh G.τ G.ε u a L s' (t cur) σ) (pc + 39) (cur + 1) Pt) := by
  have hc := hS.con
  refine i_pmul (hP 0 (by simp [gblock])) ?_
  refine i_psub (hP 1 (by simp [gblock])) ?_
  refine i_padd (hP 2 (by simp [gblock])) ?_
  refine i_padd (hP 3 (by simp [gblock])) ?_
  refine i_istore (hP 4 (by simp [gblock])) ?_
  refine i_draw (hP 5 (by simp [gblock])) ?_
  refine i_iload (hP 6 (by simp [gblock])) ?_
  refine i_padd (hP 7 (by simp [gblock])) ?_
  refine i_toReal (hP 8 (by simp [gblock])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p6, hc.p7,
    hc.p8, h10, h11, h13]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) = -4 * (u : ℤ) := by ring
  rw [e0]
  have ec : (if (-4 * (u : ℤ)) = -4 * (u : ℤ) + 2 then (s' : ℤ) else I (-4 * (u : ℤ)))
      = σ.c u := by
    rw [if_neg (by omega), hS.mc u hu hun]
  rw [ec, show ((σ.c u : ℤ) + (a : ℤ)) = ((σ.c u + a : ℕ) : ℤ) by push_cast; ring]
  generalize hc' : σ.c u + a = c'
  refine gblock_p (k := 17) hP ?_ ?_ ?_ c' (σ.e u) G.τ G.ε ?_ ?_ ?_ ?_ _ ?_
  · simp [Function.update_apply, hc.r0]
  · simp [Function.update_apply, hc.r2]
  · simp [Function.update_apply, hc.r3]
  · simp [Function.update_apply, hc.r4]
  · simp [Function.update_apply, hc.r5]
  · simp only [Function.update_apply, Nat.reduceEqDiff, if_false, h10]
    exact hS.me u hu hun
  · simp
  intro R1 hR1 h13p
  have r12 : R1 2 = 1 := by rw [hR1 2 (by omega)]; simp [Function.update_apply, hc.r2]
  have r17 : R1 7 = (t cur : ℝ) := by rw [hR1 7 (by omega)]; simp [Function.update_apply]
  have r1c : ∀ r, r ≤ 6 → R1 r = R r := by
    intro r hr
    rw [hR1 r (by omega)]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  refine i_sub (hP 22 (by simp [gblock])) ?_
  refine i_log (hP 23 (by simp [gblock])) ?_
  refine i_toReal (hP 24 (by simp [gblock])) ?_
  refine i_mul (hP 25 (by simp [gblock])) ?_
  refine i_exp (hP 26 (by simp [gblock])) ?_
  refine i_sub (hP 27 (by simp [gblock])) ?_
  refine i_iload (hP 28 (by simp [gblock])) ?_
  generalize hR2 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update R1 11 (R1 2 - R1 13)) 11 _) 14 _) 11 _) 11 _) 15 _ = R2
  have r2q : R2 15 = qval (p0val G.τ G.ε (σ.e u) c') L := by
    rw [← hR2]
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r12, h13p, h12,
      hc.p0, hc.p6, hc.p7, hc.p8, qval, Int.cast_natCast]
  have r27 : R2 7 = (t cur : ℝ) := by
    rw [← hR2]; simp [Function.update_apply, r17]
  have r2c : ∀ r, r ≤ 6 → R2 r = R r := by
    intro r hr
    rw [← hR2]
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact r1c r hr
  have ef : (if (-4 * (u : ℤ) + 1) = -4 * (u : ℤ) + 2 then (s' : ℤ) else I (-4 * (u : ℤ) + 1))
      = if σ.f u then 1 else 0 := by
    rw [if_neg (by omega), hS.mf u hu hun]
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, ef]
  have hg : gstep G.D G.Dh G.τ G.ε u a L s' (t cur) σ
      = br G.D G.Dh u a (decide ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L))
        { σ with s := Function.update σ.s u s' } := by
    unfold gstep; rw [hc']
  rw [hg]
  by_cases hf : σ.f u = true
  · refine i_pjle_t (hP 29 (by simp [gblock])) ?_ (To.done ?_)
    · simp [Function.update_apply, hc.p6, hf]
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have hbr : br G.D G.Dh u a (decide ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L))
          { σ with s := Function.update σ.s u s' }
          = AS.mk σ.e (Function.update σ.c u (σ.c u)) (Function.update σ.f u true)
              (Function.update σ.s u s') σ.H σ.a σ.bad := by
        unfold br
        rw [if_pos (show ({ σ with s := Function.update σ.s u s' } : AS).f u = true from hf),
          ← hf, Function.update_eq_self, Function.update_eq_self]
      rw [hbr]
      refine sim_vertex hS u hu _ _ _ _ r2c ?_ ?_ ?_
      · intro r hr
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
        exact hS.p14
      · intro z
        simp only [Function.update_apply]
        by_cases h2 : z = -4 * (u : ℤ) + 2
        · subst h2
          rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        rw [if_neg h2]
        by_cases h0 : z = -4 * (u : ℤ)
        · subst h0; rw [if_pos rfl, hS.mc u hu hun]
        rw [if_neg h0]
        by_cases h1 : z = -4 * (u : ℤ) + 1
        · subst h1; rw [if_pos rfl, hS.mf u hu hun, hf]; simp
        rw [if_neg h1]
    · intro r h1 h2
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
  have hf' : σ.f u = false := by simpa using hf
  refine i_pjle_f (hP 29 (by simp [gblock])) ?_ ?_
  · simp [Function.update_apply, hc.p6, hf']
  refine i_istore (hP 30 (by simp [gblock])) ?_
  refine i_sub (hP 31 (by simp [gblock])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
  have hbr : ∀ b : Bool, br G.D G.Dh u a b { σ with s := Function.update σ.s u s' }
      = AS.mk σ.e (Function.update σ.c u c') (Function.update σ.f u b)
          (Function.update σ.s u s') σ.H σ.a
          (σ.bad || (b && decide (c' < G.D)) || (!b && decide (G.Dh ≤ c'))) := by
    intro b
    unfold br
    rw [if_neg (show ¬ ({ σ with s := Function.update σ.s u s' } : AS).f u = true from hf)]
    simp only [hc']
  rw [hbr]
  have hIfin : ∀ (fl : ℤ) (z : ℤ),
      Function.update (Function.update (Function.update I (-4 * (u : ℤ) + 2) (s' : ℤ))
        (-4 * (u : ℤ)) (c' : ℤ)) (-4 * (u : ℤ) + 1) fl z
      = if z = -4 * (u : ℤ) then (c' : ℤ) else if z = -4 * (u : ℤ) + 1 then fl
        else if z = -4 * (u : ℤ) + 2 then (s' : ℤ) else I z := by
    intro fl z
    simp only [Function.update_apply]
    by_cases h1 : z = -4 * (u : ℤ) + 1
    · subst h1
      rw [if_pos rfl, if_neg (show ¬ (-4 * (u : ℤ) + 1 = -4 * (u : ℤ)) by omega), if_pos rfl]
    rw [if_neg h1]
    by_cases h0 : z = -4 * (u : ℤ)
    · rw [if_pos h0, if_pos h0]
    rw [if_neg h0, if_neg h0, if_neg h1]
  have hsub : (R2 7 - R2 15 ≤ 0) ↔ ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L) := by
    rw [r27, r2q, sub_nonpos]
  have r3c : ∀ x : ℝ, ∀ r, r ≤ 6 → Function.update R2 16 x r = R r := by
    intro x r hr
    rw [Function.update_of_ne (by omega)]; exact r2c r hr
  by_cases hx : (t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L
  · rw [decide_eq_true hx]
    refine i_jle_t (hP 32 (by simp [gblock])) ?_ ?_
    · rw [Function.update_self]; exact hsub.2 hx
    refine i_istore (hP 36 (by simp [gblock])) ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p6]
    by_cases hD : G.D ≤ c'
    · refine i_pjle_t (hP 37 (by simp [gblock])) ?_ (To.done ?_)
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p2]
        exact_mod_cast hD
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 1)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
          rw [hS.p14]
          simp [show ¬ c' < G.D by omega]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
    · refine i_pjle_f (hP 37 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p2]
        exact_mod_cast hD
      refine i_pset (hP 38 (by simp [gblock])) (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 1)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · rw [Function.update_self]
          simp [show c' < G.D by omega]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
  · rw [decide_eq_false hx]
    refine i_jle_f (hP 32 (by simp [gblock])) ?_ ?_
    · rw [Function.update_self]; exact fun h => hx (hsub.1 h)
    refine i_istore (hP 33 (by simp [gblock])) ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0]
    by_cases hD : G.Dh ≤ c'
    · refine i_pjle_t (hP 34 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p3]
        exact_mod_cast hD
      refine i_pset (hP 38 (by simp [gblock])) (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 0)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · rw [Function.update_self]
          simp [hD]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
    · refine i_pjle_f (hP 34 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p3]
        exact_mod_cast hD
      refine i_pjle_t (hP 35 (by simp [gblock])) le_rfl (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 0)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
          rw [hS.p14]
          simp [hD]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]

end NodeStableProj.Dev.Prog
end

section
/-! The blocks and loops of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

lemma Sim.ptr (hS : Sim G σ R Pt M I) {Pt' : ℕ → ℤ}
    (h : ∀ r, r ≤ 9 ∨ r = 14 ∨ r = 15 ∨ r = 26 ∨ r = 27 ∨ r = 29 → Pt' r = Pt r) :
    Sim G σ R Pt' M I := by
  refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => h r (by omega)), ?_, ?_, hS.me, hS.mc,
    hS.mf, hS.ms, hS.md, hS.out.congr (h 26 (by omega)) (h 27 (by omega)) (fun _ _ => rfl)⟩
  · rw [h 14 (by omega)]; exact hS.p14
  · rw [h 15 (by omega)]; exact hS.p15

lemma Post.weaken {σ' : AS} {pc' cur' : ℕ} {Pt0 Pt1 : ℕ → ℤ} {st : State}
    (h : Post G σ' pc' cur' Pt1 st) (hk : Keep Pt0 Pt1) : Post G σ' pc' cur' Pt0 st := by
  obtain ⟨R', Pt', M', I', e, hS, hk'⟩ := h
  exact ⟨R', Pt', M', I', e, hS, hk.trans hk'⟩

/-! ### Operation blocks -/

lemma skip_spec (hP : At P pc (skipB pc)) (hS : Sim G σ R Pt M I) (u r : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) (h13 : Pt 13 = r) :
    To P t 47 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.skip u r) (t cur) σ) (pc + 47) (cur + 1) Pt) := by
  have hc := hS.con
  unfold skipB at hP
  have hA := hP.left
  have hB : At P (pc + 8) (gblock (pc + 8)) := hP.right rfl
  refine i_pmul (hA 0 (by simp)) ?_
  refine i_psub (hA 1 (by simp)) ?_
  refine i_padd (hA 2 (by simp)) ?_
  refine i_iload (hA 3 (by simp)) ?_
  refine i_pset (hA 4 (by simp)) ?_
  refine i_pset (hA 5 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p7, hc.p8,
    h10]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) + 2 = -4 * (u : ℤ) + 2 := by ring
  rw [e0, hS.ms u hu hun]
  have key : ∀ Pt1 : ℕ → ℤ, (∀ q, q ≠ 21 → q ≠ 18 → q ≠ 28 → q ≠ 12 → q ≠ 11 → Pt1 q = Pt q) →
      Pt1 11 = ((0 : ℕ) : ℤ) → Pt1 12 = ((r - σ.s u : ℕ) : ℤ) →
      To P t 39 (mk (pc + 8) R Pt1 M I cur)
        (Post G (tstep G.D G.Dh G.τ G.ε (.skip u r) (t cur) σ) (pc + 47) (cur + 1) Pt) := by
    intro Pt1 h1 h11 h12
    have hS1 : Sim G σ R Pt1 M I :=
      hS.ptr (fun q hq => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
    have := gblock_spec (t := t) (cur := cur) hB hS1 u 0 (r - σ.s u) r hu hun
      (by rw [h1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10) h11 h12
      (by rw [h1 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13)
    refine this.trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    exact h.weaken (fun q h2 h3 => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
  by_cases h : r ≤ σ.s u
  · refine To.mono (k := 39 + 1) (i_pjle_t (hA 6 (by simp)) ?_ ?_) (by omega)
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      exact_mod_cast h
    refine key _ ?_ ?_ ?_
    · intro q h1 h2 h3 h4 h5
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    · simp [Function.update_apply]
    · simp [Function.update_apply, Nat.sub_eq_zero_of_le h]
  · refine To.mono (k := 39 + 1 + 1) (i_pjle_f (hA 6 (by simp)) ?_ ?_) (by omega)
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      exact_mod_cast h
    refine i_psub (hA 7 (by simp)) ?_
    refine key _ ?_ ?_ ?_
    · intro q h1 h2 h3 h4 h5
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    · simp [Function.update_apply]
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      omega

lemma proc_spec (hP : At P pc (procBk pc)) (hS : Sim G σ R Pt M I) (u : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) :
    To P t 46 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.procB u) (t cur) σ) (pc + 46) (cur + 1) Pt) := by
  have hc := hS.con
  unfold procBk at hP
  have hA := hP.left
  have hB : At P (pc + 7) (gblock (pc + 7)) := hP.right rfl
  refine i_pmul (hA 0 (by simp)) ?_
  refine i_psub (hA 1 (by simp)) ?_
  refine i_padd (hA 2 (by simp)) ?_
  refine i_iload (hA 3 (by simp)) ?_
  refine i_pinc (hA 4 (by simp)) ?_
  refine i_pset (hA 5 (by simp)) ?_
  refine i_pcopy (hA 6 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p7, hc.p8,
    h10]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) + 2 = -4 * (u : ℤ) + 2 := by ring
  rw [e0, hS.ms u hu hun]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update Pt 21 _) 18 _) 18 _) 13 _) 13 _) 12 _)
    11 _ = Pt1
  have h1 : ∀ q, q ≠ 21 → q ≠ 18 → q ≠ 13 → q ≠ 12 → q ≠ 11 → Pt1 q = Pt q := by
    intro q h1 h2 h3 h4 h5
    rw [← hPt1]
    simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  have hS1 : Sim G σ R Pt1 M I :=
    hS.ptr (fun q hq => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
  have := gblock_spec (t := t) (cur := cur) hB hS1 u (aval σ) 1 (σ.s u + 1) hu hun
    (by rw [h1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10)
    (by rw [← hPt1]
        simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
        rw [hS.p15]; unfold aval; split <;> simp)
    (by rw [← hPt1]; simp [Function.update_apply])
    (by rw [← hPt1]; simp [Function.update_apply])
  refine this.trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  exact h.weaken (fun q h2 h3 => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))

lemma sim_eta (hS : Sim G σ R Pt M I) (i : ℕ) (hi : 1 ≤ i) (val : ℝ)
    {R' : ℕ → ℝ} {Pt' : ℕ → ℤ} (hR : ∀ r, r ≤ 6 → R' r = R r)
    (hP : ∀ r, r ≤ 9 ∨ r = 14 ∨ r = 15 ∨ r = 26 ∨ r = 27 ∨ r = 29 → Pt' r = Pt r) :
    Sim G (setEta i val σ) R' Pt' (Function.update M (i : ℤ) val)
      (Function.update I (-4 * (i : ℤ) + 2) 1) := by
  refine ⟨hS.con.congr hR (fun r hr => hP r (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 14 (by omega)]; exact hS.p14
  · rw [hP 15 (by omega)]; exact hS.p15
  · intro u hu hun
    show Function.update M (i : ℤ) val (u : ℤ) = Function.update σ.e i val u
    by_cases h : u = i
    · subst h; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; exact hS.me u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.mc u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.mf u hu hun
  · intro u hu hun
    show _ = ((Function.update σ.s i 1 u : ℕ) : ℤ)
    by_cases h : u = i
    · subst h; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; exact hS.ms u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.md u hu hun
  · refine hS.out.congr (hP 26 (by omega)) (hP 27 (by omega)) (fun z hz => ?_)
    rw [Function.update_of_ne (by omega)]

lemma eta_spec (hP : At P pc (etaB pc)) (hS : Sim G σ R Pt M I) (i : ℕ)
    (hi : 1 ≤ i) (h22 : Pt 22 = i) :
    To P t 17 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.eta i) (t cur) σ) (pc + 17) (cur + 1) Pt) := by
  have hc := hS.con
  have key : ∀ R1 : ℕ → ℝ, (∀ r, r ≤ 6 → R1 r = R r) → R1 11 = lapInv (2 / G.ε) (t cur) →
      To P t 5 (mk (pc + 12) R1 Pt M I (cur + 1))
        (Post G (tstep G.D G.Dh G.τ G.ε (.eta i) (t cur) σ) (pc + 17) (cur + 1) Pt) := by
    intro R1 h1 h11
    refine i_store (hP 12 (by simp [etaB])) ?_
    refine i_pmul (hP 13 (by simp [etaB])) ?_
    refine i_psub (hP 14 (by simp [etaB])) ?_
    refine i_padd (hP 15 (by simp [etaB])) ?_
    refine i_istore (hP 16 (by simp [etaB])) (To.done ?_)
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have e0 : Pt 0 - Pt 8 * Pt 22 + Pt 7 = -4 * (i : ℤ) + 2 := by
        rw [hc.p0, hc.p7, hc.p8, h22]; ring
      rw [e0, hc.p6, h22, h11]
      refine sim_eta hS i hi _ h1 (fun q hq => ?_)
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · intro q h2 h3
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
  refine i_draw (hP 0 (by simp [etaB])) ?_
  refine i_sub (hP 1 (by simp [etaB])) ?_
  have hlap : lapInv (2 / G.ε) (t cur) = if ((t cur : ℝ)) < 1 / 2 then
      2 / G.ε * Real.log (2 * (t cur : ℝ))
      else -(2 / G.ε * Real.log (2 * (1 - (t cur : ℝ)))) := rfl
  by_cases h : (t cur : ℝ) < 1 / 2
  · refine i_jle_f (hP 2 (by simp [etaB])) ?_ ?_
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r3]
      linarith
    refine To.mono (k := 5 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_add (hP 3 (by simp [etaB])) ?_
    refine i_log (hP 4 (by simp [etaB])) ?_
    refine i_mul (hP 5 (by simp [etaB])) ?_
    refine i_pjle_t (hP 6 (by simp [etaB])) le_rfl ?_
    refine key _ (fun r hr => ?_) ?_
    · simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · rw [hlap, if_pos h]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r6]
      rw [two_mul (t cur : ℝ)]
  · refine i_jle_t (hP 2 (by simp [etaB])) ?_ ?_
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r3]
      linarith [not_lt.1 h]
    refine To.mono (k := 5 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_sub (hP 7 (by simp [etaB])) ?_
    refine i_add (hP 8 (by simp [etaB])) ?_
    refine i_log (hP 9 (by simp [etaB])) ?_
    refine i_mul (hP 10 (by simp [etaB])) ?_
    refine i_sub (hP 11 (by simp [etaB])) ?_
    refine key _ (fun r hr => ?_) ?_
    · simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · rw [hlap, if_neg h]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r0, hc.r2, hc.r6,
        zero_sub]
      rw [two_mul (1 - (t cur : ℝ))]

/-! ### Appending to the output -/

lemma outOK_append {G : Par} {H : List (ℕ × ℕ)} {Pt Pt' : ℕ → ℤ} {I : ℤ → ℤ}
    (h : OutOK G H Pt I) (u v : ℕ) (h26 : Pt' 26 = Pt 26 + 2) (h27 : Pt' 27 = Pt 27 + 1) :
    OutOK G (H ++ [(u, v)]) Pt' (Function.update (Function.update (Function.update I
      (Pt 26) (u : ℤ)) (Pt 26 + 1) (v : ℤ)) G.B (Pt 27 + 1)) := by
  have hB := G.hB
  have e26 := h.p26
  have e27 := h.p27
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h26, e26]; simp; ring
  · rw [h27, e27]; simp
  · rw [Function.update_self, e27]; simp
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [Function.update_of_ne (show G.B + 1 + 2 * (i : ℤ) ≠ G.B by omega),
      Function.update_of_ne (show G.B + 2 + 2 * (i : ℤ) ≠ G.B by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
    · rw [List.getElem_append_left hi']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.out i hi'
    · subst hi'
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      constructor
      · rw [Function.update_of_ne (by omega),
          show G.B + 1 + 2 * (H.length : ℤ) = Pt 26 by omega, Function.update_self]
      · rw [show G.B + 2 + 2 * (H.length : ℤ) = Pt 26 + 1 by omega, Function.update_self]
  · intro z hz hzB
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact h.inp z hz hzB

lemma append_cells {G : Par} {H : List (ℕ × ℕ)} {Pt : ℕ → ℤ} {I : ℤ → ℤ}
    (h : OutOK G H Pt I) (a b c : ℤ) (z : ℤ) (hz : z < 0) :
    Function.update (Function.update (Function.update I (Pt 26) a) (Pt 26 + 1) b) G.B c z
      = I z := by
  have hB := G.hB
  have := h.p26
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

lemma add_spec (hP : At P pc (addBk pc)) (hS : Sim G σ R Pt M I) (u v : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (hv : 1 ≤ v) (hvn : v ≤ G.n)
    (h24 : Pt 24 = u) (h25 : Pt 25 = v) :
    To P t 18 (mk pc R Pt M I cur) (Post G (pre u v σ) (pc + 18) cur Pt) := by
  have hc := hS.con
  have eu : (0 : ℤ) - 4 * (u : ℤ) + 1 = -4 * (u : ℤ) + 1 := by ring
  have ev : (0 : ℤ) - 4 * (v : ℤ) + 1 = -4 * (v : ℤ) + 1 := by ring
  refine i_pmul (hP 0 (by simp [addBk])) ?_
  refine i_psub (hP 1 (by simp [addBk])) ?_
  refine i_padd (hP 2 (by simp [addBk])) ?_
  refine i_iload (hP 3 (by simp [addBk])) ?_
  refine i_pmul (hP 4 (by simp [addBk])) ?_
  refine i_psub (hP 5 (by simp [addBk])) ?_
  refine i_padd (hP 6 (by simp [addBk])) ?_
  refine i_iload (hP 7 (by simp [addBk])) ?_
  refine i_pset (hP 8 (by simp [addBk])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p6, hc.p8,
    h24, h25]
  rw [eu, ev, hS.mf u hu hun, hS.mf v hv hvn]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update Pt
    21 _) 16 _) 17 _) 20 _) 21 _) 16 _) 17 _) 19 _) 15 _ = Pt1
  have h1 : ∀ q, q ≠ 21 → q ≠ 16 → q ≠ 17 → q ≠ 20 → q ≠ 19 → q ≠ 15 → Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5 a6
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5,
      if_neg a6]
  have h20 : Pt1 20 = if σ.f u then 1 else 0 := by
    rw [← hPt1]; simp [Function.update_apply]
  have h19 : Pt1 19 = if σ.f v then 1 else 0 := by
    rw [← hPt1]; simp [Function.update_apply]
  have h15 : Pt1 15 = 0 := by rw [← hPt1]; simp
  have h6 : Pt1 6 = 1 := by
    rw [h1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p6
  have no : ∀ pcc : ℕ, pcc = pc + 18 → (!σ.f u && !σ.f v) = false →
      Post G (pre u v σ) (pc + 18) cur Pt (mk pcc R Pt1 M I cur) := by
    intro pcc e hf
    subst e
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have : pre u v σ = AS.mk σ.e σ.c σ.f σ.s σ.H false σ.bad := by
        unfold pre; rw [hf]; rfl
      rw [this]
      refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => h1 r (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)), ?_, ?_, hS.me, hS.mc, hS.mf, hS.ms, hS.md, ?_⟩
      · rw [h1 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hS.p14
      · simpa using h15
      · exact hS.out.congr
          (h1 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (h1 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (fun _ _ => rfl)
    · intro q a1 a2
      exact h1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hfu : σ.f u = true
  · refine i_pjle_t (hP 9 (by simp [addBk])) ?_ (To.done (no _ rfl (by simp [hfu])))
    rw [h6, h20, if_pos hfu]
  refine i_pjle_f (hP 9 (by simp [addBk])) ?_ ?_
  · rw [h6, h20, if_neg hfu]; omega
  by_cases hfv : σ.f v = true
  · refine i_pjle_t (hP 10 (by simp [addBk])) ?_ (To.done (no _ rfl (by simp [hfv])))
    rw [h6, h19, if_pos hfv]
  refine i_pjle_f (hP 10 (by simp [addBk])) ?_ ?_
  · rw [h6, h19, if_neg hfv]; omega
  have hf : (!σ.f u && !σ.f v) = true := by
    simp only [Bool.not_eq_true] at hfu hfv; simp [hfu, hfv]
  have k1 : ∀ q, q ≠ 21 → q ≠ 16 → q ≠ 17 → q ≠ 20 → q ≠ 19 → q ≠ 15 → Pt1 q = Pt q := h1
  have p24 : Pt1 24 = u := by
    rw [k1 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h24
  have p25 : Pt1 25 = v := by
    rw [k1 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h25
  have p26 : Pt1 26 = Pt 26 :=
    k1 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p27 : Pt1 27 = Pt 27 :=
    k1 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p7 : Pt1 7 = 2 := by
    rw [k1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p7
  have p1 : Pt1 1 = G.B := by
    rw [k1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p1
  refine i_pset (hP 11 (by simp [addBk])) ?_
  refine i_istore (hP 12 (by simp [addBk])) ?_
  refine i_padd (hP 13 (by simp [addBk])) ?_
  refine i_istore (hP 14 (by simp [addBk])) ?_
  refine i_padd (hP 15 (by simp [addBk])) ?_
  refine i_pinc (hP 16 (by simp [addBk])) ?_
  refine i_istore (hP 17 (by simp [addBk])) (To.done ?_)
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, p24, p25, p26, p27,
    h6, p7, p1]
  refine ⟨_, _, _, _, rfl, ?_, ?_⟩
  · have : pre u v σ = AS.mk σ.e σ.c σ.f σ.s (σ.H ++ [(u, v)]) true σ.bad := by
      unfold pre; rw [hf]; rfl
    rw [this]
    have fr : ∀ q, q ≤ 9 ∨ q = 14 ∨ q = 29 →
        Function.update (Function.update (Function.update (Function.update Pt1 15 1) 28
          (Pt 26 + 1)) 26 (Pt 26 + 2)) 27 (Pt 27 + 1) q = Pt q := by
      intro q hq
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
      exact k1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => fr r (by omega)), ?_, ?_, hS.me, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [fr 14 (by omega)]; exact hS.p14
    · simp [Function.update_apply]
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.mc w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.mf w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.ms w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.md w hw hwn
    · refine outOK_append hS.out u v ?_ ?_
      · simp [Function.update_apply]
      · simp [Function.update_apply]
  · intro q a1 a2
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact k1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Loops -/

def LoopPost (G : Par) (σ' : AS) (pc' cur' : ℕ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ Sim G σ' R' Pt' M' I'

lemma trun_append (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) (a b : List AOp) (i : ℕ)
    (σ : AS) :
    trun D Dh τ ε t (a ++ b) i σ =
      trun D Dh τ ε t b (i + a.length) (trun D Dh τ ε t a i σ) := by
  induction a generalizing i σ with
  | nil => rfl
  | cons o a ih =>
    simp only [List.cons_append, trun, List.length_cons]
    rw [ih]; congr 1; omega

lemma etaLoop_spec (hP : At P pc (etaLoop pc)) (k : ℕ) :
    ∀ (i : ℕ), 1 ≤ i → i + k = G.n + 1 → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 22 = i →
      To P t (20 * k + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t ((List.range' i k).map AOp.eta) cur σ) (pc + 20)
          (cur + k)) := by
  unfold etaLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (etaB (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 18) [c_ (.pinc 22), c_ (.pjle 0 0 pc)] := hR.right rfl
  induction k with
  | zero =>
    intro i _ hik σ R Pt M I cur hS h22
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    rw [hS.con.p29, h22]; omega
  | succ k ih =>
    intro i hi hik σ R Pt M I cur hS h22
    refine To.mono (k := (17 + (20 * k + 1 + 1 + 1)) + 1) (i_pjle_f (hA 0 (by simp)) ?_ ?_)
      (by omega)
    · rw [hS.con.p29, h22]; omega
    refine (eta_spec hBd hS i hi h22).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, hk⟩ := h
    refine i_pinc (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h22' : Function.update Pt1 22 (Pt1 22 + 1) 22 = ((i + 1 : ℕ) : ℤ) := by
      rw [Function.update_self, hk 22 le_rfl (by omega), h22]; simp
    have := ih (i + 1) (by omega) (by omega) _ R1 (Function.update Pt1 22 (Pt1 22 + 1)) M1 I1
      (cur + 1) (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h22'
    rw [show cur + (k + 1) = cur + 1 + k by omega]
    exact this

lemma finLoop_spec (hP : At P pc (finLoop pc)) (k : ℕ) :
    ∀ (i : ℕ), 1 ≤ i → i + k = G.n + 1 → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 22 = i →
      To P t (52 * k + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t
          ((List.range' i k).map fun u => AOp.skip u G.n) cur σ) (pc + 52) (cur + k)) := by
  unfold finLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (finBody (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  unfold finBody at hBd
  have hB0 := hBd.left
  have hB1 : At P (pc + 3) (skipB (pc + 3)) := hBd.right rfl
  have hT : At P (pc + 50) [c_ (.pinc 22), c_ (.pjle 0 0 pc)] := hR.right rfl
  induction k with
  | zero =>
    intro i _ hik σ R Pt M I cur hS h22
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    rw [hS.con.p29, h22]; omega
  | succ k ih =>
    intro i hi hik σ R Pt M I cur hS h22
    refine To.mono (k := (47 + (52 * k + 1 + 1 + 1)) + 1 + 1 + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by omega)
    · rw [hS.con.p29, h22]; omega
    refine i_pcopy (hB0 0 (by simp)) ?_
    refine i_pcopy (hB0 1 (by simp)) ?_
    generalize hPt0 : Function.update (Function.update Pt 10 (Pt 22)) 13 _ = Pt0
    have h0 : ∀ q, q ≠ 10 → q ≠ 13 → Pt0 q = Pt q := by
      intro q a b; rw [← hPt0, Function.update_of_ne b, Function.update_of_ne a]
    have hS0 : Sim G σ R Pt0 M I := hS.ptr (fun r hr => h0 r (by omega) (by omega))
    have h10 : Pt0 10 = i := by
      rw [← hPt0]; simp [Function.update_apply, h22]
    have h13 : Pt0 13 = G.n := by
      rw [← hPt0]; simp [Function.update_apply, hS.con.p4]
    refine (skip_spec hB1 hS0 i G.n hi (by omega) h10 h13).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, hk⟩ := h
    refine i_pinc (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h22' : Function.update Pt1 22 (Pt1 22 + 1) 22 = ((i + 1 : ℕ) : ℤ) := by
      rw [Function.update_self, hk 22 le_rfl (by omega), h0 22 (by omega) (by omega), h22]
      simp
    have := ih (i + 1) (by omega) (by omega) _ R1 (Function.update Pt1 22 (Pt1 22 + 1)) M1 I1
      (cur + 1) (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h22'
    rw [show cur + (k + 1) = cur + 1 + k by omega]
    exact this

lemma edgeBody_spec (hP : At P pc (edgeBody pc)) (hS : Sim G σ R Pt M I) (u v : ℕ)
    (hu : 1 ≤ u) (huv : u < v) (hvn : v ≤ G.n)
    (hIu : I (Pt 23) = u) (hIv : I (Pt 23 + 1) = v) :
    To P t 213 (mk pc R Pt M I cur) (fun st => ∃ R' Pt' M' I',
      st = mk (pc + 213) R' Pt' M' I' (cur + 4) ∧
      Sim G (trun G.D G.Dh G.τ G.ε t (edgeOps (u, v)) cur σ) R' Pt' M' I' ∧
      Pt' 23 = Pt 23) := by
  have hc := hS.con
  unfold edgeBody at hP
  have h0 := hP.left
  have r1 := hP.right (pc' := pc + 5) rfl
  have h1 := r1.left
  have r2 := r1.right (pc' := pc + 52) rfl
  have h2 := r2.left
  have r3 := r2.right (pc' := pc + 54) rfl
  have h3 := r3.left
  have r4 := r3.right (pc' := pc + 101) rfl
  have h4 := r4.left
  have r5 := r4.right (pc' := pc + 119) rfl
  have h5 := r5.left
  have r6 := r5.right (pc' := pc + 120) rfl
  have h6 := r6.left
  have r7 := r6.right (pc' := pc + 166) rfl
  have h7 := r7.left
  have h8 : At P (pc + 167) (procBk (pc + 167)) := r7.right rfl
  clear r1 r2 r3 r4 r5 r6 r7 hP
  have hun : u ≤ G.n := by omega
  have hv : 1 ≤ v := by omega
  refine i_iload (h0 0 (by simp)) ?_
  refine i_padd (h0 1 (by simp)) ?_
  refine i_iload (h0 2 (by simp)) ?_
  refine i_pcopy (h0 3 (by simp)) ?_
  refine i_psub (h0 4 (by simp)) ?_
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update Pt 24 _) 28 _) 25 _) 10 _) 13 _ = Pt1
  have f1 : ∀ q, q ≠ 24 → q ≠ 28 → q ≠ 25 → q ≠ 10 → q ≠ 13 → Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5]
  have e24 : Pt1 24 = u := by
    rw [← hPt1]; simp [Function.update_apply, hIu]
  have e25 : Pt1 25 = v := by
    rw [← hPt1]; simp [Function.update_apply, hc.p6, hIv]
  have e10 : Pt1 10 = u := by
    rw [← hPt1]; simp [Function.update_apply, hIu]
  have e13 : Pt1 13 = ((v - 1 : ℕ) : ℤ) := by
    rw [← hPt1]; simp [Function.update_apply, hc.p6, hIv]; omega
  have e23 : Pt1 23 = Pt 23 :=
    f1 23 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hS1 : Sim G σ R Pt1 M I :=
    hS.ptr (fun r hr => f1 r (by omega) (by omega) (by omega) (by omega) (by omega))
  refine (skip_spec (cur := cur) h1 hS1 u (v - 1) hu hun e10 e13).trans (k2 := 161)
    (fun st h => ?_) (by omega)
  obtain ⟨R2, Pt2, M2, I2, rfl, hS2, hk2⟩ := h
  refine i_pcopy (h2 0 (by simp)) ?_
  refine i_pcopy (h2 1 (by simp)) ?_
  generalize hPt3 : Function.update (Function.update Pt2 10 (Pt2 25)) 13 _ = Pt3
  have f3 : ∀ q, q ≠ 10 → q ≠ 13 → Pt3 q = Pt2 q := by
    intro q a b; rw [← hPt3, Function.update_of_ne b, Function.update_of_ne a]
  have g10 : Pt3 10 = v := by
    rw [← hPt3]
    simp [Function.update_apply, hk2 25 (by omega) (by omega), e25]
  have g13 : Pt3 13 = u := by
    rw [← hPt3]
    simp [Function.update_apply, hk2 24 (by omega) (by omega), e24]
  have hS3 := hS2.ptr (Pt' := Pt3) (fun r hr => f3 r (by omega) (by omega))
  refine (skip_spec h3 hS3 v u hv hvn g10 g13).trans (k2 := 112) (fun st h => ?_) (by omega)
  obtain ⟨R4, Pt4, M4, I4, rfl, hS4, hk4⟩ := h
  have k4 : ∀ q, 22 ≤ q → q ≤ 25 → Pt4 q = Pt1 q := by
    intro q a b
    rw [hk4 q a b, f3 q (by omega) (by omega), hk2 q a b]
  refine (add_spec h4 hS4 u v hu hun hv hvn (by rw [k4 24 (by omega) (by omega), e24])
    (by rw [k4 25 (by omega) (by omega), e25])).trans (k2 := 94) (fun st h => ?_) (by omega)
  obtain ⟨R5, Pt5, M5, I5, rfl, hS5, hk5⟩ := h
  refine i_pcopy (h5 0 (by simp)) ?_
  have k5 : ∀ q, 22 ≤ q → q ≤ 25 → Pt5 q = Pt1 q := fun q a b => by rw [hk5 q a b, k4 q a b]
  have hS6 := hS5.ptr (Pt' := Function.update Pt5 10 (Pt5 24))
    (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (proc_spec h6 hS6 u hu hun (by
    rw [Function.update_self, k5 24 (by omega) (by omega), e24])).trans (k2 := 47)
    (fun st h => ?_) (by omega)
  obtain ⟨R7, Pt7, M7, I7, rfl, hS7, hk7⟩ := h
  have k7 : ∀ q, 22 ≤ q → q ≤ 25 → Pt7 q = Pt1 q := fun q a b => by
    rw [hk7 q a b, Function.update_of_ne (by omega), k5 q a b]
  refine i_pcopy (h7 0 (by simp)) ?_
  have hS8 := hS7.ptr (Pt' := Function.update Pt7 10 (Pt7 25))
    (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (proc_spec h8 hS8 v hv hvn (by
    rw [Function.update_self, k7 25 (by omega) (by omega), e25])).trans (k2 := 0)
    (fun st h => To.done ?_) (by omega)
  obtain ⟨R9, Pt9, M9, I9, rfl, hS9, hk9⟩ := h
  refine ⟨R9, Pt9, M9, I9, rfl, hS9, ?_⟩
  rw [hk9 23 (by omega) (by omega), Function.update_of_ne (by omega),
    k7 23 (by omega) (by omega), e23]

lemma gblock_length (pc : ℕ) : (gblock pc).length = 39 := rfl
lemma skipB_length (pc : ℕ) : (skipB pc).length = 47 := by
  unfold skipB; rw [List.length_append, gblock_length]; rfl
lemma procBk_length (pc : ℕ) : (procBk pc).length = 46 := by
  unfold procBk; rw [List.length_append, gblock_length]; rfl
lemma addBk_length (pc : ℕ) : (addBk pc).length = 18 := rfl
lemma edgeBody_length (pc : ℕ) : (edgeBody pc).length = 213 := by
  unfold edgeBody
  simp only [List.length_append, skipB_length, procBk_length, addBk_length, List.length_cons,
    List.length_nil]

/-- The edge list `l` is stored in the input from cell `4 + n`. -/
structure Edges (G : Par) (l : List (ℕ × ℕ)) : Prop where
  hB : G.B = 4 + G.n + 2 * l.length
  inp : ∀ j (h : j < l.length),
    G.I0 (4 + G.n + 2 * j) = (l[j]).1 ∧ G.I0 (4 + G.n + 2 * j + 1) = (l[j]).2
  ok : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ G.n

lemma read_edge {G : Par} {l : List (ℕ × ℕ)} (hE : Edges G l) {H : List (ℕ × ℕ)}
    {Pt : ℕ → ℤ} {I : ℤ → ℤ} (h : OutOK G H Pt I) (j : ℕ) (hj : j < l.length) :
    I (4 + G.n + 2 * j) = (l[j]).1 ∧ I (4 + G.n + 2 * j + 1) = (l[j]).2 := by
  have hB := hE.hB
  rw [h.inp _ (by omega) (by omega), h.inp _ (by omega) (by omega)]
  exact hE.inp j hj

lemma edgeLoop_spec {l : List (ℕ × ℕ)} (hE : Edges G l) (hP : At P pc (edgeLoop pc))
    (suf : List (ℕ × ℕ)) :
    ∀ (done : List (ℕ × ℕ)), l = done ++ suf → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 23 = 4 + G.n + 2 * done.length →
      To P t (216 * suf.length + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t (suf.flatMap edgeOps) cur σ) (pc + 216)
          (cur + 4 * suf.length)) := by
  unfold edgeLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (edgeBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 214) [.padd 23 23 7, c_ (.pjle 0 0 pc)] :=
    hR.right (by rw [edgeBody_length])
  induction suf with
  | nil =>
    intro done hl σ R Pt M I cur hS h23
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    have hB := hE.hB
    rw [hl, List.append_nil] at hB
    rw [hS.con.p1, h23, hB]
  | cons p suf ih =>
    intro done hl σ R Pt M I cur hS h23
    have hlen : l.length = done.length + suf.length + 1 := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hj : done.length < l.length := by omega
    have hp : l[done.length] = p := by
      simp only [hl]
      rw [List.getElem_append_right le_rfl]
      simp
    refine To.mono (k := (213 + (216 * suf.length + 1 + 1 + 1)) + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by rw [List.length_cons]; omega)
    · have hB := hE.hB
      rw [hS.con.p1, h23, hB]; omega
    obtain ⟨ok1, ok2, ok3⟩ := hE.ok p (by rw [hl]; simp)
    obtain ⟨r1, r2⟩ := read_edge hE hS.out done.length hj
    rw [hp] at r1 r2
    refine (edgeBody_spec (cur := cur) hBd hS p.1 p.2 ok1 ok2 ok3 (by rw [h23]; exact r1)
      (by rw [h23]; exact r2)).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, h23'⟩ := h
    refine i_padd (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h23'' : Function.update Pt1 23 (Pt1 23 + Pt1 7) 23
        = 4 + (G.n : ℤ) + 2 * ((done ++ [p]).length : ℕ) := by
      rw [Function.update_self, h23', h23, hS1.con.p7, List.length_append,
        List.length_singleton]
      push_cast; ring
    have := ih (done ++ [p]) (by rw [hl]; simp) _ R1
      (Function.update Pt1 23 (Pt1 23 + Pt1 7)) M1 I1 (cur + 4)
      (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h23''
    rw [show cur + 4 * (p :: suf).length = cur + 4 + 4 * suf.length by
      rw [List.length_cons]; omega, List.flatMap_cons, trun_append]
    exact this

end NodeStableProj.Dev.Prog
end

section
/-! The greedy fallback loop and the whole run of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

structure GSim (G : Par) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (R : ℕ → ℝ) (Pt : ℕ → ℤ)
    (I : ℤ → ℤ) : Prop where
  con : Consts G R Pt
  deg : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 3) = g.1 u
  out : OutOK G g.2 Pt I

lemma greedyBody_spec (hP : At P pc (greedyBody pc)) (g : (ℕ → ℕ) × List (ℕ × ℕ))
    (hS : GSim G g R Pt I) (u v : ℕ)
    (hu : 1 ≤ u) (huv : u < v) (hvn : v ≤ G.n)
    (hIu : I (Pt 23) = u) (hIv : I (Pt 23 + 1) = v) :
    To P t 21 (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
      st = mk (pc + 21) R Pt' M I' cur ∧ GSim G (gstepG G.Dh g (u, v)) R Pt' I' ∧
      Pt' 23 = Pt 23) := by
  have hc := hS.con
  have hun : u ≤ G.n := by omega
  have hv : 1 ≤ v := by omega
  refine i_iload (hP 0 (by simp [greedyBody])) ?_
  refine i_padd (hP 1 (by simp [greedyBody])) ?_
  refine i_iload (hP 2 (by simp [greedyBody])) ?_
  refine i_pmul (hP 3 (by simp [greedyBody])) ?_
  refine i_psub (hP 4 (by simp [greedyBody])) ?_
  refine i_iload (hP 5 (by simp [greedyBody])) ?_
  refine i_pmul (hP 6 (by simp [greedyBody])) ?_
  refine i_psub (hP 7 (by simp [greedyBody])) ?_
  refine i_iload (hP 8 (by simp [greedyBody])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p6, hc.p8, hc.p9,
    hIu, hIv]
  have eu : (3 : ℤ) - 4 * (u : ℤ) = -4 * (u : ℤ) + 3 := by ring
  have ev : (3 : ℤ) - 4 * (v : ℤ) = -4 * (v : ℤ) + 3 := by ring
  rw [eu, ev, hS.deg u hu hun, hS.deg v hv hvn]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update Pt
    24 _) 28 _) 25 _) 21 _) 16 _) 20 _) 21 _) 17 _) 19 _ = Pt1
  have f1 : ∀ q, q ≠ 24 → q ≠ 28 → q ≠ 25 → q ≠ 21 → q ≠ 16 → q ≠ 20 → q ≠ 17 → q ≠ 19 →
      Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5 a6 a7 a8
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5,
      if_neg a6, if_neg a7, if_neg a8]
  have F : ∀ q, q ≤ 15 ∨ q = 22 ∨ q = 23 ∨ q = 26 ∨ q = 27 ∨ q = 29 → Pt1 q = Pt q := by
    intro q hq
    exact f1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have e24 : Pt1 24 = u := by rw [← hPt1]; simp [Function.update_apply]
  have e25 : Pt1 25 = v := by rw [← hPt1]; simp [Function.update_apply]
  have e20 : Pt1 20 = g.1 u := by rw [← hPt1]; simp [Function.update_apply]
  have e19 : Pt1 19 = g.1 v := by rw [← hPt1]; simp [Function.update_apply]
  have e16 : Pt1 16 = -4 * (u : ℤ) + 3 := by rw [← hPt1]; simp [Function.update_apply]
  have e17 : Pt1 17 = -4 * (v : ℤ) + 3 := by rw [← hPt1]; simp [Function.update_apply]
  have e3 : Pt1 3 = G.Dh := by rw [F 3 (by omega)]; exact hc.p3
  have no : ∀ pcc : ℕ, pcc = pc + 21 → ¬ (g.1 u < G.Dh ∧ g.1 v < G.Dh) →
      ∃ Pt' I', mk pcc R Pt1 M I cur = mk (pc + 21) R Pt' M I' cur ∧
        GSim G (gstepG G.Dh g (u, v)) R Pt' I' ∧ Pt' 23 = Pt 23 := by
    intro pcc e h
    subst e
    refine ⟨_, _, rfl, ?_, F 23 (by omega)⟩
    have : gstepG G.Dh g (u, v) = g := if_neg h
    rw [this]
    exact ⟨hc.congr (fun _ _ => rfl) (fun r hr => F r (by omega)), hS.deg,
      hS.out.congr (F 26 (by omega)) (F 27 (by omega)) (fun _ _ => rfl)⟩
  by_cases h1 : G.Dh ≤ g.1 u
  · refine i_pjle_t (hP 9 (by simp [greedyBody])) ?_ (To.done (no _ rfl (by omega)))
    rw [e3, e20]; exact_mod_cast h1
  refine i_pjle_f (hP 9 (by simp [greedyBody])) ?_ ?_
  · rw [e3, e20]; exact_mod_cast h1
  by_cases h2 : G.Dh ≤ g.1 v
  · refine i_pjle_t (hP 10 (by simp [greedyBody])) ?_ (To.done (no _ rfl (by omega)))
    rw [e3, e19]; exact_mod_cast h2
  refine i_pjle_f (hP 10 (by simp [greedyBody])) ?_ ?_
  · rw [e3, e19]; exact_mod_cast h2
  have p26 : Pt1 26 = Pt 26 := F 26 (by omega)
  have p27 : Pt1 27 = Pt 27 := F 27 (by omega)
  have p7 : Pt1 7 = 2 := by rw [F 7 (by omega)]; exact hc.p7
  have p6 : Pt1 6 = 1 := by rw [F 6 (by omega)]; exact hc.p6
  have p1 : Pt1 1 = G.B := by rw [F 1 (by omega)]; exact hc.p1
  refine i_istore (hP 11 (by simp [greedyBody])) ?_
  refine i_padd (hP 12 (by simp [greedyBody])) ?_
  refine i_istore (hP 13 (by simp [greedyBody])) ?_
  refine i_padd (hP 14 (by simp [greedyBody])) ?_
  refine i_pinc (hP 15 (by simp [greedyBody])) ?_
  refine i_istore (hP 16 (by simp [greedyBody])) ?_
  refine i_pinc (hP 17 (by simp [greedyBody])) ?_
  refine i_istore (hP 18 (by simp [greedyBody])) ?_
  refine i_pinc (hP 19 (by simp [greedyBody])) ?_
  refine i_istore (hP 20 (by simp [greedyBody])) (To.done ?_)
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, e24, e25, e20, e19,
    e16, e17, p26, p27, p7, p6, p1]
  refine ⟨_, _, rfl, ?_, ?_⟩
  swap
  · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    exact F 23 (by omega)
  have hg : gstepG G.Dh g (u, v) = (Function.update (Function.update g.1 u (g.1 u + 1)) v
      (g.1 v + 1), g.2 ++ [(u, v)]) := if_pos (by simp only; omega)
  rw [hg]
  refine ⟨hc.congr (fun _ _ => rfl) (fun r hr => ?_), ?_, ?_⟩
  · simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact F r (by omega)
  · intro w hw hwn
    show _ = ((Function.update (Function.update g.1 u (g.1 u + 1)) v (g.1 v + 1) w : ℕ) : ℤ)
    by_cases hwv : w = v
    · subst hwv; rw [Function.update_self, Function.update_self]; simp
    rw [Function.update_of_ne (show -4 * (w : ℤ) + 3 ≠ -4 * (v : ℤ) + 3 by omega),
      Function.update_of_ne hwv]
    by_cases hwu : w = u
    · subst hwu; rw [Function.update_self, Function.update_self]; simp
    rw [Function.update_of_ne (show -4 * (w : ℤ) + 3 ≠ -4 * (u : ℤ) + 3 by omega),
      Function.update_of_ne hwu, append_cells hS.out _ _ _ _ (by omega)]
    exact hS.deg w hw hwn
  · have hout : OutOK G (g.2 ++ [(u, v)]) (Function.update (Function.update (Function.update
        (Function.update (Function.update Pt1 28 (Pt 26 + 1)) 26 (Pt 26 + 2)) 27 (Pt 27 + 1))
          20 ((g.1 u : ℤ) + 1)) 19 ((g.1 v : ℤ) + 1))
        (Function.update (Function.update (Function.update I (Pt 26) (u : ℤ)) (Pt 26 + 1)
          (v : ℤ)) G.B (Pt 27 + 1)) :=
      outOK_append hS.out u v (by simp [Function.update_apply]) (by simp [Function.update_apply])
    refine hout.congr rfl rfl (fun z hz => ?_)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

def GPost (G : Par) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (pc' cur' : ℕ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ GSim G g R' Pt' I'

lemma greedyLoop_spec {l : List (ℕ × ℕ)} (hE : Edges G l) (hP : At P pc (greedyLoop pc))
    (suf : List (ℕ × ℕ)) :
    ∀ (done : List (ℕ × ℕ)), l = done ++ suf → ∀ g R Pt (M : ℤ → ℝ) I cur,
      GSim G g R Pt I → Pt 23 = 4 + G.n + 2 * done.length →
      To P t (24 * suf.length + 1) (mk pc R Pt M I cur)
        (GPost G (suf.foldl (gstepG G.Dh) g) (pc + 24) cur) := by
  unfold greedyLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (greedyBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 22) [.padd 23 23 7, c_ (.pjle 0 0 pc)] := hR.right rfl
  induction suf with
  | nil =>
    intro done hl g R Pt M I cur hS h23
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    have hB := hE.hB
    rw [hl, List.append_nil] at hB
    rw [hS.con.p1, h23, hB]
  | cons p suf ih =>
    intro done hl g R Pt M I cur hS h23
    have hlen : l.length = done.length + suf.length + 1 := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hj : done.length < l.length := by omega
    have hp : l[done.length] = p := by
      simp only [hl]
      rw [List.getElem_append_right le_rfl]
      simp
    refine To.mono (k := (21 + (24 * suf.length + 1 + 1 + 1)) + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by rw [List.length_cons]; omega)
    · have hB := hE.hB
      rw [hS.con.p1, h23, hB]; omega
    obtain ⟨ok1, ok2, ok3⟩ := hE.ok p (by rw [hl]; simp)
    obtain ⟨r1, r2⟩ := read_edge hE hS.out done.length hj
    rw [hp] at r1 r2
    refine (greedyBody_spec (cur := cur) (M := M) hBd g hS p.1 p.2 ok1 ok2 ok3
      (by rw [h23]; exact r1) (by rw [h23]; exact r2)).trans (fun st h => ?_) le_rfl
    obtain ⟨Pt1, I1, rfl, hS1, h23'⟩ := h
    refine i_padd (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h23'' : Function.update Pt1 23 (Pt1 23 + Pt1 7) 23
        = 4 + (G.n : ℤ) + 2 * ((done ++ [p]).length : ℕ) := by
      rw [Function.update_self, h23', h23, hS1.con.p7, List.length_append,
        List.length_singleton]
      push_cast; ring
    have hS2 : GSim G (gstepG G.Dh g p) R (Function.update Pt1 23 (Pt1 23 + Pt1 7)) I1 :=
      ⟨hS1.con.congr (fun _ _ => rfl) (fun r hr => Function.update_of_ne (by omega) _ _),
        hS1.deg, hS1.out.congr (Function.update_of_ne (by omega) _ _)
          (Function.update_of_ne (by omega) _ _) (fun _ _ => rfl)⟩
    exact ih (done ++ [p]) (by rw [hl]; simp) _ R _ M I1 cur hS2 h23''

/-! ### The whole program -/

lemma i_halt (h : P[pc]? = some Instr.halt) {Q : State → Prop} {k : ℕ}
    (H : Q ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  To.step1 (s' := ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) (by simp [step, h]) (To.done H)

lemma at_self (P : Program) : At P 0 P := fun i h => by
  rw [Nat.zero_add]; exact List.getElem?_eq_getElem h

lemma prologue_length : prologue.length = 24 := rfl
lemma etaLoop_length (pc : ℕ) : (etaLoop pc).length = 20 := rfl
lemma edgeLoop_length (pc : ℕ) : (edgeLoop pc).length = 216 := by
  unfold edgeLoop
  simp only [List.length_append, edgeBody_length, List.length_cons, List.length_nil]
lemma finLoop_length (pc : ℕ) : (finLoop pc).length = 52 := by
  unfold finLoop finBody
  simp only [List.length_append, skipB_length, List.length_cons, List.length_nil]
lemma greedyLoop_length (pc : ℕ) : (greedyLoop pc).length = 24 := rfl

/-! ### The initial state -/

def cells (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) : List ℤ :=
  [(D : ℤ), (Dh : ℤ)] ++ ([(n : ℤ), (l.length : ℤ)] ++ (vs.map (fun v => (v : ℤ)) ++
    l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]))

def I0f (L : List ℤ) : ℤ → ℤ := fun z => if 0 ≤ z then L.getD z.toNat 0 else 0

noncomputable def M0f (ε : ℝ) : ℤ → ℝ := fun z => if 0 ≤ z then [ε].getD z.toNat 0 else 0

lemma init_eq (D Dh : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) :
    projectionInit D Dh ε vs l
      = mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) (I0f (cells D Dh vs.length vs l)) 0 := by
  unfold projectionInit initState graphCells cells I0f M0f
  simp only [List.append_assoc]

lemma flat_get (l : List (ℕ × ℕ)) : ∀ j (h : j < l.length),
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j) 0 = (l[j]).1 ∧
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j + 1) 0 = (l[j]).2 := by
  induction l with
  | nil => intro j h; simp at h
  | cons p l ih =>
    intro j h
    cases j with
    | zero => simp
    | succ j =>
      have := ih j (by simpa using h)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simpa [List.flatMap_cons] using this

lemma flat_length (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih]; ring

noncomputable def mkPar (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) : Par :=
  { n := n, D := D, Dh := Dh, ε := ε, τ := ((D : ℝ) + Dh) / 2,
    B := 4 + n + 2 * l.length, hB := by omega, I0 := I0f (cells D Dh n vs l) }

lemma cells_tail (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n) (k : ℕ) :
    (cells D Dh n vs l).getD (4 + n + k) 0
      = (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD k 0 := by
  unfold cells
  rw [← List.append_assoc, ← List.append_assoc, List.getD_append_right]
  · congr 1; simp [hvs]; omega
  · simp [hvs]; omega

lemma mkEdges (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) : Edges (mkPar D Dh n ε vs l) l := by
  refine ⟨rfl, fun j hj => ?_, hl⟩
  show I0f _ (4 + (n : ℤ) + 2 * j) = _ ∧ I0f _ (4 + (n : ℤ) + 2 * j + 1) = _
  unfold I0f
  rw [if_pos (by omega), if_pos (by omega),
    show (4 + (n : ℤ) + 2 * j).toNat = 4 + n + 2 * j by omega,
    show (4 + (n : ℤ) + 2 * j + 1).toNat = 4 + n + (2 * j + 1) by omega,
    cells_tail D Dh n vs l hvs, cells_tail D Dh n vs l hvs]
  exact flat_get l j hj

lemma flatMap_edgeOps_length (l : List (ℕ × ℕ)) :
    (l.flatMap edgeOps).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih, edgeOps]; ring

end NodeStableProj.Dev.Prog
end

section
open MeasureTheory Set

namespace NodeStableProj.Dev.Lap
open PrivLearn.Generic

lemma lap_Ici (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Ici t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  unfold laplace
  rw [withDensity_apply _ measurableSet_Ici]
  have e : ∀ x ∈ Ici t, ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) =
      ENNReal.ofReal (Real.exp ((-(1/b)) * x) / (2 * b)) := by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx)]; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ici e]
  have hneg : -(1/b) < 0 := by rw [neg_lt_zero]; positivity
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_mul_Ioi hneg]
    congr 1
    have : (-(1/b)) * t = -t / b := by ring
    rw [this]
    field_simp
  · exact (integrableOn_exp_mul_Ioi hneg t).div_const _
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma lap_Iic (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Iic (-t)) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  rw [← lap_Ici b t hb ht]
  unfold laplace
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ici]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) (Ici t)
  simp only [abs_neg] at this
  rw [← this]
  congr 2
  ext x; simp

lemma lap_prob (b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (laplace b) := by
  constructor
  have h1 : (Iio (0:ℝ)) ∪ Ici 0 = univ := Iio_union_Ici
  rw [← h1, measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
  have h2 : laplace b (Iio 0) = laplace b (Iic (-0)) := by
    rw [neg_zero]
    have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, lap_Iic b 0 hb le_rfl, lap_Ici b 0 hb le_rfl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp
  norm_num

end NodeStableProj.Dev.Lap
end

section
open MeasureTheory

/-! Lazy evaluation of a sequence of operations each reading a fresh coordinate of a product
space. -/

namespace NodeStableProj.Dev.B1law

lemma res1 {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    (g : (∀ i, X i) → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂Measure.pi μ = ∫⁻ ω, ∫⁻ x, g (Function.update ω i x) ∂μ i ∂Measure.pi μ := by
  have mp : MeasurePreserving (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
    have hm : Measurable (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1) := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_fst
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have e : (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1) ⁻¹' Set.univ.pi s
        = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using h j
      · intro h j
        by_cases hj : j = i
        · subst hj; simpa using h.1
        · simpa [Function.update_of_ne hj] using h.2 j
    rw [e, Measure.prod_prod, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => μ j (Function.update s i Set.univ j))
        (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  calc ∫⁻ ω, g ω ∂Measure.pi μ
      = ∫⁻ p, g (Function.update p.2 i p.1) ∂((μ i).prod (Measure.pi μ)) :=
        (mp.lintegral_comp hg).symm
    _ = ∫⁻ ω, ∫⁻ x, g (Function.update ω i x) ∂μ i ∂Measure.pi μ :=
        lintegral_prod_symm' _ (hg.comp mp.measurable)

variable {ι κ X β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace X] [MeasurableSpace β]

def upd (ω : ι → κ → X) (i : ι × κ) (x : X) : ι → κ → X :=
  Function.update ω i.1 (Function.update (ω i.1) i.2 x)

lemma measurable_upd (i : ι × κ) :
    Measurable (fun p : (ι → κ → X) × X => upd p.1 i p.2) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  unfold upd
  by_cases h : a = i.1
  · subst h
    simp only [Function.update_self]
    by_cases hb : b = i.2
    · subst hb; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne hb]
      exact (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_fst)

variable (μ : κ → Measure X) [∀ j, IsProbabilityMeasure (μ j)]

noncomputable abbrev P : Measure (ι → κ → X) := Measure.pi fun _ : ι => Measure.pi μ

lemma res2 (i : ι × κ) (g : (ι → κ → X) → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂P μ = ∫⁻ ω, ∫⁻ x, g (upd ω i x) ∂μ i.2 ∂P (ι := ι) μ := by
  have hG : Measurable (fun ω : ι → κ → X => ∫⁻ x, g (upd ω i x) ∂μ i.2) :=
    Measurable.lintegral_prod_right' (f := fun p : (ι → κ → X) × X => g (upd p.1 i p.2))
      (hg.comp (measurable_upd i))
  have hupd : Measurable (fun p : (ι → κ → X) × (κ → X) => Function.update p.1 i.1 p.2) := by
    refine measurable_pi_iff.2 fun a => ?_
    by_cases h : a = i.1
    · subst h; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply a).comp measurable_fst
  unfold P
  rw [res1 (fun _ : ι => Measure.pi μ) i.1 g hg,
    res1 (fun _ : ι => Measure.pi μ) i.1 _ hG]
  refine lintegral_congr fun ω => ?_
  have hg1 : Measurable (fun w : κ → X => g (Function.update ω i.1 w)) :=
    hg.comp (hupd.comp (measurable_const.prodMk measurable_id))
  rw [res1 μ i.2 _ hg1]
  refine lintegral_congr fun w => lintegral_congr fun x => ?_
  simp [upd]

structure Op (ι κ X β : Type*) where
  i : ι × κ
  F : (ι → κ → X) → β → X → β

def run (ops : List (Op ι κ X β)) (b : β) (ω : ι → κ → X) : β :=
  ops.foldl (fun b o => o.F ω b (ω o.i.1 o.i.2)) b

noncomputable def K : List (Op ι κ X β) → ((ι → κ → X) → β → ENNReal) →
    (ι → κ → X) → β → ENNReal
  | [], h, ω, b => h ω b
  | o :: os, h, ω, b => ∫⁻ x, K os h ω (o.F ω b x) ∂μ o.i.2

def Ind {γ : Type*} (i : ι × κ) (g : (ι → κ → X) → γ) : Prop := ∀ ω x, g (upd ω i x) = g ω

def OpMeas (o : Op ι κ X β) : Prop :=
  Measurable (fun p : ((ι → κ → X) × β) × X => o.F p.1.1 p.1.2 p.2)

lemma K_meas (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o)
    (h : (ι → κ → X) → β → ENNReal) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (K μ ops h)) := by
  induction ops with
  | nil => exact hh
  | cons o os ih =>
    have ih' := ih (fun o' ho' => hm o' (List.mem_cons_of_mem _ ho'))
    have ho := hm o List.mem_cons_self
    have : Measurable (fun p : ((ι → κ → X) × β) × X =>
        K μ os h p.1.1 (o.F p.1.1 p.1.2 p.2)) :=
      ih'.comp ((measurable_fst.comp measurable_fst).prodMk ho)
    exact Measurable.lintegral_prod_right' (ν := μ o.i.2) this

lemma K_ind (i : ι × κ) (ops : List (Op ι κ X β)) (h : (ι → κ → X) → β → ENNReal)
    (hh : Ind i h) (hF : ∀ o ∈ ops, Ind i o.F) : Ind i (K μ ops h) := by
  induction ops with
  | nil => exact hh
  | cons o os ih =>
    have ih' := ih (fun o' ho' => hF o' (List.mem_cons_of_mem _ ho'))
    intro ω x
    funext b
    show ∫⁻ y, K μ os h (upd ω i x) (o.F (upd ω i x) b y) ∂μ o.i.2
      = ∫⁻ y, K μ os h ω (o.F ω b y) ∂μ o.i.2
    rw [ih' ω x, hF o List.mem_cons_self ω x]

lemma run_meas (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o) (A : (ι → κ → X) → β)
    (hA : Measurable A) : Measurable (fun ω => run ops (A ω) ω) := by
  induction ops generalizing A with
  | nil => exact hA
  | cons o os ih =>
    have ho := hm o List.mem_cons_self
    exact ih (fun o' ho' => hm o' (List.mem_cons_of_mem _ ho'))
      (fun ω => o.F ω (A ω) (ω o.i.1 o.i.2))
      (ho.comp ((measurable_id.prodMk hA).prodMk
        ((measurable_pi_apply _).comp (measurable_pi_apply _))))

lemma upd_ne (ω : ι → κ → X) (i j : ι × κ) (h : j ≠ i) (x : X) :
    upd ω i x j.1 j.2 = ω j.1 j.2 := by
  unfold upd
  by_cases h1 : j.1 = i.1
  · have h2 : j.2 ≠ i.2 := fun h2 => h (Prod.ext h1 h2)
    rw [h1, Function.update_self, Function.update_of_ne h2]
  · rw [Function.update_of_ne h1]

lemma lazy (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o)
    (h : (ι → κ → X) → β → ENNReal) (hh : Measurable (Function.uncurry h))
    (A : (ι → κ → X) → β) (hA : Measurable A)
    (nd : (ops.map Op.i).Nodup)
    (hF : ∀ o ∈ ops, ∀ o' ∈ ops, Ind o.i o'.F)
    (hhI : ∀ o ∈ ops, Ind o.i h)
    (hAI : ∀ o ∈ ops, Ind o.i A) :
    ∫⁻ ω, h ω (run ops (A ω) ω) ∂P μ = ∫⁻ ω, K μ ops h ω (A ω) ∂P (ι := ι) μ := by
  induction ops generalizing A with
  | nil => rfl
  | cons o os ih =>
    have ho := hm o List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at nd
    have hm' : ∀ o' ∈ os, OpMeas o' := fun o' ho' => hm o' (List.mem_cons_of_mem _ ho')
    let A' : (ι → κ → X) → β := fun ω => o.F ω (A ω) (ω o.i.1 o.i.2)
    have hA' : Measurable A' := ho.comp ((measurable_id.prodMk hA).prodMk
      ((measurable_pi_apply _).comp (measurable_pi_apply _)))
    have hA'I : ∀ o' ∈ os, Ind o'.i A' := by
      intro o' ho' ω x
      have hne : o.i ≠ o'.i := fun e => nd.1 (e ▸ List.mem_map_of_mem ho')
      show o.F (upd ω o'.i x) (A (upd ω o'.i x)) (upd ω o'.i x o.i.1 o.i.2) = _
      rw [hF o' (List.mem_cons_of_mem _ ho') o List.mem_cons_self ω x,
        hAI o' (List.mem_cons_of_mem _ ho') ω x, upd_ne ω o'.i o.i hne]
    have e1 := ih hm' A' hA' nd.2
      (fun a ha b hb => hF a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => hhI a (List.mem_cons_of_mem _ ha)) hA'I
    refine e1.trans ?_
    have hKm := K_meas μ os hm' h hh
    have hg : Measurable (fun ω => K μ os h ω (A' ω)) := hKm.comp (measurable_id.prodMk hA')
    rw [res2 μ o.i _ hg]
    refine lintegral_congr fun ω => lintegral_congr fun x => ?_
    have hK : Ind o.i (K μ os h) := K_ind μ o.i os h (hhI o List.mem_cons_self)
      (fun o' ho' => hF o List.mem_cons_self o' (List.mem_cons_of_mem _ ho'))
    show K μ os h (upd ω o.i x) (o.F (upd ω o.i x) (A (upd ω o.i x))
      (upd ω o.i x o.i.1 o.i.2)) = K μ os h ω (o.F ω (A ω) x)
    have e2 : upd ω o.i x o.i.1 o.i.2 = x := by simp [upd]
    rw [hK ω x, hF o List.mem_cons_self o List.mem_cons_self ω x,
      hAI o List.mem_cons_self ω x, e2]

end NodeStableProj.Dev.B1law
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

lemma lap_p0 (τ ε η : ℝ) (hε : 0 < ε) (c : ℝ) :
    laplace (4 / ε) {x | τ + η < c + x} = ENNReal.ofReal
      (if 0 ≤ τ + η - c then Real.exp (-((τ + η - c) * (ε / 4))) / 2
       else 1 - Real.exp ((τ + η - c) * (ε / 4)) / 2) := by
  have hb : 0 < 4 / ε := by positivity
  have := NodeStableProj.Dev.Lap.lap_prob _ hb
  have : NullSingletonClass (laplace (4 / ε)) := by unfold laplace; infer_instance
  have hs : {x : ℝ | τ + η < c + x} = Ioi (τ + η - c) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_Ioi]; constructor <;> intro <;> linarith
  rw [hs]
  generalize τ + η - c = s
  split_ifs with h
  · rw [measure_congr Ioi_ae_eq_Ici, NodeStableProj.Dev.Lap.lap_Ici _ _ hb h]
    congr 2; congr 1; field_simp
  · have h1 := NodeStableProj.Dev.Lap.lap_Iic (4 / ε) (-s) hb (by linarith)
    rw [neg_neg] at h1
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h1,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    congr 3; congr 1; field_simp

lemma p0val_mem (τ ε η : ℝ) (hε : 0 < ε) (c : ℕ) : 0 < p0val τ ε η c ∧ p0val τ ε η c < 1 := by
  unfold p0val
  split_ifs with h
  · have h1 : Real.exp (-((τ + η - c) * (ε / 4))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (τ + η - c) * (ε / 4) := mul_nonneg h (by positivity)
      linarith
    have := Real.exp_pos (-((τ + η - c) * (ε / 4)))
    constructor <;> linarith
  · have h1 : Real.exp ((τ + η - c) * (ε / 4)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    have := Real.exp_pos ((τ + η - c) * (ε / 4))
    constructor <;> linarith

lemma qval_eq (p : ℝ) (hp : p < 1) (L : ℕ) : qval p L = 1 - (1 - p) ^ L := by
  unfold qval
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

lemma geom_le (p U : ℝ) (L : ℕ) :
    geomOfUniform p U ≤ L ↔
      (∃ j, j ≤ L ∧ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j)) ∨ ∀ j, ¬ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j) := by
  unfold geomOfUniform
  set s : Set ℕ := {j : ℕ | 1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j} with hs
  have hmem : ∀ j, j ∈ s ↔ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j) := fun j => Iff.rfl
  simp only [← hmem]
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  constructor
  · intro hl
    exact Or.inl ⟨sInf s, hl, Nat.sInf_mem h⟩
  · rintro (⟨j, hj, hjs⟩ | h2)
    · exact (Nat.sInf_le hjs).trans hj
    · obtain ⟨j, hj⟩ := h
      exact absurd hj (h2 j)

lemma meas_geom {α : Type*} [MeasurableSpace α] {p U : α → ℝ} (hp : Measurable p)
    (hU : Measurable U) {L : α → ℕ} (hL : Measurable L) :
    MeasurableSet {x | geomOfUniform (p x) (U x) ≤ L x} := by
  simp only [geom_le]
  have h : ∀ j : ℕ, MeasurableSet {x | 1 ≤ j ∧ U x ≤ 1 - (1 - p x) ^ j} := fun j =>
    (MeasurableSet.const _).inter
      (measurableSet_le hU (measurable_const.sub ((measurable_const.sub hp).pow_const j)))
  have hj : ∀ j : ℕ, MeasurableSet {x | j ≤ L x} := fun j =>
    hL (MeasurableSet.of_discrete (s := {n | j ≤ n}))
  refine measurableSet_setOf.2 (Measurable.or ?_ ?_)
  · exact Measurable.exists fun j =>
      Measurable.and (measurableSet_setOf.1 (hj j)) (measurableSet_setOf.1 (h j))
  · exact Measurable.forall fun j => (measurableSet_setOf.1 (h j)).not

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

lemma unif_geom (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (L : ℕ) (hL : 1 ≤ L) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) {U | geomOfUniform p U ≤ L} =
      ENNReal.ofReal (1 - (1 - p) ^ L) := by
  set q := 1 - (1 - p) ^ L with hq
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hq1 : q ≤ 1 := by
    have := pow_nonneg hr0 L
    linarith
  have hae : {U : ℝ | geomOfUniform p U ≤ L} =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.Iic q := by
    have h1 : ∀ᵐ U ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), U ≠ 1 :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        simp)
    have h2 : ∀ᵐ U ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), U ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, h2] with U hU1 hU
    have hU' : U < 1 := lt_of_le_of_ne hU.2 hU1
    refine propext ?_
    show geomOfUniform p U ≤ L ↔ U ≤ q
    rw [geom_le]
    constructor
    · rintro (⟨j, hj, _, h⟩ | h)
      · have : (1 - p) ^ L ≤ (1 - p) ^ j := pow_le_pow_of_le_one hr0 hr1.le hj
        linarith
      · exfalso
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - U by linarith) hr1
        refine h (n + 1) ⟨by omega, ?_⟩
        have : (1 - p) ^ (n + 1) ≤ (1 - p) ^ n :=
          pow_le_pow_of_le_one hr0 hr1.le (by omega)
        linarith
    · intro h
      exact Or.inl ⟨L, le_rfl, hL, h⟩
  rw [measure_congr hae, Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 q := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hq1⟩
  rw [this, Real.volume_Icc, sub_zero]

lemma measurable_lapInv (b : ℝ) : Measurable (fun u : unitInterval => lapInv b u) := by
  unfold lapInv
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ ?_
  · exact (Real.measurable_log.comp (measurable_subtype_coe.const_mul 2)).const_mul b
  · exact ((Real.measurable_log.comp
      ((measurable_subtype_coe.const_sub 1).const_mul 2)).const_mul b).neg

lemma lap_cdf (b t : ℝ) (hb : 0 < b) :
    laplace b (Iic t) = ENNReal.ofReal
      (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  split_ifs with h
  · have h1 := NodeStableProj.Dev.Lap.lap_Iic b (-t) hb (by linarith)
    simpa using h1
  · have ht : 0 ≤ t := not_lt.1 h
    have h1 : laplace b (Ioi t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
      have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
      rw [measure_congr Ioi_ae_eq_Ici]
      exact NodeStableProj.Dev.Lap.lap_Ici b t hb ht
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, h1,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

lemma lapInv_le_iff (b t u : ℝ) (hb : 0 < b) (h0 : 0 < u) (h1 : u < 1) :
    lapInv b u ≤ t ↔
      u ≤ (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have key1 : u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ Real.exp (t / b) / 2) := by
    intro h
    have e : b * Real.log (2 * u) ≤ t ↔ Real.log (2 * u) ≤ t / b := by
      rw [le_div_iff₀ hb, mul_comm]
    rw [lapInv, if_pos h, e, Real.log_le_iff_le_exp (by linarith)]
    constructor <;> intro <;> linarith
  have key2 : ¬ u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ 1 - Real.exp (-t / b) / 2) := by
    intro h
    have e : -(b * Real.log (2 * (1 - u))) ≤ t ↔ -t / b ≤ Real.log (2 * (1 - u)) := by
      rw [div_le_iff₀ hb]
      constructor <;> intro <;> nlinarith
    rw [lapInv, if_neg h, e, Real.le_log_iff_exp_le (by linarith)]
    constructor <;> intro <;> linarith
  split_ifs with ht
  · have he : Real.exp (t / b) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
    by_cases h : u < 1 / 2
    · exact key1 h
    · rw [key2 h]
      have : 1 < Real.exp (-t / b) := by
        rw [Real.one_lt_exp_iff]; exact div_pos (by linarith) hb
      constructor <;> intro <;> linarith [not_lt.1 h]
  · have he : Real.exp (-t / b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
    by_cases h : u < 1 / 2
    · rw [key1 h]
      have : 1 ≤ Real.exp (t / b) := by
        rw [Real.one_le_exp_iff]; exact div_nonneg (not_lt.1 ht) hb.le
      constructor <;> intro <;> linarith
    · exact key2 h

lemma map_lapInv (b : ℝ) (hb : 0 < b) :
    (volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u) = laplace b := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  have hp : IsProbabilityMeasure
      ((volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u)) :=
    Measure.isProbabilityMeasure_map (measurable_lapInv b).aemeasurable
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  rw [Measure.map_apply (measurable_lapInv b) measurableSet_Iic, lap_cdf b t hb]
  set F := (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) with hF
  have hF01 : 0 ≤ F ∧ F ≤ 1 := by
    rw [hF]
    split_ifs with ht
    · have : Real.exp (t / b) < 1 := by
        rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
      constructor
      · positivity
      · linarith
    · have : Real.exp (-t / b) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
      have := Real.exp_pos (-t / b)
      constructor <;> linarith
  have hae : ((fun u : unitInterval => lapInv b u) ⁻¹' Iic t : Set unitInterval)
      =ᵐ[volume] (Iic (⟨F, hF01⟩ : unitInterval) : Set unitInterval) := by
    have h0 : ∀ᵐ u : unitInterval ∂volume, u ≠ 0 := by
      simp [ae_iff, measure_singleton]
    have h1 : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h0, h1] with u hu0 hu1
    have a : (0:ℝ) < u := lt_of_le_of_ne u.2.1 (fun h => hu0 (Subtype.ext h.symm))
    have c : (u:ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
    exact propext (lapInv_le_iff b t u hb a c)
  rw [measure_congr hae, unitInterval.volume_Iic]

lemma unif_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (volume : Measure unitInterval) {x | (x : ℝ) ≤ q} = ENNReal.ofReal q := by
  have : {x : unitInterval | (x : ℝ) ≤ q} = Iic (⟨q, h0, h1⟩ : unitInterval) := rfl
  rw [this, unitInterval.volume_Iic]

lemma int_dec {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X → Prop) [DecidablePred p] (hp : MeasurableSet {x | p x}) (f : Bool → ℝ≥0∞) :
    ∫⁻ x, f (decide (p x)) ∂μ = μ {x | p x} * f true + (1 - μ {x | p x}) * f false := by
  have e : (fun x => f (decide (p x))) = fun x =>
      {x | p x}.indicator (fun _ => f true) x + {x | p x}ᶜ.indicator (fun _ => f false) x := by
    funext x
    by_cases h : p x <;> simp [h]
  rw [e, lintegral_add_left (measurable_const.indicator hp),
    lintegral_indicator_const hp, lintegral_indicator_const hp.compl, prob_compl_eq_one_sub hp,
    mul_comm, mul_comm (f false)]

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

lemma meas_tup : Measurable AS.tup := comap_measurable _

variable {α : Type*} [MeasurableSpace α]

lemma m_e : Measurable (fun σ : AS => σ.e) := measurable_fst.comp meas_tup
lemma m_c : Measurable (fun σ : AS => σ.c) := measurable_fst.comp (measurable_snd.comp meas_tup)
lemma m_f : Measurable (fun σ : AS => σ.f) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp meas_tup))
lemma m_s : Measurable (fun σ : AS => σ.s) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp meas_tup)))
lemma m_H : Measurable (fun σ : AS => σ.H) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp meas_tup))))
lemma m_a : Measurable (fun σ : AS => σ.a) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp meas_tup)))))
lemma m_bad : Measurable (fun σ : AS => σ.bad) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp meas_tup)))))

lemma m_mk {e : α → ℕ → ℝ} {c : α → ℕ → ℕ} {f : α → ℕ → Bool} {s : α → ℕ → ℕ}
    {H : α → List (ℕ × ℕ)} {a b : α → Bool} (he : Measurable e) (hc : Measurable c)
    (hf : Measurable f) (hs : Measurable s) (hH : Measurable H) (ha : Measurable a)
    (hb : Measurable b) :
    Measurable (fun x => AS.mk (e x) (c x) (f x) (s x) (H x) (a x) (b x)) :=
  measurable_comap_iff.2 (he.prodMk (hc.prodMk (hf.prodMk (hs.prodMk (hH.prodMk
    (ha.prodMk hb))))))

lemma m_update {γ : Type*} [MeasurableSpace γ] {g : α → ℕ → γ} {x : α → γ} (u : ℕ)
    (hg : Measurable g) (hx : Measurable x) :
    Measurable (fun a => Function.update (g a) u (x a)) := by
  refine measurable_pi_iff.2 fun w => ?_
  by_cases h : w = u
  · subst h; simpa using hx
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply w).comp hg

/-- Any function of two countable discrete quantities is measurable. -/
lemma m_two {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [Countable β] [Countable γ] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (op : β → γ → δ) {a : α → β} {b : α → γ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => op (a x) (b x)) :=
  (measurable_of_countable (fun p : β × γ => op p.1 p.2)).comp (ha.prodMk hb)

lemma m_br (D Dh u : ℕ) {a : α → ℕ} {b : α → Bool} {g : α → AS} (ha : Measurable a)
    (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun x => br D Dh u (a x) (b x) (g x)) := by
  have hc : Measurable (fun x => (g x).c u + a x) :=
    m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) ha
  have hf : Measurable (fun x => (g x).f u) := (measurable_pi_apply u).comp (m_f.comp hg)
  unfold br
  refine Measurable.ite (hf (measurableSet_singleton true)) hg ?_
  refine m_mk (m_e.comp hg) (m_update u (m_c.comp hg) hc) (m_update u (m_f.comp hg) hb)
    (m_s.comp hg) (m_H.comp hg) (m_a.comp hg) ?_
  exact m_two or (m_two or (m_bad.comp hg)
    (m_two (fun (b : Bool) (c : ℕ) => b && decide (c < D)) hb hc))
    (m_two (fun (b : Bool) (c : ℕ) => !b && decide (Dh ≤ c)) hb hc)

lemma m_setS (u : ℕ) {r : α → ℕ} {g : α → AS} (hr : Measurable r) (hg : Measurable g) :
    Measurable (fun x => ({ g x with s := Function.update (g x).s u (r x) } : AS)) :=
  m_mk (m_e.comp hg) (m_c.comp hg) (m_f.comp hg) (m_update u (m_s.comp hg) hr) (m_H.comp hg)
    (m_a.comp hg) (m_bad.comp hg)

lemma m_setEta (u : ℕ) {y : α → ℝ} {g : α → AS} (hy : Measurable y) (hg : Measurable g) :
    Measurable (fun x => setEta u (y x) (g x)) :=
  m_mk (m_update u (m_e.comp hg) hy) (m_c.comp hg) (m_f.comp hg)
    (m_update u (m_s.comp hg) measurable_const) (m_H.comp hg) (m_a.comp hg) (m_bad.comp hg)

lemma m_pre (u v : ℕ) {g : α → AS} (hg : Measurable g) :
    Measurable (fun x => pre u v (g x)) := by
  have h : Measurable (fun x => !(g x).f u && !(g x).f v) :=
    m_two (fun a b => !a && !b) ((measurable_pi_apply u).comp (m_f.comp hg))
      ((measurable_pi_apply v).comp (m_f.comp hg))
  refine m_mk (m_e.comp hg) (m_c.comp hg) (m_f.comp hg) (m_s.comp hg) ?_ h (m_bad.comp hg)
  exact m_two (fun (b : Bool) (H : List (ℕ × ℕ)) => if b then H ++ [(u, v)] else H) h
    (m_H.comp hg)

lemma m_aval {g : α → AS} (hg : Measurable g) : Measurable (fun x => aval (g x)) :=
  (measurable_of_countable (fun b : Bool => if b then 1 else 0)).comp (m_a.comp hg)

lemma m_p0 (τ ε : ℝ) {η : α → ℝ} {c : α → ℕ} (hη : Measurable η) (hc : Measurable c) :
    Measurable (fun x => p0val τ ε (η x) (c x)) := by
  have hc' : Measurable (fun x => ((c x : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hc
  have ht : Measurable (fun x => τ + η x - (c x : ℝ)) := (hη.const_add τ).sub hc'
  unfold p0val
  refine Measurable.ite (measurableSet_le measurable_const ht) ?_ ?_
  · exact (Real.measurable_exp.comp (ht.mul_const _).neg).div_const _
  · exact ((Real.measurable_exp.comp (ht.mul_const _)).div_const _).const_sub _

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

noncomputable def skipC (u r : ℕ) (σ : AS) (U : ℝ) : Bool :=
  decide (0 < r - σ.s u ∧
    geomOfUniform (p0val τ ε (σ.e u) (σ.c u)) U ≤ r - σ.s u)

noncomputable def procC (u : ℕ) (σ : AS) (ξ : ℝ) : Bool :=
  decide (τ + σ.e u < ((σ.c u + aval σ : ℕ) : ℝ) + ξ)

noncomputable def nstepP (u : ℕ) (x : ℝ × ℝ) (σ : AS) : AS :=
  br D Dh u (aval σ) (procC τ u σ x.1) { σ with s := Function.update σ.s u (σ.s u + 1) }

noncomputable def nstep : AOp → ℝ × ℝ → AS → AS
  | .eta u, x, σ => setEta u x.1 σ
  | .skip u r, x, σ =>
      br D Dh u 0 (skipC τ ε u r σ x.2) { σ with s := Function.update σ.s u r }
  | .procA u v, x, σ => nstepP D Dh τ u x (pre u v σ)
  | .procB v, x, σ => nstepP D Dh τ v x σ

lemma m_tstep (o : AOp) :
    Measurable (fun p : AS × unitInterval => tstep D Dh τ ε o p.2 p.1) := by
  have hx : Measurable (fun p : AS × unitInterval => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hg : Measurable (fun p : AS × unitInterval => p.1) := measurable_fst
  have key : ∀ (u : ℕ) (a L s' : AS × unitInterval → ℕ) (g : AS × unitInterval → AS),
      Measurable a → Measurable L → Measurable s' → Measurable g →
      Measurable (fun p => gstep D Dh τ ε u (a p) (L p) (s' p) (p.2 : ℝ) (g p)) := by
    intro u a L s' g ha hL hs hg
    have hc : Measurable (fun p => (g p).c u + a p) :=
      m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) ha
    have hp := m_p0 τ ε ((measurable_pi_apply u).comp (m_e.comp hg)) hc
    have hq : Measurable (fun p => qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)) := by
      unfold qval
      have hL' : Measurable (fun p => ((L p : ℕ) : ℝ)) :=
        (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hL
      exact (Real.measurable_exp.comp (hL'.mul (Real.measurable_log.comp
        (hp.const_sub 1)))).const_sub 1
    unfold gstep
    refine m_br D Dh u ha ?_ (m_setS u hs hg)
    refine measurable_to_bool ?_
    have : (fun p => decide ((p.2 : ℝ) ≤ qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)))
        ⁻¹' {true}
        = {p | (p.2 : ℝ) ≤ qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)} := by
      ext; simp
    rw [this]; exact measurableSet_le hx hq
  have hs : ∀ u, Measurable (fun p : AS × unitInterval => p.1.s u) :=
    fun u => (measurable_pi_apply u).comp (m_s.comp hg)
  cases o with
  | eta u => exact m_setEta u ((measurable_lapInv _).comp measurable_snd) hg
  | skip u r =>
    exact key u _ _ _ _ measurable_const
      ((measurable_of_countable (fun n : ℕ => r - n)).comp (hs u)) measurable_const hg
  | procA u v =>
    exact key u _ _ _ _ (m_aval (m_pre u v hg)) measurable_const
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp (hs u)) (m_pre u v hg)
  | procB v =>
    exact key v _ _ _ _ (m_aval hg) measurable_const
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp (hs v)) hg

lemma m_nstep (o : AOp) :
    Measurable (fun p : AS × (ℝ × ℝ) => nstep D Dh τ ε o p.2 p.1) := by
  have hg : Measurable (fun p : AS × (ℝ × ℝ) => p.1) := measurable_fst
  have key : ∀ (u : ℕ) (g : AS × (ℝ × ℝ) → AS), Measurable g →
      Measurable (fun p => nstepP D Dh τ u p.2 (g p)) := by
    intro u g hg
    unfold nstepP
    have hs : Measurable (fun p => (g p).s u) := (measurable_pi_apply u).comp (m_s.comp hg)
    refine m_br D Dh u (m_aval hg) ?_ (m_setS u
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp hs) hg)
    unfold procC
    refine measurable_to_bool ?_
    have hc : Measurable (fun p => (((g p).c u + aval (g p) : ℕ) : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) (m_aval hg))
    have : (fun p => decide (τ + (g p).e u < (((g p).c u + aval (g p) : ℕ) : ℝ) + p.2.1))
        ⁻¹' {true} = {p | τ + (g p).e u < (((g p).c u + aval (g p) : ℕ) : ℝ) + p.2.1} := by
      ext; simp
    rw [this]
    exact measurableSet_lt (((measurable_pi_apply u).comp (m_e.comp hg)).const_add τ)
      (hc.add (measurable_fst.comp measurable_snd))
  cases o with
  | eta u => exact m_setEta u (measurable_fst.comp measurable_snd) hg
  | skip u r =>
    refine m_br D Dh u measurable_const ?_ (m_setS u measurable_const hg)
    unfold skipC
    have hL : Measurable (fun p : AS × (ℝ × ℝ) => r - p.1.s u) :=
      (measurable_of_countable (fun n : ℕ => r - n)).comp
        ((measurable_pi_apply u).comp (m_s.comp hg))
    have hp : Measurable (fun p : AS × (ℝ × ℝ) => p0val τ ε (p.1.e u) (p.1.c u)) :=
      m_p0 τ ε ((measurable_pi_apply u).comp (m_e.comp hg))
        ((measurable_pi_apply u).comp (m_c.comp hg))
    refine measurable_to_bool ?_
    have : (fun p : AS × (ℝ × ℝ) => decide (0 < r - p.1.s u ∧
          geomOfUniform (p0val τ ε (p.1.e u) (p.1.c u)) p.2.2 ≤ r - p.1.s u)) ⁻¹' {true}
        = {p | 0 < r - p.1.s u} ∩
          {p | geomOfUniform (p0val τ ε (p.1.e u) (p.1.c u)) p.2.2 ≤ r - p.1.s u} := by
      ext; simp
    rw [this]
    exact (hL (MeasurableSet.of_discrete (s := {n | 0 < n}))).inter
      (meas_geom hp (measurable_snd.comp measurable_snd) hL)
  | procA u v => exact key u _ (m_pre u v hg)
  | procB v => exact key v _ hg

/-! ### The two kernels agree -/

noncomputable def μN (c : ℕ) : Measure (ℝ × ℝ) :=
  (laplace (if c = 0 then 2 / ε else 4 / ε)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

lemma μN_prob (hε : 0 < ε) (c : ℕ) : IsProbabilityMeasure (μN ε c) := by
  have : IsProbabilityMeasure (laplace (if c = 0 then 2 / ε else 4 / ε)) := by
    split <;> exact NodeStableProj.Dev.Lap.lap_prob _ (by positivity)
  unfold μN; infer_instance

def AOp.isEta : AOp → Bool
  | .eta _ => true
  | _ => false

lemma kernel_eq (hε : 0 < ε) (o : AOp) (c : ℕ) (hc : c = 0 ↔ o.isEta = true) (σ : AS)
    (ψ : AS → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ x, ψ (tstep D Dh τ ε o x σ) ∂(volume : Measure unitInterval)
      = ∫⁻ x, ψ (nstep D Dh τ ε o x σ) ∂μN ε c := by
  have h2 : 0 < 2 / ε := by positivity
  have h4 : 0 < 4 / ε := by positivity
  have := NodeStableProj.Dev.Lap.lap_prob _ h2
  have := NodeStableProj.Dev.Lap.lap_prob _ h4
  have := μN_prob ε hε c
  have hm : Measurable (fun x => ψ (nstep D Dh τ ε o x σ)) :=
    hψ.comp ((m_nstep D Dh τ ε o).comp (measurable_const.prodMk measurable_id))
  have proc : ∀ (u : ℕ) (σ' : AS),
      ∫⁻ x : unitInterval, ψ (gstep D Dh τ ε u (aval σ') 1 (σ'.s u + 1) x σ') =
      ∫⁻ x, ψ (nstepP D Dh τ u x σ')
        ∂((laplace (4 / ε)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    intro u σ'
    set F : Bool → ℝ≥0∞ := fun b => ψ (br D Dh u (aval σ') b
      { σ' with s := Function.update σ'.s u (σ'.s u + 1) }) with hF
    have hp := p0val_mem τ ε (σ'.e u) hε (σ'.c u + aval σ')
    have hq : qval (p0val τ ε (σ'.e u) (σ'.c u + aval σ')) 1
        = p0val τ ε (σ'.e u) (σ'.c u + aval σ') := by
      rw [qval_eq _ hp.2]; ring
    have hl : ∫⁻ x : unitInterval, ψ (gstep D Dh τ ε u (aval σ') 1 (σ'.s u + 1) x σ')
        = ∫⁻ x : unitInterval, F (decide ((x : ℝ)
            ≤ p0val τ ε (σ'.e u) (σ'.c u + aval σ'))) := by
      refine lintegral_congr fun x => ?_
      unfold gstep; rw [hq]
    have hm1 : MeasurableSet {x : unitInterval |
        (x : ℝ) ≤ p0val τ ε (σ'.e u) (σ'.c u + aval σ')} :=
      measurableSet_le measurable_subtype_coe measurable_const
    have hm2 : MeasurableSet {ξ : ℝ |
        τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ} :=
      measurableSet_lt measurable_const (measurable_const.add measurable_id)
    have hr : ∫⁻ x, ψ (nstepP D Dh τ u x σ')
          ∂((laplace (4 / ε)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        = ∫⁻ ξ, F (decide (τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ))
            ∂laplace (4 / ε) := by
      have hmF : Measurable (fun ξ => F (decide
          (τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ))) := by
        refine (measurable_of_countable F).comp (measurable_to_bool ?_)
        have : (fun ξ => decide (τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ)) ⁻¹' {true}
            = {ξ : ℝ | τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ} := by ext; simp
        rw [this]; exact hm2
      exact (measurePreserving_fst (μ := laplace (4 / ε))
        (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hmF
    rw [hl, hr, int_dec volume (fun x : unitInterval =>
        (x : ℝ) ≤ p0val τ ε (σ'.e u) (σ'.c u + aval σ')) hm1 F,
      int_dec (laplace (4 / ε)) (fun ξ => τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ) hm2 F,
      unif_le _ hp.1.le hp.2.le, lap_p0 τ ε _ hε]
    rfl
  cases o with
  | eta u =>
    have hc0 : c = 0 := hc.2 rfl
    subst hc0
    have hmy : Measurable (fun y => ψ (setEta u y σ)) :=
      hψ.comp (m_setEta u measurable_id measurable_const)
    have hr : ∫⁻ x, ψ (nstep D Dh τ ε (.eta u) x σ) ∂μN ε 0
        = ∫⁻ y, ψ (setEta u y σ) ∂laplace (2 / ε) := by
      unfold μN
      rw [if_pos rfl]
      exact (measurePreserving_fst (μ := laplace (2 / ε))
        (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hmy
    rw [hr, ← map_lapInv _ h2, lintegral_map hmy (measurable_lapInv _)]
    rfl
  | skip u r =>
    have hc0 : c ≠ 0 := fun h => by have := hc.1 h; simp [AOp.isEta] at this
    set L := r - σ.s u with hL
    set F : Bool → ℝ≥0∞ := fun b => ψ (br D Dh u 0 b
      { σ with s := Function.update σ.s u r }) with hF
    set p := p0val τ ε (σ.e u) (σ.c u) with hpdef
    have hp : 0 < p ∧ p < 1 := p0val_mem τ ε (σ.e u) hε (σ.c u)
    have hq : qval p L = 1 - (1 - p) ^ L := qval_eq _ hp.2 L
    have hq0 : 0 ≤ qval p L := by
      rw [hq]; have := pow_le_one₀ (n := L) (a := 1 - p) (by linarith) (by linarith); linarith
    have hq1 : qval p L ≤ 1 := by
      rw [hq]; have := pow_nonneg (a := 1 - p) (by linarith) L; linarith
    have hl : ∫⁻ x : unitInterval, ψ (tstep D Dh τ ε (.skip u r) x σ)
        = ∫⁻ x : unitInterval, F (decide ((x : ℝ) ≤ qval p L)) := rfl
    have hm1 : MeasurableSet {x : unitInterval | (x : ℝ) ≤ qval p L} :=
      measurableSet_le measurable_subtype_coe measurable_const
    have hm2 : MeasurableSet {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} :=
      (MeasurableSet.const _).inter (meas_geom measurable_const measurable_id measurable_const)
    have hmF : Measurable (fun U => F (decide (0 < L ∧ geomOfUniform p U ≤ L))) := by
      refine (measurable_of_countable F).comp (measurable_to_bool ?_)
      have : (fun U => decide (0 < L ∧ geomOfUniform p U ≤ L)) ⁻¹' {true}
          = {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} := by ext; simp
      rw [this]; exact hm2
    have hr : ∫⁻ x, ψ (nstep D Dh τ ε (.skip u r) x σ) ∂μN ε c
        = ∫⁻ U, F (decide (0 < L ∧ geomOfUniform p U ≤ L))
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      unfold μN
      rw [if_neg hc0]
      exact (measurePreserving_snd (μ := laplace (4 / ε))
        (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hmF
    have hmeas : (volume.restrict (Set.Icc (0 : ℝ) 1)) {U | 0 < L ∧ geomOfUniform p U ≤ L}
        = ENNReal.ofReal (qval p L) := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · have e : {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} = ∅ := by
          ext; simp [h0]
        rw [e, hq, h0]; simp
      · have e : {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} = {U | geomOfUniform p U ≤ L} := by
          ext; simp [h0]
        rw [e, hq, unif_geom p hp.1 hp.2.le L h0]
    rw [hl, hr, int_dec volume (fun x : unitInterval => (x : ℝ) ≤ qval p L) hm1 F,
      int_dec _ (fun U => 0 < L ∧ geomOfUniform p U ≤ L) hm2 F, unif_le _ hq0 hq1, hmeas]
  | procA u v =>
    have hc0 : c ≠ 0 := fun h => by have := hc.1 h; simp [AOp.isEta] at this
    unfold μN
    rw [if_neg hc0]
    exact proc u (pre u v σ)
  | procB v =>
    have hc0 : c ≠ 0 := fun h => by have := hc.1 h; simp [AOp.isEta] at this
    unfold μN
    rw [if_neg hc0]
    exact proc v σ

noncomputable def Kt : List AOp → (AS → ℝ≥0∞) → AS → ℝ≥0∞
  | [], φ, σ => φ σ
  | o :: os, φ, σ => ∫⁻ x : unitInterval, Kt os φ (tstep D Dh τ ε o x σ)

noncomputable def Kn : List AOp → (ℕ → ℕ) → (AS → ℝ≥0∞) → AS → ℝ≥0∞
  | [], _, φ, σ => φ σ
  | o :: os, k, φ, σ =>
      ∫⁻ x, Kn os (Function.update k o.vtx (k o.vtx + 1)) φ (nstep D Dh τ ε o x σ)
        ∂μN ε (k o.vtx)

/-- Each operation is the first one on its vertex exactly when it draws the threshold noise. -/
def WF : List AOp → (ℕ → ℕ) → Prop
  | [], _ => True
  | o :: os, k => (k o.vtx = 0 ↔ o.isEta = true) ∧ WF os (Function.update k o.vtx (k o.vtx + 1))

lemma m_Kn (hε : 0 < ε) (os : List AOp) (φ : AS → ℝ≥0∞) (hφ : Measurable φ) :
    ∀ k, Measurable (Kn D Dh τ ε os k φ) := by
  induction os with
  | nil => intro _; exact hφ
  | cons o os ih =>
    intro k
    have := μN_prob ε hε (k o.vtx)
    exact Measurable.lintegral_prod_right' (ν := μN ε (k o.vtx))
      ((ih _).comp (m_nstep D Dh τ ε o))

lemma Kt_eq_Kn (hε : 0 < ε) (φ : AS → ℝ≥0∞) (hφ : Measurable φ) (os : List AOp) :
    ∀ k σ, WF os k → Kt D Dh τ ε os φ σ = Kn D Dh τ ε os k φ σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k σ h
    show ∫⁻ x : unitInterval, Kt D Dh τ ε os φ (tstep D Dh τ ε o x σ) = _
    rw [lintegral_congr fun x : unitInterval => ih _ (tstep D Dh τ ε o x σ) h.2]
    exact kernel_eq D Dh τ ε hε o (k o.vtx) h.1 σ _ (m_Kn D Dh τ ε hε os φ hφ _)

/-! ### Lazy sampling on both sides -/

open NodeStableProj.Dev.B1law in
noncomputable def tops (N : ℕ) : (os : List AOp) → (j : ℕ) → j + os.length = N →
    List (Op Unit (Fin N) unitInterval AS)
  | [], _, _ => []
  | o :: os, j, h =>
      ⟨((), ⟨j, by rw [List.length_cons] at h; omega⟩),
        fun _ σ x => tstep D Dh τ ε o x σ⟩ ::
        tops N os (j + 1) (by rw [List.length_cons] at h; omega)

open NodeStableProj.Dev.B1law

lemma tops_run (N : ℕ) (t : ℕ → unitInterval) (os : List AOp) :
    ∀ j h σ, run (tops D Dh τ ε N os j h) σ (fun _ i => t i) = trun D Dh τ ε t os j σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih => intro j h σ; exact ih _ _ _

lemma tops_mem (N : ℕ) (os : List AOp) :
    ∀ j h, ∀ z ∈ tops D Dh τ ε N os j h, j ≤ (z.i.2 : ℕ) ∧ ∃ o, z.F = fun _ σ
      (x : unitInterval) => tstep D Dh τ ε o x σ := by
  induction os with
  | nil => intro j h z hz; simp [tops] at hz
  | cons o os ih =>
    intro j h z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨le_rfl, o, rfl⟩
    · obtain ⟨a, b⟩ := ih _ _ z hz
      exact ⟨by omega, b⟩

lemma tops_nodup (N : ℕ) (os : List AOp) :
    ∀ j h, ((tops D Dh τ ε N os j h).map Op.i).Nodup := by
  induction os with
  | nil => intros; simp [tops]
  | cons o os ih =>
    intro j h
    simp only [tops, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih _ _⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    have := (tops_mem D Dh τ ε N os _ _ z hz).1
    rw [e] at this
    simp only at this
    omega

lemma tops_K (N : ℕ) (φ : AS → ℝ≥0∞) (ω : Unit → Fin N → unitInterval) (os : List AOp) :
    ∀ j h σ, K (fun _ : Fin N => (volume : Measure unitInterval)) (tops D Dh τ ε N os j h)
      (fun _ b => φ b) ω σ = Kt D Dh τ ε os φ σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro j h σ
    exact lintegral_congr fun x => ih _ _ _

lemma tape_map (N : ℕ) :
    MeasurePreserving (fun (t : ℕ → unitInterval) (_ : Unit) (i : Fin N) => t i) tapeLaw
      (Measure.pi fun _ : Unit => Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) := by
  have h1 : MeasurePreserving (fun (t : ℕ → unitInterval) (i : Fin N) => t i) tapeLaw
      (Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) := by
    have hm : Measurable (fun (t : ℕ → unitInterval) (i : Fin N) => t i) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    let s' : ℕ → Set unitInterval := fun n => if h : n < N then s ⟨n, h⟩ else univ
    have e : (fun (t : ℕ → unitInterval) (i : Fin N) => t i) ⁻¹' Set.univ.pi s
        = Set.pi (Finset.range N : Set ℕ) s' := by
      ext t
      simp only [Set.mem_preimage, Set.mem_pi, mem_univ, true_implies, Finset.coe_range,
        mem_Iio, s']
      constructor
      · intro h n hn; rw [dif_pos hn]; exact h ⟨n, hn⟩
      · intro h i; have := h i i.2; rwa [dif_pos i.2] at this
    rw [e]
    unfold tapeLaw
    rw [Measure.infinitePi_pi]
    · rw [Finset.prod_range]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [s']
    · intro n hn
      simp only [s', dif_pos (Finset.mem_range.1 hn)]
      exact hs _
  exact (MeasurePreserving.symm _ (measurePreserving_funUnique
    (Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) Unit)).comp h1

lemma tape_side (φ : AS → ℝ≥0∞) (hφ : Measurable φ) (os : List AOp) (σ : AS) :
    ∫⁻ t, φ (trun D Dh τ ε t os 0 σ) ∂tapeLaw = Kt D Dh τ ε os φ σ := by
  set N := os.length with hN
  set ops := tops D Dh τ ε N os 0 (by omega) with hops
  have hmem := tops_mem D Dh τ ε N os 0 (by omega)
  have hm : ∀ z ∈ ops, OpMeas z := by
    intro z hz
    obtain ⟨_, o, e⟩ := hmem z hz
    unfold OpMeas
    rw [e]
    exact (m_tstep D Dh τ ε o).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hrm : Measurable (fun ω => φ (run ops σ ω)) :=
    hφ.comp (run_meas ops hm (fun _ => σ) measurable_const)
  have h1 : ∫⁻ t, φ (trun D Dh τ ε t os 0 σ) ∂tapeLaw
      = ∫⁻ ω, φ (run ops σ ω) ∂B1law.P (ι := Unit)
          (fun _ : Fin N => (volume : Measure unitInterval)) := by
    unfold B1law.P
    rw [← (tape_map N).lintegral_comp hrm]
    refine lintegral_congr fun t => ?_
    rw [hops, tops_run]
  have hF : ∀ o ∈ ops, ∀ o' ∈ ops, Ind o.i o'.F := by
    intro o _ o' ho' ω x
    obtain ⟨_, a, e⟩ := hmem o' ho'
    rw [e]
  rw [h1, lazy (fun _ : Fin N => (volume : Measure unitInterval)) ops hm (fun _ b => φ b)
    (hφ.comp measurable_snd) (fun _ => σ) measurable_const (tops_nodup D Dh τ ε N os _ _) hF
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
  rw [hops]
  simp only [tops_K]
  have : IsProbabilityMeasure (B1law.P (ι := Unit)
      (fun _ : Fin N => (volume : Measure unitInterval))) := by
    unfold B1law.P; infer_instance
  rw [lintegral_const, measure_univ, mul_one]

/-! The noise side. -/

def bumpk (k : ℕ → ℕ) (u : ℕ) : ℕ → ℕ := Function.update k u (k u + 1)

noncomputable def nrun (ν : ℕ → ℕ → ℝ × ℝ) : List AOp → (ℕ → ℕ) → AS → AS
  | [], _, σ => σ
  | o :: os, k, σ =>
      nrun ν os (bumpk k o.vtx) (nstep D Dh τ ε o (ν o.vtx (k o.vtx)) σ)

def cnt (u : ℕ) (os : List AOp) : ℕ := os.countP fun o => decide (o.vtx = u)

lemma cnt_cons (u : ℕ) (o : AOp) (os : List AOp) :
    cnt u (o :: os) = cnt u os + if o.vtx = u then 1 else 0 := by
  unfold cnt; rw [List.countP_cons]; simp

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

def cd (u j : ℕ) : ↥V × Fin M :=
  (if h : u ∈ V then ⟨u, h⟩ else u0, if h : j < M then ⟨j, h⟩ else ⟨0, hM⟩)

noncomputable def nops : List AOp → (ℕ → ℕ) → List (Op ↥V (Fin M) (ℝ × ℝ) AS)
  | [], _ => []
  | o :: os, k =>
      ⟨cd u0 hM o.vtx (k o.vtx), fun _ σ x => nstep D Dh τ ε o x σ⟩ ::
        nops os (bumpk k o.vtx)

/-- Every coordinate used stays inside the noise space. -/
def Fits (V : Finset ℕ) (M : ℕ) (os : List AOp) (k : ℕ → ℕ) : Prop :=
  (∀ o ∈ os, o.vtx ∈ V) ∧ ∀ u ∈ V, k u + cnt u os ≤ M

lemma Fits.tail {o : AOp} {os : List AOp} {k : ℕ → ℕ} (h : Fits V M (o :: os) k) :
    Fits V M os (bumpk k o.vtx) ∧ o.vtx ∈ V ∧ k o.vtx < M := by
  have ho := h.1 o List.mem_cons_self
  have h2 := h.2 o.vtx ho
  rw [cnt_cons, if_pos rfl] at h2
  refine ⟨⟨fun a ha => h.1 a (List.mem_cons_of_mem _ ha), fun u hu => ?_⟩, ho, by omega⟩
  have := h.2 u hu
  rw [cnt_cons] at this
  unfold bumpk
  by_cases e : o.vtx = u
  · subst e; rw [Function.update_self]; rw [if_pos rfl] at this; omega
  · rw [Function.update_of_ne (Ne.symm e)]; rw [if_neg e] at this; omega

lemma cd_inj {u j u' j' : ℕ} (hu : u ∈ V) (hj : j < M) (hu' : u' ∈ V) (hj' : j' < M)
    (e : cd u0 hM u j = cd u0 hM u' j') : u = u' ∧ j = j' := by
  unfold cd at e
  rw [dif_pos hu, dif_pos hj, dif_pos hu', dif_pos hj'] at e
  simpa using e

lemma nops_mem (os : List AOp) : ∀ k, Fits V M os k → ∀ z ∈ nops D Dh τ ε u0 hM os k,
    (∃ u j, z.i = cd u0 hM u j ∧ u ∈ V ∧ j < M ∧ k u ≤ j) ∧
    ∃ o, z.F = fun _ σ x => nstep D Dh τ ε o x σ := by
  induction os with
  | nil => intro k _ z hz; simp [nops] at hz
  | cons o os ih =>
    intro k h z hz
    obtain ⟨ht, hv, hlt⟩ := h.tail
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨⟨o.vtx, k o.vtx, rfl, hv, hlt, le_rfl⟩, o, rfl⟩
    · obtain ⟨⟨u, j, e, hu, hj, hk⟩, hF⟩ := ih _ ht z hz
      refine ⟨⟨u, j, e, hu, hj, le_trans ?_ hk⟩, hF⟩
      unfold bumpk
      by_cases e' : u = o.vtx
      · subst e'; rw [Function.update_self]; omega
      · rw [Function.update_of_ne e']

lemma nops_nodup (os : List AOp) : ∀ k, Fits V M os k →
    ((nops D Dh τ ε u0 hM os k).map Op.i).Nodup := by
  induction os with
  | nil => intros; simp [nops]
  | cons o os ih =>
    intro k h
    obtain ⟨ht, hv, hlt⟩ := h.tail
    simp only [nops, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih _ ht⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    obtain ⟨⟨u, j, e', hu, hj, hk⟩, _⟩ := nops_mem D Dh τ ε u0 hM os _ ht z hz
    obtain ⟨a, b⟩ := cd_inj u0 hM hu hj hv hlt (e'.symm.trans e)
    subst a b
    simp [bumpk] at hk

lemma nops_run (os : List AOp) (ν : ℕ → ℕ → ℝ × ℝ) (ω : ↥V → Fin M → ℝ × ℝ)
    (hν : ∀ u ∈ V, ∀ j < M, ν u j = ω (cd u0 hM u j).1 (cd u0 hM u j).2) :
    ∀ k σ, Fits V M os k →
      run (nops D Dh τ ε u0 hM os k) σ ω = nrun D Dh τ ε ν os k σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k σ h
    obtain ⟨ht, hv, hlt⟩ := h.tail
    show run (nops D Dh τ ε u0 hM os (bumpk k o.vtx))
        (nstep D Dh τ ε o (ω (cd u0 hM o.vtx (k o.vtx)).1 (cd u0 hM o.vtx (k o.vtx)).2) σ) ω
      = nrun D Dh τ ε ν os (bumpk k o.vtx) (nstep D Dh τ ε o (ν o.vtx (k o.vtx)) σ)
    rw [← hν _ hv _ hlt]
    exact ih _ _ ht

lemma nops_K (μ : Fin M → Measure (ℝ × ℝ)) (hμ : ∀ j, μ j = μN ε j)
    (φ : AS → ℝ≥0∞) (ω : ↥V → Fin M → ℝ × ℝ) (os : List AOp) : ∀ k σ, Fits V M os k →
    K μ (nops D Dh τ ε u0 hM os k) (fun _ b => φ b) ω σ = Kn D Dh τ ε os k φ σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k σ h
    obtain ⟨ht, hv, hlt⟩ := h.tail
    have e : μ (cd u0 hM o.vtx (k o.vtx)).2 = μN ε (k o.vtx) := by
      rw [hμ]; unfold cd; rw [dif_pos hlt]
    show ∫⁻ x, K μ (nops D Dh τ ε u0 hM os (bumpk k o.vtx)) (fun _ b => φ b) ω
        (nstep D Dh τ ε o x σ) ∂μ (cd u0 hM o.vtx (k o.vtx)).2 = _
    rw [e]
    exact lintegral_congr fun x => ih _ _ ht

lemma noise_side (hε : 0 < ε) (φ : AS → ℝ≥0∞) (hφ : Measurable φ) (os : List AOp) (σ : AS)
    (k : ℕ → ℕ) (h : Fits V M os k) :
    ∫⁻ ω, φ (run (nops D Dh τ ε u0 hM os k) σ ω)
        ∂(Measure.pi fun _ : ↥V => Measure.pi fun j : Fin M => μN ε j)
      = Kn D Dh τ ε os k φ σ := by
  have : ∀ j : Fin M, IsProbabilityMeasure (μN ε j) := fun j => μN_prob ε hε j
  set ops := nops D Dh τ ε u0 hM os k with hops
  have hmem := nops_mem D Dh τ ε u0 hM os k h
  have hm : ∀ z ∈ ops, OpMeas z := by
    intro z hz
    obtain ⟨_, o, e⟩ := hmem z hz
    unfold OpMeas
    rw [e]
    exact (m_nstep D Dh τ ε o).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hF : ∀ o ∈ ops, ∀ o' ∈ ops, Ind o.i o'.F := by
    intro o _ o' ho' ω x
    obtain ⟨_, a, e⟩ := hmem o' ho'
    rw [e]
  have := lazy (fun j : Fin M => μN ε j) ops hm (fun _ b => φ b)
    (hφ.comp measurable_snd) (fun _ => σ) measurable_const (nops_nodup D Dh τ ε u0 hM os k h)
    hF (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  unfold B1law.P at this
  rw [this, hops]
  simp only [nops_K D Dh τ ε u0 hM (fun j : Fin M => μN ε j) (fun _ => rfl) φ _ os k σ h]
  rw [lintegral_const, measure_univ, mul_one]

lemma nrun_meas (os : List AOp) (σ : AS) (k : ℕ → ℕ) (h : Fits V M os k) :
    Measurable (fun ω : ↥V → Fin M → ℝ × ℝ => run (nops D Dh τ ε u0 hM os k) σ ω) := by
  refine run_meas _ (fun z hz => ?_) (fun _ => σ) measurable_const
  obtain ⟨_, o, e⟩ := nops_mem D Dh τ ε u0 hM os k h z hz
  unfold OpMeas
  rw [e]
  exact (m_nstep D Dh τ ε o).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

end

end NodeStableProj.Dev.Prog
end

section
open MeasureTheory

namespace NodeStableProj.Dev.L36
open NodeStableProj.Main PrivLearn.Generic NodeStableProj.Dev.Lap

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 < p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := hp
  exact ⟨huv, hu, hv⟩

lemma lexPairs_nodup (V : Finset ℕ) : (lexPairs V).Nodup := by
  unfold lexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (f := fun v : ℕ => (_, v)) (fun x y h => by simpa using h)
    exact (Finset.sort_nodup _ _).filter _
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x _ y _ hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have := congrArg Prod.fst hw
    simp only at this
    exact hxy this.symm

end NodeStableProj.Dev.L36
end

section
/-! Lemma B.1 (sorted input): the program has the output law of Algorithm 5 and runs in linear
time. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main PrivLearn.Generic NodeStableProj.Dev.B1law

/-! ### The greedy fallback rule -/

noncomputable def Fg (Dh : ℕ) (G : Graph) : Graph :=
  G.withEdges (toE (greedy Dh (lexEdges G)).2)

lemma toE_append (l : List (ℕ × ℕ)) (u v : ℕ) :
    toE (l ++ [(u, v)]) = insert s(u, v) (toE l) := by
  unfold toE
  rw [List.map_append, List.toFinset_append, List.map_singleton, List.toFinset_cons,
    List.toFinset_nil, Finset.union_comm]
  rfl

lemma mem_lexPairs (V : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ lexPairs V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := NodeStableProj.Dev.L36.lexPairs_lt V p h
    exact ⟨b, c, a⟩
  · rintro ⟨a, b, c⟩
    unfold lexPairs
    rw [List.mem_flatMap]
    refine ⟨p.1, (Finset.mem_sort _).2 a, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, List.mem_filter.2 ⟨(Finset.mem_sort _).2 b, by simpa using c⟩, rfl⟩

lemma mem_lexEdges (G : Graph) (p : ℕ × ℕ) :
    p ∈ lexEdges G ↔ (p.1 ∈ G.V ∧ p.2 ∈ G.V ∧ p.1 < p.2) ∧ s(p.1, p.2) ∈ G.E := by
  unfold lexEdges
  rw [List.mem_filter, mem_lexPairs, decide_eq_true_eq]

lemma lexEdges_nodup (G : Graph) : (lexEdges G).Nodup :=
  (NodeStableProj.Dev.L36.lexPairs_nodup G.V).filter _

lemma card_filter_insert (H : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (u : ℕ) (he : e ∉ H) :
    ((insert e H).filter (fun x => u ∈ x)).card =
      (H.filter (fun x => u ∈ x)).card + (if u ∈ e then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases hu : u ∈ e
  · rw [if_pos hu, if_pos hu, Finset.card_insert_of_notMem (by simp [he])]
  · rw [if_neg hu, if_neg hu]; simp

structure GI (Dh : ℕ) (done : List (ℕ × ℕ)) (g : (ℕ → ℕ) × List (ℕ × ℕ)) : Prop where
  sub : ∀ p ∈ g.2, p ∈ done
  deg : ∀ w, g.1 w = ((toE g.2).filter (fun e => w ∈ e)).card
  le : ∀ w, g.1 w ≤ Dh
  full : ∀ p ∈ done, p ∉ g.2 → Dh ≤ g.1 p.1 ∨ Dh ≤ g.1 p.2

lemma GI_step (Dh : ℕ) (done : List (ℕ × ℕ)) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (p : ℕ × ℕ)
    (h : GI Dh done g) (hp : p ∉ done) (hlt : p.1 < p.2) (hdone : ∀ q ∈ done, q.1 < q.2) :
    GI Dh (done ++ [p]) (gstepG Dh g p) := by
  unfold gstepG
  by_cases hc : g.1 p.1 < Dh ∧ g.1 p.2 < Dh
  swap
  · rw [if_neg hc]
    refine ⟨fun q hq => List.mem_append_left _ (h.sub q hq), h.deg, h.le, fun q hq hn => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact h.full q hq hn
    · rw [List.mem_singleton] at hq
      subst hq; omega
  rw [if_pos hc]
  have hne : p.1 ≠ p.2 := hlt.ne
  have hfresh : s(p.1, p.2) ∉ toE g.2 := by
    intro hm
    simp only [toE, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨q, hq, e⟩ := hm
    have hqd := h.sub q hq
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
    · exact hp (by rwa [show p = q from Prod.ext a.symm b.symm])
    · have := hdone q hqd; omega
  have hmono : ∀ w, g.1 w ≤ Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2
      (g.1 p.2 + 1) w := by
    intro w
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self]; omega
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self]; omega
    rw [Function.update_of_ne h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (h.sub q hq)
    · exact List.mem_append_right _ hq
  · intro w
    show Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1) w = _
    rw [show toE (g.2 ++ [p]) = insert s(p.1, p.2) (toE g.2) from toE_append _ _ _,
      card_filter_insert _ _ _ hfresh, ← h.deg w]
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self, if_pos (Sym2.mem_mk_right _ _)]
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self, if_pos (Sym2.mem_mk_left _ _)]
    rw [Function.update_of_ne h1, if_neg (by rw [Sym2.mem_iff]; tauto), add_zero]
  · intro w
    show Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1) w ≤ Dh
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self]; omega
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self]; omega
    rw [Function.update_of_ne h1]; exact h.le w
  · intro q hq hn
    simp only [List.mem_append, List.mem_singleton, not_or] at hq hn
    rcases hq with hq | hq
    · rcases h.full q hq hn.1 with a | a
      · exact Or.inl (a.trans (hmono _))
      · exact Or.inr (a.trans (hmono _))
    · exact absurd hq hn.2

lemma GI_fold (Dh : ℕ) (suf : List (ℕ × ℕ)) :
    ∀ done g, GI Dh done g → (done ++ suf).Nodup → (∀ q ∈ done ++ suf, q.1 < q.2) →
      GI Dh (done ++ suf) (suf.foldl (gstepG Dh) g) := by
  induction suf with
  | nil => intro done g h _ _; simpa using h
  | cons p suf ih =>
    intro done g h nd hlt
    have e : done ++ p :: suf = (done ++ [p]) ++ suf := by simp
    rw [e] at nd hlt ⊢
    refine ih _ _ (GI_step Dh done g p h ?_ (hlt p (by simp)) (fun q hq => hlt q (by simp [hq])))
      nd hlt
    intro hp
    have := (List.nodup_append.1 (List.nodup_append.1 nd).1).2.2 p hp p (by simp)
    exact this rfl

lemma greedy_GI (Dh : ℕ) (G : Graph) : GI Dh (lexEdges G) (greedy Dh (lexEdges G)) := by
  have h0 : GI Dh [] ((fun _ => 0), []) :=
    ⟨by simp, by simp [toE], by simp, by simp⟩
  have := GI_fold Dh (lexEdges G) [] _ h0 (by simpa using lexEdges_nodup G)
    (fun q hq => ((mem_lexEdges G q).1 (by simpa using hq)).1.2.2)
  simpa [greedy] using this

lemma toE_sub (G : Graph) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p ∈ lexEdges G) :
    ∀ e ∈ toE l, e ∈ G.E := by
  intro e he
  simp only [toE, List.mem_toFinset, List.mem_map] at he
  obtain ⟨q, hq, rfl⟩ := he
  exact ((mem_lexEdges G q).1 (h q hq)).2

lemma we_E (G : Graph) (F : Finset (Sym2 ℕ)) (h : ∀ e ∈ F, e ∈ G.E) : (G.withEdges F).E = F :=
  Finset.filter_true_of_mem h

lemma Fg_rule (Dh : ℕ) : IsFallbackRule Dh (Fg Dh) := by
  intro G
  have hI := greedy_GI Dh G
  have hE : (Fg Dh G).E = toE (greedy Dh (lexEdges G)).2 := we_E _ _ (toE_sub G _ hI.sub)
  have hdeg : ∀ w, (Fg Dh G).deg w = (greedy Dh (lexEdges G)).1 w := by
    intro w; unfold Graph.deg; rw [hE, hI.deg w]
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · rw [hE]; exact fun e he => toE_sub G _ hI.sub e he
  · intro u _
    rw [hdeg]; exact_mod_cast hI.le u
  · intro e he hne
    rw [hE] at hne
    have key : ∀ a b : ℕ, a < b → s(a, b) = e → ∃ x ∈ e, (Dh : ℝ) < ((Fg Dh G).deg x : ℝ) + 1 := by
      intro a b hab hab'
      have hq : (a, b) ∈ lexEdges G := by
        rw [mem_lexEdges]
        refine ⟨⟨?_, ?_, hab⟩, by rw [hab']; exact he⟩
        · exact G.edge_subset e he a (by rw [← hab']; exact Sym2.mem_mk_left _ _)
        · exact G.edge_subset e he b (by rw [← hab']; exact Sym2.mem_mk_right _ _)
      have hn : (a, b) ∉ (greedy Dh (lexEdges G)).2 := by
        intro h
        apply hne
        simp only [toE, List.mem_toFinset, List.mem_map]
        exact ⟨(a, b), h, hab'⟩
      rcases hI.full _ hq hn with h | h
      · refine ⟨a, by rw [← hab']; exact Sym2.mem_mk_left _ _, ?_⟩
        rw [hdeg]
        have : (Dh : ℝ) ≤ ((greedy Dh (lexEdges G)).1 a : ℝ) := by exact_mod_cast h
        linarith
      · refine ⟨b, by rw [← hab']; exact Sym2.mem_mk_right _ _, ?_⟩
        rw [hdeg]
        have : (Dh : ℝ) ≤ ((greedy Dh (lexEdges G)).1 b : ℝ) := by exact_mod_cast h
        linarith
    have hl := G.loopless e he
    induction e with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hl
      rcases lt_or_gt_of_ne hl with h | h
      · exact key a b h rfl
      · exact key b a h Sym2.eq_swap

/-! ### Algorithm 5 against the noise-driven abstract algorithm -/

section corr
variable (D Dh : ℕ) (εt : ℝ) (V : Finset ℕ) (ν : ℕ → ℕ → ℝ × ℝ)

structure Rel (st : Alg5State) (σ : AS) (k : ℕ → ℕ) : Prop where
  c : ∀ w ∈ V, (st.det w).count = (σ.c w : ℝ)
  f : ∀ w ∈ V, (st.det w).flag = σ.f w
  s : ∀ w ∈ V, (st.det w).s = σ.s w
  ops : ∀ w ∈ V, (st.det w).ops + 1 = k w
  e : ∀ w ∈ V, σ.e w = (ν w 0).1
  H : st.H = toE σ.H
  bad : st.bad = σ.bad

lemma br_H (u a : ℕ) (b : Bool) (σ : AS) : (br D Dh u a b σ).H = σ.H := by
  unfold br; split <;> rfl

lemma br_a (u a : ℕ) (b : Bool) (σ : AS) : (br D Dh u a b σ).a = σ.a := by
  unfold br; split <;> rfl

lemma rel_apply (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u : ℕ) (hu : u ∈ V)
    (g : FFDetector → FFDetector) (a s' : ℕ) (b : Bool)
    (hops : (g (st.det u)).ops = (st.det u).ops + 1) (hs : (g (st.det u)).s = s')
    (hc : (g (st.det u)).count
      = if (st.det u).flag then (st.det u).count else (st.det u).count + a)
    (hf : (g (st.det u)).flag = if (st.det u).flag then true else b) :
    Rel V ν (st.apply D Dh u g)
      (br D Dh u a b { σ with s := Function.update σ.s u s' }) (bumpk k u) := by
  have hdet : ∀ w, (st.apply D Dh u g).det w = if w = u then g (st.det u) else st.det w := by
    intro w; unfold Alg5State.apply; simp only [Function.update_apply]
  have hbad : (st.apply D Dh u g).bad
      = (st.bad || badStep D Dh (st.det u).toDetector (g (st.det u)).toDetector) := rfl
  have hHst : (st.apply D Dh u g).H = st.H := rfl
  have hfu := h.f u hu
  have hcu := h.c u hu
  have hbk : ∀ w ∈ V, ((st.apply D Dh u g).det w).ops + 1 = bumpk k u w := by
    intro w hw
    rw [hdet]
    unfold bumpk
    by_cases e : w = u
    · subst e; rw [if_pos rfl, Function.update_self, hops, h.ops w hw]
    · rw [if_neg e, Function.update_of_ne e, h.ops w hw]
  have hss : ∀ w ∈ V, ((st.apply D Dh u g).det w).s = Function.update σ.s u s' w := by
    intro w hw
    rw [hdet]
    by_cases e : w = u
    · subst e; rw [if_pos rfl, Function.update_self, hs]
    · rw [if_neg e, Function.update_of_ne e, h.s w hw]
  by_cases hflag : σ.f u = true
  · have hbr : br D Dh u a b { σ with s := Function.update σ.s u s' }
        = { σ with s := Function.update σ.s u s' } := by
      unfold br; exact if_pos hflag
    rw [hbr]
    have hd : (st.det u).flag = true := hfu.trans hflag
    rw [hd] at hc hf
    simp only [if_true] at hc hf
    refine ⟨?_, ?_, hss, hbk, h.e, hHst.trans h.H, ?_⟩
    · intro w hw
      rw [hdet]
      by_cases e : w = u
      · subst e; rw [if_pos rfl, hc]; exact hcu
      · rw [if_neg e]; exact h.c w hw
    · intro w hw
      rw [hdet]
      by_cases e : w = u
      · subst e; rw [if_pos rfl, hf]; exact hflag.symm
      · rw [if_neg e]; exact h.f w hw
    · rw [hbad]
      have : badStep D Dh (st.det u).toDetector (g (st.det u)).toDetector = false := by
        simp [badStep, FFDetector.toDetector, hd, hf]
      rw [this, Bool.or_false]; exact h.bad
  · have hflag' : σ.f u = false := by simpa using hflag
    have hd : (st.det u).flag = false := hfu.trans hflag'
    rw [hd] at hc hf
    simp only [Bool.false_eq_true, if_false] at hc hf
    have hbr : br D Dh u a b { σ with s := Function.update σ.s u s' }
        = AS.mk σ.e (Function.update σ.c u (σ.c u + a)) (Function.update σ.f u b)
          (Function.update σ.s u s') σ.H σ.a
          (σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a))) := by
      unfold br; exact if_neg hflag
    rw [hbr]
    have hc' : (g (st.det u)).count = ((σ.c u + a : ℕ) : ℝ) := by
      rw [hc, hcu]; push_cast; ring
    refine ⟨?_, ?_, hss, hbk, h.e, hHst.trans h.H, ?_⟩
    · intro w hw
      rw [hdet]
      show _ = ((Function.update σ.c u (σ.c u + a) w : ℕ) : ℝ)
      by_cases e : w = u
      · subst e; rw [if_pos rfl, Function.update_self, hc']
      · rw [if_neg e, Function.update_of_ne e]; exact h.c w hw
    · intro w hw
      rw [hdet]
      show _ = Function.update σ.f u b w
      by_cases e : w = u
      · subst e; rw [if_pos rfl, Function.update_self, hf]
      · rw [if_neg e, Function.update_of_ne e]; exact h.f w hw
    · rw [hbad]
      show _ = (σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a)))
      have e1 : ((σ.c u + a : ℕ) : ℝ) < (D : ℝ) ↔ σ.c u + a < D := Nat.cast_lt
      have e2 : (Dh : ℝ) ≤ ((σ.c u + a : ℕ) : ℝ) ↔ Dh ≤ σ.c u + a := Nat.cast_le
      have : badStep D Dh (st.det u).toDetector (g (st.det u)).toDetector
          = ((b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a))) := by
        simp only [badStep, FFDetector.toDetector, hd, hf, hc', true_and, e1, e2]
        cases b <;> simp
      rw [this, h.bad, Bool.or_assoc]

variable (hε : 0 < εt)
include hε

lemma rel_skip (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u : ℕ) (hu : u ∈ V)
    (r : ℕ) :
    Rel V ν (st.apply D Dh u (FFDetector.skipTo (((D : ℝ) + Dh) / 2) εt (ν u) r))
      (nstep D Dh (((D : ℝ) + Dh) / 2) εt (.skip u r) (ν u (k u)) σ) (bumpk k u) := by
  set d := st.det u with hd
  have hops : d.ops + 1 = k u := h.ops u hu
  have hs : d.s = σ.s u := h.s u hu
  have hp : (laplace (4 / εt) {x | ((D : ℝ) + Dh) / 2 + (ν u 0).1 < d.count + x}).toReal
      = p0val (((D : ℝ) + Dh) / 2) εt (σ.e u) (σ.c u) := by
    rw [h.e u hu, show d.count = (σ.c u : ℝ) from h.c u hu, lap_p0 _ _ _ hε,
      ENNReal.toReal_ofReal]
    · rfl
    · exact (p0val_mem (((D : ℝ) + Dh) / 2) εt (ν u 0).1 hε (σ.c u)).1.le
  refine rel_apply D Dh V ν st σ k h u hu _ 0 r _ ?_ ?_ ?_ ?_
  all_goals rw [← hd]
  all_goals unfold FFDetector.skipTo
  all_goals dsimp only
  · split <;> rfl
  · split <;> rfl
  · split <;> simp
  · by_cases hc : d.flag = false ∧ d.s < r
    · rw [if_pos hc]
      simp only [hc.1, Bool.false_eq_true, if_false]
      unfold skipC
      rw [hp, hops, ← hs]
      have : 0 < r - d.s := by omega
      simp [this]
    · rw [if_neg hc]
      by_cases hfl : d.flag = true
      · simp [hfl]
      · have hfl' : d.flag = false := by simpa using hfl
        have : r - σ.s u = 0 := by
          rw [← hs]
          have : ¬ d.s < r := fun h' => hc ⟨hfl', h'⟩
          omega
        simp [hfl', skipC, this]

omit hε in
lemma rel_proc (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u : ℕ) (hu : u ∈ V) :
    Rel V ν (st.apply D Dh u (FFDetector.process (((D : ℝ) + Dh) / 2) (ν u) ((aval σ : ℕ) : ℝ)))
      (nstepP D Dh (((D : ℝ) + Dh) / 2) u (ν u (k u)) σ) (bumpk k u) := by
  set d := st.det u with hd
  have hops : d.ops + 1 = k u := h.ops u hu
  have hs : d.s = σ.s u := h.s u hu
  refine rel_apply D Dh V ν st σ k h u hu _ (aval σ) (σ.s u + 1) _ ?_ ?_ ?_ ?_
  all_goals rw [← hd]
  all_goals unfold FFDetector.process
  all_goals dsimp only
  · split <;> rfl
  · split <;> simp [hs]
  · by_cases hfl : d.flag = false
    · simp [hfl]
    · have : d.flag = true := by simpa using hfl
      simp [this]
  · by_cases hfl : d.flag = false
    · rw [if_pos hfl]
      simp only [hfl, Bool.false_eq_true, if_false]
      unfold procC
      rw [hops, h.e u hu, show d.count = (σ.c u : ℝ) from h.c u hu, Nat.cast_add]
    · have : d.flag = true := by simpa using hfl
      simp [this]

lemma rel_edge (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u v : ℕ)
    (hu : u ∈ V) (hv : v ∈ V) (huv : u < v) (rest : List AOp) :
    ∃ σ' k', Rel V ν (alg5Step D Dh εt ν st (u, v)) σ' k' ∧
      nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (edgeOps (u, v) ++ rest) k σ
        = nrun D Dh (((D : ℝ) + Dh) / 2) εt ν rest k' σ' ∧
      (∀ p ∈ σ'.H, p ∈ σ.H ∨ p = (u, v)) := by
  set τ := ((D : ℝ) + Dh) / 2 with hτ
  have e1 : piPos u v = v - 1 := by unfold piPos; rw [if_neg (by omega)]
  have e2 : piPos v u = u := by unfold piPos; rw [if_pos huv]
  have h1 := rel_skip D Dh εt V ν hε st σ k h u hu (v - 1)
  set σ1 := nstep D Dh τ εt (.skip u (v - 1)) (ν u (k u)) σ with hσ1
  set k1 := bumpk k u with hk1
  have h2 := rel_skip D Dh εt V ν hε _ σ1 k1 h1 v hv u
  set σ2 := nstep D Dh τ εt (.skip v u) (ν v (k1 v)) σ1 with hσ2
  set k2 := bumpk k1 v with hk2
  set st2 := (st.apply D Dh u (FFDetector.skipTo τ εt (ν u) (v - 1))).apply D Dh v
    (FFDetector.skipTo τ εt (ν v) u) with hst2
  have hadd : (!(st2.det u).flag && !(st2.det v).flag) = (pre u v σ2).a := by
    rw [h2.f u hu, h2.f v hv]; rfl
  set st3 : Alg5State := { st2 with
    H := if (pre u v σ2).a then insert s(u, v) st2.H else st2.H } with hst3
  have h3 : Rel V ν st3 (pre u v σ2) k2 := by
    refine ⟨h2.c, h2.f, h2.s, h2.ops, h2.e, ?_, h2.bad⟩
    show (if (pre u v σ2).a then insert s(u, v) st2.H else st2.H) = toE (pre u v σ2).H
    rw [h2.H]
    show _ = toE (if (!σ2.f u && !σ2.f v) then σ2.H ++ [(u, v)] else σ2.H)
    show (if (!σ2.f u && !σ2.f v) then _ else _) = _
    split
    · rw [toE_append]
    · rfl
  have h4 := rel_proc D Dh V ν st3 (pre u v σ2) k2 h3 u hu
  set σ4 := nstepP D Dh τ u (ν u (k2 u)) (pre u v σ2) with hσ4
  have h5 := rel_proc D Dh V ν _ σ4 (bumpk k2 u) h4 v hv
  have ha4 : aval σ4 = aval (pre u v σ2) := by
    unfold aval; rw [hσ4]; unfold nstepP; rw [br_a]
  rw [ha4] at h5
  have hstep : alg5Step D Dh εt ν st (u, v)
      = (st3.apply D Dh u (FFDetector.process τ (ν u) ((aval (pre u v σ2) : ℕ) : ℝ))).apply
          D Dh v (FFDetector.process τ (ν v) ((aval (pre u v σ2) : ℕ) : ℝ)) := by
    have ea : ((aval (pre u v σ2) : ℕ) : ℝ) = if (pre u v σ2).a then 1 else 0 := by
      unfold aval; split <;> simp
    rw [ea, hst3]
    unfold alg5Step
    simp only [e1, e2, ← hτ]
    rw [← hst2, hadd]
  refine ⟨_, _, hstep ▸ h5, rfl, ?_⟩
  intro p hp
  have H1 : σ1.H = σ.H := by rw [hσ1]; exact br_H _ _ _ _ _ _
  have H2 : σ2.H = σ.H := by rw [hσ2]; exact (br_H _ _ _ _ _ _).trans H1
  have H4 : σ4.H = (pre u v σ2).H := by rw [hσ4]; exact br_H _ _ _ _ _ _
  have hp' : p ∈ (pre u v σ2).H := by
    rw [← H4]
    have hp2 : p ∈ (nstepP D Dh τ v (ν v (bumpk k2 u v)) σ4).H := hp
    unfold nstepP at hp2
    rwa [br_H] at hp2
  change p ∈ (if (!σ2.f u && !σ2.f v) then σ2.H ++ [(u, v)] else σ2.H) at hp'
  split at hp'
  · rcases List.mem_append.1 hp' with h | h
    · exact Or.inl (H2 ▸ h)
    · exact Or.inr (List.mem_singleton.1 h)
  · exact Or.inl (H2 ▸ hp')

lemma rel_edges (L l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2)
    (hlL : ∀ p ∈ l, p ∈ L) (rest : List AOp) :
    ∀ st σ k, Rel V ν st σ k → (∀ p ∈ σ.H, p ∈ L) →
      ∃ σ' k', Rel V ν (l.foldl (alg5Step D Dh εt ν) st) σ' k' ∧
        nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (l.flatMap edgeOps ++ rest) k σ
          = nrun D Dh (((D : ℝ) + Dh) / 2) εt ν rest k' σ' ∧ (∀ p ∈ σ'.H, p ∈ L) := by
  induction l with
  | nil => intro st σ k h hH; exact ⟨σ, k, h, rfl, hH⟩
  | cons p l ih =>
    intro st σ k h hH
    obtain ⟨a, b, c⟩ := hl p List.mem_cons_self
    obtain ⟨σ1, k1, h1, e1, H1⟩ := rel_edge D Dh εt V ν hε st σ k h p.1 p.2 a b c
      (l.flatMap edgeOps ++ rest)
    obtain ⟨σ2, k2, h2, e2, H2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun q hq => hlL q (List.mem_cons_of_mem _ hq)) _ σ1 k1 h1 (fun q hq => by
        rcases H1 q hq with h | h
        · exact hH q h
        · exact h ▸ hlL p List.mem_cons_self)
    refine ⟨σ2, k2, h2, ?_, H2⟩
    rw [List.flatMap_cons, List.append_assoc]
    exact e1.trans e2

lemma rel_fin (n : ℕ) (vs : List ℕ) (hvs : ∀ u ∈ vs, u ∈ V) :
    ∀ st σ k, Rel V ν st σ k →
      ∃ σ' k', Rel V ν (vs.foldl (fun s u => s.apply D Dh u
          (FFDetector.skipTo (((D : ℝ) + Dh) / 2) εt (ν u) n)) st) σ' k' ∧
        nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (vs.map fun u => AOp.skip u n) k σ = σ' ∧
        σ'.H = σ.H := by
  induction vs with
  | nil => intro st σ k h; exact ⟨σ, k, h, rfl, rfl⟩
  | cons u vs ih =>
    intro st σ k h
    have h1 := rel_skip D Dh εt V ν hε st σ k h u (hvs u List.mem_cons_self) n
    obtain ⟨σ2, k2, h2, e2, H2⟩ := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) _ _ _ h1
    exact ⟨σ2, k2, h2, e2, H2.trans (br_H _ _ _ _ _ _)⟩

omit hε in
lemma nrun_eta (τ ε : ℝ) (rest : List AOp) (vs : List ℕ) (nd : vs.Nodup) :
    ∀ (σ : AS) (k : ℕ → ℕ), (∀ u ∈ vs, k u = 0) →
      ∃ σ' k', nrun D Dh τ ε ν (vs.map AOp.eta ++ rest) k σ = nrun D Dh τ ε ν rest k' σ' ∧
        (∀ w, k' w = if w ∈ vs then 1 else k w) ∧
        (∀ w, σ'.e w = if w ∈ vs then (ν w 0).1 else σ.e w) ∧
        (∀ w, σ'.s w = if w ∈ vs then 1 else σ.s w) ∧
        σ'.c = σ.c ∧ σ'.f = σ.f ∧ σ'.H = σ.H ∧ σ'.bad = σ.bad := by
  induction vs with
  | nil => intro σ k _; exact ⟨σ, k, rfl, by simp, by simp, by simp, rfl, rfl, rfl, rfl⟩
  | cons u vs ih =>
    intro σ k hk
    rw [List.nodup_cons] at nd
    have hk0 := hk u List.mem_cons_self
    obtain ⟨σ', k', e, hk', he, hs, hc, hf, hH, hb⟩ :=
      ih nd.2 (setEta u (ν u 0).1 σ) (bumpk k u) (fun w hw => by
        have : w ≠ u := fun h => nd.1 (h ▸ hw)
        unfold bumpk
        rw [Function.update_of_ne this]
        exact hk w (List.mem_cons_of_mem _ hw))
    refine ⟨σ', k', ?_, ?_, ?_, ?_, hc, hf, hH, hb⟩
    · rw [← e]
      show nrun D Dh τ ε ν (vs.map AOp.eta ++ rest) (bumpk k u)
        (setEta u (ν u (k u)).1 σ) = _
      rw [hk0]
    · intro w
      rw [hk']
      unfold bumpk
      by_cases hw : w = u
      · subst hw; rw [if_neg nd.1, Function.update_self, hk0, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hw]; simp [hw]
    · intro w
      rw [he]
      show (if w ∈ vs then _ else Function.update σ.e u (ν u 0).1 w) = _
      by_cases hw : w = u
      · subst hw; rw [if_neg nd.1, Function.update_self, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hw]; simp [hw]
    · intro w
      rw [hs]
      show (if w ∈ vs then _ else Function.update σ.s u 1 w) = _
      by_cases hw : w = u
      · subst hw; rw [if_neg nd.1, Function.update_self, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hw]; simp [hw]

end corr

lemma sort_Icc (n : ℕ) : (Finset.Icc 1 n).sort (· ≤ ·) = List.range' 1 n := by
  have h : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
    ext w
    rw [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  rw [← h]
  exact (List.toFinset_sort (· ≤ ·) List.nodup_range').2 List.pairwise_le_range'

/-- Algorithm 5 is the noise-driven abstract algorithm. -/
lemma alg5_eq (D Dh n : ℕ) (εt : ℝ) (hε : 0 < εt) (F : Graph → Graph) (G : Graph)
    (hV : G.V = Finset.Icc 1 n) (ν : ℕ → ℕ → ℝ × ℝ) :
    let σ := nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (aops n (lexEdges G)) (fun _ => 0) AS.init
    (∀ p ∈ σ.H, p ∈ lexEdges G) ∧
    alg5Out D Dh εt F G ν = if σ.bad then F G else G.withEdges (toE σ.H) := by
  intro σ
  have hmem : ∀ w, w ∈ List.range' 1 n ↔ w ∈ G.V := by
    intro w; rw [hV, List.mem_range'_1, Finset.mem_Icc]; omega
  obtain ⟨σ0, k0, e0, hk, he, hs, hc, hf, hH, hb⟩ :=
    nrun_eta D Dh ν (((D : ℝ) + Dh) / 2) εt
      ((lexEdges G).flatMap edgeOps ++ (List.range' 1 n).map fun u => AOp.skip u n)
      (List.range' 1 n) List.nodup_range' AS.init (fun _ => 0) (fun _ _ => rfl)
  have h0 : Rel G.V ν Alg5State.init σ0 k0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w _; rw [hc]; simp [Alg5State.init, FFDetector.init, AS.init]
    · intro w _; rw [hf]; rfl
    · intro w hw; rw [hs, if_pos ((hmem w).2 hw)]; rfl
    · intro w hw; rw [hk, if_pos ((hmem w).2 hw)]; rfl
    · intro w hw; rw [he, if_pos ((hmem w).2 hw)]
    · rw [hH]; rfl
    · rw [hb]; rfl
  obtain ⟨σ1, k1, h1, e1, H1⟩ := rel_edges D Dh εt G.V ν hε (lexEdges G) (lexEdges G)
    (fun p hp => ((mem_lexEdges G p).1 hp).1) (fun _ h => h)
    ((List.range' 1 n).map fun u => AOp.skip u n) _ σ0 k0 h0 (by rw [hH]; simp [AS.init])
  obtain ⟨σ2, k2, h2, e2, H2⟩ := rel_fin D Dh εt G.V ν hε n (List.range' 1 n)
    (fun w hw => (hmem w).1 hw) _ σ1 k1 h1
  have hσ : σ = σ2 := by
    show nrun _ _ _ _ _ (aops n (lexEdges G)) _ _ = _
    unfold aops
    rw [e0, e1, e2]
  rw [hσ]
  refine ⟨H2 ▸ H1, ?_⟩
  have hsort : G.V.sort (· ≤ ·) = List.range' 1 n := by rw [hV, sort_Icc]
  have hcard : G.V.card = n := by rw [hV, Nat.card_Icc]; omega
  unfold alg5Out
  simp only [hsort, hcard]
  rw [h2.bad, h2.H]

/-! ### The operation list fits the noise space -/

def foldk (os : List AOp) (k : ℕ → ℕ) : ℕ → ℕ := os.foldl (fun k o => bumpk k o.vtx) k

lemma WF_append (a b : List AOp) : ∀ k, WF a k → WF b (foldk a k) → WF (a ++ b) k := by
  induction a with
  | nil => intro k _ h; exact h
  | cons o a ih => intro k h h'; exact ⟨h.1, ih _ h.2 h'⟩

lemma foldk_apply (os : List AOp) : ∀ k u, foldk os k u = k u + cnt u os := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k u
    show foldk os (bumpk k o.vtx) u = _
    rw [ih, cnt_cons]
    unfold bumpk
    by_cases h : o.vtx = u
    · subst h; rw [Function.update_self, if_pos rfl]; omega
    · rw [Function.update_of_ne (Ne.symm h), if_neg h]; omega

lemma WF_eta (vs : List ℕ) (nd : vs.Nodup) : ∀ k : ℕ → ℕ, (∀ u ∈ vs, k u = 0) →
    WF (vs.map AOp.eta) k := by
  induction vs with
  | nil => intros; trivial
  | cons u vs ih =>
    intro k hk
    rw [List.nodup_cons] at nd
    refine ⟨⟨fun _ => rfl, fun _ => hk u List.mem_cons_self⟩, ih nd.2 _ (fun w hw => ?_)⟩
    have : w ≠ u := fun h => nd.1 (h ▸ hw)
    show Function.update k u (k u + 1) w = 0
    rw [Function.update_of_ne this]
    exact hk w (List.mem_cons_of_mem _ hw)

lemma WF_rest (os : List AOp) : ∀ k : ℕ → ℕ, (∀ o ∈ os, o.isEta = false ∧ k o.vtx ≠ 0) →
    WF os k := by
  induction os with
  | nil => intros; trivial
  | cons o os ih =>
    intro k h
    obtain ⟨h1, h2⟩ := h o List.mem_cons_self
    refine ⟨⟨fun h' => absurd h' h2, fun h' => by rw [h1] at h'; simp at h'⟩, ih _ (fun a ha => ?_)⟩
    obtain ⟨a1, a2⟩ := h a (List.mem_cons_of_mem _ ha)
    refine ⟨a1, ?_⟩
    show Function.update k o.vtx (k o.vtx + 1) a.vtx ≠ 0
    rw [Function.update_apply]; split <;> omega

lemma rest_ops (n : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) :
    ∀ o ∈ l.flatMap edgeOps ++ (List.range' 1 n).map (fun u => AOp.skip u n),
      o.isEta = false ∧ o.vtx ∈ Finset.Icc 1 n := by
  intro o ho
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨p, hp, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨a, b, c⟩ := hl p hp
    simp only [edgeOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, Finset.mem_Icc.2 (by simp only [AOp.vtx]; omega)⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range'_1] at hu
    exact ⟨rfl, Finset.mem_Icc.2 (by simp only [AOp.vtx]; omega)⟩

lemma cnt_eta (u : ℕ) (vs : List ℕ) : cnt u (vs.map AOp.eta) = vs.count u := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    rw [List.map_cons, cnt_cons, ih, List.count_cons]
    simp only [AOp.vtx, beq_iff_eq]
    by_cases h : w = u <;> simp [h]

lemma cnt_skip (u n : ℕ) (vs : List ℕ) :
    cnt u (vs.map fun w => AOp.skip w n) = vs.count u := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    rw [List.map_cons, cnt_cons, ih, List.count_cons]
    simp only [AOp.vtx, beq_iff_eq]
    by_cases h : w = u <;> simp [h]

lemma cnt_edges (u : ℕ) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.1 < p.2) :
    cnt u (l.flatMap edgeOps)
      = 2 * (l.filter fun p => decide (p.1 = u ∨ p.2 = u)).length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold cnt at ih' ⊢
    rw [List.flatMap_cons, List.countP_append, ih', List.filter_cons]
    by_cases h1 : p.1 = u
    · have h2 : ¬ p.2 = u := by omega
      simp [edgeOps, AOp.vtx, h1, h2, List.countP_cons]; omega
    · by_cases h2 : p.2 = u
      · simp [edgeOps, AOp.vtx, h1, h2, List.countP_cons]; omega
      · simp [edgeOps, AOp.vtx, h1, h2, List.countP_cons]

lemma deg_le (n u : ℕ) (hu : u ∈ Finset.Icc 1 n) (l : List (ℕ × ℕ)) (nd : l.Nodup)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) :
    (l.filter fun p => decide (p.1 = u ∨ p.2 = u)).length ≤ n - 1 := by
  set t := l.filter fun p => decide (p.1 = u ∨ p.2 = u) with ht
  have hmem : ∀ p ∈ t, p ∈ l ∧ (p.1 = u ∨ p.2 = u) := by
    intro p hp
    rw [ht, List.mem_filter, decide_eq_true_eq] at hp
    exact hp
  have ndm : (t.map fun p => if p.1 = u then p.2 else p.1).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb e => ?_) (nd.filter _)
    obtain ⟨a1, a2⟩ := hmem a ha
    obtain ⟨b1, b2⟩ := hmem b hb
    have := hl a a1
    have := hl b b1
    refine Prod.ext ?_ ?_ <;> split_ifs at e <;> omega
  have hsub : (t.map fun p => if p.1 = u then p.2 else p.1).toFinset
      ⊆ (Finset.Icc 1 n).erase u := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    obtain ⟨a1, a2⟩ := hmem p hp
    have := hl p a1
    rw [Finset.mem_erase, Finset.mem_Icc]
    split_ifs <;> omega
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup ndm, List.length_map, Finset.card_erase_of_mem hu,
    Nat.card_Icc] at this
  omega

lemma aops_fits (n : ℕ) (l : List (ℕ × ℕ)) (nd : l.Nodup)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) :
    Fits (Finset.Icc 1 n) (2 * n + 1) (aops n l) (fun _ => 0) ∧ WF (aops n l) (fun _ => 0) := by
  have hr : ∀ w, w ∈ List.range' 1 n ↔ w ∈ Finset.Icc 1 n := by
    intro w; rw [List.mem_range'_1, Finset.mem_Icc]; omega
  refine ⟨⟨fun o ho => ?_, fun u hu => ?_⟩, ?_⟩
  · unfold aops at ho
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
      exact (hr u).1 hu
    · exact (rest_ops n l hl o ho).2
  · have c1 : (List.range' 1 n).count u = 1 :=
      List.count_eq_one_of_mem List.nodup_range' ((hr u).2 hu)
    have h1 : cnt u (aops n l) = cnt u ((List.range' 1 n).map AOp.eta)
        + (cnt u (l.flatMap edgeOps)
          + cnt u ((List.range' 1 n).map fun w => AOp.skip w n)) := by
      unfold aops cnt
      rw [List.countP_append, List.countP_append]
    rw [h1, cnt_eta, cnt_skip, c1, cnt_edges u l (fun p hp => (hl p hp).2.1)]
    have d1 := deg_le n u hu l nd hl
    have d2 := (Finset.mem_Icc.1 hu)
    show 0 + _ ≤ _
    omega
  · unfold aops
    refine WF_append _ _ _ (WF_eta _ List.nodup_range' _ (fun _ _ => rfl))
      (WF_rest _ _ (fun o ho => ?_))
    obtain ⟨a, b⟩ := rest_ops n l hl o ho
    refine ⟨a, ?_⟩
    rw [foldk_apply, cnt_eta]
    have : 0 < (List.range' 1 n).count o.vtx := List.count_pos_iff.2 ((hr _).2 b)
    omega

/-! ### The two laws -/

/-- The output of the abstract algorithm as a program output. -/
def outO (Dh : ℕ) (l : List (ℕ × ℕ)) (σ : AS) : EdgeOutput := some (outE Dh l σ)

lemma meas_outO (Dh : ℕ) (l : List (ℕ × ℕ)) : Measurable (outO Dh l) := by
  have : Measurable (fun p : List (ℕ × ℕ) × Bool =>
      (show EdgeOutput from some (if p.2 then toE (greedy Dh l).2 else toE p.1))) :=
    measurable_of_countable _
  exact this.comp (m_H.prodMk m_bad)

lemma law_eq (D Dh n : ℕ) (εt : ℝ) (hε : 0 < εt) (G : Graph) (hV : G.V = Finset.Icc 1 n) :
    tapeLaw.map (fun t => outO Dh (lexEdges G)
        (trun D Dh (((D : ℝ) + Dh) / 2) εt t (aops n (lexEdges G)) 0 AS.init))
      = (alg5Law D Dh εt (Fg Dh) G).map edgeOutput := by
  set l := lexEdges G with hldef
  set τ := ((D : ℝ) + Dh) / 2 with hτ
  have hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n := by
    intro p hp
    obtain ⟨⟨a, b, c⟩, _⟩ := (mem_lexEdges G p).1 hp
    rw [hV, Finset.mem_Icc] at a b
    omega
  obtain ⟨hfits, hwf⟩ := aops_fits n l (lexEdges_nodup G) hl
  rw [← hV] at hfits
  have hcard : G.V.card = n := by rw [hV, Nat.card_Icc]; omega
  -- the tape side is measurable
  have htm : Measurable (fun t => trun D Dh τ εt t (aops n l) 0 AS.init) := by
    set N := (aops n l).length with hN
    have hm : ∀ z ∈ tops D Dh τ εt N (aops n l) 0 (by omega), OpMeas z := by
      intro z hz
      obtain ⟨_, o, e⟩ := tops_mem D Dh τ εt N (aops n l) 0 (by omega) z hz
      unfold OpMeas
      rw [e]
      exact (m_tstep D Dh τ εt o).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have := (run_meas _ hm (fun _ => AS.init) measurable_const).comp (tape_map N).measurable
    have e : (fun t => trun D Dh τ εt t (aops n l) 0 AS.init)
        = (fun ω => run (tops D Dh τ εt N (aops n l) 0 (by omega)) AS.init ω) ∘
          (fun (t : ℕ → unitInterval) (_ : Unit) (i : Fin N) => t i) := by
      funext t
      exact (tops_run D Dh τ εt N t (aops n l) 0 (by omega) AS.init).symm
    rw [e]; exact this
  have hom := meas_outO Dh l
  refine Measure.ext fun A hA => ?_
  set φ : AS → ℝ≥0∞ := fun σ => A.indicator 1 (outO Dh l σ) with hφdef
  have hφ : Measurable φ := (measurable_const.indicator hA).comp hom
  have law : ∀ {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) (g : Ω → AS), Measurable g →
      m.map (fun ω => outO Dh l (g ω)) A = ∫⁻ ω, φ (g ω) ∂m := by
    intro Ω _ m g hg
    have hfm : Measurable (fun ω => outO Dh l (g ω)) := hom.comp hg
    rw [Measure.map_apply hfm hA, ← lintegral_indicator_one (hfm hA)]
    refine lintegral_congr fun ω => ?_
    rfl
  have L : tapeLaw.map (fun t => outO Dh l (trun D Dh τ εt t (aops n l) 0 AS.init)) A
      = Kt D Dh τ εt (aops n l) φ AS.init := by
    rw [law _ _ htm]
    exact tape_side D Dh τ εt φ hφ (aops n l) AS.init
  rw [L]
  have hM : 0 < 2 * n + 1 := by omega
  have hnoise : noise5Law εt G.V
      = Measure.pi fun _ : ↥G.V => Measure.pi fun c : Fin (2 * G.V.card + 1) => μN εt c := rfl
  have houtG : ∀ ω : ℕ → ℕ → ℝ × ℝ,
      edgeOutput (alg5Out D Dh εt (Fg Dh) G ω)
        = outO Dh l (nrun D Dh τ εt ω (aops n l) (fun _ => 0) AS.init) := by
    intro ω
    obtain ⟨hsub, e⟩ := alg5_eq D Dh n εt hε (Fg Dh) G hV ω
    rw [← hldef, ← hτ] at hsub e
    rw [e]
    unfold edgeOutput outO outE
    congr 1
    split
    · exact we_E _ _ (toE_sub G _ (greedy_GI Dh G).sub)
    · exact we_E _ _ (toE_sub G _ hsub)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hV0 : G.V = ∅ := by rw [hV, hn]; rfl
    have hl0 : l = [] := by
      rw [hldef]; simp [lexEdges, lexPairs, hV0]
    have hops : aops n l = [] := by rw [hl0, hn]; rfl
    have hprob : IsProbabilityMeasure (noise5Law εt G.V) := by
      have : ∀ c : Fin (2 * G.V.card + 1), IsProbabilityMeasure (μN εt c) :=
        fun c => μN_prob εt hε c
      rw [hnoise]; infer_instance
    have hconst : (fun ν : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
        alg5Out D Dh εt (Fg Dh) G (extendNoise5 ν))
        = fun _ => alg5Out D Dh εt (Fg Dh) G (fun _ _ => (0, 0)) := by
      funext ν
      have : extendNoise5 ν = fun _ _ => (0, 0) := by
        funext u c
        unfold extendNoise5
        rw [dif_neg (by rw [hV0]; simp)]
      rw [this]
    unfold alg5Law
    rw [hconst, Measure.map_const, measure_univ, one_smul,
      Measure.map_dirac' (measurable_from_top), Measure.dirac_apply' _ hA, houtG, hops]
    rfl
  have u0 : ↥G.V := ⟨1, by rw [hV, Finset.mem_Icc]; omega⟩
  have hfits' : Fits G.V (2 * G.V.card + 1) (aops n l) (fun _ => 0) := by rw [hcard]; exact hfits
  have hM' : 0 < 2 * G.V.card + 1 := by omega
  have hrun : ∀ ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ,
      edgeOutput (alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω))
        = outO Dh l (run (nops D Dh τ εt u0 hM' (aops n l) (fun _ => 0)) AS.init ω) := by
    intro ω
    rw [houtG]
    congr 1
    refine (nops_run D Dh τ εt u0 hM' (aops n l) (extendNoise5 ω) ω (fun u hu j hj => ?_)
      _ _ hfits').symm
    unfold extendNoise5 cd
    rw [dif_pos hu, dif_pos hj, dif_pos hu, dif_pos hj]
  have hrm := nrun_meas D Dh τ εt u0 hM' (aops n l) AS.init (fun _ => 0) hfits'
  have halg : Measurable (fun ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
      alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω)) := by
    have hg : Measurable (fun p : List (ℕ × ℕ) × Bool =>
        if p.2 then Fg Dh G else G.withEdges (toE p.1)) := measurable_of_countable _
    have e : (fun ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
          alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω))
        = (fun σ : AS => if σ.bad then Fg Dh G else G.withEdges (toE σ.H)) ∘
          (fun ω => run (nops D Dh τ εt u0 hM' (aops n l) (fun _ => 0)) AS.init ω) := by
      funext ω
      obtain ⟨_, e⟩ := alg5_eq D Dh n εt hε (Fg Dh) G hV (extendNoise5 ω)
      rw [← hldef, ← hτ] at e
      rw [e, Function.comp_apply]
      rw [nops_run D Dh τ εt u0 hM' (aops n l) (extendNoise5 ω) ω (fun u hu j hj => by
        unfold extendNoise5 cd
        rw [dif_pos hu, dif_pos hj, dif_pos hu, dif_pos hj]) _ _ hfits']
    rw [e]
    exact (hg.comp (m_H.prodMk m_bad)).comp hrm
  have heo : Measurable edgeOutput := measurable_from_top
  unfold alg5Law
  rw [Measure.map_map heo halg]
  have e : edgeOutput ∘ (fun ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
        alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω))
      = fun ω => outO Dh l (run (nops D Dh τ εt u0 hM' (aops n l) (fun _ => 0)) AS.init ω) := by
    funext ω; exact hrun ω
  rw [e, law _ _ hrm, hnoise,
    noise_side D Dh τ εt u0 hM' hε φ hφ (aops n l) AS.init (fun _ => 0) hfits']
  exact Kt_eq_Kn D Dh τ εt hε φ hφ (aops n l) _ _ hwf

/-! ### The theorem -/

def okI : Instr → Prop
  | .core (.const _ value) => ∃ q : ℚ, value = (q : ℝ)
  | .core .accept => False
  | .core .reject => False
  | _ => True

def Ok (l : List Instr) : Prop := ∀ op ∈ l, okI op

lemma Ok_nil : Ok [] := fun _ h => absurd h List.not_mem_nil
lemma Ok_cons {a : Instr} {l : List Instr} (h : okI a) (h' : Ok l) : Ok (a :: l) :=
  List.forall_mem_cons.2 ⟨h, h'⟩
lemma Ok_append {a b : List Instr} (h : Ok a) (h' : Ok b) : Ok (a ++ b) :=
  List.forall_mem_append.2 ⟨h, h'⟩

lemma Ok_gblock (pc : ℕ) : Ok (gblock pc) := by
  unfold gblock
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_skipB (pc : ℕ) : Ok (skipB pc) := by
  unfold skipB
  refine Ok_append ?_ (Ok_gblock _)
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_procBk (pc : ℕ) : Ok (procBk pc) := by
  unfold procBk
  refine Ok_append ?_ (Ok_gblock _)
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_etaB (pc : ℕ) : Ok (etaB pc) := by
  unfold etaB
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_addBk (pc : ℕ) : Ok (addBk pc) := by
  unfold addBk
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_greedyBody (pc : ℕ) : Ok (greedyBody pc) := by
  unfold greedyBody
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_one {a : Instr} (h : okI a) : Ok [a] := Ok_cons h Ok_nil

lemma Ok_two {a b : Instr} (h : okI a) (h' : okI b) : Ok [a, b] := Ok_cons h (Ok_one h')

lemma Ok_prologue : Ok prologue := by
  unfold prologue
  refine Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial
    (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial
    (Ok_cons ⟨1, by simp⟩ (Ok_cons ⟨1 / 2, by simp⟩ (Ok_cons trivial (Ok_cons trivial
    (Ok_cons trivial (Ok_cons ⟨4, by simp⟩ (Ok_cons trivial (Ok_cons ⟨2, by simp⟩ ?_))))))))))))))))
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma final_of (P : Program) (s0 : State) (tape : ℕ → unitInterval) (m : ℕ)
    (h : (NodeStableProj.Main.run P tape s0 m).halted = true) :
    finalState P s0 tape = some (NodeStableProj.Main.run P tape s0 m) := by
  classical
  have hex : ∃ t, (NodeStableProj.Main.run P tape s0 t).halted = true := ⟨m, h⟩
  unfold finalState
  rw [dif_pos hex]
  congr 1
  have hstut : ∀ a b, (NodeStableProj.Main.run P tape s0 a).halted = true →
      NodeStableProj.Main.run P tape s0 (b + a) = NodeStableProj.Main.run P tape s0 a := by
    intro a b ha
    unfold NodeStableProj.Main.run at ha ⊢
    rw [Function.iterate_add_apply]
    have fix : ∀ st : State, st.halted = true → step P tape st = st := by
      intro st hst; unfold step; rw [if_pos hst]
    exact Function.iterate_fixed (fix _ ha) b
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ m := Nat.find_le h
  have := hstut _ (m - Nat.find hex) h1
  rw [Nat.sub_add_cancel h2] at this
  exact this.symm

end NodeStableProj.Dev.Prog
end

section
/-! A reusable bottom-up merge sort of integer pairs on the real RAM.

`sortB pc` sorts, lexicographically, the `m` pairs stored (two cells each) from address
`p[33]`, with `p[31] = 1`, `p[32] = 2`, `p[34] = 2 * m`, `p[35] = 2`.  It uses the memory from
`p[33]` upwards (one fresh buffer per pass), leaves every cell below `p[33]` unchanged, ends at
`pc + 52` with the sorted pairs from the (new) address `p[33]`, takes at most
`47 * m * clog 2 m + 1` steps, and writes only the pointer registers in `used`. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.ProgG
open NodeStableProj.Main SmaleNinth
open NodeStableProj.Dev.Prog

/-! ### Arrays of pairs -/

def Arr (I : ℤ → ℤ) (a : ℤ) : List (ℤ × ℤ) → Prop
  | [] => True
  | x :: l => I a = x.1 ∧ I (a + 1) = x.2 ∧ Arr I (a + 2) l

lemma Arr_append (I : ℤ → ℤ) (l1 l2 : List (ℤ × ℤ)) : ∀ a : ℤ,
    Arr I a (l1 ++ l2) ↔ Arr I a l1 ∧ Arr I (a + 2 * l1.length) l2 := by
  induction l1 with
  | nil => intro a; simp [Arr]
  | cons x l1 ih =>
    intro a
    have e : a + 2 + 2 * (l1.length : ℤ) = a + 2 * ((x :: l1).length : ℕ) := by
      rw [List.length_cons]; push_cast; ring
    simp only [List.cons_append, Arr, ih, e, and_assoc]

lemma Arr_congr {I I' : ℤ → ℤ} (l : List (ℤ × ℤ)) : ∀ a : ℤ,
    (∀ z, a ≤ z → z < a + 2 * l.length → I' z = I z) → Arr I a l → Arr I' a l := by
  induction l with
  | nil => intros; trivial
  | cons x l ih =>
    intro a h ⟨h1, h2, h3⟩
    have hl : ((x :: l).length : ℤ) = l.length + 1 := by simp
    refine ⟨?_, ?_, ih _ (fun z hz hz' => h z (by omega) (by omega)) h3⟩
    · rw [h a le_rfl (by omega), h1]
    · rw [h (a + 1) (by omega) (by omega), h2]

lemma Arr_of_get (I : ℤ → ℤ) (l : List (ℤ × ℤ)) : ∀ a : ℤ,
    (∀ j (h : j < l.length), I (a + 2 * j) = (l[j]).1 ∧ I (a + 2 * j + 1) = (l[j]).2) →
    Arr I a l := by
  induction l with
  | nil => intros; trivial
  | cons x l ih =>
    intro a h
    have h0 := h 0 (by simp)
    simp at h0
    refine ⟨h0.1, h0.2, ih _ (fun j hj => ?_)⟩
    have := h (j + 1) (by simpa using hj)
    have e : a + 2 * ((j + 1 : ℕ) : ℤ) = a + 2 + 2 * j := by push_cast; ring
    rw [e] at this
    simpa using this

lemma Arr_get (I : ℤ → ℤ) (l : List (ℤ × ℤ)) : ∀ a : ℤ, Arr I a l →
    ∀ j (h : j < l.length), I (a + 2 * j) = (l[j]).1 ∧ I (a + 2 * j + 1) = (l[j]).2 := by
  induction l with
  | nil => intro a _ j h; simp at h
  | cons x l ih =>
    intro a ⟨h1, h2, h3⟩ j hj
    cases j with
    | zero => simp [h1, h2]
    | succ j =>
      have := ih _ h3 j (by simpa using hj)
      have e : a + 2 * ((j + 1 : ℕ) : ℤ) = a + 2 + 2 * j := by push_cast; ring
      rw [e]
      simpa using this

/-! ### The registers -/

def used : List ℕ :=
  [31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63]

/-- Only registers in `used` may have changed. -/
def Fr (a b : ℕ → ℤ) : Prop := ∀ r, r ∉ used → b r = a r

lemma Fr.refl (a : ℕ → ℤ) : Fr a a := fun _ _ => rfl
lemma Fr.trans {a b c : ℕ → ℤ} (h : Fr a b) (h' : Fr b c) : Fr a c :=
  fun r hr => (h' r hr).trans (h r hr)
lemma Fr.upd {a b : ℕ → ℤ} (h : Fr a b) {q : ℕ} (v : ℤ) (hq : q ∈ used) :
    Fr a (Function.update b q v) := by
  intro r hr
  have e : r ≠ q := by rintro rfl; exact hr hq
  rw [Function.update_of_ne e, h r hr]

/-! ### The order -/

def leP (a b : ℤ × ℤ) : Bool := decide (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2)

lemma leP_trans (a b c : ℤ × ℤ) : leP a b = true → leP b c = true → leP a c = true := by
  simp only [leP, decide_eq_true_eq]; omega

lemma leP_total (a b : ℤ × ℤ) : (leP a b || leP b a) = true := by
  simp only [leP, Bool.or_eq_true, decide_eq_true_eq]; omega

lemma leP_antisymm (a b : ℤ × ℤ) : leP a b = true → leP b a = true → a = b := by
  simp only [leP, decide_eq_true_eq]
  intro h h'
  exact Prod.ext (by omega) (by omega)

def Srt (l : List (ℤ × ℤ)) : Prop := l.Pairwise (fun a b => leP a b = true)

/-! ### The code -/

def takeB (s pc0 : ℕ) : List Instr :=
  [ .iload 60 s, .istore 45 60, .padd 62 s 31, .iload 60 62, .padd 63 45 31, .istore 63 60,
    .padd s s 32, .padd 45 45 32, c_ (.pjle 31 31 pc0) ]

def cmpB (pc0 : ℕ) : List Instr :=
  [ c_ (.pjle 42 41 (pc0 + 14)), c_ (.pjle 44 43 (pc0 + 16)), .iload 60 41, .iload 61 43,
    c_ (.pjle 60 61 (pc0 + 6)), c_ (.pjle 31 31 (pc0 + 25)), c_ (.pjle 61 60 (pc0 + 8)),
    c_ (.pjle 31 31 (pc0 + 16)), .padd 62 41 31, .iload 60 62, .padd 62 43 31, .iload 61 62,
    c_ (.pjle 60 61 (pc0 + 16)), c_ (.pjle 31 31 (pc0 + 25)),
    c_ (.pjle 44 43 (pc0 + 34)), c_ (.pjle 31 31 (pc0 + 25)) ]

def mergeB (pc0 : ℕ) : List Instr := cmpB pc0 ++ (takeB 41 pc0 ++ takeB 43 pc0)

def sortB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 34 35 (pc + 52)), .padd 36 33 34, c_ (.pcopy 45 36), c_ (.pcopy 40 33) ] ++
  ([ c_ (.pjle 36 40 (pc + 49)), c_ (.pcopy 41 40), .padd 42 40 35,
     c_ (.pjle 42 36 (pc + 9)), c_ (.pcopy 42 36), c_ (.pcopy 43 42), .padd 44 42 35,
     c_ (.pjle 44 36 (pc + 13)), c_ (.pcopy 44 36) ] ++
  (mergeB (pc + 13) ++
  [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
    c_ (.pjle 31 31 pc) ]))

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### Merging -/

lemma take_spec (s pc0 : ℕ) (hs : s = 41 ∨ s = 43) (hP : At P pc (takeB s pc0))
    (x : ℤ × ℤ) (a o : ℤ) (h31 : Pt 31 = 1) (h32 : Pt 32 = 2) (hsv : Pt s = a)
    (h45 : Pt 45 = o) (hx1 : I a = x.1) (hx2 : I (a + 1) = x.2) (hao : a + 2 ≤ o) :
    To P t 9 (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
      st = mk pc0 R Pt' M I' cur ∧ Fr Pt Pt' ∧ Pt' s = a + 2 ∧ Pt' 45 = o + 2 ∧
      (∀ r, r ≠ s → r ≠ 45 → r < 60 → Pt' r = Pt r) ∧
      I' o = x.1 ∧ I' (o + 1) = x.2 ∧ (∀ z, z ≠ o → z ≠ o + 1 → I' z = I z)) := by
  have hsu : s ∈ used := by rcases hs with rfl | rfl <;> decide
  have s31 : s ≠ 31 := by omega
  have s32 : s ≠ 32 := by omega
  have s45 : s ≠ 45 := by omega
  have s60 : s ≠ 60 := by omega
  have s62 : s ≠ 62 := by omega
  have s63 : s ≠ 63 := by omega
  refine i_iload (hP 0 (by simp [takeB])) ?_
  refine i_istore (hP 1 (by simp [takeB])) ?_
  refine i_padd (hP 2 (by simp [takeB])) ?_
  refine i_iload (hP 3 (by simp [takeB])) ?_
  refine i_padd (hP 4 (by simp [takeB])) ?_
  refine i_istore (hP 5 (by simp [takeB])) ?_
  refine i_padd (hP 6 (by simp [takeB])) ?_
  refine i_padd (hP 7 (by simp [takeB])) ?_
  refine i_pjle_t (hP 8 (by simp [takeB])) le_rfl (To.done ?_)
  have n1 : a + 1 ≠ o := by omega
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((((Fr.refl Pt).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _
      (by decide))).upd _ hsu).upd _ (by decide)
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, hsv, h32]
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h32]
  · intro r h1 h2 h3
    have a1 : r ≠ 60 := by omega
    have a2 : r ≠ 62 := by omega
    have a3 : r ≠ 63 := by omega
    simp [Function.update_apply, h1, h2, a1, a2, a3]
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h31, hsv, hx1]
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h31, hsv, n1, hx2]
  · intro z h1 h2
    simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h31, h1, h2]

/-- Which side the comparison selects. -/
lemma cmp_spec {pc0 : ℕ} (hP : At P pc0 (cmpB pc0)) (x y : ℤ × ℤ) (a b : ℤ)
    (h31 : Pt 31 = 1) (h41 : Pt 41 = a) (h43 : Pt 43 = b) (hp : ¬ Pt 42 ≤ Pt 41)
    (hq : ¬ Pt 44 ≤ Pt 43) (hx1 : I a = x.1) (hx2 : I (a + 1) = x.2) (hy1 : I b = y.1)
    (hy2 : I (b + 1) = y.2) :
    To P t 14 (mk pc0 R Pt M I cur) (fun st => ∃ Pt',
      st = mk (if leP x y then pc0 + 16 else pc0 + 25) R Pt' M I cur ∧ Fr Pt Pt' ∧
      (∀ r, r < 60 → Pt' r = Pt r)) := by
  refine i_pjle_f (hP 0 (by simp [cmpB])) hp ?_
  refine i_pjle_f (hP 1 (by simp [cmpB])) hq ?_
  refine i_iload (hP 2 (by simp [cmpB])) ?_
  refine i_iload (hP 3 (by simp [cmpB])) ?_
  have key : ∀ (Pt' : ℕ → ℤ) (pc' : ℕ), Fr Pt Pt' → (∀ r, r < 60 → Pt' r = Pt r) →
      pc' = (if leP x y then pc0 + 16 else pc0 + 25) →
      ∃ Pt'', mk pc' R Pt' M I cur
        = mk (if leP x y then pc0 + 16 else pc0 + 25) R Pt'' M I cur ∧ Fr Pt Pt'' ∧
        (∀ r, r < 60 → Pt'' r = Pt r) :=
    fun Pt' pc' h1 h2 e => ⟨Pt', by rw [e], h1, h2⟩
  have F2 : Fr Pt (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) :=
    ((Fr.refl Pt).upd _ (by decide)).upd _ (by decide)
  have v60 : (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) 60 = x.1 := by
    simp [Function.update_apply, h41, hx1]
  have v61 : (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) 61 = y.1 := by
    simp [Function.update_apply, h43, hy1]
  have low : ∀ r, r < 60 → (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) r = Pt r := by
    intro r hr
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  generalize Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43)) = Q at F2 v60 v61 low ⊢
  by_cases c1 : x.1 ≤ y.1
  swap
  · refine To.mono (k := 1 + 1 + 0) ?_ (by omega)
    refine i_pjle_f (hP 4 (by simp [cmpB])) (by rw [v60, v61]; exact c1) ?_
    refine i_pjle_t (hP 5 (by simp [cmpB])) le_rfl (To.done ?_)
    refine key _ _ F2 low ?_
    rw [if_neg]; simp only [leP, decide_eq_true_eq]; omega
  by_cases c2 : y.1 ≤ x.1
  swap
  · refine To.mono (k := 1 + 1 + 1 + 0) ?_ (by omega)
    refine i_pjle_t (hP 4 (by simp [cmpB])) (by rw [v60, v61]; exact c1) ?_
    refine i_pjle_f (hP 6 (by simp [cmpB])) (by rw [v60, v61]; exact c2) ?_
    refine i_pjle_t (hP 7 (by simp [cmpB])) le_rfl (To.done ?_)
    refine key _ _ F2 low ?_
    rw [if_pos]; simp only [leP, decide_eq_true_eq]; omega
  refine To.mono (k := 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0) ?_ (by omega)
  refine i_pjle_t (hP 4 (by simp [cmpB])) (by rw [v60, v61]; exact c1) ?_
  refine i_pjle_t (hP 6 (by simp [cmpB])) (by rw [v60, v61]; exact c2) ?_
  refine i_padd (hP 8 (by simp [cmpB])) ?_
  refine i_iload (hP 9 (by simp [cmpB])) ?_
  refine i_padd (hP 10 (by simp [cmpB])) ?_
  refine i_iload (hP 11 (by simp [cmpB])) ?_
  have e41 : Q 41 = a := (low 41 (by omega)).trans h41
  have e43 : Q 43 = b := (low 43 (by omega)).trans h43
  have e31 : Q 31 = 1 := (low 31 (by omega)).trans h31
  generalize hQ' : Function.update (Function.update (Function.update (Function.update Q 62
    (Q 41 + Q 31)) 60 _) 62 _) 61 _ = Q'
  have w60 : Q' 60 = x.2 := by
    rw [← hQ']; simp [Function.update_apply, e41, e31, hx2]
  have w61 : Q' 61 = y.2 := by
    rw [← hQ']; simp [Function.update_apply, e43, e31, hy2]
  have F' : Fr Pt Q' := by
    rw [← hQ']
    exact (((F2.upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)
  have low' : ∀ r, r < 60 → Q' r = Pt r := by
    intro r hr
    rw [← hQ', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), low r hr]
  by_cases c3 : x.2 ≤ y.2
  · refine i_pjle_t (hP 12 (by simp [cmpB])) (by rw [w60, w61]; exact c3) (To.done ?_)
    refine key _ _ F' low' ?_
    rw [if_pos]; simp only [leP, decide_eq_true_eq]; omega
  · refine i_pjle_f (hP 12 (by simp [cmpB])) (by rw [w60, w61]; exact c3) ?_
    refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pjle_t (hP 13 (by simp [cmpB])) le_rfl (To.done ?_)
    refine key _ _ F' low' ?_
    rw [if_neg]; simp only [leP, decide_eq_true_eq]; omega

def MPost (pc' cur : ℕ) (R : ℕ → ℝ) (M : ℤ → ℝ) (Pt : ℕ → ℤ) (I : ℤ → ℤ) (o : ℤ)
    (l : List (ℤ × ℤ)) (st : State) : Prop :=
  ∃ Pt' I', st = mk pc' R Pt' M I' cur ∧ Fr Pt Pt' ∧
    (∀ r, r ≠ 41 → r ≠ 43 → r ≠ 45 → r < 60 → Pt' r = Pt r) ∧
    Pt' 45 = o + 2 * l.length ∧ Arr I' o l ∧
    (∀ z, z < o ∨ o + 2 * l.length ≤ z → I' z = I z)

lemma merge_spec {pc0 : ℕ} (hP : At P pc0 (mergeB pc0)) (N : ℕ) :
    ∀ (A B : List (ℤ × ℤ)), A.length + B.length = N → ∀ (a b o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ),
      Pt 31 = 1 → Pt 32 = 2 → Pt 41 = a → Pt 42 = a + 2 * A.length → Pt 43 = b →
      Pt 44 = b + 2 * B.length → Pt 45 = o → a + 2 * A.length ≤ o → b + 2 * B.length ≤ o →
      Arr I a A → Arr I b B →
      To P t (25 * N + 2) (mk pc0 R Pt M I cur)
        (MPost (pc0 + 34) cur R M Pt I o (A.merge B leP)) := by
  have h0 : At P pc0 (cmpB pc0) := At.left hP
  have h1 : At P (pc0 + 16) (takeB 41 pc0 ++ takeB 43 pc0) := At.right hP rfl
  have hL : At P (pc0 + 16) (takeB 41 pc0) := At.left h1
  have hRt : At P (pc0 + 25) (takeB 43 pc0) := At.right h1 rfl
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A B hN a b o Pt I h31 h32 h41 h42 h43 h44 h45 hao hbo hA hB
  -- one take step from the left or right, then the induction hypothesis
  have stepL : ∀ (x : ℤ × ℤ) (A' : List (ℤ × ℤ)), A = x :: A' → ∀ (Q : ℕ → ℤ), Fr Pt Q →
      (∀ r, r < 60 → Q r = Pt r) →
      To P t (25 * (A'.length + B.length) + 11) (mk (pc0 + 16) R Q M I cur)
        (MPost (pc0 + 34) cur R M Pt I o (x :: A'.merge B leP)) := by
    intro x A' eA Q FQ low
    subst eA
    have lA : ((x :: A').length : ℤ) = A'.length + 1 := by simp
    obtain ⟨hx1, hx2, hA'⟩ := hA
    refine (take_spec (cur := cur) 41 pc0 (Or.inl rfl) hL x a o
      (by rw [low 31 (by omega)]; exact h31) (by rw [low 32 (by omega)]; exact h32)
      (by rw [low 41 (by omega)]; exact h41) (by rw [low 45 (by omega)]; exact h45)
      hx1 hx2 (by omega)).trans (k2 := 25 * (A'.length + B.length) + 2) (fun st h => ?_)
      (by omega)
    obtain ⟨Q1, I1, rfl, F1, v41, v45, k1, o1, o2, keep⟩ := h
    have hlt : A'.length + B.length < N := by rw [← hN, List.length_cons]; omega
    have hA1 : Arr I1 (a + 2) A' :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hA'
    have hB1 : Arr I1 b B :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hB
    refine (ih _ hlt A' B rfl (a + 2) b (o + 2) Q1 I1
      (by rw [k1 31 (by omega) (by omega) (by omega), low 31 (by omega)]; exact h31)
      (by rw [k1 32 (by omega) (by omega) (by omega), low 32 (by omega)]; exact h32)
      v41 (by rw [k1 42 (by omega) (by omega) (by omega), low 42 (by omega), h42, lA]; ring)
      (by rw [k1 43 (by omega) (by omega) (by omega), low 43 (by omega)]; exact h43)
      (by rw [k1 44 (by omega) (by omega) (by omega), low 44 (by omega)]; exact h44)
      v45 (by omega) (by omega) hA1 hB1).mono le_rfl |>.trans (k2 := 0)
      (fun st h => To.done ?_) (by omega)
    obtain ⟨Q2, I2, rfl, F2, k2, w45, harr, keep2⟩ := h
    have ll : ((x :: A'.merge B leP).length : ℤ) = (A'.merge B leP).length + 1 := by simp
    refine ⟨Q2, I2, rfl, FQ.trans (F1.trans F2), fun r r1 r2 r3 r4 => ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [k2 r r1 r2 r3 r4, k1 r r1 r3 r4, low r r4]
    · rw [w45, ll]; ring
    · rw [keep2 o (Or.inl (by omega))]; exact o1
    · rw [keep2 (o + 1) (Or.inl (by omega))]; exact o2
    · exact harr
    · intro z hz
      rw [ll] at hz
      rw [keep2 z (by omega), keep z (by omega) (by omega)]
  have stepR : ∀ (y : ℤ × ℤ) (B' : List (ℤ × ℤ)), B = y :: B' → ∀ (Q : ℕ → ℤ), Fr Pt Q →
      (∀ r, r < 60 → Q r = Pt r) →
      To P t (25 * (A.length + B'.length) + 11) (mk (pc0 + 25) R Q M I cur)
        (MPost (pc0 + 34) cur R M Pt I o (y :: A.merge B' leP)) := by
    intro y B' eB Q FQ low
    subst eB
    have lB : ((y :: B').length : ℤ) = B'.length + 1 := by simp
    obtain ⟨hy1, hy2, hB'⟩ := hB
    refine (take_spec (cur := cur) 43 pc0 (Or.inr rfl) hRt y b o
      (by rw [low 31 (by omega)]; exact h31) (by rw [low 32 (by omega)]; exact h32)
      (by rw [low 43 (by omega)]; exact h43) (by rw [low 45 (by omega)]; exact h45)
      hy1 hy2 (by omega)).trans (k2 := 25 * (A.length + B'.length) + 2) (fun st h => ?_)
      (by omega)
    obtain ⟨Q1, I1, rfl, F1, v43, v45, k1, o1, o2, keep⟩ := h
    have hlt : A.length + B'.length < N := by rw [← hN, List.length_cons]; omega
    have hA1 : Arr I1 a A :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hA
    have hB1 : Arr I1 (b + 2) B' :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hB'
    refine (ih _ hlt A B' rfl a (b + 2) (o + 2) Q1 I1
      (by rw [k1 31 (by omega) (by omega) (by omega), low 31 (by omega)]; exact h31)
      (by rw [k1 32 (by omega) (by omega) (by omega), low 32 (by omega)]; exact h32)
      (by rw [k1 41 (by omega) (by omega) (by omega), low 41 (by omega)]; exact h41)
      (by rw [k1 42 (by omega) (by omega) (by omega), low 42 (by omega)]; exact h42)
      v43 (by rw [k1 44 (by omega) (by omega) (by omega), low 44 (by omega), h44, lB]; ring)
      v45 (by omega) (by omega) hA1 hB1).mono le_rfl |>.trans (k2 := 0)
      (fun st h => To.done ?_) (by omega)
    obtain ⟨Q2, I2, rfl, F2, k2, w45, harr, keep2⟩ := h
    have ll : ((y :: A.merge B' leP).length : ℤ) = (A.merge B' leP).length + 1 := by simp
    refine ⟨Q2, I2, rfl, FQ.trans (F1.trans F2), fun r r1 r2 r3 r4 => ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [k2 r r1 r2 r3 r4, k1 r r2 r3 r4, low r r4]
    · rw [w45, ll]; ring
    · rw [keep2 o (Or.inl (by omega))]; exact o1
    · rw [keep2 (o + 1) (Or.inl (by omega))]; exact o2
    · exact harr
    · intro z hz
      rw [ll] at hz
      rw [keep2 z (by omega), keep z (by omega) (by omega)]
  cases hAc : A with
  | nil =>
    have c0 : Pt 42 ≤ Pt 41 := by rw [h42, h41, hAc]; simp
    cases hBc : B with
    | nil =>
      have hN0 : N = 0 := by rw [← hN, hAc, hBc]; rfl
      subst hN0
      refine i_pjle_t (k := 1) (h0 0 (by simp [cmpB])) c0 ?_
      refine i_pjle_t (k := 0) (h0 14 (by simp [cmpB]))
        (by rw [h44, h43, hBc]; simp) (To.done ?_)
      refine ⟨Pt, I, rfl, Fr.refl _, fun _ _ _ _ _ => rfl, ?_, ?_, fun _ _ => rfl⟩
      · rw [h45]; simp
      · simp [Arr]
    | cons y B' =>
      have hNe : N = B'.length + 1 := by rw [← hN, hAc, hBc]; simp
      refine To.mono (k := (25 * (A.length + B'.length) + 11) + 1 + 1 + 1) ?_
        (by rw [hAc, List.length_nil]; omega)
      refine i_pjle_t (h0 0 (by simp [cmpB])) c0 ?_
      refine i_pjle_f (h0 14 (by simp [cmpB]))
        (by rw [h44, h43, hBc, List.length_cons]; omega) ?_
      refine i_pjle_t (h0 15 (by simp [cmpB])) le_rfl ?_
      have := stepR y B' hBc Pt (Fr.refl _) (fun _ _ => rfl)
      rw [hAc] at this ⊢
      simpa [List.merge] using this
  | cons x A' =>
    have c0 : ¬ Pt 42 ≤ Pt 41 := by rw [h42, h41, hAc, List.length_cons]; omega
    cases hBc : B with
    | nil =>
      have hNe : N = A'.length + 1 := by rw [← hN, hAc, hBc]; simp
      refine To.mono (k := (25 * (A'.length + B.length) + 11) + 1 + 1) ?_
        (by rw [hBc, List.length_nil]; omega)
      refine i_pjle_f (h0 0 (by simp [cmpB])) c0 ?_
      refine i_pjle_t (h0 1 (by simp [cmpB])) (by rw [h44, h43, hBc]; simp) ?_
      have := stepL x A' hAc Pt (Fr.refl _) (fun _ _ => rfl)
      rw [hBc] at this ⊢
      simpa [List.merge] using this
    | cons y B' =>
      have cq : ¬ Pt 44 ≤ Pt 43 := by rw [h44, h43, hBc, List.length_cons]; omega
      have hNe : N = A'.length + B'.length + 2 := by
        rw [← hN, hAc, hBc]; simp; omega
      have hA0 := hA
      have hB0 := hB
      rw [hAc] at hA0
      rw [hBc] at hB0
      refine (cmp_spec (cur := cur) h0 x y a b h31 h41 h43 c0 cq hA0.1 hA0.2.1 hB0.1
        hB0.2.1).trans (k2 := 25 * N + 2 - 14) (fun st h => ?_) (by omega)
      obtain ⟨Q, rfl, FQ, low⟩ := h
      have em : (x :: A').merge (y :: B') leP
          = if leP x y then x :: A'.merge (y :: B') leP else y :: (x :: A').merge B' leP := by
        simp [List.merge]
      by_cases c : leP x y = true
      · rw [if_pos c, em, if_pos c]
        have := stepL x A' hAc Q FQ low
        rw [hBc] at this
        refine this.mono ?_
        rw [List.length_cons]; omega
      · rw [if_neg c, em, if_neg c]
        have := stepR y B' hBc Q FQ low
        rw [hAc] at this
        refine this.mono ?_
        rw [List.length_cons]; omega

/-! ### One pass -/

def passL (w : ℕ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  if h : l = [] ∨ w = 0 then []
  else (l.take w).merge ((l.drop w).take w) leP ++ passL w (l.drop (2 * w))
termination_by l.length
decreasing_by
  rw [not_or] at h
  have := List.length_pos_of_ne_nil h.1
  rw [List.length_drop]
  omega

lemma split3 (w : ℕ) (l : List (ℤ × ℤ)) :
    l = l.take w ++ ((l.drop w).take w ++ l.drop (2 * w)) := by
  rw [two_mul, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

lemma split3_len (w : ℕ) (l : List (ℤ × ℤ)) :
    l.length = (l.take w).length + ((l.drop w).take w).length + (l.drop (2 * w)).length := by
  have := congrArg List.length (split3 w l)
  rw [List.length_append, List.length_append] at this
  omega

lemma passL_nil (w : ℕ) : passL w [] = [] := by rw [passL]; simp

lemma passL_cons (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) (hl : l ≠ []) :
    passL w l = (l.take w).merge ((l.drop w).take w) leP ++ passL w (l.drop (2 * w)) := by
  rw [passL, dif_neg]
  rw [not_or]; exact ⟨hl, by omega⟩

lemma passL_perm (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) : (passL w l).Perm l := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hl : l = []
  · rw [hl, passL_nil]
  have hpos := List.length_pos_of_ne_nil hl
  rw [passL_cons w hw l hl]
  conv_rhs => rw [split3 w l, ← List.append_assoc]
  exact (List.merge_perm_append _).append
    (ih _ (by rw [List.length_drop]; omega) _ rfl)

lemma passL_length (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) : (passL w l).length = l.length :=
  (passL_perm w hw l).length_eq

def Chk (w : ℕ) (l : List (ℤ × ℤ)) : Prop := ∀ i, Srt ((l.drop (i * w)).take w)

lemma Chk_one (l : List (ℤ × ℤ)) : Chk 1 l := by
  intro i
  unfold Srt
  generalize l.drop (i * 1) = d
  cases d <;> simp

lemma Chk_full (w : ℕ) (l : List (ℤ × ℤ)) (h : l.length ≤ w) (hc : Chk w l) : Srt l := by
  have := hc 0
  rwa [Nat.zero_mul, List.drop_zero, List.take_of_length_le h] at this

lemma Chk_drop (w k : ℕ) (l : List (ℤ × ℤ)) (hc : Chk w l) : Chk w (l.drop (k * w)) := by
  intro i
  rw [List.drop_drop, ← Nat.add_mul]
  exact hc _

lemma merge_srt {a b : List (ℤ × ℤ)} (ha : Srt a) (hb : Srt b) : Srt (a.merge b leP) :=
  List.pairwise_merge leP_trans leP_total _ _ ha hb

lemma passL_chk (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) (hc : Chk w l) :
    Chk (2 * w) (passL w l) := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hl : l = []
  · rw [hl, passL_nil]; intro i; simp [Srt]
  have hpos := List.length_pos_of_ne_nil hl
  rw [passL_cons w hw l hl]
  set m := (l.take w).merge ((l.drop w).take w) leP with hm
  have hms : Srt m := by
    refine merge_srt ?_ ?_
    · have := hc 0; rwa [Nat.zero_mul, List.drop_zero] at this
    · have := hc 1; rwa [Nat.one_mul] at this
  have hmlen : m.length = (l.take w).length + ((l.drop w).take w).length := by
    rw [hm, List.length_merge]
  have hrest : Chk (2 * w) (passL w (l.drop (2 * w))) :=
    ih _ (by rw [List.length_drop]; omega) _ (Chk_drop w 2 l hc) rfl
  by_cases hbig : 2 * w ≤ l.length
  · have e : m.length = 2 * w := by
      rw [hmlen, List.length_take, List.length_take, List.length_drop]; omega
    intro i
    cases i with
    | zero =>
      rw [Nat.zero_mul, List.drop_zero, List.take_left' e]; exact hms
    | succ i =>
      rw [show (i + 1) * (2 * w) = m.length + i * (2 * w) by rw [e]; ring,
        List.drop_length_add_append]
      exact hrest i
  · have e0 : l.drop (2 * w) = [] := List.drop_of_length_le (by omega)
    rw [e0, passL_nil, List.append_nil]
    have e : m.length ≤ 2 * w := by
      rw [hmlen, List.length_take, List.length_take, List.length_drop]; omega
    intro i
    cases i with
    | zero => rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le e]; exact hms
    | succ i =>
      have : m.length ≤ (i + 1) * (2 * w) :=
        e.trans (Nat.le_mul_of_pos_left _ (by omega))
      rw [List.drop_of_length_le this]; simp [Srt]

lemma block_loop (hP : At P pc (sortB pc)) (w : ℕ) (hw : 0 < w) (E : ℤ) (N : ℕ) :
    ∀ (l : List (ℤ × ℤ)), l.length = N → ∀ (i : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ),
      Pt 31 = 1 → Pt 32 = 2 → Pt 35 = 2 * w → Pt 36 = E → Pt 40 = i → E = i + 2 * l.length →
      i + 2 * l.length ≤ Pt 45 → Arr I i l →
      To P t (39 * N + 1) (mk (pc + 4) R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 49) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r ≤ 39 ∨ (46 ≤ r ∧ r ≤ 59) → Pt' r = Pt r) ∧ Arr I' (Pt 45) (passL w l) ∧
        (∀ z, z < Pt 45 → I' z = I z)) := by
  have hA : At P pc ([ c_ (.pjle 34 35 (pc + 52)), .padd 36 33 34, c_ (.pcopy 45 36),
      c_ (.pcopy 40 33) ]) := At.left hP
  have hB : At P (pc + 4) ([ c_ (.pjle 36 40 (pc + 49)), c_ (.pcopy 41 40), .padd 42 40 35,
      c_ (.pjle 42 36 (pc + 9)), c_ (.pcopy 42 36), c_ (.pcopy 43 42), .padd 44 42 35,
      c_ (.pjle 44 36 (pc + 13)), c_ (.pcopy 44 36) ] ++ (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ])) := At.right hP rfl
  have hH := At.left hB
  have hC : At P (pc + 13) (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ]) := At.right hB rfl
  have hMg := At.left hC
  have hT : At P (pc + 47) [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36),
      .padd 35 35 35, c_ (.pjle 31 31 pc) ] := At.right hC rfl
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro l hN i Pt I h31 h32 h35 h36 h40 hE ho harr
  by_cases hl : l = []
  · refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pjle_t (hH 0 (by simp)) (by rw [h36, h40, hE, hl]; simp) (To.done ?_)
    refine ⟨Pt, I, rfl, Fr.refl _, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
    rw [hl, passL_nil]; trivial
  have hpos := List.length_pos_of_ne_nil hl
  set A := l.take w with hAd
  set B := (l.drop w).take w with hBd
  set rest := l.drop (2 * w) with hrd
  have hlen : l.length = A.length + B.length + rest.length := split3_len w l
  have hAlen : A.length = min w l.length := List.length_take
  have hBlen : B.length = min w (l.length - w) := by rw [hBd, List.length_take, List.length_drop]
  have harr3 := harr
  rw [split3 w l, Arr_append, Arr_append, ← hAd, ← hBd, ← hrd] at harr3
  obtain ⟨arrA, arrB, arrR⟩ := harr3
  have hrlt : rest.length < N := by omega
  have hsz : 1 ≤ A.length + B.length := by omega
  refine To.mono (k := (8 + (25 * (A.length + B.length) + 2) + 2 + (39 * rest.length + 1)) + 1)
    ?_ (by omega)
  refine i_pjle_f (hH 0 (by simp)) (by rw [h36, h40, hE]; omega) ?_
  -- set up the bounds of the two runs
  have setup : To P t 8 (mk (pc + 5) R Pt M I cur) (fun st => ∃ Q,
      st = mk (pc + 13) R Q M I cur ∧ Fr Pt Q ∧ (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q r = Pt r) ∧
      Q 41 = i ∧ Q 42 = i + 2 * A.length ∧ Q 43 = i + 2 * A.length ∧
      Q 44 = i + 2 * A.length + 2 * B.length) := by
    refine i_pcopy (hH 1 (by simp)) ?_
    refine i_padd (hH 2 (by simp)) ?_
    have second : ∀ (Q : ℕ → ℤ), Fr Pt Q → (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q r = Pt r) → Q 41 = i →
        Q 42 = i + 2 * A.length →
        To P t 4 (mk (pc + 9) R Q M I cur) (fun st => ∃ Q',
          st = mk (pc + 13) R Q' M I cur ∧ Fr Pt Q' ∧ (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q' r = Pt r) ∧
          Q' 41 = i ∧ Q' 42 = i + 2 * A.length ∧ Q' 43 = i + 2 * A.length ∧
          Q' 44 = i + 2 * A.length + 2 * B.length) := by
      intro Q FQ low q41 q42
      refine i_pcopy (hH 5 (by simp)) ?_
      refine i_padd (hH 6 (by simp)) ?_
      have e35 : Q 35 = 2 * w := by rw [low 35 (by omega)]; exact h35
      have e36 : Q 36 = E := by rw [low 36 (by omega)]; exact h36
      generalize hQ1 : Function.update (Function.update Q 43 (Q 42)) 44
        (Function.update Q 43 (Q 42) 42 + Function.update Q 43 (Q 42) 35) = Q1
      have FQ1 : Fr Pt Q1 := by rw [← hQ1]; exact (FQ.upd _ (by decide)).upd _ (by decide)
      have low1 : ∀ r, r ≠ 43 → r ≠ 44 → Q1 r = Q r := by
        intro r a b; rw [← hQ1, Function.update_of_ne b, Function.update_of_ne a]
      have v43 : Q1 43 = i + 2 * A.length := by
        rw [← hQ1]; simp [Function.update_apply, q42]
      have v44 : Q1 44 = i + 2 * A.length + 2 * w := by
        rw [← hQ1]; simp [Function.update_apply, q42, e35]
      have v36 : Q1 36 = E := by rw [low1 36 (by omega) (by omega)]; exact e36
      have fin : ∀ Q2 : ℕ → ℤ, Fr Pt Q2 → (∀ r, r ≠ 44 → Q2 r = Q1 r) →
          Q2 44 = i + 2 * A.length + 2 * B.length →
          ∃ Q', mk (pc + 13) R Q2 M I cur = mk (pc + 13) R Q' M I cur ∧ Fr Pt Q' ∧
            (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q' r = Pt r) ∧ Q' 41 = i ∧ Q' 42 = i + 2 * A.length ∧
            Q' 43 = i + 2 * A.length ∧ Q' 44 = i + 2 * A.length + 2 * B.length := by
        intro Q2 F2 l2 w44
        refine ⟨Q2, rfl, F2, fun r hr => ?_, ?_, ?_, ?_, w44⟩
        · rw [l2 r (by omega), low1 r (by omega) (by omega), low r hr]
        · rw [l2 41 (by omega), low1 41 (by omega) (by omega)]; exact q41
        · rw [l2 42 (by omega), low1 42 (by omega) (by omega)]; exact q42
        · rw [l2 43 (by omega)]; exact v43
      by_cases c : Q1 44 ≤ Q1 36
      · refine To.mono (k := 0 + 1) ?_ (by omega)
        refine i_pjle_t (hH 7 (by simp)) c (To.done ?_)
        refine fin Q1 FQ1 (fun _ _ => rfl) ?_
        rw [v44]; rw [v44, v36] at c; omega
      · refine i_pjle_f (hH 7 (by simp)) c ?_
        refine i_pcopy (hH 8 (by simp)) (To.done ?_)
        refine fin _ (FQ1.upd _ (by decide)) (fun r hr => Function.update_of_ne hr _ _) ?_
        rw [Function.update_self, v36]; rw [v44, v36] at c; omega
    generalize hQ0 : Function.update (Function.update Pt 41 (Pt 40)) 42
      (Function.update Pt 41 (Pt 40) 40 + Function.update Pt 41 (Pt 40) 35) = Q0
    have FQ0 : Fr Pt Q0 := by
      rw [← hQ0]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
    have low0 : ∀ r, r ≠ 41 → r ≠ 42 → Q0 r = Pt r := by
      intro r a b; rw [← hQ0, Function.update_of_ne b, Function.update_of_ne a]
    have v41 : Q0 41 = i := by rw [← hQ0]; simp [Function.update_apply, h40]
    have v42 : Q0 42 = i + 2 * w := by rw [← hQ0]; simp [Function.update_apply, h40, h35]
    have v36 : Q0 36 = E := by rw [low0 36 (by omega) (by omega)]; exact h36
    by_cases c : Q0 42 ≤ Q0 36
    · refine To.mono (k := 4 + 1) ?_ (by omega)
      refine i_pjle_t (hH 3 (by simp)) c ?_
      refine second Q0 FQ0 (fun r hr => low0 r (by omega) (by omega)) v41 ?_
      rw [v42]; rw [v42, v36] at c; omega
    · refine i_pjle_f (hH 3 (by simp)) c ?_
      refine i_pcopy (hH 4 (by simp)) ?_
      refine second _ (FQ0.upd _ (by decide)) (fun r hr => ?_) ?_ ?_
      · rw [Function.update_of_ne (by omega), low0 r (by omega) (by omega)]
      · rw [Function.update_of_ne (by omega)]; exact v41
      · rw [Function.update_self, v36]; rw [v42, v36] at c; omega
  refine setup.trans (k2 := (25 * (A.length + B.length) + 2) + 2 + (39 * rest.length + 1))
    (fun st h => ?_) (by omega)
  obtain ⟨Q, rfl, FQ, low, q41, q42, q43, q44⟩ := h
  have hlz : (l.length : ℤ) = A.length + B.length + rest.length := by rw [hlen]; push_cast; ring
  refine (merge_spec hMg (A.length + B.length) A B rfl i (i + 2 * A.length) (Pt 45) Q I
    (by rw [low 31 (by omega)]; exact h31) (by rw [low 32 (by omega)]; exact h32)
    q41 q42 q43 q44 (low 45 (by omega)) (by omega) (by omega) arrA arrB).trans
    (k2 := 2 + (39 * rest.length + 1)) (fun st h => ?_) (by omega)
  obtain ⟨Q1, I1, rfl, F1, k1, w45, marr, keep⟩ := h
  refine To.mono (k := (39 * rest.length + 1) + 1 + 1) ?_ (by omega)
  refine i_pcopy (hT 0 (by simp)) ?_
  refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
  have g44 : Q1 44 = i + 2 * A.length + 2 * B.length := by
    rw [k1 44 (by omega) (by omega) (by omega) (by omega)]; exact q44
  have e40 : Function.update Q1 40 (Q1 44) 40 = i + 2 * A.length + 2 * B.length := by
    rw [Function.update_self, g44]
  have kk : ∀ r, r ≤ 39 ∨ (46 ≤ r ∧ r ≤ 59) → Function.update Q1 40 (Q1 44) r = Pt r := by
    intro r hr
    rw [Function.update_of_ne (by omega),
      k1 r (by omega) (by omega) (by omega) (by omega), low r (by omega)]
  have e45 : Function.update Q1 40 (Q1 44) 45
      = Pt 45 + 2 * ((A.merge B leP).length : ℕ) := by
    rw [Function.update_of_ne (by omega)]; exact w45
  have ml : (A.merge B leP).length = A.length + B.length := List.length_merge ..
  have mlz : ((A.merge B leP).length : ℤ) = A.length + B.length := by rw [ml]; push_cast; ring
  have arrR1 : Arr I1 (i + 2 * A.length + 2 * B.length) rest :=
    Arr_congr _ _ (fun z _ h2 => keep z (Or.inl (by omega))) arrR
  refine (ih rest.length hrlt rest rfl (i + 2 * A.length + 2 * B.length)
    (Function.update Q1 40 (Q1 44)) I1
    (by rw [kk 31 (by omega)]; exact h31) (by rw [kk 32 (by omega)]; exact h32)
    (by rw [kk 35 (by omega)]; exact h35) (by rw [kk 36 (by omega)]; exact h36) e40
    (by omega) (by rw [e45]; omega) arrR1).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  obtain ⟨Q2, I2, rfl, F2, k2, parr, keep2⟩ := h
  refine ⟨Q2, I2, rfl, FQ.trans (F1.trans ((Fr.upd (Fr.refl _) _ (by decide)).trans F2)),
    fun r hr => by rw [k2 r hr, kk r hr], ?_, ?_⟩
  · rw [passL_cons w hw l hl, ← hAd, ← hBd, ← hrd, Arr_append]
    refine ⟨Arr_congr _ _ (fun z _ h2 => keep2 z (by rw [e45]; omega)) marr, ?_⟩
    rw [← e45]; exact parr
  · intro z hz
    rw [keep2 z (by rw [e45]; omega), keep z (Or.inl hz)]

/-! ### The sort -/

lemma sort_outer (hP : At P pc (sortB pc)) (m : ℕ) (K : ℕ) :
    ∀ j, Nat.clog 2 m - j = K → ∀ (S : ℤ) (l : List (ℤ × ℤ)) (Pt : ℕ → ℤ) (I : ℤ → ℤ),
      l.length = m → Chk (2 ^ j) l → Pt 31 = 1 → Pt 32 = 2 → Pt 33 = S → Pt 34 = 2 * m →
      Pt 35 = 2 * (2 ^ j : ℕ) → Arr I S l →
      To P t (47 * m * K + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I' l',
        st = mk (pc + 52) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r ≤ 32 ∨ r = 34 ∨ (46 ≤ r ∧ r ≤ 59) → Pt' r = Pt r) ∧ S ≤ Pt' 33 ∧
        l'.Perm l ∧ Srt l' ∧ Arr I' (Pt' 33) l' ∧ (∀ z, z < S → I' z = I z)) := by
  have hA : At P pc ([ c_ (.pjle 34 35 (pc + 52)), .padd 36 33 34, c_ (.pcopy 45 36),
      c_ (.pcopy 40 33) ]) := At.left hP
  have hB : At P (pc + 4) ([ c_ (.pjle 36 40 (pc + 49)), c_ (.pcopy 41 40), .padd 42 40 35,
      c_ (.pjle 42 36 (pc + 9)), c_ (.pcopy 42 36), c_ (.pcopy 43 42), .padd 44 42 35,
      c_ (.pjle 44 36 (pc + 13)), c_ (.pcopy 44 36) ] ++ (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ])) := At.right hP rfl
  have hC : At P (pc + 13) (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ]) := At.right hB rfl
  have hT : At P (pc + 47) [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36),
      .padd 35 35 35, c_ (.pjle 31 31 pc) ] := At.right hC rfl
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro j hK S l Pt I hlm hc h31 h32 h33 h34 h35 harr
  by_cases hdone : m ≤ 2 ^ j
  · refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pjle_t (hA 0 (by simp)) (by rw [h34, h35]; omega) (To.done ?_)
    refine ⟨Pt, I, l, rfl, Fr.refl _, fun _ _ => rfl, by rw [h33], List.Perm.refl _,
      Chk_full _ _ (by omega) hc, by rw [h33]; exact harr, fun _ _ => rfl⟩
  have hlt : 2 ^ j < m := by omega
  have hj : j < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt (by omega)).2 hlt
  have hm2 : 2 ≤ m := by
    have := Nat.one_le_two_pow (n := j); omega
  have hw : 0 < 2 ^ j := Nat.two_pow_pos j
  have hcost : 47 * m * K = 47 * m * (K - 1) + 47 * m := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  refine To.mono (k := (((39 * m + 1) + ((47 * m * (K - 1) + 1) + 1 + 1 + 1)) + 1 + 1 + 1) + 1)
    ?_ (by omega)
  refine i_pjle_f (hA 0 (by simp)) (by rw [h34, h35]; omega) ?_
  refine i_padd (hA 1 (by simp)) ?_
  refine i_pcopy (hA 2 (by simp)) ?_
  refine i_pcopy (hA 3 (by simp)) ?_
  generalize hQ : Function.update (Function.update (Function.update Pt 36 (Pt 33 + Pt 34)) 45
    (Function.update Pt 36 (Pt 33 + Pt 34) 36)) 40
    (Function.update (Function.update Pt 36 (Pt 33 + Pt 34)) 45
      (Function.update Pt 36 (Pt 33 + Pt 34) 36) 33) = Q
  have FQ : Fr Pt Q := by
    rw [← hQ]
    exact (((Fr.refl _).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)
  have low : ∀ r, r ≠ 36 → r ≠ 45 → r ≠ 40 → Q r = Pt r := by
    intro r a b c
    rw [← hQ, Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have q36 : Q 36 = S + 2 * m := by rw [← hQ]; simp [Function.update_apply, h33, h34]
  have q45 : Q 45 = S + 2 * m := by rw [← hQ]; simp [Function.update_apply, h33, h34]
  have q40 : Q 40 = S := by rw [← hQ]; simp [Function.update_apply, h33]
  have hlz : (l.length : ℤ) = m := by rw [hlm]
  refine (block_loop hP (2 ^ j) hw (S + 2 * m) m l hlm S Q I
    (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31)
    (by rw [low 32 (by omega) (by omega) (by omega)]; exact h32)
    (by rw [low 35 (by omega) (by omega) (by omega)]; exact h35)
    q36 q40 (by rw [hlz]) (by rw [q45, hlz]) harr).trans
    (k2 := (47 * m * (K - 1) + 1) + 1 + 1 + 1) (fun st h => ?_) le_rfl
  obtain ⟨Q1, I1, rfl, F1, k1, parr, keep⟩ := h
  rw [q45] at parr keep
  refine i_pcopy (hT 2 (by simp)) ?_
  refine i_padd (hT 3 (by simp)) ?_
  refine i_pjle_t (hT 4 (by simp)) le_rfl ?_
  generalize hQ2 : Function.update (Function.update Q1 33 (Q1 36)) 35
    (Function.update Q1 33 (Q1 36) 35 + Function.update Q1 33 (Q1 36) 35) = Q2
  have F2 : Fr Q1 Q2 := by
    rw [← hQ2]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
  have low2 : ∀ r, r ≠ 33 → r ≠ 35 → Q2 r = Q1 r := by
    intro r a b; rw [← hQ2, Function.update_of_ne b, Function.update_of_ne a]
  have kk : ∀ r, r ≤ 32 ∨ r = 34 ∨ (46 ≤ r ∧ r ≤ 59) → Q2 r = Pt r := by
    intro r hr
    rw [low2 r (by omega) (by omega), k1 r (by omega),
      low r (by omega) (by omega) (by omega)]
  have w33 : Q2 33 = S + 2 * m := by
    rw [← hQ2]; simp [Function.update_apply, k1 36 (by omega), q36]
  have w35 : Q2 35 = 2 * (2 ^ (j + 1) : ℕ) := by
    have : Q1 35 = 2 * (2 ^ j : ℕ) := by
      rw [k1 35 (by omega), low 35 (by omega) (by omega) (by omega)]; exact h35
    rw [← hQ2]; simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, this]
    push_cast; ring
  have hc' : Chk (2 ^ (j + 1)) (passL (2 ^ j) l) := by
    rw [pow_succ']; exact passL_chk _ hw _ hc
  refine (ih (K - 1) (by omega) (j + 1) (by omega) (S + 2 * m) (passL (2 ^ j) l) Q2 I1
    (by rw [passL_length _ hw, hlm]) hc' (by rw [kk 31 (by omega)]; exact h31)
    (by rw [kk 32 (by omega)]; exact h32) w33 (by rw [kk 34 (by omega)]; exact h34) w35
    parr).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  obtain ⟨Q3, I3, l', rfl, F3, k3, hS, hp, hs, ha, hz⟩ := h
  refine ⟨Q3, I3, l', rfl, FQ.trans (F1.trans (F2.trans F3)),
    fun r hr => by rw [k3 r hr, kk r hr], by omega, hp.trans (passL_perm _ hw _), hs, ha,
    fun z hz' => by rw [hz z (by omega), keep z (by omega)]⟩

/-- **The sort.** -/
lemma sort_spec (hP : At P pc (sortB pc)) (S : ℤ) (l : List (ℤ × ℤ)) (h31 : Pt 31 = 1)
    (h32 : Pt 32 = 2) (h33 : Pt 33 = S) (h34 : Pt 34 = 2 * l.length) (h35 : Pt 35 = 2)
    (harr : Arr I S l) :
    To P t (47 * l.length * Nat.clog 2 l.length + 1) (mk pc R Pt M I cur)
      (fun st => ∃ Pt' I' l',
        st = mk (pc + 52) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r ≤ 32 ∨ r = 34 ∨ (46 ≤ r ∧ r ≤ 59) → Pt' r = Pt r) ∧ S ≤ Pt' 33 ∧
        l'.Perm l ∧ Srt l' ∧ Arr I' (Pt' 33) l' ∧ (∀ z, z < S → I' z = I z)) :=
  sort_outer hP l.length _ 0 (Nat.sub_zero _) S l Pt I rfl (by rw [pow_zero]; exact Chk_one l)
    h31 h32 h33 h34 (by simpa using h35) harr

end NodeStableProj.Dev.ProgG
end

section
/-! Lemma B.1 on an arbitrary encoding: normalise and sort the edge list, then run the program for
the sorted input. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.ProgG
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.Dev.Prog

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### Normalising the pairs -/

def normZ (x : ℤ × ℤ) : ℤ × ℤ := (min x.1 x.2, max x.1 x.2)

def normB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 50 40 (pc + 14)), .iload 60 40, .padd 62 40 31, .iload 61 62, .padd 63 45 31,
    c_ (.pjle 60 61 (pc + 9)), .istore 45 61, .istore 63 60, c_ (.pjle 31 31 (pc + 11)),
    .istore 45 60, .istore 63 61, .padd 40 40 32, .padd 45 45 32, c_ (.pjle 31 31 pc) ]

lemma norm_spec (hP : At P pc (normB pc)) (l : List (ℤ × ℤ)) :
    ∀ (i o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 31 = 1 → Pt 32 = 2 → Pt 40 = i → Pt 45 = o →
      Pt 50 = i + 2 * l.length → i + 2 * l.length ≤ o → Arr I i l →
      To P t (14 * l.length + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 14) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r < 40 ∨ (46 ≤ r ∧ r < 60) → Pt' r = Pt r) ∧ Arr I' o (l.map normZ) ∧
        (∀ z, z < o → I' z = I z)) := by
  induction l with
  | nil =>
    intro i o Pt I h31 h32 h40 h45 h50 ho _
    refine i_pjle_t (k := 0) (hP 0 (by simp [normB])) (by rw [h50, h40]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, Fr.refl _, fun _ _ => rfl, trivial, fun _ _ => rfl⟩
  | cons x l ih =>
    intro i o Pt I h31 h32 h40 h45 h50 ho ⟨hx1, hx2, harr⟩
    have lz : ((x :: l).length : ℤ) = l.length + 1 := by simp
    rw [lz] at h50 ho
    -- one iteration, up to the two increments
    have body : To P t 9 (mk pc R Pt M I cur) (fun st => ∃ Q I1,
        st = mk (pc + 11) R Q M I1 cur ∧ Fr Pt Q ∧ (∀ r, r < 60 → Q r = Pt r) ∧
        I1 o = (normZ x).1 ∧ I1 (o + 1) = (normZ x).2 ∧
        (∀ z, z ≠ o → z ≠ o + 1 → I1 z = I z)) := by
      refine i_pjle_f (hP 0 (by simp [normB])) (by rw [h50, h40]; omega) ?_
      refine i_iload (hP 1 (by simp [normB])) ?_
      refine i_padd (hP 2 (by simp [normB])) ?_
      refine i_iload (hP 3 (by simp [normB])) ?_
      refine i_padd (hP 4 (by simp [normB])) ?_
      generalize hQ : Function.update (Function.update (Function.update
        (Function.update Pt 60 (I (Pt 40))) 62 _) 61 _) 63 _ = Q
      have FQ : Fr Pt Q := by
        rw [← hQ]
        exact ((((Fr.refl _).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _
          (by decide)
      have low : ∀ r, r < 60 → Q r = Pt r := by
        intro r hr
        rw [← hQ, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have q60 : Q 60 = x.1 := by
        rw [← hQ]; simp [Function.update_apply, h40, hx1]
      have q61 : Q 61 = x.2 := by
        rw [← hQ]; simp [Function.update_apply, h40, h31, hx2]
      have q63 : Q 63 = o + 1 := by
        rw [← hQ]; simp [Function.update_apply, h45, h31]
      have q45 : Q 45 = o := (low 45 (by omega)).trans h45
      have ne : o ≠ o + 1 := by omega
      by_cases c : x.1 ≤ x.2
      · refine i_pjle_t (hP 5 (by simp [normB])) (by rw [q60, q61]; exact c) ?_
        refine i_istore (hP 9 (by simp [normB])) ?_
        refine i_istore (hP 10 (by simp [normB])) (To.done ?_)
        refine ⟨Q, _, rfl, FQ, low, ?_, ?_, ?_⟩
        · simp [Function.update_apply, q45, q63, ne, q60, normZ, min_eq_left c]
        · simp [Function.update_apply, q63, q61, normZ, max_eq_right c]
        · intro z h1 h2; simp [Function.update_apply, q45, q63, h1, h2]
      · refine To.mono (k := 0 + 1 + 1 + 1 + 1) ?_ (by omega)
        have c' : x.2 ≤ x.1 := by omega
        refine i_pjle_f (hP 5 (by simp [normB])) (by rw [q60, q61]; exact c) ?_
        refine i_istore (hP 6 (by simp [normB])) ?_
        refine i_istore (hP 7 (by simp [normB])) ?_
        refine i_pjle_t (hP 8 (by simp [normB])) le_rfl (To.done ?_)
        refine ⟨Q, _, rfl, FQ, low, ?_, ?_, ?_⟩
        · simp [Function.update_apply, q45, q63, ne, q61, normZ, min_eq_right c']
        · simp [Function.update_apply, q63, q60, normZ, max_eq_left c']
        · intro z h1 h2; simp [Function.update_apply, q45, q63, h1, h2]
    refine body.trans (k2 := (14 * l.length + 1) + 1 + 1 + 1) (fun st h => ?_)
      (by rw [List.length_cons]; omega)
    obtain ⟨Q, I1, rfl, FQ, low, o1, o2, keep⟩ := h
    refine i_padd (hP 11 (by simp [normB])) ?_
    refine i_padd (hP 12 (by simp [normB])) ?_
    refine i_pjle_t (hP 13 (by simp [normB])) le_rfl ?_
    generalize hQ2 : Function.update (Function.update Q 40 (Q 40 + Q 32)) 45
      (Function.update Q 40 (Q 40 + Q 32) 45 + Function.update Q 40 (Q 40 + Q 32) 32) = Q2
    have F2 : Fr Q Q2 := by
      rw [← hQ2]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
    have low2 : ∀ r, r ≠ 40 → r ≠ 45 → r < 60 → Q2 r = Pt r := by
      intro r a b c
      rw [← hQ2, Function.update_of_ne b, Function.update_of_ne a, low r c]
    have w40 : Q2 40 = i + 2 := by
      rw [← hQ2]; simp [Function.update_apply, low 40, low 32, h40, h32]
    have w45 : Q2 45 = o + 2 := by
      rw [← hQ2]; simp [Function.update_apply, low 45, low 32, h45, h32]
    have harr1 : Arr I1 (i + 2) l :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) harr
    refine (ih (i + 2) (o + 2) Q2 I1
      (by rw [low2 31 (by omega) (by omega) (by omega)]; exact h31)
      (by rw [low2 32 (by omega) (by omega) (by omega)]; exact h32) w40 w45
      (by rw [low2 50 (by omega) (by omega) (by omega), h50]; ring) (by omega) harr1).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q3, I3, rfl, F3, k3, a3, keep3⟩ := h
    refine ⟨Q3, I3, rfl, FQ.trans (F2.trans F3), fun r hr => ?_, ⟨?_, ?_, a3⟩, fun z hz => ?_⟩
    · rw [k3 r hr, low2 r (by omega) (by omega) (by omega)]
    · rw [keep3 o (by omega)]; exact o1
    · rw [keep3 (o + 1) (by omega)]; exact o2
    · rw [keep3 z (by omega), keep z (by omega) (by omega)]

/-! ### Copying cells -/

def copyB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 50 45 (pc + 6)), .iload 60 40, .istore 45 60, .padd 40 40 31, .padd 45 45 31,
    c_ (.pjle 31 31 pc) ]

lemma copy_spec (hP : At P pc (copyB pc)) (n : ℕ) :
    ∀ (i o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 31 = 1 → Pt 40 = i → Pt 45 = o →
      Pt 50 = o + n → o + n ≤ i →
      To P t (6 * n + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 6) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ k : ℤ, 0 ≤ k → k < n → I' (o + k) = I (i + k)) ∧
        (∀ z, z < o ∨ o + n ≤ z → I' z = I z)) := by
  induction n with
  | zero =>
    intro i o Pt I h31 h40 h45 h50 hio
    refine i_pjle_t (k := 0) (hP 0 (by simp [copyB])) (by rw [h50, h45]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, Fr.refl _, fun k h1 h2 => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro i o Pt I h31 h40 h45 h50 hio
    push_cast at h50 hio
    refine To.mono (k := (6 * n + 1) + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [copyB])) (by rw [h50, h45]; omega) ?_
    refine i_iload (hP 1 (by simp [copyB])) ?_
    refine i_istore (hP 2 (by simp [copyB])) ?_
    refine i_padd (hP 3 (by simp [copyB])) ?_
    refine i_padd (hP 4 (by simp [copyB])) ?_
    refine i_pjle_t (hP 5 (by simp [copyB])) le_rfl ?_
    have e1 : Function.update Pt 60 (I (Pt 40)) 45 = o := by simp [Function.update_apply, h45]
    have e2 : Function.update Pt 60 (I (Pt 40)) 60 = I i := by simp [h40]
    rw [e1, e2]
    generalize hQ : Function.update (Function.update (Function.update Pt 60 (I (Pt 40))) 40 _)
      45 _ = Q
    have FQ : Fr Pt Q := by
      rw [← hQ]
      exact (((Fr.refl _).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)
    have low : ∀ r, r ≠ 40 → r ≠ 45 → r ≠ 60 → Q r = Pt r := by
      intro r a b c
      rw [← hQ, Function.update_of_ne b, Function.update_of_ne a, Function.update_of_ne c]
    have w40 : Q 40 = i + 1 := by rw [← hQ]; simp [Function.update_apply, h40, h31]
    have w45 : Q 45 = o + 1 := by rw [← hQ]; simp [Function.update_apply, h45, h31]
    refine (ih (i + 1) (o + 1) Q (Function.update I o (I i))
      (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31) w40 w45
      (by rw [low 50 (by omega) (by omega) (by omega), h50]; ring) (by omega)).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q3, I3, rfl, F3, a3, keep3⟩ := h
    refine ⟨Q3, I3, rfl, FQ.trans F3, fun k h1 h2 => ?_, fun z hz => ?_⟩
    · by_cases hk : k = 0
      · subst hk
        rw [add_zero, add_zero, keep3 o (Or.inl (by omega)), Function.update_self]
      · have := a3 (k - 1) (by omega) (by push_cast at h2; omega)
        rw [show o + 1 + (k - 1) = o + k by ring, show i + 1 + (k - 1) = i + k by ring] at this
        rw [this, Function.update_of_ne (by omega)]
    · push_cast at hz
      rw [keep3 z (by omega), Function.update_of_ne (by omega)]

/-! ### Resetting registers -/

def resetB (rs : List ℕ) : List Instr := rs.map fun r => c_ (.pset r 0)

lemma reset_spec (rs : List ℕ) : ∀ (pc : ℕ) (Pt : ℕ → ℤ), At P pc (resetB rs) →
    To P t rs.length (mk pc R Pt M I cur) (fun st => ∃ Pt',
      st = mk (pc + rs.length) R Pt' M I cur ∧ ∀ r, Pt' r = if r ∈ rs then 0 else Pt r) := by
  induction rs with
  | nil => intro pc Pt _; exact To.done ⟨Pt, rfl, fun r => by simp⟩
  | cons a rs ih =>
    intro pc Pt hP
    have h1 : At P (pc + 1) (resetB rs) :=
      At.right (a := [c_ (.pset a 0)]) (b := resetB rs) hP rfl
    refine i_pset (hP 0 (by simp [resetB])) ?_
    refine (ih (pc + 1) _ h1).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q, rfl, hQ⟩ := h
    refine ⟨Q, by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1], fun r => ?_⟩
    rw [hQ]
    by_cases h : r ∈ rs
    · simp [h]
    · by_cases h' : r = a
      · subst h'; simp [h]
      · simp [h, h']

/-! ### The preprocessing -/

def head : List Instr :=
  [ c_ (.pset 31 1), c_ (.pset 32 2), .iload 46 32, c_ (.pset 47 3), .iload 48 47, .padd 34 48 48,
    c_ (.pset 49 4), .padd 40 49 46, c_ (.pcopy 51 40), .padd 50 40 34, .padd 33 50 31,
    c_ (.pcopy 45 33) ]

def preB : List Instr :=
  head ++ (normB 12 ++ ([c_ (.pset 35 2)] ++ (sortB 27 ++
    ([c_ (.pcopy 40 33), c_ (.pcopy 45 51)] ++ (copyB 81 ++ resetB used)))))

lemma preB_length : preB.length = 109 := rfl

lemma pre_spec (hP : At P 0 preB) (n : ℕ) (l : List (ℤ × ℤ)) (I : ℤ → ℤ) (h2 : I 2 = n)
    (h3 : I 3 = l.length) (harr : Arr I (4 + n) l) :
    To P t (41 + 26 * l.length + 47 * l.length * Nat.clog 2 l.length)
      (mk 0 (fun _ => 0) (fun _ => 0) M I 0)
      (fun st => ∃ I' L, st = mk 109 (fun _ => 0) (fun _ => 0) M I' 0 ∧
        L.Perm (l.map normZ) ∧ Srt L ∧ Arr I' (4 + n) L ∧
        (∀ z : ℤ, z < 4 + n ∨ z = 4 + n + 2 * l.length → I' z = I z)) := by
  have pH : At P 0 head := At.left hP
  have r1 := At.right (pc' := 12) hP rfl
  have pN : At P 12 (normB 12) := At.left r1
  have r2 := At.right (pc' := 26) r1 rfl
  have pW : At P 26 [c_ (.pset 35 2)] := At.left r2
  have r3 := At.right (pc' := 27) r2 rfl
  have pS : At P 27 (sortB 27) := At.left r3
  have r4 := At.right (pc' := 79) r3 rfl
  have pM : At P 79 [c_ (.pcopy 40 33), c_ (.pcopy 45 51)] := At.left r4
  have r5 := At.right (pc' := 81) r4 rfl
  have pC : At P 81 (copyB 81) := At.left r5
  have pR : At P 87 (resetB used) := At.right (pc' := 87) r5 rfl
  set m := l.length with hm
  set B : ℤ := 4 + n + 2 * m with hB
  have start : To P t 12 (mk 0 (fun _ => 0) (fun _ => 0) M I 0) (fun st => ∃ Q,
      st = mk 12 (fun _ => 0) Q M I 0 ∧ (∀ r, r ∉ used → Q r = 0) ∧ Q 31 = 1 ∧ Q 32 = 2 ∧
      Q 33 = B + 1 ∧ Q 34 = 2 * m ∧ Q 40 = 4 + n ∧ Q 45 = B + 1 ∧ Q 50 = B ∧
      Q 51 = 4 + n) := by
    refine i_pset (pH 0 (by simp [head])) ?_
    refine i_pset (pH 1 (by simp [head])) ?_
    refine i_iload (pH 2 (by simp [head])) ?_
    refine i_pset (pH 3 (by simp [head])) ?_
    refine i_iload (pH 4 (by simp [head])) ?_
    refine i_padd (pH 5 (by simp [head])) ?_
    refine i_pset (pH 6 (by simp [head])) ?_
    refine i_padd (pH 7 (by simp [head])) ?_
    refine i_pcopy (pH 8 (by simp [head])) ?_
    refine i_padd (pH 9 (by simp [head])) ?_
    refine i_padd (pH 10 (by simp [head])) ?_
    refine i_pcopy (pH 11 (by simp [head])) (To.done ?_)
    refine ⟨_, rfl, fun r hr => ?_, ?_⟩
    · simp only [used, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Function.update_apply, hr, if_false]
    · have e : (m : ℤ) + m = 2 * m := by ring
      have e' : (4 : ℤ) + n + 2 * m = B := hB.symm
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h2, h3, e, e',
        and_self]
  refine start.trans (k2 := (14 * m + 1) + ((47 * m * Nat.clog 2 m + 1) + (6 * (2 * m) + 1 + 2 +
    22) + 1)) (fun st h => ?_) (by omega)
  obtain ⟨Q, rfl, z0, q31, q32, q33, q34, q40, q45, q50, q51⟩ := h
  refine (norm_spec pN l (4 + n) (B + 1) Q I q31 q32 q40 q45 q50 (by omega) harr).trans
    (k2 := (47 * m * Nat.clog 2 m + 1) + (6 * (2 * m) + 1 + 2 + 22) + 1) (fun st h => ?_) le_rfl
  obtain ⟨Q1, I1, rfl, F1, k1, a1, keep1⟩ := h
  refine i_pset (pW 0 (by simp)) ?_
  have low2 : ∀ r, r ≠ 35 → r < 40 ∨ (46 ≤ r ∧ r < 60) → Function.update Q1 35 2 r = Q r := by
    intro r a b; rw [Function.update_of_ne a, k1 r b]
  have ml : (l.map normZ).length = m := by rw [List.length_map]
  have hs := sort_spec (t := t) (cur := 0) (R := fun _ => 0) (M := M)
    (Pt := Function.update Q1 35 2) (I := I1) pS (B + 1) (l.map normZ)
    (by rw [low2 31 (by omega) (by omega)]; exact q31)
    (by rw [low2 32 (by omega) (by omega)]; exact q32)
    (by rw [low2 33 (by omega) (by omega)]; exact q33)
    (by rw [low2 34 (by omega) (by omega), ml]; exact q34) (by rw [Function.update_self]) a1
  rw [ml] at hs
  refine hs.trans (k2 := 6 * (2 * m) + 1 + 2 + 22) (fun st h => ?_) le_rfl
  obtain ⟨Q2, I2, L, rfl, F2, k2, hS, perm, srt, aL, keep2⟩ := h
  have Lm : L.length = m := by rw [perm.length_eq, ml]
  refine To.mono (k := ((6 * (2 * m) + 1) + 22) + 1 + 1) ?_ (by omega)
  refine i_pcopy (pM 0 (by simp)) ?_
  refine i_pcopy (pM 1 (by simp)) ?_
  have e51 : Function.update Q2 40 (Q2 33) 51 = 4 + (n : ℤ) := by
    rw [Function.update_of_ne (by omega), k2 51 (by omega), low2 51 (by omega) (by omega)]
    exact q51
  rw [e51]
  generalize hQ3 : Function.update (Function.update Q2 40 (Q2 33)) 45 (4 + (n : ℤ)) = Q3
  have F3 : Fr Q2 Q3 := by
    rw [← hQ3]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
  have low3 : ∀ r, r ≠ 40 → r ≠ 45 → Q3 r = Q2 r := by
    intro r a b; rw [← hQ3, Function.update_of_ne b, Function.update_of_ne a]
  have w40 : Q3 40 = Q2 33 := by rw [← hQ3]; simp [Function.update_apply]
  have w45 : Q3 45 = 4 + (n : ℤ) := by rw [← hQ3]; simp
  have w31 : Q3 31 = 1 := by
    rw [low3 31 (by omega) (by omega), k2 31 (by omega), low2 31 (by omega) (by omega)]
    exact q31
  have w50 : Q3 50 = 4 + (n : ℤ) + ((2 * m : ℕ) : ℤ) := by
    rw [low3 50 (by omega) (by omega), k2 50 (by omega), low2 50 (by omega) (by omega), q50, hB]
    push_cast; ring
  refine (copy_spec pC (2 * m) (Q2 33) (4 + n) Q3 I2 w31 w40 w45 w50
    (by push_cast; omega)).trans (k2 := 22) (fun st h => ?_) le_rfl
  obtain ⟨Q4, I4, rfl, F4, a4, keep4⟩ := h
  have hR := reset_spec (t := t) (cur := 0) (R := fun _ => 0) (M := M) (I := I4) used 87 Q4 pR
  refine hR.trans (k2 := 0) (fun st h => To.done ?_) (by decide)
  obtain ⟨Q5, rfl, h5⟩ := h
  have z5 : Q5 = fun _ => 0 := by
    funext r
    rw [h5]
    by_cases hr : r ∈ used
    · rw [if_pos hr]
    rw [if_neg hr]
    have F : Fr Q Q4 :=
      F1.trans ((Fr.upd (Fr.refl _) _ (by decide)).trans (F2.trans (F3.trans F4)))
    rw [F r hr, z0 r hr]
  refine ⟨I4, L, by rw [z5]; rfl, perm, srt, ?_, fun z hz => ?_⟩
  · refine Arr_of_get _ _ _ (fun j hj => ?_)
    have g := Arr_get _ _ _ aL j hj
    have c1 := a4 (2 * j) (by omega) (by push_cast; omega)
    have c2 := a4 (2 * j + 1) (by omega) (by push_cast; omega)
    rw [← add_assoc, ← add_assoc] at c2
    exact ⟨c1.trans g.1, c2.trans g.2⟩
  · have hz' : z < 4 + (n : ℤ) ∨ 4 + (n : ℤ) + ((2 * m : ℕ) : ℤ) ≤ z := by
      push_cast; omega
    rw [keep4 z hz', keep2 z (by omega), keep1 z (by omega)]

/-! ### The main program at an offset -/

noncomputable def mainB (K : ℕ) : List Instr :=
  prologue ++ (etaLoop (K + 24) ++ ([.padd 23 8 4] ++ (edgeLoop (K + 45) ++ ([c_ (.pset 22 1)] ++
  (finLoop (K + 262) ++ ([ c_ (.pjle 14 0 (K + 343)), c_ (.pset 27 0), .istore 1 27, .padd 26 1 6,
    .padd 23 8 4 ] ++ (greedyLoop (K + 319) ++ [.halt])))))))

lemma main_parts (K : ℕ) (hP : At P K (mainB K)) :
    At P K prologue ∧ At P (K + 24) (etaLoop (K + 24)) ∧ At P (K + 44) [.padd 23 8 4] ∧
    At P (K + 45) (edgeLoop (K + 45)) ∧ At P (K + 261) [c_ (.pset 22 1)] ∧
    At P (K + 262) (finLoop (K + 262)) ∧
    At P (K + 314) [c_ (.pjle 14 0 (K + 343)), c_ (.pset 27 0), .istore 1 27, .padd 26 1 6,
      .padd 23 8 4] ∧ At P (K + 319) (greedyLoop (K + 319)) ∧ At P (K + 343) [.halt] := by
  unfold mainB at hP
  have a1 := At.left hP
  have b1 := At.right (pc' := K + 24) hP (by rw [prologue_length])
  have a2 := At.left b1
  have b2 := At.right (pc' := K + 44) b1 (by have := etaLoop_length (K + 24); omega)
  have a3 := At.left b2
  have b3 := At.right (pc' := K + 45) b2 (by rw [List.length_singleton])
  have a4 := At.left b3
  have b4 := At.right (pc' := K + 261) b3 (by have := edgeLoop_length (K + 45); omega)
  have a5 := At.left b4
  have b5 := At.right (pc' := K + 262) b4 (by rw [List.length_singleton])
  have a6 := At.left b5
  have b6 := At.right (pc' := K + 314) b5 (by have := finLoop_length (K + 262); omega)
  have a7 := At.left b6
  have b7 := At.right (pc' := K + 319) b6 (by simp only [List.length_cons, List.length_nil])
  have a8 := At.left b7
  have b8 := At.right (pc' := K + 343) b7 (by have := greedyLoop_length (K + 319); omega)
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, b8⟩

noncomputable def mkPar' (D Dh n m : ℕ) (ε : ℝ) (I : ℤ → ℤ) : Par :=
  { n := n, D := D, Dh := Dh, ε := ε, τ := ((D : ℝ) + Dh) / 2,
    B := 4 + n + 2 * m, hB := by omega, I0 := I }

/-- Memory `I` agrees with the sorted input up to the output base. -/
def Agree (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) (I : ℤ → ℤ) : Prop :=
  ∀ z : ℤ, z ≤ 4 + n + 2 * l.length → I z = I0f (cells D Dh n vs l) z

lemma mkEdges' (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) (I : ℤ → ℤ)
    (hI : Agree D Dh n vs l I) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) : Edges (mkPar' D Dh n l.length ε I) l := by
  have E := mkEdges D Dh n ε vs l hvs hl
  refine ⟨rfl, fun j hj => ?_, hl⟩
  have e := E.inp j hj
  have gn : (mkPar D Dh n ε vs l).n = n := rfl
  have gI : (mkPar D Dh n ε vs l).I0 = I0f (cells D Dh n vs l) := rfl
  rw [gn, gI] at e
  show I (4 + (n : ℤ) + 2 * j) = _ ∧ I (4 + (n : ℤ) + 2 * j + 1) = _
  rw [hI _ (by omega), hI _ (by omega)]
  exact e

lemma prologue_spec' {K : ℕ} (hP : At P K prologue) (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ)
    (l : List (ℕ × ℕ)) (hvs : vs.length = n) (I : ℤ → ℤ) (hI : Agree D Dh n vs l I) :
    To P t 24 (mk K (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => ∃ R Pt, st = mk (K + 24) R Pt (M0f ε) I 0 ∧
        Sim (mkPar' D Dh n l.length ε I) AS.init R Pt (M0f ε) I ∧ Pt 22 = 1) := by
  have c0 : I 0 = D := by rw [hI 0 (by omega)]; simp [I0f, cells]
  have c1 : I 1 = Dh := by rw [hI 1 (by omega)]; simp [I0f, cells]
  have c2 : I 2 = n := by rw [hI 2 (by omega)]; simp [I0f, cells]
  have c3 : I 3 = l.length := by rw [hI 3 (by omega)]; simp [I0f, cells]
  have neg : ∀ z : ℤ, z < 0 → I z = 0 := by
    intro z hz
    rw [hI z (by omega)]; unfold I0f; rw [if_neg (by omega)]
  have m0 : M0f ε 0 = ε := by simp [M0f]
  refine i_pset (hP 0 (by simp [prologue])) ?_
  refine i_pset (hP 1 (by simp [prologue])) ?_
  refine i_pset (hP 2 (by simp [prologue])) ?_
  refine i_pset (hP 3 (by simp [prologue])) ?_
  refine i_iload (hP 4 (by simp [prologue])) ?_
  refine i_iload (hP 5 (by simp [prologue])) ?_
  refine i_iload (hP 6 (by simp [prologue])) ?_
  refine i_iload (hP 7 (by simp [prologue])) ?_
  refine i_load (hP 8 (by simp [prologue])) ?_
  refine i_const (hP 9 (by simp [prologue])) ?_
  refine i_const (hP 10 (by simp [prologue])) ?_
  refine i_padd (hP 11 (by simp [prologue])) ?_
  refine i_toReal (hP 12 (by simp [prologue])) ?_
  refine i_mul (hP 13 (by simp [prologue])) ?_
  refine i_const (hP 14 (by simp [prologue])) ?_
  refine i_div (hP 15 (by simp [prologue])) ?_
  refine i_const (hP 16 (by simp [prologue])) ?_
  refine i_div (hP 17 (by simp [prologue])) ?_
  refine i_padd (hP 18 (by simp [prologue])) ?_
  refine i_padd (hP 19 (by simp [prologue])) ?_
  refine i_padd (hP 20 (by simp [prologue])) ?_
  refine i_padd (hP 21 (by simp [prologue])) ?_
  refine i_padd (hP 22 (by simp [prologue])) ?_
  refine i_pset (hP 23 (by simp [prologue])) (To.done ?_)
  refine ⟨_, _, rfl, ?_, ?_⟩
  swap
  · simp [Function.update_apply]
  have hB : (4 : ℤ) + n + l.length + l.length = 4 + n + 2 * l.length := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;>
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c0, c1, c2, c3, m0,
        mkPar']
    · push_cast; ring
    · exact hB
  · simp [Function.update_apply, AS.init]
  · simp [Function.update_apply, AS.init]
  · intro u hu _
    show M0f ε u = 0
    unfold M0f
    rw [if_pos (by omega), Int.toNat_natCast, List.getD_eq_default _ _ (by simpa using hu)]
  · intro u hu _
    show I _ = ((0 : ℕ) : ℤ)
    rw [neg _ (by omega)]; rfl
  · intro u hu _
    show I _ = (if false = true then 1 else 0)
    rw [neg _ (by omega)]; rfl
  · intro u hu _
    show I _ = ((0 : ℕ) : ℤ)
    rw [neg _ (by omega)]; rfl
  · intro u hu _
    exact neg _ (by omega)
  · have hI' : I (4 + n + 2 * l.length) = 0 := by
      rw [hI _ le_rfl]
      unfold I0f
      rw [if_pos (by omega),
        show (4 + (n : ℤ) + 2 * l.length).toNat = 4 + n + 2 * l.length by omega,
        cells_tail D Dh n vs l hvs, List.getD_eq_default _ _ (by rw [flat_length])]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c0, c1, c2, c3,
        mkPar', AS.init, List.length_nil]
      push_cast; ring
    · simp [Function.update_apply, AS.init]
    · exact hI'
    · intro i hi; simp [AS.init] at hi
    · intro z _ _; rfl

/-! ### The whole program -/

noncomputable def progG : Program := preB ++ mainB 109

def castZ (p : ℕ × ℕ) : ℤ × ℤ := (p.1, p.2)

def normN (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

lemma normZ_cast (p : ℕ × ℕ) : normZ (castZ p) = castZ (normN p) := by
  simp [normZ, castZ, normN, Nat.cast_min, Nat.cast_max]

lemma sym_normN (p : ℕ × ℕ) : s((normN p).1, (normN p).2) = s(p.1, p.2) := by
  unfold normN
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact Sym2.eq_swap

lemma lexPairs_pairwise (V : Finset ℕ) :
    (lexPairs V).Pairwise (fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) := by
  have hs : (V.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort V (· ≤ ·)).and (Finset.sort_nodup V (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  unfold lexPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, hs.imp (fun {a b} h x hx y hy => ?_)⟩
  · rw [List.pairwise_map]
    exact (hs.filter _).imp (fun h => Or.inr ⟨rfl, h⟩)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact Or.inl h

lemma lex_srt (G : Graph) : Srt ((lexEdges G).map castZ) := by
  unfold Srt
  rw [List.pairwise_map]
  refine ((lexPairs_pairwise G.V).filter _).imp (fun {a b} h => ?_)
  show decide ((a.1 : ℤ) < b.1 ∨ (a.1 : ℤ) = b.1 ∧ (a.2 : ℤ) ≤ b.2) = true
  rw [decide_eq_true_eq]
  omega

lemma facts (n : ℕ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hV : G.V = Finset.Icc 1 n) (h : IsEncoding G vs es) :
    vs.length = n ∧ (∀ p ∈ lexEdges G, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) ∧
      es.length = G.E.card ∧ (lexEdges G).length = es.length ∧
      (es.map normN).Perm (lexEdges G) := by
  obtain ⟨nd, hvs, nde, he⟩ := h
  have hcard : es.length = G.E.card := by
    rw [← he, List.toFinset_card_of_nodup nde, List.length_map]
  have hmap : (es.map normN).map (fun p => s(p.1, p.2)) = es.map (fun p => s(p.1, p.2)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p _ => sym_normN p)
  have ndn : (es.map normN).Nodup := by
    refine List.Nodup.of_map (fun p => s(p.1, p.2)) ?_
    rw [hmap]; exact nde
  have hperm : (es.map normN).Perm (lexEdges G) := by
    rw [List.perm_ext_iff_of_nodup ndn (lexEdges_nodup G)]
    intro q
    rw [mem_lexEdges]
    constructor
    · intro hq
      have hqE : s(q.1, q.2) ∈ G.E := by
        rw [← he, List.mem_toFinset, ← hmap]
        exact List.mem_map.2 ⟨q, hq, rfl⟩
      have h1 := G.edge_subset _ hqE q.1 (Sym2.mem_mk_left _ _)
      have h2 := G.edge_subset _ hqE q.2 (Sym2.mem_mk_right _ _)
      have h3 := G.loopless _ hqE
      rw [Sym2.mk_isDiag_iff] at h3
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      refine ⟨⟨h1, h2, lt_of_le_of_ne ?_ h3⟩, hqE⟩
      exact min_le_max
    · rintro ⟨⟨_, _, hlt⟩, hqE⟩
      rw [← he, List.mem_toFinset, ← hmap] at hqE
      obtain ⟨r, hr, e⟩ := List.mem_map.1 hqE
      have hr' : r.1 ≤ r.2 := by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hr
        exact min_le_max
      have : r = q := by
        rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
        · exact Prod.ext a b
        · omega
      exact this ▸ hr
  refine ⟨?_, ?_, hcard, ?_, hperm⟩
  · rw [← List.toFinset_card_of_nodup nd, hvs, hV, Nat.card_Icc]; omega
  · intro p hp
    obtain ⟨⟨a, b, c⟩, _⟩ := (mem_lexEdges G p).1 hp
    rw [hV, Finset.mem_Icc] at a b
    omega
  · rw [← hperm.length_eq, List.length_map]

lemma flat_castZ_arr (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) :
    Arr (I0f (cells D Dh n vs es)) (4 + n) (es.map castZ) := by
  refine Arr_of_get _ _ _ (fun j hj => ?_)
  have hj' : j < es.length := by simpa using hj
  have a : (0 : ℤ) ≤ 4 + n + 2 * j := by omega
  have b : (0 : ℤ) ≤ 4 + n + 2 * j + 1 := by omega
  unfold I0f
  rw [if_pos a, if_pos b,
    show (4 + (n : ℤ) + 2 * j).toNat = 4 + n + 2 * j by omega,
    show (4 + (n : ℤ) + 2 * j + 1).toNat = 4 + n + (2 * j + 1) by omega,
    cells_tail D Dh n vs es hvs, cells_tail D Dh n vs es hvs, List.getElem_map]
  exact flat_get es j hj'

/-- The cells before the edge list depend only on its length. -/
lemma cells_head (D Dh n : ℕ) (vs : List ℕ) (es l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hlen : l.length = es.length) (z : ℤ) (hz : z < 4 + n) :
    I0f (cells D Dh n vs es) z = I0f (cells D Dh n vs l) z := by
  unfold I0f
  by_cases h : 0 ≤ z
  swap
  · rw [if_neg h, if_neg h]
  rw [if_pos h, if_pos h]
  have key : ∀ l' : List (ℕ × ℕ), (cells D Dh n vs l').getD z.toNat 0
      = ([(D : ℤ), (Dh : ℤ), (n : ℤ), (l'.length : ℤ)] ++ vs.map (fun v => (v : ℤ))).getD
        z.toNat 0 := by
    intro l'
    have e : cells D Dh n vs l'
        = ([(D : ℤ), (Dh : ℤ), (n : ℤ), (l'.length : ℤ)] ++ vs.map (fun v => (v : ℤ))) ++
          l'.flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)]) := by
      simp [cells]
    rw [e, List.getD_append]
    simp [hvs]; omega
  rw [key, key, hlen]

lemma admissible_progG : Admissible progG := by
  have key : Ok progG := by
    unfold progG
    refine Ok_append ?_ ?_
    · unfold preB head normB sortB mergeB cmpB takeB copyB resetB used
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
    · unfold mainB
      refine Ok_append Ok_prologue (Ok_append ?_ (Ok_append (Ok_one trivial)
        (Ok_append ?_ (Ok_append (Ok_one trivial) (Ok_append ?_ (Ok_append ?_
        (Ok_append ?_ (Ok_one trivial))))))))
      · unfold etaLoop
        exact Ok_append (Ok_one trivial) (Ok_append (Ok_etaB _) (Ok_two trivial trivial))
      · unfold edgeLoop edgeBody
        refine Ok_append (Ok_one trivial) (Ok_append (Ok_append ?_ (Ok_append (Ok_skipB _)
          (Ok_append (Ok_two trivial trivial) (Ok_append (Ok_skipB _) (Ok_append (Ok_addBk _)
          (Ok_append (Ok_one trivial) (Ok_append (Ok_procBk _)
          (Ok_append (Ok_one trivial) (Ok_procBk _))))))))) (Ok_two trivial trivial))
        repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
      · unfold finLoop finBody
        exact Ok_append (Ok_one trivial) (Ok_append (Ok_append (Ok_two trivial trivial)
          (Ok_skipB _)) (Ok_two trivial trivial))
      · repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
      · unfold greedyLoop
        exact Ok_append (Ok_one trivial) (Ok_append (Ok_greedyBody _) (Ok_two trivial trivial))
  intro op hop
  have h := key op hop
  cases op with
  | core i =>
    cases i with
    | const d v => exact h
    | accept => exact h
    | reject => exact h
    | _ => trivial
  | _ => trivial

end NodeStableProj.Dev.ProgG
end

section
/-! The relabelling program: replace vertex labels by their ranks, run the program for the vertex
set `[n]` (relocated), translate the output back. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.ProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.Dev.Prog NodeStableProj.Dev.ProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### Relocation -/

def relo (K L : ℕ) : Instr → Instr
  | .core (.jle i tg) => .core (.jle i (tg + K))
  | .core (.pjle q i tg) => .core (.pjle q i (tg + K))
  | .halt => .core (.pjle 0 0 L)
  | op => op

def shiftS (K : ℕ) (s : State) : State := { s with core := { s.core with pc := s.core.pc + K } }

lemma step_relo (A Q : Program) (K L : ℕ) (hQ : ∀ i op, A[i]? = some op →
      Q[i + K]? = some (relo K L op)) (t : ℕ → unitInterval) (s : State) (op : Instr)
    (hs : s.halted = false) (hop : A[s.core.pc]? = some op) (hne : op ≠ .halt) :
    step Q t (shiftS K s) = shiftS K (step A t s) ∧ (step A t s).halted = false := by
  have hq := hQ _ _ hop
  obtain ⟨⟨pc, R, Pt, M⟩, I, cur, h⟩ := s
  simp only at hs hop hq
  subst hs
  have e : pc + 1 + K = pc + K + 1 := by omega
  cases op with
  | halt => exact absurd rfl hne
  | core i =>
    have hc : (coreProgram A)[pc]? = some i := core_at hop
    cases i with
    | jle i tg =>
      have hc' : (coreProgram Q)[pc + K]? = some (.jle i (tg + K)) := core_at hq
      simp only [step, shiftS, hop, hq, relo, RAMStep, hc, hc', Bool.false_eq_true, if_false]
      by_cases h : R i ≤ 0 <;> simp [h, e]
    | pjle q i tg =>
      have hc' : (coreProgram Q)[pc + K]? = some (.pjle q i (tg + K)) := core_at hq
      simp only [step, shiftS, hop, hq, relo, RAMStep, hc, hc', Bool.false_eq_true, if_false]
      by_cases h : Pt q ≤ Pt i <;> simp [h, e]
    | _ =>
      have hc' := core_at (P := Q) (pc := pc + K) hq
      simp [step, shiftS, hop, hq, relo, RAMStep, hc, hc', e]
  | _ => simp [step, shiftS, hop, hq, relo, e]

lemma sim_relo (A Q : Program) (K L : ℕ) (hQ : ∀ i op, A[i]? = some op →
      Q[i + K]? = some (relo K L op)) (t : ℕ → unitInterval) (n : ℕ) :
    ∀ s : State, s.halted = false → ((step A t)^[n] s).halted = true →
      To Q t n (shiftS K s) (fun st => ∃ R, st = mk L R ((step A t)^[n] s).core.ptrs
        ((step A t)^[n] s).core.mem ((step A t)^[n] s).imem ((step A t)^[n] s).cursor) := by
  induction n with
  | zero => intro s h h'; rw [Function.iterate_zero_apply, h] at h'; simp at h'
  | succ n ih =>
    intro s hs hn
    cases hop : A[s.core.pc]? with
    | none =>
      have fix : step A t s = s := by
        unfold step; rw [if_neg (by simp [hs])]; simp only [hop]
      rw [Function.iterate_fixed fix, hs] at hn
      simp at hn
    | some op =>
      by_cases hh : op = .halt
      · subst hh
        have e1 : step A t s = ⟨{ s.core with pc := s.core.pc + 1 }, s.imem, s.cursor, true⟩ := by
          unfold step; rw [if_neg (by simp [hs])]; simp only [hop]
        have e2 : (step A t)^[n + 1] s
            = ⟨{ s.core with pc := s.core.pc + 1 }, s.imem, s.cursor, true⟩ := by
          rw [Function.iterate_succ_apply, e1]
          exact Function.iterate_fixed (by unfold step; rw [if_pos rfl]) n
        rw [e2]
        have hq := hQ _ _ hop
        refine To.mono (k := 0 + 1) ?_ (by omega)
        obtain ⟨⟨pc, R, Pt, M⟩, I, cur, h⟩ := s
        simp only at hs hq
        subst hs
        refine i_pjle_t (P := Q) (pc := pc + K) (q := 0) (i := 0) (tg := L) hq le_rfl
          (To.done ⟨R, rfl⟩)
      · obtain ⟨e, hf⟩ := step_relo A Q K L hQ t s op hs hop hh
        refine To.step1 e ?_
        rw [Function.iterate_succ_apply] at hn ⊢
        exact ih _ hf hn

/-! ### The loops of the preprocessing -/

def dupB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 73 76 (pc + 8)), .iload 78 76, .istore 77 78, .padd 77 77 31, .istore 77 78,
    .padd 77 77 31, .padd 76 76 31, c_ (.pjle 31 31 pc) ]

lemma dup_spec (hP : At P pc (dupB pc)) (N : ℕ) :
    ∀ (c o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 31 = 1 → Pt 76 = c → Pt 77 = o →
      Pt 73 = c + N → c + N ≤ o →
      To P t (8 * N + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 8) R Pt' M I' cur ∧
        (∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → Pt' r = Pt r) ∧
        (∀ j : ℕ, j < N → I' (o + 2 * j) = I (c + j) ∧ I' (o + 2 * j + 1) = I (c + j)) ∧
        (∀ z, z < o → I' z = I z)) := by
  induction N with
  | zero =>
    intro c o Pt I h31 h76 h77 h73 _
    refine i_pjle_t (k := 0) (hP 0 (by simp [dupB])) (by rw [h73, h76]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun j hj => by omega, fun _ _ => rfl⟩
  | succ N ih =>
    intro c o Pt I h31 h76 h77 h73 ho
    push_cast at h73 ho
    refine To.mono (k := (8 * N + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [dupB])) (by rw [h73, h76]; omega) ?_
    refine i_iload (hP 1 (by simp [dupB])) ?_
    refine i_istore (hP 2 (by simp [dupB])) ?_
    refine i_padd (hP 3 (by simp [dupB])) ?_
    refine i_istore (hP 4 (by simp [dupB])) ?_
    refine i_padd (hP 5 (by simp [dupB])) ?_
    refine i_padd (hP 6 (by simp [dupB])) ?_
    refine i_pjle_t (hP 7 (by simp [dupB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h31, h76, h77]
    generalize hQ : Function.update (Function.update (Function.update
      (Function.update Pt 78 (I c)) 77 (o + 1)) 77 (o + 1 + 1)) 76 (c + 1) = Q
    have low : ∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → Q r = Pt r := by
      intro r a b d
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, if_false]
    have w76 : Q 76 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    have w77 : Q 77 = o + 1 + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update (Function.update I o (I c)) (o + 1) (I c) = I1
    have k1 : ∀ z, z ≠ o → z ≠ o + 1 → I1 z = I z := by
      intro z a b; rw [← hI1, Function.update_of_ne b, Function.update_of_ne a]
    have v0 : I1 o = I c := by
      rw [← hI1, Function.update_of_ne (by omega), Function.update_self]
    have v1 : I1 (o + 1) = I c := by rw [← hI1, Function.update_self]
    refine (ih (c + 1) (o + 1 + 1) Q I1 (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31)
      w76 w77 (by rw [low 73 (by omega) (by omega) (by omega), h73]; ring) (by omega)).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a, keep⟩ := h
    refine ⟨Q', I', rfl, fun r a b d => by rw [k r a b d, low r a b d], fun j hj => ?_,
      fun z hz => by rw [keep z (by omega), k1 z (by omega) (by omega)]⟩
    cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact ⟨by rw [keep o (by omega), v0], by rw [keep (o + 1) (by omega), v1]⟩
    | succ j =>
      have h := a j (by omega)
      have e1 : o + 1 + 1 + 2 * (j : ℤ) = o + 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      have e2 : c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2] at h
      rw [h.1, h.2, k1 _ (by omega) (by omega)]
      exact ⟨rfl, rfl⟩

def tabB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 73 76 (pc + 10)), .iload 79 77, .istore 76 79, .psub 80 0 79, .psub 80 80 31,
    .istore 80 78, .padd 77 77 32, .padd 78 78 31, .padd 76 76 31, c_ (.pjle 31 31 pc) ]

lemma tab_spec (hP : At P pc (tabB pc)) (x : List ℕ) :
    ∀ (c o r : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), x.Nodup → Pt 0 = 0 → Pt 31 = 1 → Pt 32 = 2 →
      Pt 76 = c → Pt 77 = o → Pt 78 = r → Pt 73 = c + x.length → 0 ≤ c → c + x.length ≤ o →
      (∀ j (h : j < x.length), I (o + 2 * j) = x[j]) →
      To P t (10 * x.length + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 10) R Pt' M I' cur ∧
        (∀ q, q ≠ 76 → q ≠ 77 → q ≠ 78 → q ≠ 79 → q ≠ 80 → Pt' q = Pt q) ∧
        (∀ j (h : j < x.length), I' (c + j) = x[j] ∧ I' (-(x[j] : ℤ) - 1) = r + j) ∧
        (∀ z, (z < c ∨ c + x.length ≤ z) → (∀ v ∈ x, z ≠ -(v : ℤ) - 1) → I' z = I z)) := by
  induction x with
  | nil =>
    intro c o r Pt I _ _ _ _ h76 _ _ h73 _ _ _
    refine i_pjle_t (k := 0) (hP 0 (by simp [tabB])) (by rw [h73, h76]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ _ _ => rfl, fun j hj => by simp at hj, fun _ _ _ => rfl⟩
  | cons v x ih =>
    intro c o r Pt I nd h0 h31 h32 h76 h77 h78 h73 hc ho hx
    have lz : ((v :: x).length : ℤ) = x.length + 1 := by simp
    rw [lz] at h73 ho
    obtain ⟨hv, nd'⟩ := List.nodup_cons.1 nd
    have hI0 : I o = v := by
      have := hx 0 (by simp)
      simpa using this
    refine To.mono (k := (10 * x.length + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_
      (by rw [List.length_cons]; omega)
    refine i_pjle_f (hP 0 (by simp [tabB])) (by rw [h73, h76]; omega) ?_
    refine i_iload (hP 1 (by simp [tabB])) ?_
    refine i_istore (hP 2 (by simp [tabB])) ?_
    refine i_psub (hP 3 (by simp [tabB])) ?_
    refine i_psub (hP 4 (by simp [tabB])) ?_
    refine i_istore (hP 5 (by simp [tabB])) ?_
    refine i_padd (hP 6 (by simp [tabB])) ?_
    refine i_padd (hP 7 (by simp [tabB])) ?_
    refine i_padd (hP 8 (by simp [tabB])) ?_
    refine i_pjle_t (hP 9 (by simp [tabB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h31, h32, h76, h77,
      h78, hI0, zero_sub]
    generalize hQ : Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update Pt 79 (v : ℤ)) 80 (-(v : ℤ))) 80 (-(v : ℤ) - 1))
      77 (o + 2)) 78 (r + 1)) 76 (c + 1) = Q
    have low : ∀ q, q ≠ 76 → q ≠ 77 → q ≠ 78 → q ≠ 79 → q ≠ 80 → Q q = Pt q := by
      intro q a b d e f
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, e, f, if_false]
    have w76 : Q 76 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    have w77 : Q 77 = o + 2 := by rw [← hQ]; simp [Function.update_apply]
    have w78 : Q 78 = r + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update (Function.update I c (v : ℤ)) (-(v : ℤ) - 1) r = I1
    have k1 : ∀ z, z ≠ c → z ≠ -(v : ℤ) - 1 → I1 z = I z := by
      intro z a b; rw [← hI1, Function.update_of_ne b, Function.update_of_ne a]
    have v0 : I1 c = v := by
      rw [← hI1, Function.update_of_ne (by omega), Function.update_self]
    have v1 : I1 (-(v : ℤ) - 1) = r := by rw [← hI1, Function.update_self]
    have hx' : ∀ j (h : j < x.length), I1 (o + 2 + 2 * j) = x[j] := by
      intro j hj
      rw [k1 _ (by omega) (by omega)]
      have := hx (j + 1) (by simpa using hj)
      have e : o + 2 * ((j + 1 : ℕ) : ℤ) = o + 2 + 2 * j := by push_cast; ring
      rw [e] at this
      simpa using this
    refine (ih (c + 1) (o + 2) (r + 1) Q I1 nd'
      (by rw [low 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h0)
      (by rw [low 31 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h31)
      (by rw [low 32 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h32)
      w76 w77 w78
      (by rw [low 73 (by omega) (by omega) (by omega) (by omega) (by omega), h73]; ring)
      (by omega) (by omega) hx').trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a, keep⟩ := h
    refine ⟨Q', I', rfl, fun q a b d e f => by rw [k q a b d e f, low q a b d e f],
      fun j hj => ?_, fun z hz hz' => ?_⟩
    · cases j with
      | zero =>
        simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero]
        refine ⟨?_, ?_⟩
        · rw [keep c (Or.inl (by omega)) (fun w _ => by omega), v0]
        · rw [keep (-(v : ℤ) - 1) (Or.inl (by omega)) (fun w hw => ?_), v1]
          intro h
          exact hv (by rw [show v = w by omega]; exact hw)
      | succ j =>
        have h := a j (by simpa using hj)
        have e1 : c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        have e2 : r + 1 + (j : ℤ) = r + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, e2] at h
        simpa using h
    · rw [lz] at hz
      have hz1 := hz' v List.mem_cons_self
      rw [keep z (by omega) (fun w hw => hz' w (List.mem_cons_of_mem _ hw)),
        k1 z (by omega) hz1]

def rewB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 74 76 (pc + 8)), .iload 79 76, .psub 80 0 79, .psub 80 80 31, .iload 78 80,
    .istore 76 78, .padd 76 76 31, c_ (.pjle 31 31 pc) ]

lemma rew_spec (hP : At P pc (rewB pc)) (N : ℕ) :
    ∀ (c : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 0 = 0 → Pt 31 = 1 → Pt 76 = c → Pt 74 = c + N →
      0 ≤ c → (∀ j : ℕ, j < N → 0 ≤ I (c + j)) →
      To P t (8 * N + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 8) R Pt' M I' cur ∧
        (∀ q, q ≠ 76 → q ≠ 78 → q ≠ 79 → q ≠ 80 → Pt' q = Pt q) ∧
        (∀ j : ℕ, j < N → I' (c + j) = I (-(I (c + j)) - 1)) ∧
        (∀ z, (z < c ∨ c + N ≤ z) → I' z = I z)) := by
  induction N with
  | zero =>
    intro c Pt I _ _ h76 h74 _ _
    refine i_pjle_t (k := 0) (hP 0 (by simp [rewB])) (by rw [h74, h76]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ _ => rfl, fun j hj => by omega, fun _ _ => rfl⟩
  | succ N ih =>
    intro c Pt I h0 h31 h76 h74 hc hpos
    push_cast at h74
    have p0 : 0 ≤ I c := by simpa using hpos 0 (by omega)
    refine To.mono (k := (8 * N + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [rewB])) (by rw [h74, h76]; omega) ?_
    refine i_iload (hP 1 (by simp [rewB])) ?_
    refine i_psub (hP 2 (by simp [rewB])) ?_
    refine i_psub (hP 3 (by simp [rewB])) ?_
    refine i_iload (hP 4 (by simp [rewB])) ?_
    refine i_istore (hP 5 (by simp [rewB])) ?_
    refine i_padd (hP 6 (by simp [rewB])) ?_
    refine i_pjle_t (hP 7 (by simp [rewB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h31, h76, zero_sub]
    generalize hQ : Function.update (Function.update (Function.update (Function.update
      (Function.update Pt 79 (I c)) 80 (-I c)) 80 (-I c - 1)) 78 (I (-I c - 1))) 76 (c + 1) = Q
    have low : ∀ q, q ≠ 76 → q ≠ 78 → q ≠ 79 → q ≠ 80 → Q q = Pt q := by
      intro q a b d e
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, e, if_false]
    have w76 : Q 76 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update I c (I (-I c - 1)) = I1
    have k1 : ∀ z, z ≠ c → I1 z = I z := by
      intro z a; rw [← hI1, Function.update_of_ne a]
    have v0 : I1 c = I (-I c - 1) := by rw [← hI1, Function.update_self]
    have e : ∀ j : ℕ, c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) := fun j => by push_cast; ring
    have hpos' : ∀ j : ℕ, j < N → 0 ≤ I1 (c + 1 + j) := by
      intro j hj
      rw [k1 _ (by omega), e]
      exact hpos _ (by omega)
    refine (ih (c + 1) Q I1
      (by rw [low 0 (by omega) (by omega) (by omega) (by omega)]; exact h0)
      (by rw [low 31 (by omega) (by omega) (by omega) (by omega)]; exact h31) w76
      (by rw [low 74 (by omega) (by omega) (by omega) (by omega), h74]; ring) (by omega)
      hpos').trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a, keep⟩ := h
    refine ⟨Q', I', rfl, fun q a b d f => by rw [k q a b d f, low q a b d f], fun j hj => ?_,
      fun z hz => ?_⟩
    · cases j with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        rw [keep c (Or.inl (by omega)), v0]
      | succ j =>
        have h := a j (by omega)
        have hp : 0 ≤ I (c + ((j + 1 : ℕ) : ℤ)) := hpos _ hj
        rw [e, k1 (c + ((j + 1 : ℕ) : ℤ)) (by omega), k1 _ (by omega)] at h
        exact h
    · push_cast at hz
      rw [keep z (by omega), k1 z (by omega)]

def clrB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 73 76 (pc + 7)), .iload 79 76, .psub 80 0 79, .psub 80 80 31, .istore 80 0,
    .padd 76 76 31, c_ (.pjle 31 31 pc) ]

lemma clr_spec (hP : At P pc (clrB pc)) (x : List ℕ) :
    ∀ (c : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 0 = 0 → Pt 31 = 1 → Pt 76 = c →
      Pt 73 = c + x.length → 0 ≤ c → (∀ j (h : j < x.length), I (c + j) = x[j]) →
      To P t (7 * x.length + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 7) R Pt' M I' cur ∧
        (∀ q, q ≠ 76 → q ≠ 79 → q ≠ 80 → Pt' q = Pt q) ∧
        (∀ v ∈ x, I' (-(v : ℤ) - 1) = 0) ∧
        (∀ z, (∀ v ∈ x, z ≠ -(v : ℤ) - 1) → I' z = I z)) := by
  induction x with
  | nil =>
    intro c Pt I _ _ h76 h73 _ _
    refine i_pjle_t (k := 0) (hP 0 (by simp [clrB])) (by rw [h73, h76]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun v hv => by simp at hv, fun _ _ => rfl⟩
  | cons v x ih =>
    intro c Pt I h0 h31 h76 h73 hc hx
    have lz : ((v :: x).length : ℤ) = x.length + 1 := by simp
    rw [lz] at h73
    have hI0 : I c = v := by
      have := hx 0 (by simp)
      simpa using this
    refine To.mono (k := (7 * x.length + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_
      (by rw [List.length_cons]; omega)
    refine i_pjle_f (hP 0 (by simp [clrB])) (by rw [h73, h76]; omega) ?_
    refine i_iload (hP 1 (by simp [clrB])) ?_
    refine i_psub (hP 2 (by simp [clrB])) ?_
    refine i_psub (hP 3 (by simp [clrB])) ?_
    refine i_istore (hP 4 (by simp [clrB])) ?_
    refine i_padd (hP 5 (by simp [clrB])) ?_
    refine i_pjle_t (hP 6 (by simp [clrB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h31, h76, hI0,
      zero_sub]
    generalize hQ : Function.update (Function.update (Function.update
      (Function.update Pt 79 (v : ℤ)) 80 (-(v : ℤ))) 80 (-(v : ℤ) - 1)) 76 (c + 1) = Q
    have low : ∀ q, q ≠ 76 → q ≠ 79 → q ≠ 80 → Q q = Pt q := by
      intro q a b d
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, if_false]
    have w76 : Q 76 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update I (-(v : ℤ) - 1) 0 = I1
    have k1 : ∀ z, z ≠ -(v : ℤ) - 1 → I1 z = I z := by
      intro z a; rw [← hI1, Function.update_of_ne a]
    have v0 : I1 (-(v : ℤ) - 1) = 0 := by rw [← hI1, Function.update_self]
    have hx' : ∀ j (h : j < x.length), I1 (c + 1 + j) = x[j] := by
      intro j hj
      rw [k1 _ (by omega)]
      have := hx (j + 1) (by simpa using hj)
      have e : c + ((j + 1 : ℕ) : ℤ) = c + 1 + j := by push_cast; ring
      rw [e] at this
      simpa using this
    refine (ih (c + 1) Q I1 (by rw [low 0 (by omega) (by omega) (by omega)]; exact h0)
      (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31) w76
      (by rw [low 73 (by omega) (by omega) (by omega), h73]; ring) (by omega) hx').trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a, keep⟩ := h
    refine ⟨Q', I', rfl, fun q a b d => by rw [k q a b d, low q a b d], fun w hw => ?_,
      fun z hz => ?_⟩
    · by_cases h : w ∈ x
      · exact a w h
      · have e : w = v := by simpa [h] using hw
        subst e
        rw [keep _ (fun u hu => ?_), v0]
        intro h'
        exact h (by rw [show w = u by omega]; exact hu)
    · rw [keep z (fun w hw => hz w (List.mem_cons_of_mem _ hw)),
        k1 z (hz v List.mem_cons_self)]

/-! ### The translation of the output -/

def trB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 75 74 (pc + 7)), .iload 76 74, .padd 76 76 72, .iload 77 76, .istore 74 77,
    .padd 74 74 70, c_ (.pjle 70 70 pc) ]

lemma tr_spec (hP : At P pc (trB pc)) (a : ℤ) (n : ℕ) (N : ℕ) :
    ∀ (c : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 70 = 1 → Pt 72 = 3 → Pt 74 = c → Pt 75 = c + N →
      (3 + (n : ℤ)) < a → a ≤ c → (∀ j : ℕ, j < N → 1 ≤ I (c + j) ∧ I (c + j) ≤ n) →
      To P t (7 * N + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 7) R Pt' M I' cur ∧
        (∀ q, q ≠ 74 → q ≠ 76 → q ≠ 77 → Pt' q = Pt q) ∧
        (∀ j : ℕ, j < N → I' (c + j) = I (3 + I (c + j))) ∧
        (∀ z, z < c → I' z = I z)) := by
  induction N with
  | zero =>
    intro c Pt I _ _ h74 h75 _ _ _
    refine i_pjle_t (k := 0) (hP 0 (by simp [trB])) (by rw [h74, h75]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun j hj => by omega, fun _ _ => rfl⟩
  | succ N ih =>
    intro c Pt I h70 h72 h74 h75 ha hac hb
    push_cast at h75
    have p0 : 1 ≤ I c ∧ I c ≤ n := by simpa using hb 0 (by omega)
    refine To.mono (k := (7 * N + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [trB])) (by rw [h74, h75]; omega) ?_
    refine i_iload (hP 1 (by simp [trB])) ?_
    refine i_padd (hP 2 (by simp [trB])) ?_
    refine i_iload (hP 3 (by simp [trB])) ?_
    refine i_istore (hP 4 (by simp [trB])) ?_
    refine i_padd (hP 5 (by simp [trB])) ?_
    refine i_pjle_t (hP 6 (by simp [trB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h70, h72, h74,
      add_comm (I c) 3]
    generalize hQ : Function.update (Function.update (Function.update
      (Function.update Pt 76 (I c)) 76 (3 + I c)) 77 (I (3 + I c))) 74 (c + 1) = Q
    have low : ∀ q, q ≠ 74 → q ≠ 76 → q ≠ 77 → Q q = Pt q := by
      intro q a b d
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, if_false]
    have w74 : Q 74 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update I c (I (3 + I c)) = I1
    have k1 : ∀ z, z ≠ c → I1 z = I z := by
      intro z a; rw [← hI1, Function.update_of_ne a]
    have v0 : I1 c = I (3 + I c) := by rw [← hI1, Function.update_self]
    have e : ∀ j : ℕ, c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) := fun j => by push_cast; ring
    have hb' : ∀ j : ℕ, j < N → 1 ≤ I1 (c + 1 + j) ∧ I1 (c + 1 + j) ≤ n := by
      intro j hj
      rw [k1 _ (by omega), e]
      exact hb _ (by omega)
    refine (ih (c + 1) Q I1 (by rw [low 70 (by omega) (by omega) (by omega)]; exact h70)
      (by rw [low 72 (by omega) (by omega) (by omega)]; exact h72) w74
      (by rw [low 75 (by omega) (by omega) (by omega), h75]; ring) ha (by omega) hb').trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a', keep⟩ := h
    refine ⟨Q', I', rfl, fun q a b d => by rw [k q a b d, low q a b d], fun j hj => ?_,
      fun z hz => by rw [keep z (by omega), k1 z (by omega)]⟩
    cases j with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [keep c (by omega), v0]
    | succ j =>
      have h := a' j (by omega)
      have hp := hb (j + 1) hj
      rw [e, k1 (c + ((j + 1 : ℕ) : ℤ)) (by omega), k1 _ (by omega)] at h
      exact h

def postB (L : ℕ) : List Instr :=
  [ c_ (.pset 70 1), c_ (.pset 71 2), c_ (.pset 72 3), .iload 73 1, .padd 74 1 70,
    .padd 75 73 73, .padd 75 75 74 ] ++ (trB (L + 7) ++ [.halt])

lemma post_spec {L : ℕ} (hP : At P L (postB L)) (n k : ℕ) (a : ℤ) (h1 : Pt 1 = a)
    (hk : I a = k) (ha : 3 + (n : ℤ) < a)
    (hb : ∀ j : ℕ, j < 2 * k → 1 ≤ I (a + 1 + j) ∧ I (a + 1 + j) ≤ n) :
    To P t (14 * k + 10) (mk L R Pt M I cur) (fun st => st.halted = true ∧
      st.core.ptrs 1 = a ∧ st.imem a = k ∧
      ∀ j : ℕ, j < 2 * k → st.imem (a + 1 + j) = I (3 + I (a + 1 + j))) := by
  have p1 : At P L [ c_ (.pset 70 1), c_ (.pset 71 2), c_ (.pset 72 3), .iload 73 1, .padd 74 1 70,
      .padd 75 73 73, .padd 75 75 74 ] := At.left hP
  have r := At.right (pc' := L + 7) hP rfl
  have p2 : At P (L + 7) (trB (L + 7)) := At.left r
  have p3 : At P (L + 14) [.halt] := At.right (pc' := L + 14) r (by simp [trB])
  refine To.mono (k := ((7 * (2 * k) + 1) + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine i_pset (p1 0 (by simp)) ?_
  refine i_pset (p1 1 (by simp)) ?_
  refine i_pset (p1 2 (by simp)) ?_
  refine i_iload (p1 3 (by simp)) ?_
  refine i_padd (p1 4 (by simp)) ?_
  refine i_padd (p1 5 (by simp)) ?_
  refine i_padd (p1 6 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h1, hk]
  generalize hQ : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update Pt 70 1) 71 2) 72 3) 73 (k : ℤ))
    74 (a + 1)) 75 ((k : ℤ) + k)) 75 ((k : ℤ) + k + (a + 1)) = Q
  have q1 : Q 1 = a := by rw [← hQ]; simp [Function.update_apply, h1]
  have q70 : Q 70 = 1 := by rw [← hQ]; simp [Function.update_apply]
  have q72 : Q 72 = 3 := by rw [← hQ]; simp [Function.update_apply]
  have q74 : Q 74 = a + 1 := by rw [← hQ]; simp [Function.update_apply]
  have q75 : Q 75 = a + 1 + ((2 * k : ℕ) : ℤ) := by
    rw [← hQ]; simp [Function.update_apply]; ring
  refine (tr_spec p2 a n (2 * k) (a + 1) Q I q70 q72 q74 q75 ha (by omega) hb).trans (k2 := 1)
    (fun st h => ?_) le_rfl
  obtain ⟨Q', I', rfl, kk, av, keep⟩ := h
  refine i_halt (p3 0 (by simp)) ⟨rfl, ?_, ?_, av⟩
  · show Q' 1 = a
    rw [kk 1 (by omega) (by omega) (by omega), q1]
  · show I' a = k
    rw [keep a (by omega), hk]

end NodeStableProj.Dev.ProgE
end

section
/-! The whole relabelling program and its run. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.ProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.Dev.Prog NodeStableProj.Dev.ProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The main program of `ProgG`, with the memory it preserves -/

/-- The final state of the main program: halted, output base in `p[1]`, input cells preserved,
and the output list. -/
def MPost' (Dh n : ℕ) (l : List (ℕ × ℕ)) (I0 : ℤ → ℤ) (σ : AS) (st : State) : Prop :=
  st.halted = true ∧ st.core.ptrs 1 = 4 + n + 2 * l.length ∧
    (∀ z : ℤ, 0 ≤ z → z < 4 + n + 2 * l.length → st.imem z = I0 z) ∧
    ∃ H : List (ℕ × ℕ), st.imem (4 + n + 2 * l.length) = H.length ∧
      (∀ i (h : i < H.length),
        st.imem (4 + n + 2 * l.length + 1 + 2 * i) = (H[i]).1 ∧
        st.imem (4 + n + 2 * l.length + 2 + 2 * i) = (H[i]).2) ∧
      toE H = outE Dh l σ ∧ (H = σ.H ∨ H = (greedy Dh l).2)

lemma main_run' {K : ℕ} (hPm : At P K (mainB K)) (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ)
    (l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) (I : ℤ → ℤ) (hI : Agree D Dh n vs l I) :
    To P t (72 * n + 240 * l.length + 40) (mk K (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => MPost' Dh n l I
        (trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init) st) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := main_parts K hPm
  set G := mkPar' D Dh n l.length ε I with hG
  have hE : Edges G l := mkEdges' D Dh n ε vs l I hI hvs hl
  have gn : G.n = n := rfl
  have gD : G.D = D := rfl
  have gDh : G.Dh = Dh := rfl
  have gτ : G.τ = ((D : ℝ) + Dh) / 2 := rfl
  have gε : G.ε = ε := rfl
  set σ1 := trun D Dh (((D : ℝ) + Dh) / 2) ε t ((List.range' 1 n).map AOp.eta) 0 AS.init with h1
  set σ2 := trun D Dh (((D : ℝ) + Dh) / 2) ε t (l.flatMap edgeOps) n σ1 with h2
  set σ3 := trun D Dh (((D : ℝ) + Dh) / 2) ε t
    ((List.range' 1 n).map fun u => AOp.skip u n) (n + 4 * l.length) σ2 with h3
  have hall : trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init = σ3 := by
    have hlen := flatMap_edgeOps_length l
    unfold aops
    rw [trun_append, trun_append, h3, h2, h1]
    simp only [List.length_map, List.length_range', hlen, Nat.zero_add]
  rw [hall]
  refine (prologue_spec' p1 D Dh n ε vs l hvs I hI).trans
    (k2 := 72 * n + 240 * l.length + 16) (fun st h => ?_) (by omega)
  obtain ⟨R, Pt, rfl, hS, h22⟩ := h
  refine (etaLoop_spec p2 n 1 le_rfl (by rw [gn]; omega) _ R Pt _ _ 0 hS h22).trans
    (k2 := 52 * n + 240 * l.length + 15) (fun st h => ?_) (by omega)
  obtain ⟨R1, Pt1, M1, I1, rfl, hS1⟩ := h
  rw [Nat.zero_add]
  rw [gD, gDh, gτ, gε, ← h1] at hS1
  refine To.mono (k := (52 * n + 240 * l.length + 14) + 1) ?_ le_rfl
  refine i_padd (p3 0 (by simp)) ?_
  have hS1' : Sim G σ1 R1 (Function.update Pt1 23 (Pt1 8 + Pt1 4)) M1 I1 :=
    hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)
  have h23 : Function.update Pt1 23 (Pt1 8 + Pt1 4) 23
      = 4 + G.n + 2 * ([] : List (ℕ × ℕ)).length := by
    rw [Function.update_self, hS1.con.p8, hS1.con.p4]; simp [hG]
  refine (edgeLoop_spec hE p4 l [] rfl _ R1 _ M1 I1 n hS1' h23).trans
    (k2 := 52 * n + 24 * l.length + 13) (fun st h => ?_) (by omega)
  obtain ⟨R2, Pt2, M2, I2, rfl, hS2⟩ := h
  rw [gD, gDh, gτ, gε, ← h2] at hS2
  refine To.mono (k := (52 * n + 24 * l.length + 12) + 1) ?_ le_rfl
  refine i_pset (p5 0 (by simp)) ?_
  have hS2' : Sim G σ2 R2 (Function.update Pt2 22 1) M2 I2 :=
    hS2.ptr (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (finLoop_spec p6 n 1 le_rfl (by rw [gn]; omega) _ R2 _ M2 I2 (n + 4 * l.length) hS2'
    (by simp)).trans (k2 := 24 * l.length + 11) (fun st h => ?_) (by omega)
  obtain ⟨R3, Pt3, M3, I3, rfl, hS3⟩ := h
  rw [gD, gDh, gτ, gε, gn, ← h3] at hS3
  have fin : ∀ (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) (cur : ℕ)
      (H : List (ℕ × ℕ)), Consts G R Pt → OutOK G H Pt I → toE H = outE Dh l σ3 →
      (H = σ3.H ∨ H = (greedy Dh l).2) →
      To P t 1 (mk (K + 343) R Pt M I cur) (fun st => MPost' Dh n l G.I0 σ3 st) := by
    intro R Pt M I cur H hc ho he hor
    exact i_halt (p9 0 (by simp)) ⟨rfl, hc.p1, ho.inp, H, ho.len, ho.out, he, hor⟩
  by_cases hbad : σ3.bad = true
  swap
  · have hb : σ3.bad = false := by simpa using hbad
    refine To.mono (k := 1 + 1) ?_ (by omega)
    refine i_pjle_t (p7 0 (by simp)) ?_ ?_
    · rw [hS3.p14, hS3.con.p0, hb]; simp
    exact fin _ _ _ _ _ σ3.H hS3.con hS3.out (by unfold outE; rw [if_neg hbad]) (Or.inl rfl)
  refine To.mono (k := (24 * l.length + 1 + 1) + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine i_pjle_f (p7 0 (by simp)) ?_ ?_
  · rw [hS3.p14, hS3.con.p0, if_pos hbad]; omega
  refine i_pset (p7 1 (by simp)) ?_
  refine i_istore (p7 2 (by simp)) ?_
  refine i_padd (p7 3 (by simp)) ?_
  refine i_padd (p7 4 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hS3.con.p1,
    hS3.con.p4, hS3.con.p6, hS3.con.p8]
  generalize hPt4 : Function.update (Function.update (Function.update Pt3 27 0) 26 (G.B + 1))
    23 (4 + (G.n : ℤ)) = Pt4
  have f4 : ∀ q, q ≠ 27 → q ≠ 26 → q ≠ 23 → Pt4 q = Pt3 q := by
    intro q a b c
    rw [← hPt4, Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have hg : GSim G (fun _ => 0, []) R3 Pt4 (Function.update I3 G.B 0) := by
    refine ⟨hS3.con.congr (fun _ _ => rfl) (fun r hr => f4 r (by omega) (by omega) (by omega)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hun
      have := G.hB
      rw [Function.update_of_ne (by omega)]
      exact hS3.md u hu hun
    · rw [← hPt4]; simp [Function.update_apply]
    · rw [← hPt4]; simp [Function.update_apply]
    · simp
    · intro i hi; simp at hi
    · intro z hz hzB
      rw [Function.update_of_ne (by omega)]
      exact hS3.out.inp z hz hzB
  refine (greedyLoop_spec hE p8 l [] rfl _ R3 Pt4 M3 _ _ hg
    (by rw [← hPt4]; simp)).trans (k2 := 1) (fun st h => ?_) le_rfl
  obtain ⟨R5, Pt5, M5, I5, rfl, hS5⟩ := h
  refine fin _ _ _ _ _ _ hS5.con hS5.out ?_ (Or.inr rfl)
  unfold outE greedy
  rw [if_pos hbad]
  rfl


lemma run_progG' (D Dh n : ℕ) (ε : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hV : G.V = Finset.Icc 1 n) (vs0 : List ℕ) (henc : IsEncoding G vs0 es) (hvs : vs.length = n)
    (I : ℤ → ℤ) (hI : Agree D Dh n vs es I) (t : ℕ → unitInterval) :
    To progG t (72 * n + 266 * es.length + 47 * es.length * Nat.clog 2 es.length + 81)
      (mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => ∃ I', (∀ z : ℤ, z < 4 + n → I' z = I z) ∧
        MPost' Dh n (lexEdges G) I'
          (trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n (lexEdges G)) 0 AS.init) st) := by
  obtain ⟨_, hl, _, hlen, hperm⟩ := facts n G vs0 es hV henc
  have h0 : At progG 0 progG := at_self _
  have pP : At progG 0 preB := At.left (b := mainB 109) h0
  have pM : At progG 109 (mainB 109) := At.right (a := preB) h0 (by rw [preB_length])
  have c2 : I 2 = n := by rw [hI 2 (by omega)]; simp [I0f, cells]
  have c3 : I 3 = (es.map castZ).length := by rw [hI 3 (by omega)]; simp [I0f, cells]
  have harr : Arr I (4 + n) (es.map castZ) := by
    refine Arr_congr _ _ (fun z _ h => hI z ?_) (flat_castZ_arr D Dh n vs es hvs)
    rw [List.length_map] at h
    omega
  have hp := pre_spec (t := t) (M := M0f ε) pP n (es.map castZ) I c2 c3 harr
  rw [List.length_map] at hp
  refine hp.trans (k2 := 72 * n + 240 * (lexEdges G).length + 40) (fun st h => ?_)
    (by rw [hlen]; omega)
  obtain ⟨I', L, rfl, perm, srt, arr, keep⟩ := h
  have e1 : (es.map castZ).map normZ = (es.map normN).map castZ := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun p _ => normZ_cast p)
  have eL : L = (lexEdges G).map castZ := by
    rw [e1] at perm
    exact (perm.trans (hperm.map _)).eq_of_pairwise
      (fun a b _ _ h h' => leP_antisymm a b h h') srt (lex_srt G)
  subst eL
  have hA : Agree D Dh n vs (lexEdges G) I' := by
    intro z hz
    rcases lt_or_ge z (4 + (n : ℤ)) with h | h
    · rw [keep z (Or.inl h), hI z (by omega)]
      exact cells_head D Dh n vs es (lexEdges G) hvs hlen z h
    rcases lt_or_eq_of_le hz with h' | h'
    swap
    · have zero : ∀ l' : List (ℕ × ℕ), l'.length = es.length →
          I0f (cells D Dh n vs l') z = 0 := by
        intro l' hl'
        unfold I0f
        rw [if_pos (by omega), show z.toNat = 4 + n + 2 * l'.length by omega,
          cells_tail D Dh n vs l' hvs, List.getD_eq_default _ _ (by rw [flat_length])]
      rw [keep z (Or.inr (by rw [h', hlen])), hI z (by omega), zero es rfl,
        zero (lexEdges G) hlen]
    · obtain ⟨j, hj, hz2⟩ : ∃ j : ℕ, j < (lexEdges G).length ∧
          (z = 4 + n + 2 * j ∨ z = 4 + n + 2 * j + 1) :=
        ⟨(z - 4 - n).toNat / 2, by omega, by omega⟩
      have a1 := Arr_get _ _ _ arr j (by simpa using hj)
      have a2 := Arr_get _ _ _ (flat_castZ_arr D Dh n vs (lexEdges G) hvs) j (by simpa using hj)
      rcases hz2 with rfl | rfl
      · rw [a1.1, a2.1]
      · rw [a1.2, a2.2]
  refine (main_run' pM D Dh n ε vs (lexEdges G) hvs hl I' hA).trans (k2 := 0)
    (fun st h => To.done ⟨I', fun z hz => keep z (Or.inl hz), h⟩) le_rfl

/-! ### The output list is a sublist of the edge list -/

def procE : AOp → Option (ℕ × ℕ)
  | .procA u v => some (u, v)
  | _ => none

lemma tstep_H (D Dh : ℕ) (τ ε : ℝ) (o : AOp) (x : ℝ) (σ : AS) :
    (tstep D Dh τ ε o x σ).H.Sublist (σ.H ++ (procE o).toList) := by
  cases o with
  | eta u => simp [tstep, setEta, procE]
  | skip u r => simp [tstep, gstep, br_H, procE]
  | procA u v =>
    simp only [tstep, gstep, br_H, procE, pre, Option.toList_some]
    split
    · exact List.Sublist.refl _
    · exact List.sublist_append_left _ _
  | procB v => simp [tstep, gstep, br_H, procE]

lemma trun_H (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) (os : List AOp) :
    ∀ (i : ℕ) (σ : AS), (trun D Dh τ ε t os i σ).H.Sublist (σ.H ++ os.filterMap procE) := by
  induction os with
  | nil => intro i σ; simp [trun]
  | cons o os ih =>
    intro i σ
    refine (ih _ _).trans ?_
    have e : (o :: os).filterMap procE = (procE o).toList ++ os.filterMap procE := by
      cases h : procE o <;> simp [h]
    rw [e, ← List.append_assoc]
    exact (tstep_H D Dh τ ε o _ σ).append (List.Sublist.refl _)

lemma procE_edges (l : List (ℕ × ℕ)) : (l.flatMap edgeOps).filterMap procE = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    rfl

lemma procE_aops (n : ℕ) (l : List (ℕ × ℕ)) : (aops n l).filterMap procE = l := by
  have h1 : ((List.range' 1 n).map AOp.eta).filterMap procE = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ho
    rfl
  have h2 : ((List.range' 1 n).map fun u => AOp.skip u n).filterMap procE = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ho
    rfl
  unfold aops
  rw [List.filterMap_append, List.filterMap_append, h1, h2, procE_edges]
  simp

lemma greedy_sub (Dh : ℕ) (l : List (ℕ × ℕ)) :
    ∀ g : (ℕ → ℕ) × List (ℕ × ℕ), (l.foldl (gstepG Dh) g).2.Sublist (g.2 ++ l) := by
  induction l with
  | nil => intro g; simp
  | cons p l ih =>
    intro g
    refine (ih _).trans ?_
    have h : (gstepG Dh g p).2.Sublist (g.2 ++ [p]) := by
      unfold gstepG
      split
      · exact List.Sublist.refl _
      · exact List.sublist_append_left _ _
    simpa using h.append (List.Sublist.refl l)

/-! ### The whole program -/

def headE : List Instr :=
  [ c_ (.pset 31 1), c_ (.pset 32 2), .iload 70 32, c_ (.pset 76 3), .iload 72 76,
    c_ (.pset 71 4), .padd 73 71 70, .padd 74 73 72, .padd 74 74 72, .padd 75 74 31,
    c_ (.pcopy 76 71), c_ (.pcopy 77 75) ]

def regsE : List ℕ := used ++ [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]

def preE : List Instr :=
  headE ++ (dupB 12 ++ ([c_ (.pcopy 33 75), .padd 34 70 70, c_ (.pset 35 2)] ++ (sortB 23 ++
  ([c_ (.pcopy 77 33), c_ (.pcopy 76 71), c_ (.pset 78 1)] ++ (tabB 78 ++
  ([c_ (.pcopy 76 73)] ++ (rewB 89 ++ ([c_ (.pcopy 76 71)] ++ (clrB 98 ++ resetB regsE)))))))))

set_option maxRecDepth 20000 in
lemma preE_length : preE.length = 138 := rfl

noncomputable def LL : ℕ := 138 + progG.length

noncomputable def progE : Program := preE ++ (progG.map (relo 138 LL) ++ postB LL)

lemma progE_relo (i : ℕ) (op : Instr) (h : progG[i]? = some op) :
    progE[i + 138]? = some (relo 138 LL op) := by
  have hi : i < progG.length := (List.getElem?_eq_some_iff.1 h).1
  unfold progE
  rw [List.getElem?_append_right (by rw [preE_length]; omega), preE_length,
    Nat.add_sub_cancel, List.getElem?_append_left (by rw [List.length_map]; exact hi),
    List.getElem?_map, h]
  rfl

lemma progE_pre : At progE 0 preE :=
  At.left (b := progG.map (relo 138 LL) ++ postB LL) (at_self progE)

lemma progE_post : At progE LL (postB LL) := by
  have h := At.right (pc' := 138) (a := preE) (at_self progE) (by rw [preE_length])
  exact At.right (pc' := LL) h (by rw [List.length_map]; rfl)

lemma admissible_progE : Admissible progE := by
  have key : Ok progE := by
    unfold progE
    refine Ok_append ?_ (Ok_append ?_ ?_)
    · unfold preE headE dupB sortB mergeB cmpB takeB tabB rewB clrB resetB regsE used
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
    · intro op hop
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hop
      have h := admissible_progG o ho
      cases o with
      | core i =>
        cases i with
        | const d v => exact h
        | accept => exact h.elim
        | reject => exact h.elim
        | _ => exact trivial
      | _ => exact trivial
    · unfold postB trB
      simp only [List.cons_append, List.nil_append]
      repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
  intro op hop
  have h := key op hop
  cases op with
  | core i =>
    cases i with
    | const d v => exact h
    | accept => exact h
    | reject => exact h
    | _ => trivial
  | _ => trivial

/-! ### The preprocessing -/

def natflat (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun p => [p.1, p.2]

lemma natflat_length (es : List (ℕ × ℕ)) : (natflat es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons p l ih => simp only [natflat, List.flatMap_cons] at ih ⊢; simp [ih]; ring

lemma flat_eq (es : List (ℕ × ℕ)) :
    (es.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]) = (natflat es).map (fun v : ℕ => (v : ℤ)) := by
  unfold natflat
  rw [List.map_flatMap]
  rfl

lemma natflat_map (f : ℕ → ℕ) (es : List (ℕ × ℕ)) :
    natflat (es.map (Prod.map f f)) = (natflat es).map f := by
  unfold natflat
  rw [List.flatMap_map, List.map_flatMap]
  rfl

lemma cells_vert (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) (j : ℕ)
    (hj : j < vs.length) : I0f (cells D Dh n vs es) (4 + j) = (vs[j] : ℤ) := by
  unfold I0f
  rw [if_pos (by omega), show (4 + (j : ℤ)).toNat = j + 4 by omega]
  have e : cells D Dh n vs es = [(D : ℤ), (Dh : ℤ), (n : ℤ), (es.length : ℤ)] ++
      (vs.map (fun v : ℕ => (v : ℤ)) ++ es.flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)])) := by
    simp [cells, ← List.map_eq_flatMap]
  rw [e, List.getD_append_right _ _ _ _ (by simp),
    show j + 4 - [(D : ℤ), (Dh : ℤ), (n : ℤ), (es.length : ℤ)].length = j by simp,
    List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map]

lemma cells_edge (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) (j : ℕ)
    (hj : j < (natflat es).length) :
    I0f (cells D Dh n vs es) (4 + n + j) = ((natflat es)[j] : ℤ) := by
  unfold I0f
  rw [if_pos (by omega), show (4 + (n : ℤ) + j).toNat = 4 + n + j by omega,
    cells_tail D Dh n vs es hvs, flat_eq, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map]

lemma cells_end (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) :
    I0f (cells D Dh n vs es) (4 + n + 2 * es.length) = 0 := by
  unfold I0f
  rw [if_pos (by omega),
    show (4 + (n : ℤ) + 2 * es.length).toNat = 4 + n + 2 * es.length by omega,
    cells_tail D Dh n vs es hvs, List.getD_eq_default _ _ (by rw [flat_length])]

lemma final_mem (D Dh n m : ℕ) (vs srt : List ℕ) (es : List (ℕ × ℕ)) (ψ : ℕ → ℕ)
    (hn : vs.length = n) (hm : es.length = m) (hsl : srt.length = n) (hperm : srt.Perm vs)
    (hψ : ∀ j (h : j < srt.length), ψ (srt[j]) = j + 1) (hes : ∀ x ∈ natflat es, x ∈ vs)
    (I2 I3 I4 I5 : ℤ → ℤ) (T : ℤ)
    (keep02 : ∀ z : ℤ, z < 4 + (n : ℤ) + 2 * m + 1 → I2 z = I0f (cells D Dh n vs es) z)
    (a3 : ∀ j (h : j < srt.length), I3 (4 + j) = srt[j] ∧ I3 (-(srt[j] : ℤ) - 1) = 1 + j)
    (keep3 : ∀ z : ℤ, (z < 4 ∨ 4 + (srt.length : ℤ) ≤ z) → (∀ v ∈ srt, z ≠ -(v : ℤ) - 1) →
      I3 z = I2 z)
    (a4 : ∀ j : ℕ, j < 2 * m → I4 (4 + n + j) = I3 (-(I3 (4 + n + j)) - 1))
    (keep4 : ∀ z : ℤ, (z < 4 + (n : ℤ) ∨ 4 + (n : ℤ) + ((2 * m : ℕ) : ℤ) ≤ z) → I4 z = I3 z)
    (a5 : ∀ v ∈ srt, I5 (-(v : ℤ) - 1) = 0)
    (keep5 : ∀ z : ℤ, (∀ v ∈ srt, z ≠ -(v : ℤ) - 1) → I5 z = I4 z) :
    Agree D Dh n srt (es.map (Prod.map ψ ψ)) I5 := by
  have hnf : (natflat es).length = 2 * m := by rw [natflat_length, hm]
  have neg0 : ∀ z : ℤ, z < 0 → I0f (cells D Dh n vs es) z = 0 := by
    intro z hz; unfold I0f; rw [if_neg (by omega)]
  have keep3' : ∀ z : ℤ, (z < 4 ∨ 4 + (n : ℤ) ≤ z) → 0 ≤ z → I3 z = I2 z := fun z hz h0 =>
    keep3 z (by rw [hsl]; exact hz) (fun v _ => by omega)
  have neg3 : ∀ z : ℤ, z < 0 → (∀ v ∈ srt, z ≠ -(v : ℤ) - 1) → I3 z = 0 := by
    intro z hz h
    rw [keep3 z (Or.inl (by omega)) h, keep02 z (by omega), neg0 z hz]
  have edge3 : ∀ j (h : j < 2 * m), I3 (4 + n + j) = ((natflat es)[j]'(by omega) : ℤ) := by
    intro j hj
    rw [keep3' _ (Or.inr (by omega)) (by omega), keep02 _ (by omega)]
    exact cells_edge D Dh n vs es hn j (by omega)
  have vert4 : ∀ j (h : j < srt.length), I4 (4 + j) = srt[j] := by
    intro j hj
    rw [keep4 _ (Or.inl (by omega))]
    exact (a3 j hj).1
  have pos : ∀ z : ℤ, 0 ≤ z → I5 z = I4 z := fun z hz => keep5 z (fun v _ => by omega)
  have l'len : (es.map (Prod.map ψ ψ)).length = m := by rw [List.length_map, hm]
  intro z hz
  rw [l'len] at hz
  rcases lt_or_ge z 0 with hneg | h0
  · have e0 : I0f (cells D Dh n srt (es.map (Prod.map ψ ψ))) z = 0 := by
      unfold I0f; rw [if_neg (by omega)]
    rw [e0]
    by_cases h : ∃ v ∈ srt, z = -(v : ℤ) - 1
    · obtain ⟨v, hv, rfl⟩ := h
      exact a5 v hv
    · have h' : ∀ v ∈ srt, z ≠ -(v : ℤ) - 1 := fun v hv e => h ⟨v, hv, e⟩
      rw [keep5 z h', keep4 z (Or.inl (by omega)), neg3 z hneg h']
  rw [pos z h0]
  rcases lt_or_ge z 4 with h4 | h4
  · rw [keep4 z (Or.inl (by omega)), keep3 z (Or.inl h4) (fun v _ => by omega),
      keep02 z (by omega)]
    unfold I0f
    rw [if_pos h0, if_pos h0]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = k := ⟨z.toNat, by omega⟩
    have hk : k < 4 := by omega
    rw [Int.toNat_natCast]
    have e : ∀ (v : List ℕ) (l : List (ℕ × ℕ)), (cells D Dh n v l).getD k 0
        = [(D : ℤ), (Dh : ℤ), (n : ℤ), (l.length : ℤ)].getD k 0 := by
      intro v l
      have : cells D Dh n v l = [(D : ℤ), (Dh : ℤ), (n : ℤ), (l.length : ℤ)] ++
          (v.map (fun v : ℕ => (v : ℤ)) ++ l.flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)])) := by
        simp [cells, ← List.map_eq_flatMap]
      rw [this, List.getD_append _ _ _ _ (by simpa using hk)]
    rw [e, e, l'len, hm]
  rcases lt_or_ge z (4 + n) with hv | hv
  · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < srt.length ∧ z = 4 + j :=
      ⟨(z - 4).toNat, by omega, by omega⟩
    rw [vert4 j hj, cells_vert D Dh n srt _ hsl j hj]
  rcases lt_or_eq_of_le hz with he | he
  · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < 2 * m ∧ z = 4 + n + j :=
      ⟨(z - 4 - n).toNat, by omega, by omega⟩
    have hj' : j < (natflat (es.map (Prod.map ψ ψ))).length := by
      rw [natflat_length, l'len]; exact hj
    rw [a4 j hj, edge3 j hj, cells_edge D Dh n srt _ hsl j hj']
    have hmem : (natflat es)[j]'(by omega) ∈ srt :=
      hperm.mem_iff.2 (hes _ (List.getElem_mem _))
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
    have e1 : (natflat (es.map (Prod.map ψ ψ)))[j] = ψ ((natflat es)[j]'(by omega)) := by
      simp only [natflat_map, List.getElem_map]
    rw [e1, ← hie, hψ i hi, (a3 i hi).2]
    push_cast; ring
  · subst he
    have e := cells_end D Dh n srt (es.map (Prod.map ψ ψ)) hsl
    rw [l'len] at e
    have e2 := cells_end D Dh n vs es hn
    rw [hm] at e2
    rw [e, keep4 _ (Or.inr (by push_cast; omega)), keep3' _ (Or.inr (by omega)) (by omega),
      keep02 _ (by omega), e2]

lemma preE_parts (hP : At P 0 preE) : At P 0 headE ∧ At P 12 (dupB 12) ∧
    At P 20 [c_ (.pcopy 33 75), .padd 34 70 70, c_ (.pset 35 2)] ∧ At P 23 (sortB 23) ∧
    At P 75 [c_ (.pcopy 77 33), c_ (.pcopy 76 71), c_ (.pset 78 1)] ∧ At P 78 (tabB 78) ∧
    At P 88 [c_ (.pcopy 76 73)] ∧ At P 89 (rewB 89) ∧ At P 97 [c_ (.pcopy 76 71)] ∧
    At P 98 (clrB 98) ∧ At P 105 (resetB regsE) := by
  have pH : At P 0 headE := At.left hP
  have r1 := At.right (pc' := 12) hP rfl
  have pA : At P 12 (dupB 12) := At.left r1
  have r2 := At.right (pc' := 20) r1 rfl
  have pW1 : At P 20 [c_ (.pcopy 33 75), .padd 34 70 70, c_ (.pset 35 2)] := At.left r2
  have r3 := At.right (pc' := 23) r2 rfl
  have pS : At P 23 (sortB 23) := At.left r3
  have r4 := At.right (pc' := 75) r3 rfl
  have pW2 : At P 75 [c_ (.pcopy 77 33), c_ (.pcopy 76 71), c_ (.pset 78 1)] := At.left r4
  have r5 := At.right (pc' := 78) r4 rfl
  have pB : At P 78 (tabB 78) := At.left r5
  have r6 := At.right (pc' := 88) r5 rfl
  have pW3 : At P 88 [c_ (.pcopy 76 73)] := At.left r6
  have r7 := At.right (pc' := 89) r6 rfl
  have pC : At P 89 (rewB 89) := At.left r7
  have r8 := At.right (pc' := 97) r7 rfl
  have pW4 : At P 97 [c_ (.pcopy 76 71)] := At.left r8
  have r9 := At.right (pc' := 98) r8 rfl
  have pD : At P 98 (clrB 98) := At.left r9
  have pR : At P 105 (resetB regsE) := At.right (pc' := 105) r9 rfl
  exact ⟨pH, pA, pW1, pS, pW2, pB, pW3, pC, pW4, pD, pR⟩

/-- Registers after copying and sorting the vertex labels. -/
structure RegA (n : ℕ) (B T : ℤ) (Q : ℕ → ℤ) : Prop where
  zero : ∀ r, r ∉ used → r ≠ 76 → r ≠ 77 → r ≠ 78 → r ∉ regsE → Q r = 0
  q0 : Q 0 = 0
  q31 : Q 31 = 1
  q32 : Q 32 = 2
  q33 : Q 33 = T
  q71 : Q 71 = 4
  q73 : Q 73 = 4 + n
  q74 : Q 74 = B

lemma preA0 (hP : At P 0 preE) (D Dh : ℕ) (ε : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (n m : ℕ) (hn : n = vs.length) (hm : m = es.length) (B : ℤ) (hB : B = 4 + n + 2 * m) :
    To P t (8 * n + 13) (projectionInit D Dh ε vs es)
      (fun st => ∃ (Q : ℕ → ℤ) (I1 : ℤ → ℤ), st = mk 20 (fun _ => 0) Q (M0f ε) I1 0 ∧
        (∀ r, r ∉ regsE → Q r = 0) ∧ Q 0 = 0 ∧ Q 31 = 1 ∧ Q 32 = 2 ∧ Q 70 = n ∧ Q 71 = 4 ∧
        Q 73 = 4 + n ∧ Q 74 = B ∧ Q 75 = B + 1 ∧
        (∀ z : ℤ, z < B + 1 → I1 z = I0f (cells D Dh n vs es) z) ∧
        Arr I1 (B + 1) (vs.map fun v : ℕ => ((v : ℤ), (v : ℤ)))) := by
  obtain ⟨pH, pA, -⟩ := preE_parts hP
  obtain ⟨I0, hI0⟩ : ∃ I0 : ℤ → ℤ, I0 = I0f (cells D Dh n vs es) := ⟨_, rfl⟩
  have hinit : projectionInit D Dh ε vs es
      = mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) I0 0 := by rw [hI0, hn]; exact init_eq D Dh ε vs es
  rw [hinit]
  have c2 : I0 2 = n := by simp [hI0, I0f, cells]
  have c3 : I0 3 = m := by simp [hI0, I0f, cells, hm]
  have start : To P t 12 (mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) I0 0) (fun st => ∃ Q,
      st = mk 12 (fun _ => 0) Q (M0f ε) I0 0 ∧ (∀ r, r ∉ regsE → Q r = 0) ∧ Q 0 = 0 ∧
      Q 31 = 1 ∧ Q 32 = 2 ∧ Q 70 = n ∧ Q 71 = 4 ∧ Q 73 = 4 + n ∧ Q 74 = B ∧ Q 75 = B + 1 ∧
      Q 76 = 4 ∧ Q 77 = B + 1) := by
    refine i_pset (pH 0 (by simp [headE])) ?_
    refine i_pset (pH 1 (by simp [headE])) ?_
    refine i_iload (pH 2 (by simp [headE])) ?_
    refine i_pset (pH 3 (by simp [headE])) ?_
    refine i_iload (pH 4 (by simp [headE])) ?_
    refine i_pset (pH 5 (by simp [headE])) ?_
    refine i_padd (pH 6 (by simp [headE])) ?_
    refine i_padd (pH 7 (by simp [headE])) ?_
    refine i_padd (pH 8 (by simp [headE])) ?_
    refine i_padd (pH 9 (by simp [headE])) ?_
    refine i_pcopy (pH 10 (by simp [headE])) ?_
    refine i_pcopy (pH 11 (by simp [headE])) (To.done ?_)
    refine ⟨_, rfl, fun r hr => ?_, ?_⟩
    · simp only [regsE, used, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hr
      simp only [Function.update_apply, hr, if_false]
    · have e : (4 : ℤ) + n + m + m = B := by rw [hB]; ring
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c2, c3, e, and_self]
  refine start.trans (k2 := 8 * n + 1) (fun st h => ?_) (by omega)
  obtain ⟨Q, rfl, z0, q0, q31, q32, q70, q71, q73, q74, q75, q76, q77⟩ := h
  -- duplicate the vertex labels
  refine (dup_spec pA n 4 (B + 1) Q I0 q31 q76 q77 (by rw [q73]) (by omega)).trans
    (k2 := 0) (fun st h => To.done ?_) le_rfl
  obtain ⟨Q1, I1, rfl, k1, a1, keep1⟩ := h
  have low : ∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → Q1 r = Q r := k1
  refine ⟨Q1, I1, rfl, fun r hr => ?_, by rw [low 0 (by decide) (by decide) (by decide), q0],
    by rw [low 31 (by decide) (by decide) (by decide), q31],
    by rw [low 32 (by decide) (by decide) (by decide), q32],
    by rw [low 70 (by decide) (by decide) (by decide), q70],
    by rw [low 71 (by decide) (by decide) (by decide), q71],
    by rw [low 73 (by decide) (by decide) (by decide), q73],
    by rw [low 74 (by decide) (by decide) (by decide), q74],
    by rw [low 75 (by decide) (by decide) (by decide), q75],
    fun z hz => (keep1 z hz).trans (congrFun hI0 z), Arr_of_get _ _ _ (fun j hj => ?_)⟩
  · have ne : ∀ x ∈ regsE, r ≠ x := fun x hx h => hr (h ▸ hx)
    rw [low r (ne 76 (by decide)) (ne 77 (by decide)) (ne 78 (by decide)), z0 r hr]
  · have hj' : j < n := by simpa [hn] using hj
    have a := a1 j hj'
    have e : I0 (4 + (j : ℤ)) = (vs[j]'(by omega) : ℤ) := by
      exact (congrFun hI0 _).trans (cells_vert D Dh n vs es hn.symm j (by omega))
    rw [e] at a
    simpa using a

set_option maxHeartbeats 1000000 in
lemma preA (hP : At P 0 preE) (D Dh : ℕ) (ε : ℝ) (vs srt : List ℕ) (es : List (ℕ × ℕ))
    (hperm : srt.Perm vs) (hsrt : srt.Pairwise (· < ·)) (n m : ℕ) (hn : n = vs.length)
    (hm : m = es.length) (B : ℤ) (hB : B = 4 + n + 2 * m) :
    To P t (8 * n + 47 * n * Nat.clog 2 n + 17) (projectionInit D Dh ε vs es)
      (fun st => ∃ (Q : ℕ → ℤ) (I2 : ℤ → ℤ) (T : ℤ),
        st = mk 75 (fun _ => 0) Q (M0f ε) I2 0 ∧ RegA n B T Q ∧ B + 1 ≤ T ∧
        (∀ z : ℤ, z < B + 1 → I2 z = I0f (cells D Dh n vs es) z) ∧
        (∀ j (h : j < srt.length), I2 (T + 2 * j) = srt[j])) := by
  obtain ⟨-, -, pW1, pS, -⟩ := preE_parts hP
  have hsl : srt.length = n := by rw [hn]; exact hperm.length_eq
  refine (preA0 hP D Dh ε vs es n m hn hm B hB).trans
    (k2 := 3 + (47 * n * Nat.clog 2 n + 1)) (fun st h => ?_) (by omega)
  obtain ⟨Q, I1, rfl, z0, q0, q31, q32, q70, q71, q73, q74, q75, keep1, harr⟩ := h
  refine To.mono (k := (47 * n * Nat.clog 2 n + 1) + 1 + 1 + 1) ?_ (by omega)
  refine i_pcopy (pW1 0 (by simp)) ?_
  refine i_padd (pW1 1 (by simp)) ?_
  refine i_pset (pW1 2 (by simp)) ?_
  generalize hQ2 : Function.update (Function.update (Function.update Q 33 (Q 75)) 34
    (Function.update Q 33 (Q 75) 70 + Function.update Q 33 (Q 75) 70)) 35 2 = Q2
  have low2 : ∀ r, r ≠ 33 → r ≠ 34 → r ≠ 35 → Q2 r = Q r := by
    intro r a b c
    rw [← hQ2, Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have w33 : Q2 33 = B + 1 := by
    rw [← hQ2]; simp [Function.update_apply, q75]
  have w34 : Q2 34 = 2 * ((vs.map fun v : ℕ => ((v : ℤ), (v : ℤ))).length : ℤ) := by
    rw [← hQ2, List.length_map, ← hn]; simp [Function.update_apply, q70]; ring
  have w35 : Q2 35 = 2 := by rw [← hQ2]; simp
  have hs := sort_spec (t := t) (cur := 0) (R := fun _ => 0) (M := M0f ε) (Pt := Q2) (I := I1) pS
    (B + 1) (vs.map fun v : ℕ => ((v : ℤ), (v : ℤ)))
    (by rw [low2 31 (by decide) (by decide) (by decide)]; exact q31)
    (by rw [low2 32 (by decide) (by decide) (by decide)]; exact q32)
    w33 w34 w35 harr
  rw [List.length_map, ← hn] at hs
  refine hs.mono le_rfl |>.trans (k2 := 0) (fun st h => To.done ?_) le_rfl
  obtain ⟨Q3, I2, L, rfl, F3, k3, hT, perm, srtL, aL, keep2⟩ := h
  have eL : L = srt.map fun v : ℕ => ((v : ℤ), (v : ℤ)) := by
    have hs' : Srt (srt.map fun v : ℕ => ((v : ℤ), (v : ℤ))) := by
      unfold Srt
      rw [List.pairwise_map]
      refine hsrt.imp (fun {a b} h => ?_)
      show decide ((a : ℤ) < b ∨ (a : ℤ) = b ∧ (a : ℤ) ≤ b) = true
      rw [decide_eq_true_eq]; omega
    exact (perm.trans (hperm.symm.map _)).eq_of_pairwise
      (fun a b _ _ h h' => leP_antisymm a b h h') srtL hs'
  subst eL
  generalize hTT : Q3 33 = T at hT aL
  have keep02 : ∀ z : ℤ, z < B + 1 → I2 z = I0f (cells D Dh n vs es) z := fun z hz => by
    rw [keep2 z hz, keep1 z hz]
  have low3 : ∀ r, r ∉ used → Q3 r = Q r := by
    intro r a
    have ne : ∀ x ∈ used, r ≠ x := fun x hx h => a (h ▸ hx)
    rw [F3 r a, low2 r (ne 33 (by decide)) (ne 34 (by decide)) (ne 35 (by decide))]
  have s31 : Q3 31 = 1 := by
    rw [k3 31 (by omega), low2 31 (by decide) (by decide) (by decide)]; exact q31
  have s32 : Q3 32 = 2 := by
    rw [k3 32 (by omega), low2 32 (by decide) (by decide) (by decide)]; exact q32
  have s0 : Q3 0 = 0 := by rw [low3 0 (by decide)]; exact q0
  have s71 : Q3 71 = 4 := by rw [low3 71 (by decide)]; exact q71
  have s73 : Q3 73 = 4 + n := by rw [low3 73 (by decide)]; exact q73
  have s74 : Q3 74 = B := by rw [low3 74 (by decide)]; exact q74
  refine ⟨Q3, I2, T, rfl, ⟨fun r a _ _ _ e => ?_, s0, s31, s32, hTT, s71, s73, s74⟩, hT, keep02,
    fun j hj => ?_⟩
  · rw [low3 r a, z0 r e]
  · have := (Arr_get _ _ _ aL j (by simpa using hj)).1
    simpa using this

lemma preB' (hP : At P 0 preE) (srt : List ℕ) (ε : ℝ) (n : ℕ) (hsl : srt.length = n)
    (hsnd : srt.Nodup) (B T : ℤ) (hB : (4 : ℤ) + n ≤ B) (hT : B + 1 ≤ T) (Q3 : ℕ → ℤ) (I2 : ℤ → ℤ)
    (hQ : RegA n B T Q3) (hx : ∀ j (h : j < srt.length), I2 (T + 2 * j) = srt[j]) :
    To P t (10 * n + 4) (mk 75 (fun _ => 0) Q3 (M0f ε) I2 0)
      (fun st => ∃ (Q5 : ℕ → ℤ) (I3 : ℤ → ℤ), st = mk 88 (fun _ => 0) Q5 (M0f ε) I3 0 ∧
        (∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 79 → r ≠ 80 → Q5 r = Q3 r) ∧
        (∀ j (h : j < srt.length), I3 (4 + j) = srt[j] ∧ I3 (-(srt[j] : ℤ) - 1) = 1 + j) ∧
        (∀ z : ℤ, (z < 4 ∨ 4 + (srt.length : ℤ) ≤ z) → (∀ v ∈ srt, z ≠ -(v : ℤ) - 1) →
          I3 z = I2 z)) := by
  obtain ⟨-, -, -, -, pW2, pB, -⟩ := preE_parts hP
  obtain ⟨-, s0, s31, s32, hTT, s71, s73, s74⟩ := hQ
  refine To.mono (k := (10 * srt.length + 1) + 1 + 1 + 1) ?_ (by omega)
  refine i_pcopy (pW2 0 (by simp)) ?_
  refine i_pcopy (pW2 1 (by simp)) ?_
  refine i_pset (pW2 2 (by simp)) ?_
  generalize hQ4 : Function.update (Function.update (Function.update Q3 77 (Q3 33)) 76
    (Function.update Q3 77 (Q3 33) 71)) 78 1 = Q4
  have low4 : ∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → Q4 r = Q3 r := by
    intro r a b c
    rw [← hQ4, Function.update_of_ne c, Function.update_of_ne a, Function.update_of_ne b]
  have t76 : Q4 76 = 4 := by rw [← hQ4]; simp [Function.update_apply, s71]
  have t77 : Q4 77 = T := by rw [← hQ4]; simp [Function.update_apply, hTT]
  have t78 : Q4 78 = 1 := by rw [← hQ4]; simp
  refine (tab_spec pB srt 4 T 1 Q4 I2 hsnd
    (by rw [low4 0 (by decide) (by decide) (by decide)]; exact s0)
    (by rw [low4 31 (by decide) (by decide) (by decide)]; exact s31)
    (by rw [low4 32 (by decide) (by decide) (by decide)]; exact s32) t76 t77 t78
    (by rw [low4 73 (by decide) (by decide) (by decide), hsl]; exact s73) (by decide)
    (by rw [hsl]; omega) hx).trans (k2 := 0) (fun st h => To.done ?_) le_rfl
  obtain ⟨Q5, I3, rfl, k5, a3, keep3⟩ := h
  exact ⟨Q5, I3, rfl, fun r a b c d e => by rw [k5 r a b c d e, low4 r a b c], a3, keep3⟩

set_option maxHeartbeats 1000000 in
lemma preC (hP : At P 0 preE) (srt : List ℕ) (ε : ℝ) (n m : ℕ) (hsl : srt.length = n) (B T : ℤ)
    (hB : B = 4 + n + 2 * m) (Q3 Q5 : ℕ → ℤ) (I3 : ℤ → ℤ) (hQ : RegA n B T Q3)
    (k5 : ∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 79 → r ≠ 80 → Q5 r = Q3 r)
    (vert3 : ∀ j (h : j < srt.length), I3 (4 + j) = srt[j])
    (pos3 : ∀ j : ℕ, j < 2 * m → 0 ≤ I3 (4 + n + j)) :
    To P t (16 * m + 7 * n + 37) (mk 88 (fun _ => 0) Q5 (M0f ε) I3 0)
      (fun st => ∃ (I4 I5 : ℤ → ℤ), st = mk 138 (fun _ => 0) (fun _ => 0) (M0f ε) I5 0 ∧
        (∀ j : ℕ, j < 2 * m → I4 (4 + n + j) = I3 (-(I3 (4 + n + j)) - 1)) ∧
        (∀ z : ℤ, (z < 4 + (n : ℤ) ∨ 4 + (n : ℤ) + ((2 * m : ℕ) : ℤ) ≤ z) → I4 z = I3 z) ∧
        (∀ v ∈ srt, I5 (-(v : ℤ) - 1) = 0) ∧
        (∀ z : ℤ, (∀ v ∈ srt, z ≠ -(v : ℤ) - 1) → I5 z = I4 z)) := by
  obtain ⟨-, -, -, -, -, -, pW3, pC, pW4, pD, pR⟩ := preE_parts hP
  obtain ⟨zr, s0, s31, s32, hTT, s71, s73, s74⟩ := hQ
  have low5 : ∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 79 → r ≠ 80 → Q5 r = Q3 r := k5
  refine To.mono (k := ((8 * (2 * m) + 1) + (1 + (7 * n + 1) + 33)) + 1) ?_ (by omega)
  refine i_pcopy (pW3 0 (by simp)) ?_
  generalize hQ6 : Function.update Q5 76 (Q5 73) = Q6
  have low6 : ∀ r, r ≠ 76 → Q6 r = Q5 r := fun r a => by rw [← hQ6, Function.update_of_ne a]
  have u76 : Q6 76 = 4 + n := by
    rw [← hQ6, Function.update_self, low5 73 (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact s73
  have u74 : Q6 74 = 4 + n + ((2 * m : ℕ) : ℤ) := by
    rw [low6 74 (by decide), low5 74 (by decide) (by decide) (by decide) (by decide) (by decide), s74,
      hB]
    push_cast; ring
  refine (rew_spec pC (2 * m) (4 + n) Q6 I3
    (by rw [low6 0 (by decide), low5 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact s0)
    (by rw [low6 31 (by decide), low5 31 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact s31) u76 u74 (by omega) pos3).trans (k2 := 1 + (7 * n + 1) + 33)
    (fun st h => ?_) (by omega)
  obtain ⟨Q7, I4, rfl, k7, a4, keep4⟩ := h
  have low7 : ∀ r, r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 79 → r ≠ 80 → Q7 r = Q3 r := by
    intro r a b c d e
    rw [k7 r a c d e, low6 r a, low5 r a b c d e]
  -- clear the table
  refine To.mono (k := ((7 * srt.length + 1) + 33) + 1) ?_ (by omega)
  refine i_pcopy (pW4 0 (by simp)) ?_
  generalize hQ8 : Function.update Q7 76 (Q7 71) = Q8
  have low8 : ∀ r, r ≠ 76 → Q8 r = Q7 r := fun r a => by rw [← hQ8, Function.update_of_ne a]
  have v76 : Q8 76 = 4 := by
    rw [← hQ8, Function.update_self, low7 71 (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact s71
  have vert4 : ∀ j (h : j < srt.length), I4 (4 + j) = srt[j] := by
    intro j hj
    rw [keep4 _ (Or.inl (by omega))]
    exact vert3 j hj
  refine (clr_spec pD srt 4 Q8 I4
    (by rw [low8 0 (by decide), low7 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact s0)
    (by rw [low8 31 (by decide), low7 31 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact s31) v76
    (by rw [low8 73 (by decide), low7 73 (by decide) (by decide) (by decide) (by decide) (by decide),
          hsl]
        exact s73) (by omega) vert4).trans (k2 := 33) (fun st h => ?_) (by omega)
  obtain ⟨Q9, I5, rfl, k9, a5, keep5⟩ := h
  have hR := reset_spec (t := t) (cur := 0) (R := fun _ => 0) (M := M0f ε) (I := I5) regsE 105 Q9
    pR
  refine hR.trans (k2 := 0) (fun st h => To.done ?_) (by decide)
  obtain ⟨Q10, rfl, h10⟩ := h
  have zfin : Q10 = fun _ => 0 := by
    funext r
    rw [h10]
    by_cases hr : r ∈ regsE
    · rw [if_pos hr]
    rw [if_neg hr]
    have hu : r ∉ used := fun h => hr (List.mem_append_left _ h)
    have ne : ∀ x ∈ [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80], r ≠ x :=
      fun x hx h => hr (List.mem_append_right _ (h ▸ hx))
    have n76 := ne 76 (by decide)
    have n77 := ne 77 (by decide)
    have n78 := ne 78 (by decide)
    have n79 := ne 79 (by decide)
    have n80 := ne 80 (by decide)
    rw [k9 r n76 n79 n80, low8 r n76, low7 r n76 n77 n78 n79 n80, zr r hu n76 n77 n78 hr]
  exact ⟨I4, I5, by rw [zfin]; rfl, a4, keep4, a5, keep5⟩

lemma preE_spec (hP : At P 0 preE) (D Dh : ℕ) (ε : ℝ) (vs srt : List ℕ) (es : List (ℕ × ℕ))
    (hperm : srt.Perm vs) (hsrt : srt.Pairwise (· < ·)) (ψ : ℕ → ℕ)
    (hψ : ∀ j (h : j < srt.length), ψ (srt[j]) = j + 1) (hes : ∀ x ∈ natflat es, x ∈ vs) :
    To P t (25 * vs.length + 16 * es.length + 47 * vs.length * Nat.clog 2 vs.length + 80)
      (projectionInit D Dh ε vs es)
      (fun st => ∃ I1, st = mk 138 (fun _ => 0) (fun _ => 0) (M0f ε) I1 0 ∧
        Agree D Dh vs.length srt (es.map (Prod.map ψ ψ)) I1) := by
  obtain ⟨n, hn⟩ : ∃ n, n = vs.length := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = es.length := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = 4 + n + 2 * m := ⟨_, rfl⟩
  rw [← hn, ← hm]
  have hsl : srt.length = n := by rw [hn]; exact hperm.length_eq
  have hsnd : srt.Nodup := hsrt.imp (fun h => Nat.ne_of_lt h)
  refine (preA hP D Dh ε vs srt es hperm hsrt n m hn hm B hB).trans
    (k2 := (10 * n + 4) + (16 * m + 7 * n + 37)) (fun st h => ?_) (by omega)
  obtain ⟨Q3, I2, T, rfl, hR, hT, keep02, hx⟩ := h
  refine (preB' hP srt ε n hsl hsnd B T (by omega) hT Q3 I2 hR hx).trans
    (k2 := 16 * m + 7 * n + 37) (fun st h => ?_) le_rfl
  obtain ⟨Q5, I3, rfl, k5, a3, keep3⟩ := h
  have vert3 : ∀ j (h : j < srt.length), I3 (4 + j) = srt[j] := fun j hj => (a3 j hj).1
  have pos3 : ∀ j : ℕ, j < 2 * m → 0 ≤ I3 (4 + n + j) := by
    intro j hj
    have hnf : (natflat es).length = 2 * m := by rw [natflat_length, hm]
    rw [keep3 _ (Or.inr (by omega)) (fun v _ => by omega), keep02 _ (by omega),
      cells_edge D Dh n vs es hn.symm j (by omega)]
    omega
  refine (preC hP srt ε n m hsl B T hB Q3 Q5 I3 hR k5 vert3 pos3).mono le_rfl |>.trans (k2 := 0)
    (fun st h => To.done ?_) le_rfl
  obtain ⟨I4, I5, rfl, a4, keep4, a5, keep5⟩ := h
  refine ⟨I5, rfl, ?_⟩
  exact final_mem D Dh n m vs srt es ψ hn.symm hm.symm hsl hperm hψ hes I2 I3 I4 I5 T
    (fun z hz => keep02 z (by omega)) a3 keep3 a4 keep4 a5 keep5

/-! ### The whole run -/

lemma run_progE (D Dh : ℕ) (ε : ℝ) (vs srt : List ℕ) (es : List (ℕ × ℕ))
    (hperm : srt.Perm vs) (hsrt : srt.Pairwise (· < ·)) (ψ : ℕ → ℕ)
    (hψ : ∀ j (h : j < srt.length), ψ (srt[j]) = j + 1) (hes : ∀ x ∈ natflat es, x ∈ vs)
    (G' : Graph) (hV : G'.V = Finset.Icc 1 vs.length) (vs0 : List ℕ)
    (henc : IsEncoding G' vs0 (es.map (Prod.map ψ ψ))) (φ : ℕ → ℕ)
    (hφ : ∀ j (h : j < srt.length), φ (j + 1) = srt[j]) (t : ℕ → unitInterval) :
    To progE t (97 * vs.length + 296 * es.length + 47 * vs.length * Nat.clog 2 vs.length
        + 47 * es.length * Nat.clog 2 es.length + 171)
      (projectionInit D Dh ε vs es)
      (fun st => st.halted = true ∧ decodeProjection st =
        (outE Dh (lexEdges G') (trun D Dh (((D : ℝ) + Dh) / 2) ε t
          (aops vs.length (lexEdges G')) 0 AS.init)).image (Sym2.map φ)) := by
  set n := vs.length with hn
  set m := es.length with hm
  have hsl : srt.length = n := hperm.length_eq
  set es' := es.map (Prod.map ψ ψ) with hes'
  have hm' : es'.length = m := by rw [hes', List.length_map]
  obtain ⟨_, hl, _, hlen, _⟩ := facts n G' vs0 es' hV henc
  set l := lexEdges G' with hldef
  have hlm : l.length = m := by rw [hlen, hm']
  refine (preE_spec progE_pre D Dh ε vs srt es hperm hsrt ψ hψ hes).trans
    (k2 := (72 * n + 266 * m + 47 * m * Nat.clog 2 m + 81) + (14 * m + 10))
    (fun st h => ?_) (by rw [← hn, ← hm]; omega)
  obtain ⟨I1, rfl, hA⟩ := h
  rw [← hn, ← hes'] at hA
  have hrun := run_progG' D Dh n ε G' srt es' hV vs0 henc hsl I1 hA t
  rw [hm', ← hldef] at hrun
  set σ := trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init with hσ
  obtain ⟨k, hk, I', hI', hpost⟩ := hrun
  set s0 := mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) I1 0 with hs0
  have hsim := sim_relo progG progE 138 LL progE_relo t k s0 rfl hpost.1
  have es0 : shiftS 138 s0 = mk 138 (fun _ => 0) (fun _ => 0) (M0f ε) I1 0 := by
    rw [hs0]; simp [shiftS, mk]
  rw [es0] at hsim
  refine (hsim.mono hk).trans (k2 := 14 * m + 10) (fun st h => ?_) le_rfl
  obtain ⟨R, rfl⟩ := h
  obtain ⟨_, hp1, hinp, H, hHlen, hHout, hHE, hHor⟩ := hpost
  have hHl : H.Sublist l := by
    rcases hHor with h | h
    · rw [h, hσ]
      have := trun_H D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init
      rwa [procE_aops] at this
    · rw [h]
      exact greedy_sub Dh l (fun _ => 0, [])
  have hHm : H.length ≤ m := hlm ▸ hHl.length_le
  have hHb : ∀ i (h : i < H.length), (1 ≤ (H[i]).1 ∧ (H[i]).1 ≤ n) ∧
      (1 ≤ (H[i]).2 ∧ (H[i]).2 ≤ n) := by
    intro i hi
    have := hl _ (hHl.subset (List.getElem_mem hi))
    omega
  set a : ℤ := 4 + n + 2 * l.length with ha
  set Im := ((step progG t)^[k] s0).imem with hIm
  have hcell : ∀ j : ℕ, j < 2 * H.length → 1 ≤ Im (a + 1 + j) ∧ Im (a + 1 + j) ≤ n := by
    intro j hj
    obtain ⟨i, hi, h2⟩ : ∃ i : ℕ, i < H.length ∧ (j = 2 * i ∨ j = 2 * i + 1) :=
      ⟨j / 2, by omega, by omega⟩
    have o := hHout i hi
    have b := hHb i hi
    rcases h2 with rfl | rfl
    · have e : a + 1 + ((2 * i : ℕ) : ℤ) = a + 1 + 2 * i := by push_cast; ring
      rw [e, o.1]; omega
    · have e : a + 1 + ((2 * i + 1 : ℕ) : ℤ) = a + 2 + 2 * i := by push_cast; ring
      rw [e, o.2]; omega
  refine (post_spec (t := t) progE_post n H.length a hp1 hHlen (by omega) hcell).mono
    (by omega) |>.trans (k2 := 0) (fun st h => To.done ?_) le_rfl
  obtain ⟨hh, q1, qa, qc⟩ := h
  refine ⟨hh, ?_⟩
  have hvert : ∀ r : ℕ, 1 ≤ r → r ≤ n → Im (3 + r) = (φ r : ℤ) := by
    intro r h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    have hj : j < srt.length := by omega
    have e : (3 : ℤ) + ((j + 1 : ℕ) : ℤ) = 4 + j := by push_cast; ring
    rw [e, hinp _ (by omega) (by omega), hI' _ (by omega), hA _ (by omega),
      cells_vert D Dh n srt _ hsl j hj, hφ j hj]
  have key : ∀ i (h : i < H.length), st.imem (a + 1 + 2 * i) = (φ (H[i]).1 : ℤ) ∧
      st.imem (a + 2 + 2 * i) = (φ (H[i]).2 : ℤ) := by
    intro i hi
    have o := hHout i hi
    have b := hHb i hi
    have c1 := qc (2 * i) (by omega)
    have c2 := qc (2 * i + 1) (by omega)
    have e1 : a + 1 + ((2 * i : ℕ) : ℤ) = a + 1 + 2 * i := by push_cast; ring
    have e2 : a + 1 + ((2 * i + 1 : ℕ) : ℤ) = a + 2 + 2 * i := by push_cast; ring
    rw [e1, o.1, hvert _ b.1.1 b.1.2] at c1
    rw [e2, o.2, hvert _ b.2.1 b.2.2] at c2
    exact ⟨c1, c2⟩
  show decodeEdges st.imem (st.core.ptrs 1) = _
  rw [q1, ← hHE]
  unfold decodeEdges toE
  rw [qa, Int.toNat_natCast]
  have e : (List.range H.length).map (fun i : ℕ =>
        s((st.imem (a + 1 + 2 * i)).toNat, (st.imem (a + 2 + 2 * i)).toNat))
      = (H.map fun p => s(p.1, p.2)).map (Sym2.map φ) := by
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    have hi : i < H.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, (key i hi).1, (key i hi).2,
      Int.toNat_natCast, Sym2.map_pair_eq]
  have e' : (H.map fun p => s(p.1, p.2)).toFinset.image (Sym2.map φ)
      = ((H.map fun p => s(p.1, p.2)).map (Sym2.map φ)).toFinset := by
    ext x; simp
  rw [e', ← e]
  congr 1
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map]
  rfl

end NodeStableProj.Dev.ProgE
end

section
/-! Lemma 3.3 item 2: the relabelling program has the output law of Algorithm 1 on every encoded
graph, and runs in `O(m log m)` steps. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.ProgE
open NodeStableProj.Main SmaleNinth MeasureTheory PrivLearn.Generic
open NodeStableProj.Dev.Prog NodeStableProj.Dev.ProgG

/-! ### Reindexing the noise -/

lemma pi_reindex {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α] (e : κ ≃ ι)
    (μ : Measure α) [SigmaFinite μ] :
    (Measure.pi fun _ : ι => μ).map (fun ν a => ν (e a)) = Measure.pi fun _ : κ => μ := by
  have h := ((measurePreserving_piCongrLeft (α := fun _ : ι => α) (fun _ : ι => μ) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : ι => α) e)).map_eq
  exact h

def reidx {V W : Finset ℕ} (e : ↥W ≃ ↥V) (h : W.card = V.card)
    (ν : ↥V → Fin V.card → ℝ) : ↥W → Fin W.card → ℝ := fun a j => ν (e a) (Fin.cast h j)

lemma meas_reidx {V W : Finset ℕ} (e : ↥W ≃ ↥V) (h : W.card = V.card) :
    Measurable (reidx e h) :=
  measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply (e a))

lemma noise_reindex (εt : ℝ) (hε : 0 < εt) {V W : Finset ℕ} (e : ↥W ≃ ↥V)
    (h : W.card = V.card) : (noiseLaw εt V).map (reidx e h) = noiseLaw εt W := by
  have hp : ∀ k : ℕ, IsProbabilityMeasure (laplace (if k = 0 then 2 / εt else 4 / εt)) :=
    fun k => NodeStableProj.Dev.Lap.lap_prob _ (by split <;> positivity)
  unfold noiseLaw reidx
  generalize V.card = k at h ⊢
  subst h
  simp only [Fin.cast_eq_self]
  exact pi_reindex e _

/-! ### Relabelling Algorithm 1 -/

section
variable (G G' : Graph) (φ : ℕ → ℕ)

structure RR (st st' : Alg1State) : Prop where
  det : ∀ a ∈ G'.V, st.det (φ a) = st'.det a
  H : st.H = st'.H.image (Sym2.map φ)
  bad : st.bad = st'.bad
  sub : st'.H ⊆ G'.E

lemma step_rel (inj : ∀ a ∈ G'.V, ∀ b ∈ G'.V, φ a = φ b → a = b)
    (hE : ∀ a ∈ G'.V, ∀ b ∈ G'.V, (s(φ a, φ b) ∈ G.E ↔ s(a, b) ∈ G'.E))
    (D Dh : ℕ) (ν ν' : ℕ → ℕ → ℝ) (hν : ∀ a ∈ G'.V, ν (φ a) = ν' a)
    (st st' : Alg1State) (h : RR G' φ st st') (p : ℕ × ℕ) (h1 : p.1 ∈ G'.V) (h2 : p.2 ∈ G'.V) :
    RR G' φ (alg1Step D Dh G ν st (Prod.map φ φ p)) (alg1Step D Dh G' ν' st' p) := by
  obtain ⟨u, v⟩ := p
  simp only at h1 h2
  have du := h.det u h1
  have dv := h.det v h2
  unfold alg1Step
  simp only [Prod.map_apply, du, dv, hν u h1, hν v h2, decide_eq_decide.2 (hE u h1 v h2)]
  generalize hA : (decide (s(u, v) ∈ G'.E) && !(st'.det u).flag && !(st'.det v).flag) = add
  refine ⟨fun a ha => ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    have e : ∀ b ∈ G'.V, (φ a = φ b ↔ a = b) := fun b hb => ⟨inj a ha b hb, fun h => h ▸ rfl⟩
    simp only [e u h1, e v h2, h.det a ha]
  · cases add
    · exact h.H
    · simp only [if_true, Finset.image_insert, h.H, Sym2.map_mk]
  · simp only [h.bad]
  · cases add
    · exact h.sub
    · simp only [if_true]
      refine Finset.insert_subset ?_ h.sub
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
      exact hA.1.1

lemma fold_rel (inj : ∀ a ∈ G'.V, ∀ b ∈ G'.V, φ a = φ b → a = b)
    (hE : ∀ a ∈ G'.V, ∀ b ∈ G'.V, (s(φ a, φ b) ∈ G.E ↔ s(a, b) ∈ G'.E))
    (D Dh : ℕ) (ν ν' : ℕ → ℕ → ℝ) (hν : ∀ a ∈ G'.V, ν (φ a) = ν' a) (l : List (ℕ × ℕ)) :
    ∀ st st', RR G' φ st st' → (∀ p ∈ l, p.1 ∈ G'.V ∧ p.2 ∈ G'.V) →
      RR G' φ ((l.map (Prod.map φ φ)).foldl (alg1Step D Dh G ν) st)
        (l.foldl (alg1Step D Dh G' ν') st') := by
  induction l with
  | nil => intro st st' h _; exact h
  | cons p l ih =>
    intro st st' h hl
    obtain ⟨a, b⟩ := hl p List.mem_cons_self
    exact ih _ _ (step_rel G G' φ inj hE D Dh ν ν' hν st st' h p a b)
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))

end

lemma lexPairs_map (V W : Finset ℕ) (φ : ℕ → ℕ)
    (hs : V.sort (· ≤ ·) = (W.sort (· ≤ ·)).map φ)
    (mono : ∀ a ∈ W, ∀ b ∈ W, (φ a < φ b ↔ a < b)) :
    lexPairs V = (lexPairs W).map (Prod.map φ φ) := by
  unfold lexPairs
  rw [hs, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr (fun a ha => ?_)
  rw [List.filter_map, List.map_map, List.map_map]
  have e : (W.sort (· ≤ ·)).filter ((fun v => decide (φ a < v)) ∘ φ)
      = (W.sort (· ≤ ·)).filter (fun v => decide (a < v)) := by
    refine List.filter_congr (fun b hb => ?_)
    exact decide_eq_decide.2 (mono a ((Finset.mem_sort _).1 ha) b ((Finset.mem_sort _).1 hb))
  rw [e]
  rfl

/-! ### Measurability of the tape side -/

lemma meas_trun (D Dh : ℕ) (τ εt : ℝ) (os : List AOp) :
    Measurable (fun t => trun D Dh τ εt t os 0 AS.init) := by
  have hm : ∀ z ∈ tops D Dh τ εt os.length os 0 (by omega), NodeStableProj.Dev.B1law.OpMeas z := by
    intro z hz
    obtain ⟨_, o, e⟩ := tops_mem D Dh τ εt os.length os 0 (by omega) z hz
    unfold NodeStableProj.Dev.B1law.OpMeas
    rw [e]
    exact (m_tstep D Dh τ εt o).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have := (NodeStableProj.Dev.B1law.run_meas _ hm (fun _ => AS.init) measurable_const).comp
    (tape_map os.length).measurable
  have e : (fun t => trun D Dh τ εt t os 0 AS.init)
      = (fun ω => NodeStableProj.Dev.B1law.run (tops D Dh τ εt os.length os 0 (by omega))
          AS.init ω) ∘ (fun (t : ℕ → unitInterval) (_ : Unit) (i : Fin os.length) => t i) := by
    funext t
    exact (tops_run D Dh τ εt os.length t os 0 (by omega) AS.init).symm
  rw [e]; exact this

lemma tapeLaw_univ : tapeLaw Set.univ = 1 := by
  have : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
  exact measure_univ

/-! ### Subgraph property of Algorithm 1's output -/

lemma out_sub (D Dh : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) :
    (alg1Out D Dh (Fg Dh) G ν).E ⊆ G.E := by
  unfold alg1Out
  split
  · exact (Fg_rule Dh G).1.2
  · intro e he
    exact (Finset.mem_filter.1 he).2

/-! ### The law -/

lemma law_progE (D Dh : ℕ) (εt : ℝ) (hD : 0 < D) (hDD : D < Dh) (hε : 0 < εt) (G : Graph)
    (vs : List ℕ) (es : List (ℕ × ℕ)) (henc : IsEncoding G vs es) :
    (∃ F : Graph → Graph, IsFallbackRule Dh F ∧
      projectionProgramLaw progE D Dh εt vs es = (alg1Law D Dh εt F G).map edgeOutput) ∧
    ∀ tape : ℕ → unitInterval,
      To progE tape (97 * vs.length + 296 * es.length + 47 * vs.length * Nat.clog 2 vs.length
          + 47 * es.length * Nat.clog 2 es.length + 171)
        (projectionInit D Dh εt vs es) (fun st => st.halted = true) := by
  obtain ⟨vnd, vfs, end_, efs⟩ := henc
  set n := vs.length with hn
  set srt := G.V.sort (· ≤ ·) with hsrtdef
  have srtnd : srt.Nodup := Finset.sort_nodup _ _
  have memsrt : ∀ v, v ∈ srt ↔ v ∈ G.V := fun v => Finset.mem_sort _
  have hperm : srt.Perm vs := by
    rw [List.perm_ext_iff_of_nodup srtnd vnd]
    intro a
    rw [memsrt, ← vfs, List.mem_toFinset]
  have hsrt : srt.Pairwise (· < ·) :=
    ((Finset.pairwise_sort G.V (· ≤ ·)).and srtnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hsl : srt.length = n := hperm.length_eq
  set ψ : ℕ → ℕ := fun v => srt.idxOf v + 1 with hψdef
  set φ : ℕ → ℕ := fun k => srt.getD (k - 1) 0 with hφdef
  have hψ : ∀ j (h : j < srt.length), ψ (srt[j]) = j + 1 := by
    intro j h
    simp only [hψdef, srtnd.idxOf_getElem j h]
  have hφ : ∀ j (h : j < srt.length), φ (j + 1) = srt[j] := by
    intro j h
    simp only [hφdef, Nat.add_sub_cancel, List.getD_eq_getElem _ _ h]
  set W := Finset.Icc 1 n with hW
  have hWm : ∀ a ∈ W, ∃ j, ∃ _ : j < srt.length, a = j + 1 := by
    intro a ha
    rw [hW, Finset.mem_Icc] at ha
    exact ⟨a - 1, by omega, by omega⟩
  have hVm : ∀ v ∈ G.V, ∃ j, ∃ h : j < srt.length, v = srt[j] := by
    intro v hv
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 ((memsrt v).2 hv)
    exact ⟨j, hj, e.symm⟩
  have φmem : ∀ a ∈ W, φ a ∈ G.V := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := hWm a ha
    rw [hφ j hj]
    exact (memsrt _).1 (List.getElem_mem _)
  have ψmem : ∀ v ∈ G.V, ψ v ∈ W := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hVm v hv
    rw [hψ j hj, hW, Finset.mem_Icc]
    omega
  have ψφ : ∀ a ∈ W, ψ (φ a) = a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := hWm a ha
    rw [hφ j hj, hψ j hj]
  have φψ : ∀ v ∈ G.V, φ (ψ v) = v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hVm v hv
    rw [hψ j hj, hφ j hj]
  have inj : ∀ a ∈ W, ∀ b ∈ W, φ a = φ b → a = b := by
    intro a ha b hb h
    rw [← ψφ a ha, ← ψφ b hb, h]
  have mono : ∀ a ∈ W, ∀ b ∈ W, (φ a < φ b ↔ a < b) := by
    have m : ∀ a ∈ W, ∀ b ∈ W, a < b → φ a < φ b := by
      intro a ha b hb h
      obtain ⟨i, hi, rfl⟩ := hWm a ha
      obtain ⟨j, hj, rfl⟩ := hWm b hb
      rw [hφ i hi, hφ j hj]
      exact List.pairwise_iff_getElem.1 hsrt i j hi hj (by omega)
    intro a ha b hb
    refine ⟨fun h => ?_, m a ha b hb⟩
    rcases lt_trichotomy a b with c | c | c
    · exact c
    · subst c; omega
    · have := m b hb a ha c; omega
  -- the relabelled graph
  have emap : ∀ e ∈ G.E, Sym2.map φ (Sym2.map ψ e) = e := by
    intro e he
    rw [Sym2.map_map]
    exact (Sym2.map_congr (g := fun x => x) (fun x hx => φψ x (G.edge_subset e he x hx))).trans
      (congrFun Sym2.map_id' e)
  let G' : Graph :=
    { V := W
      E := G.E.image (Sym2.map ψ)
      loopless := by
        intro e he hd
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
        refine G.loopless f hf ?_
        rw [← emap f hf]
        exact hd.map
      edge_subset := by
        intro e he x hx
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
        exact ψmem y (G.edge_subset f hf y hy) }
  have G'V : G'.V = W := rfl
  have G'E : G'.E = G.E.image (Sym2.map ψ) := rfl
  have back : G'.E.image (Sym2.map φ) = G.E := by
    rw [G'E, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := G.E)]
    exact Finset.image_congr (fun e he => emap e he)
  have hE : ∀ a ∈ W, ∀ b ∈ W, (s(φ a, φ b) ∈ G.E ↔ s(a, b) ∈ G'.E) := by
    intro a ha b hb
    constructor
    · intro h
      rw [G'E, Finset.mem_image]
      exact ⟨_, h, by rw [Sym2.map_mk, ψφ a ha, ψφ b hb]⟩
    · intro h
      rw [← back, Finset.mem_image]
      exact ⟨_, h, Sym2.map_mk _ _ _⟩
  have hes : ∀ x ∈ natflat es, x ∈ vs := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    have hpE : s(p.1, p.2) ∈ G.E := by
      rw [← efs, List.mem_toFinset]
      exact List.mem_map.2 ⟨p, hp, rfl⟩
    rw [← List.mem_toFinset, vfs]
    refine G.edge_subset _ hpE x ?_
    rw [Sym2.mem_iff]
    simpa using hx
  set es' := es.map (Prod.map ψ ψ) with hes'
  have esm : es'.map (fun p => s(p.1, p.2))
      = (es.map (fun p => s(p.1, p.2))).map (Sym2.map ψ) := by
    rw [hes', List.map_map, List.map_map]
    exact List.map_congr_left (fun p _ => (Sym2.map_mk ψ p.1 p.2).symm)
  have henc' : IsEncoding G' (List.range' 1 n) es' := by
    refine ⟨List.nodup_range', ?_, ?_, ?_⟩
    · ext a
      rw [List.mem_toFinset, List.mem_range'_1, G'V, hW, Finset.mem_Icc]
      omega
    · rw [esm]
      refine List.Nodup.map_on (fun x hx y hy h => ?_) end_
      have hx' : x ∈ G.E := by rw [← efs]; exact List.mem_toFinset.2 hx
      have hy' : y ∈ G.E := by rw [← efs]; exact List.mem_toFinset.2 hy
      rw [← emap x hx', ← emap y hy', h]
    · rw [esm, G'E, ← efs]
      ext x
      simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]
  refine ⟨?_, fun tape => ?_⟩
  swap
  · obtain ⟨k, hk, hh, _⟩ := run_progE D Dh εt vs srt es hperm hsrt ψ hψ hes G' hW
      (List.range' 1 n) henc' φ hφ tape
    exact ⟨k, hk, hh⟩
  -- the program side
  set τ := ((D : ℝ) + Dh) / 2 with hτ
  set l := lexEdges G' with hl
  set g : (ℕ → unitInterval) → EdgeOutput :=
    fun t => outO Dh l (trun D Dh τ εt t (aops n l) 0 AS.init) with hg
  have gm : Measurable g := (meas_outO Dh l).comp (meas_trun D Dh τ εt (aops n l))
  set relE : EdgeOutput → EdgeOutput :=
    fun o => (Option.map (fun E : Finset (Sym2 ℕ) => E.image (Sym2.map φ)) o :
      Option (Finset (Sym2 ℕ))) with hrelE
  have rm : Measurable relE := fun _ _ => trivial
  have P1 : projectionProgramLaw progE D Dh εt vs es = (tapeLaw.map g).map relE := by
    rw [Measure.map_map rm gm]
    unfold projectionProgramLaw
    congr 1
    funext tape
    obtain ⟨k, _, hh, hd⟩ := run_progE D Dh εt vs srt es hperm hsrt ψ hψ hes G' hW
      (List.range' 1 n) henc' φ hφ tape
    rw [final_of progE (projectionInit D Dh εt vs es) tape k hh]
    show some (decodeProjection _) = some _
    exact congrArg some hd
  -- the law on the relabelled graph
  have P2 : tapeLaw.map g = (alg1Law D Dh εt (Fg Dh) G').map edgeOutput := by
    rw [← NodeStableProj.Main.lemma_B_1.1 n G' D Dh εt (Fg Dh) hW hD hDD hε (Fg_rule Dh)]
    exact law_eq D Dh n εt hε G' hW
  set f' : (↥G'.V → Fin G'.V.card → ℝ) → Graph :=
    fun ν => alg1Out D Dh (Fg Dh) G' (extendNoise ν) with hf'
  have fm' : AEMeasurable f' (noiseLaw εt G'.V) := by
    by_contra h
    have z : alg1Law D Dh εt (Fg Dh) G' = 0 := Measure.map_of_not_aemeasurable h
    rw [z, Measure.map_zero] at P2
    have := congrArg (fun m : Measure EdgeOutput => m Set.univ) P2
    simp only [Measure.map_apply gm MeasurableSet.univ, Set.preimage_univ, tapeLaw_univ] at this
    exact one_ne_zero this
  -- the fallback rule for `G`
  set Rel : Graph → Graph := fun H => G.withEdges (H.E.image (Sym2.map φ)) with hRel
  have RelE : ∀ H : Graph, H.E ⊆ G'.E → (Rel H).E = H.E.image (Sym2.map φ) := by
    intro H hH
    refine Finset.filter_true_of_mem (fun e he => ?_)
    rw [← back]
    exact Finset.image_subset_image hH he
  have fbmax : G.IsMaximalBoundedSubgraph Dh (Rel (Fg Dh G')) := by
    obtain ⟨⟨hV0, hsub⟩, hb, hmax⟩ := Fg_rule Dh G'
    set K := Fg Dh G' with hK
    have KE := RelE K hsub
    have mem_iff : ∀ a ∈ W, ∀ e ∈ G'.E, (φ a ∈ Sym2.map φ e ↔ a ∈ e) := by
      intro a ha e he
      rw [Sym2.mem_map]
      constructor
      · rintro ⟨y, hy, h⟩
        rwa [inj y (G'.edge_subset e he y hy) a ha h] at hy
      · exact fun h => ⟨a, h, rfl⟩
    have deg : ∀ a ∈ W, (Rel K).deg (φ a) = K.deg a := by
      intro a ha
      unfold Graph.deg
      rw [KE, Finset.filter_image, Finset.filter_congr (fun e he => mem_iff a ha e (hsub he))]
      refine Finset.card_image_of_injOn (fun x hx y hy h => ?_)
      have key : ∀ z ∈ G'.E, Sym2.map ψ (Sym2.map φ z) = z := by
        intro z hz
        rw [Sym2.map_map]
        exact (Sym2.map_congr (g := fun x => x) (fun w hw => ψφ w (G'.edge_subset z hz w hw))).trans
          (congrFun Sym2.map_id' z)
      rw [← key x (hsub (Finset.mem_filter.1 hx).1), ← key y (hsub (Finset.mem_filter.1 hy).1), h]
    refine ⟨⟨rfl, fun e he => (Finset.mem_filter.1 he).2⟩, ?_, ?_⟩
    · intro u hu
      have hu' : u ∈ G.V := hu
      have := deg (ψ u) (ψmem u hu')
      rw [φψ u hu'] at this
      rw [this]
      refine hb (ψ u) ?_
      rw [hV0]
      exact ψmem u hu'
    · intro e he hne
      have he' : Sym2.map ψ e ∈ G'.E := Finset.mem_image_of_mem _ he
      have hne' : Sym2.map ψ e ∉ K.E := by
        intro h
        apply hne
        rw [KE, Finset.mem_image]
        exact ⟨_, h, emap e he⟩
      obtain ⟨x, hx, hlt⟩ := hmax _ he' hne'
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
      have hyV := G.edge_subset e he y hy
      refine ⟨y, hy, ?_⟩
      have := deg (ψ y) (ψmem y hyV)
      rw [φψ y hyV] at this
      rwa [this]
  classical
  set F : Graph → Graph := fun H => if H = G then Rel (Fg Dh G') else Fg Dh H with hF
  have Frule : IsFallbackRule Dh F := by
    intro H
    by_cases h : H = G
    · have e : F H = Rel (Fg Dh G') := if_pos h
      rw [e, h]; exact fbmax
    · have e : F H = Fg Dh H := if_neg h
      rw [e]; exact Fg_rule Dh H
  refine ⟨F, Frule, ?_⟩
  -- the noise
  have hcard : G'.V.card = G.V.card := by
    rw [G'V, hW, Nat.card_Icc, ← vfs, List.toFinset_card_of_nodup vnd]
    omega
  let e : ↥G'.V ≃ ↥G.V :=
    { toFun := fun a => ⟨φ a.1, φmem a.1 a.2⟩
      invFun := fun v => ⟨ψ v.1, ψmem v.1 v.2⟩
      left_inv := fun a => Subtype.ext (ψφ a.1 a.2)
      right_inv := fun v => Subtype.ext (φψ v.1 v.2) }
  have hnoise := noise_reindex εt hε e hcard
  have hsort : G.V.sort (· ≤ ·) = (G'.V.sort (· ≤ ·)).map φ := by
    have e1 : G'.V.sort (· ≤ ·) = List.range' 1 n := by
      have : (G'.V.sort (· ≤ ·)).Perm (List.range' 1 n) := by
        rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) List.nodup_range']
        intro a
        rw [Finset.mem_sort, List.mem_range'_1, G'V, hW, Finset.mem_Icc]
        omega
      exact this.eq_of_pairwise (fun a b _ _ h h' => le_antisymm h h')
        (Finset.pairwise_sort _ _) List.pairwise_le_range'
    rw [e1, ← hsrtdef]
    refine List.ext_getElem (by simp [hsl]) (fun j h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_comm, hφ j h1]
  have hlex := lexPairs_map G.V G'.V φ hsort mono
  have point : ∀ ν : ↥G.V → Fin G.V.card → ℝ,
      alg1Out D Dh F G (extendNoise ν) = Rel (f' (reidx e hcard ν)) := by
    intro ν
    have hν : ∀ a ∈ G'.V, extendNoise ν (φ a) = extendNoise (reidx e hcard ν) a := by
      intro a ha
      funext j
      unfold extendNoise
      rw [dif_pos (φmem a ha), dif_pos ha]
      by_cases hj : j < G.V.card
      · rw [dif_pos hj, dif_pos (hcard ▸ hj)]
        rfl
      · rw [dif_neg hj, dif_neg (hcard ▸ hj)]
    have hp : ∀ p ∈ lexPairs G'.V, p.1 ∈ G'.V ∧ p.2 ∈ G'.V := fun p hp => by
      have := (mem_lexPairs _ p).1 hp
      exact ⟨this.1, this.2.1⟩
    have R := fold_rel G G' φ inj hE D Dh (extendNoise ν) (extendNoise (reidx e hcard ν)) hν
      (lexPairs G'.V) Alg1State.init Alg1State.init
      ⟨fun _ _ => rfl, (Finset.image_empty _).symm, rfl, Finset.empty_subset _⟩ hp
    rw [← hlex] at R
    change RR G' φ (alg1Final D Dh G (extendNoise ν))
      (alg1Final D Dh G' (extendNoise (reidx e hcard ν))) at R
    simp only [hf']
    unfold alg1Out
    rw [R.bad]
    by_cases hb : (alg1Final D Dh G' (extendNoise (reidx e hcard ν))).bad = true
    · rw [if_pos hb, if_pos hb]
      exact if_pos rfl
    · rw [if_neg hb, if_neg hb]
      unfold projTilde
      have w : (G'.withEdges (alg1Final D Dh G' (extendNoise (reidx e hcard ν))).H).E
          = (alg1Final D Dh G' (extendNoise (reidx e hcard ν))).H :=
        Finset.filter_true_of_mem (fun x hx => R.sub hx)
      simp only [hRel]
      rw [w, R.H]
  have point' : ∀ ν : ↥G.V → Fin G.V.card → ℝ,
      edgeOutput (alg1Out D Dh F G (extendNoise ν))
        = relE (edgeOutput (f' (reidx e hcard ν))) := by
    intro ν
    rw [point ν]
    unfold edgeOutput
    rw [RelE _ (out_sub D Dh G' _)]
    rfl
  have rel_m : Measurable Rel := fun _ _ => trivial
  have eo_m : Measurable edgeOutput := fun _ _ => trivial
  have fm2 : AEMeasurable f' ((noiseLaw εt G.V).map (reidx e hcard)) := by rw [hnoise]; exact fm'
  have fm3 : AEMeasurable (fun ν => f' (reidx e hcard ν)) (noiseLaw εt G.V) :=
    fm2.comp_measurable (meas_reidx e hcard)
  have fG : (fun ν => alg1Out D Dh F G (extendNoise ν))
      = fun ν => Rel (f' (reidx e hcard ν)) := funext point
  have fGm : AEMeasurable (fun ν => alg1Out D Dh F G (extendNoise ν)) (noiseLaw εt G.V) := by
    rw [fG]; exact rel_m.comp_aemeasurable fm3
  have f'm2 : AEMeasurable (fun ν => edgeOutput (f' ν)) ((noiseLaw εt G.V).map (reidx e hcard)) :=
    eo_m.comp_aemeasurable fm2
  have R1 : (alg1Law D Dh εt F G).map edgeOutput
      = (noiseLaw εt G.V).map
          (fun ν => relE (edgeOutput (f' (reidx e hcard ν)))) := by
    unfold alg1Law
    rw [AEMeasurable.map_map_of_aemeasurable eo_m.aemeasurable fGm]
    exact congrArg (fun h => Measure.map h (noiseLaw εt G.V)) (funext point')
  have R2 : ((alg1Law D Dh εt (Fg Dh) G').map edgeOutput).map relE
      = (noiseLaw εt G.V).map
          (fun ν => relE (edgeOutput (f' (reidx e hcard ν)))) := by
    have z : alg1Law D Dh εt (Fg Dh) G' = (noiseLaw εt G'.V).map f' := rfl
    rw [z, AEMeasurable.map_map_of_aemeasurable eo_m.aemeasurable fm', ← hnoise,
      AEMeasurable.map_map_of_aemeasurable (f := reidx e hcard)
        (g := edgeOutput ∘ f') f'm2 (meas_reidx e hcard).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (g := relE) (f := (edgeOutput ∘ f') ∘ reidx e hcard)
        rm.aemeasurable (f'm2.comp_measurable (meas_reidx e hcard))]
    rfl
  rw [P1, P2, R2, R1]

/-! ### The running time -/

lemma clog_le_log (k : ℕ) (hk : 2 ≤ k) : (Nat.clog 2 k : ℝ) ≤ 3 * Real.log k := by
  set c := Nat.clog 2 k with hc
  have hc1 : 1 ≤ c := Nat.clog_pos (by omega) hk
  have hlt : 2 ^ (c - 1) < k := Nat.pow_pred_clog_lt_self (by omega) (by omega)
  have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have h3 : ((c : ℝ) - 1) * Real.log 2 ≤ Real.log k := by
    have : ((2 : ℝ) ^ (c - 1)) ≤ k := by exact_mod_cast hlt.le
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at this
    exact this
  have l2 := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have : (c : ℝ) * 0.69 ≤ c * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) c0
  linarith

lemma time_boundE (c' : ℝ) (hc' : 0 < c') : ∃ C : ℝ, ∀ n m T : ℕ, 2 ≤ n → 2 ≤ m →
    (n : ℝ) ≤ c' * m →
    T ≤ 97 * n + 296 * m + 47 * n * Nat.clog 2 n + 47 * m * Nat.clog 2 m + 171 →
    (T : ℝ) ≤ C * m * Real.log m := by
  set A : ℝ := 3 * (2 * |Real.log c'| + 1) with hA
  refine ⟨194 * c' + 592 + 47 * c' * A + 141 + 171, fun n m T hn hm hnm hT => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have l2 := Real.log_two_gt_d9
  have lm : (1 : ℝ) / 2 ≤ Real.log m := by
    have : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hmR
    linarith
  have ln : Real.log n ≤ |Real.log c'| + Real.log m := by
    have h1 : Real.log n ≤ Real.log (c' * m) := Real.log_le_log (by linarith) hnm
    rw [Real.log_mul (ne_of_gt hc') (by positivity)] at h1
    have := le_abs_self (Real.log c')
    linarith
  have a0 := abs_nonneg (Real.log c')
  have cn : (Nat.clog 2 n : ℝ) ≤ A * Real.log m := by
    refine (clog_le_log n hn).trans ?_
    have : |Real.log c'| * 1 ≤ |Real.log c'| * (2 * Real.log m) :=
      mul_le_mul_of_nonneg_left (by linarith) a0
    rw [hA]
    linarith
  have cm := clog_le_log m hm
  have cn0 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ m := by linarith
  set L := Real.log m with hL
  set Y : ℝ := (m : ℝ) * L with hY
  have mY : (m : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left lm m0
    rw [hY]; linarith
  have Y1 : 1 ≤ Y := by linarith
  have nY : (n : ℝ) ≤ 2 * c' * Y := by
    have := mul_le_mul_of_nonneg_left mY hc'.le
    linarith
  have ncl : (n : ℝ) * Nat.clog 2 n ≤ c' * A * Y := by
    have := mul_le_mul hnm cn cn0 (by positivity)
    rw [hY]; linarith
  have mcl : (m : ℝ) * Nat.clog 2 m ≤ 3 * Y := by
    have := mul_le_mul_of_nonneg_left cm m0
    rw [hY]; linarith
  have hT' : (T : ℝ) ≤ 97 * n + 296 * m + 47 * (n * Nat.clog 2 n) + 47 * (m * Nat.clog 2 m)
      + 171 := by
    have : (T : ℝ) ≤ ((97 * n + 296 * m + 47 * n * Nat.clog 2 n + 47 * m * Nat.clog 2 m
        + 171 : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at this
    linarith
  have e : (194 * c' + 592 + 47 * c' * A + 141 + 171) * m * L
      = 194 * c' * Y + 592 * Y + 47 * (c' * A * Y) + 141 * Y + 171 * Y := by rw [hY]; ring
  rw [e]
  linarith

/-! ### The theorem -/

theorem chk_lemma_3_3_efficiency :
    ∃ P : Program, Admissible P ∧
      (∀ (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)),
        0 < D → D < Dhat → 0 < εt → IsEncoding G vs es →
        ∃ F : Graph → Graph, IsFallbackRule Dhat F ∧
          projectionProgramLaw P D Dhat εt vs es =
            (alg1Law D Dhat εt F G).map edgeOutput) ∧
      ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, ∀ (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ)
        (es : List (ℕ × ℕ)),
        0 < D → D < Dhat → 0 < εt → IsEncoding G vs es →
        2 ≤ G.V.card → 2 ≤ G.E.card → (G.V.card : ℝ) ≤ c' * G.E.card →
        HaltsWithin P (projectionInit D Dhat εt vs es)
          (C * G.E.card * Real.log G.E.card) := by
  refine ⟨progE, admissible_progE, ?_, ?_⟩
  · intro G D Dh εt vs es hD hDD hε henc
    exact (law_progE D Dh εt hD hDD hε G vs es henc).1
  · intro c' hc'
    obtain ⟨C, hC⟩ := time_boundE c' hc'
    refine ⟨C, fun G D Dh εt vs es hD hDD hε henc hn hm hnm tape => ?_⟩
    obtain ⟨k, hk, hh⟩ := (law_progE D Dh εt hD hDD hε G vs es henc).2 tape
    obtain ⟨vnd, vfs, end_, efs⟩ := henc
    have hvs : vs.length = G.V.card := by rw [← vfs, List.toFinset_card_of_nodup vnd]
    have hes : es.length = G.E.card := by
      rw [← efs, List.toFinset_card_of_nodup end_, List.length_map]
    rw [hvs, hes] at hk
    exact ⟨k, hC _ _ k hn hm hnm hk, hh⟩

end NodeStableProj.Dev.ProgE
end

theorem solution : type_of% @NodeStableProj.Dev.ProgE.chk_lemma_3_3_efficiency := @NodeStableProj.Dev.ProgE.chk_lemma_3_3_efficiency
