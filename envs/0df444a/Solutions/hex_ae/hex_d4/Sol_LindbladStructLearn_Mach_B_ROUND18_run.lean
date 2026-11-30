-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.ROUND18_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:57:20.727408+00:00
-- url     : https://prove2.me/submissions/e87215c6-5ebd-4af6-9228-e40671caf295

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_d9.hex_6c.Thm_LindbladStructLearn_Mach_B_IDX_run
import Theorems.hex_ed.hex_2a.Thm_LindbladStructLearn_Mach_B_RLloop_run

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.exec_fin (st : Stmt) (h : st.NoLoop) (s : MState) : Exec st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec.ins i s h
  | seq a b iha ihb => exact Exec.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt.fin Stmt.steps
    split_ifs with hc
    · exact Exec.iteT hc (iha h.1 _)
    · exact Exec.iteF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.exec_fin (st : Stmt2) (h : st.NoLoop) (s : MState) : Exec2 st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec2.ins i s h
  | seq a b iha ihb => exact Exec2.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteT hc (iha h.1 _)
    · exact Exec2.iteF hc (ihb h.2 _)
  | iteR r a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteRT hc (iha h.1 _)
    · exact Exec2.iteRF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.fin {st : Stmt2} (h : st.NoLoop) (s : MState) :
    Runs st s (fun s' => s' = st.fin s) (st.steps s) :=
  ⟨st.fin s, st.steps s, st.exec_fin h s, le_rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.of_fin {st : Stmt2} (h : st.NoLoop) {s : MState} {Q : MState → Prop} {c : ℕ}
    (hQ : Q (st.fin s)) (hc : st.steps s ≤ c) : Runs st s Q c :=
  (Runs.fin h s).mono (fun s' e => e ▸ hQ) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.forLoop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (N cost : ℕ)
    (hc : ∀ j s, Inv j s → s.core.ptrs x = N ∧ s.core.ptrs y = j)
    (hstep : ∀ j < N, ∀ s, Inv j s → Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv N sT ∧ s' = tick sT) (N * (cost + 2) + 1) := by
  refine Runs.loop Inv N cost (fun j hj s hs => ⟨?_, hstep j hj s hs⟩) (fun s hs => ?_) s h0
  · obtain ⟨h1, h2⟩ := hc j s hs; rw [h1, h2]; push_cast; omega
  · obtain ⟨h1, h2⟩ := hc N s hs; rw [h1, h2]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_seq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q c) : Runs (.seq (.ins i) b) s Q (c + 1) := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', 1 + m, Exec2.seq (Exec2.ins i s hp) he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_regs (s : MState) : (tick s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_le {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c c' : ℕ}
    (h : Runs b (ains i s) Q c) (hc : c + 1 ≤ c') : Runs (.seq (.ins i) b) s Q c' :=
  (Runs.ins_seq hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_le {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) (hc : c1 + c2 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.steps_le_msteps (st : Stmt2) (s : MState) : st.steps s ≤ st.msteps := by
  induction st generalizing s with
  | ins i => simp [Stmt2.steps, Stmt2.msteps]
  | seq a b iha ihb => simp only [Stmt2.steps, Stmt2.msteps]; exact Nat.add_le_add (iha s) (ihb _)
  | loop x y b ih => simp [Stmt2.steps, Stmt2.msteps]
  | ite x y a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
  | iteR r a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_succ (k : ℕ) (p : ℤ) (j : ℕ) : recA k p (j + 1) = recA k p j + (3 * k + 3) := by
  unfold recA; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_le (k : ℕ) (p : ℤ) {j J : ℕ} (h : j ≤ J) : recA k p j ≤ recA k p J := by
  unfold recA
  have : (j : ℤ) * (3 * k + 3) ≤ J * (3 * k + 3) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma recA_lt_of {k : ℕ} {p : ℤ} {j K : ℕ} (hj : j < K) (c : ℤ) (hc : c ≤ 3 * k + 2) :
    recA k p j + c < recA k p K := by
  have := recA_le k p (Nat.succ_le_of_lt hj)
  rw [recA_succ] at this; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l3 (k : ℕ) : (s3 k).length = (PRE13b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l6 (k : ℕ) : (s6 k).length = INIT13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m4 (k : ℕ) : (t4 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m5 : t5.length = 2 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m6 (k : ℕ) : (t6 k).length = (INIT18 k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Exec2.pc18 {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    s'.core.pc = s.core.pc := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | iteRT _ _ ih => exact ih
  | iteRF _ _ ih => exact ih
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.pc18 {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    Runs st s (fun s' => Q s' ∧ s'.core.pc = s.core.pc ∧ s'.output = s.output ∧
      s'.durations = s.durations) c := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm, hq, Exec2.pc18 he, he.output, he.durations⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma PREs_noLoop : PREs.NoLoop := by simp [PREs, LOADP, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma PREs_steps (y : MState) : PREs.steps y ≤ 33 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [PREs, LOADP, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma PREs_fin (y : MState) :
    let u := PREs.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧
    (∀ q, q ∉ PREp → u.core.ptrs q = y.core.ptrs q) ∧
    (∀ r, r ≠ 850 → r ≠ 851 → r ≠ 852 → r ≠ 899 → u.core.regs r = y.core.regs r) ∧
    u.core.ptrs 850 = y.intMem (-2) ∧ u.core.ptrs 851 = y.intMem (-3) ∧ u.core.ptrs 852 = y.intMem (-4) ∧
    u.core.ptrs 853 = y.intMem (-5) ∧ u.core.ptrs 854 = y.intMem (-6) ∧ u.core.ptrs 855 = y.intMem (-7) ∧
    u.core.ptrs 856 = y.intMem (-8) ∧ u.core.ptrs 857 = y.intMem (-9) ∧ u.core.ptrs 858 = y.intMem (-10) ∧
    u.core.ptrs 859 = y.intMem (-11) ∧ u.core.ptrs 860 = y.intMem (-12) ∧ u.core.ptrs 861 = y.intMem (-13) ∧
    u.core.ptrs 862 = y.intMem (-14) ∧
    u.core.regs 850 = y.core.mem 4 ∧ u.core.regs 851 = y.core.mem 5 ∧ u.core.regs 852 = y.core.mem 6 ∧
    u.core.regs 899 = 0 := by
  intro u
  have E : u = PREs.fin y := rfl
  simp only [PREs, LOADP, sq, Stmt2.fin, ps, pin, pde, ild, rld, rcn] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_⟩
  · intro p hp
    simp only [PREp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hp
    rw [E]; simp [Function.update_apply, *]
  · intro p a1 a2 a3 a4; rw [E]; simp [Function.update_apply, a1, a2, a3, a4]
  · rw [E]; simp [Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Exec2.sq_app18 : ∀ (l1 l2 : List Stmt2) {s s1 s2 : MState} {m1 m2 : ℕ}, l1 ≠ [] → l2 ≠ [] →
    Exec2 (sq l1) s s1 m1 → Exec2 (sq l2) s1 s2 m2 → Exec2 (sq (l1 ++ l2)) s s2 (m1 + m2)
  | [], _, _, _, _, _, _, h, _, _, _ => absurd rfl h
  | [a], b :: l2, _, _, _, _, _, _, _, h1, h2 => Exec2.seq h1 h2
  | [a], [], _, _, _, _, _, _, h, _, _ => absurd rfl h
  | a :: b :: t, l2, _, _, _, _, _, _, hl2, h1, h2 => by
    change Exec2 (.seq a (sq (b :: t))) _ _ _ at h1
    cases h1 with
    | seq ha hb =>
      have := Exec2.sq_app18 (b :: t) l2 (by simp) hl2 hb h2
      rw [Nat.add_assoc]
      exact Exec2.seq ha this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_app18 {l1 l2 : List Stmt2} (h1 : l1 ≠ []) (h2 : l2 ≠ []) {s : MState} {Q R : MState → Prop}
    {c1 c2 c : ℕ} (ha : Runs (sq l1) s Q c1) (hb : ∀ s', Q s' → Runs (sq l2) s' R c2) (hc : c1 + c2 ≤ c) :
    Runs (sq (l1 ++ l2)) s R c := by
  obtain ⟨s1, m1, he1, hm1, hq1⟩ := ha
  obtain ⟨s2, m2, he2, hm2, hq2⟩ := hb s1 hq1
  exact ⟨s2, m1 + m2, Exec2.sq_app18 l1 l2 h1 h2 he1 he2, by omega, hq2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma RCtx.SC_le (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) :
    SC + 2 * n ≤ LCb ∧ LCb + m ≤ NLb ∧ NLb + k * d ≤ FH ∧ FH + 2 * K = W ∧ 0 ≤ SC ∧ 37 ≤ SC := by
  obtain ⟨hp, hSC, hSB, hLST, hLCb, hNLb, hFH, hW, -, -, -, -, -⟩ := hc
  have h1 : 0 ≤ (n : ℤ) * d := by positivity
  have h2 : 0 ≤ (k : ℤ) * d := by positivity
  have h3 : p + 1 ≤ recA k p K := by unfold recA; have : (0 : ℤ) ≤ K * (3 * k + 3) := by positivity
                                     omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DFSp_rng18 : ∀ x ∈ DFSp, 500 ≤ x ∧ x < 750 ∧ (x < 701 ∨ x = 709 ∨ x = 710 ∨ 714 ≤ x) := by
  intro x hx
  simp only [DFSp, LEAFp, NEWLp, UNIp, LTBp, BTp, REGp, CSp, TGSGp, RBp, TTp, CFp, MOBp, TMPtrs, mainPtrs, qPtrs,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notDFSp18 (x : ℕ) (h : x < 500 ∨ 750 ≤ x ∨ (701 ≤ x ∧ x ≤ 708) ∨ x = 712 ∨ x = 713) : x ∉ DFSp := by
  intro hx; have := DFSp_rng18 x hx; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notRLp18 (x : ℕ) (h : x < 500 ∨ (750 ≤ x ∧ x ≠ 870 ∧ x ≠ 871 ∧ x ≠ 872 ∧ x ≠ 873 ∧ x ≠ 876 ∧ x ≠ 877 ∧
    x ≠ 884) ∨ (701 ≤ x ∧ x ≤ 708) ∨ x = 712 ∨ x = 713) : x ∉ RLp18 := by
  have h1 := notDFSp18 x (by omega)
  intro hx
  simp only [RLp18, RDp18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with (hx | hx) | hx
  · exact h1 hx
  · omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CPFb_fin (y : MState) :
    let u := CPFb.fin y
    let a := y.core.ptrs 871 + y.core.ptrs 18 - 1 - 1
    let f := y.core.ptrs 884
    let m1 := Function.update y.core.mem a (y.core.mem f)
    u.intMem = y.intMem ∧ (∀ r, r ≠ 874 → u.core.regs r = y.core.regs r) ∧
    u.core.mem = Function.update m1 (a + 1) (m1 (f + 1)) ∧
    (∀ x, x ≠ 870 → x ≠ 871 → x ≠ 873 → x ≠ 884 → u.core.ptrs x = y.core.ptrs x) ∧
    u.core.ptrs 870 = y.core.ptrs 870 + 1 ∧ u.core.ptrs 871 = y.core.ptrs 871 + y.core.ptrs 18 ∧
    u.core.ptrs 884 = y.core.ptrs 884 + 1 + 1 := by
  intro u a f m1
  have E : u = CPFb.fin y := rfl
  simp only [CPFb, sq, Stmt2.fin, rst, rld, pin, pad, pde] at E
  refine ⟨by rw [E]; simp, fun r hr => by rw [E]; simp [Function.update_apply, hr], ?_,
    fun x a1 a2 a3 a4 => by rw [E]; simp [Function.update_apply, a1, a2, a3, a4], ?_, ?_, ?_⟩
  · rw [E]; simp [m1, a, f]
  all_goals (rw [E]; simp [Function.update_apply])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CPF_run (t : MState) (k K : ℕ) (p FH SC : ℤ) (h12 : t.core.ptrs 12 = p) (h14 : t.core.ptrs 14 = K)
    (h18 : t.core.ptrs 18 = 3 * k + 3) (h862 : t.core.ptrs 862 = FH) (hSC : recA k p K ≤ SC) (hFH : SC ≤ FH) :
    Runs CPF t (fun u => u.intMem = t.intMem ∧ (∀ r, r ≠ 874 → u.core.regs r = t.core.regs r) ∧
      (∀ x, x ≠ 870 → x ≠ 871 → x ≠ 873 → x ≠ 884 → u.core.ptrs x = t.core.ptrs x) ∧
      (∀ a, (∀ jr < K, a ≠ recA k p jr + 3 * k + 1 ∧ a ≠ recA k p jr + 3 * k + 2) → u.core.mem a = t.core.mem a) ∧
      ∀ jr < K, cAt u.core.mem (recA k p jr + 3 * k + 1) = cAt t.core.mem (FH + 2 * jr))
      (4 + (K * (12 + 2) + 1)) := by
  show Runs (.seq (pcp 871 12) (.seq (pin 871) (.seq (pcp 884 862) (.seq (ps 870 0) (.loop 14 870 CPFb))))) _ _ _
  refine Runs.ins_le (i := .core (.pcopy 871 12)) trivial ?_ (c := 3 + (K * (12 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pinc 871)) trivial ?_ (c := 2 + (K * (12 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 884 862)) trivial ?_ (c := 1 + (K * (12 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 870 0)) trivial ?_ (c := (K * (12 + 2) + 1)) (by omega)
  set t2 := ains (.core (.pset 870 0)) (ains (.core (.pcopy 884 862)) (ains (.core (.pinc 871))
    (ains (.core (.pcopy 871 12)) t))) with ht2
  have hsep : ∀ jr j : ℕ, jr < j → recA k p jr + 3 * k + 3 ≤ recA k p j := fun jr j h => by
    have := recA_le k p (Nat.succ_le_of_lt h); rw [recA_succ] at this; omega
  have hlt : ∀ jr < K, recA k p jr + 3 * k + 2 < FH := fun jr h => by
    have := recA_lt_of (k := k) (p := p) h (3 * k + 2) le_rfl; omega
  let Inv : ℕ → MState → Prop := fun j w => w.core.ptrs 871 = recA k p j ∧ w.core.ptrs 884 = FH + 2 * j ∧
    w.core.ptrs 870 = j ∧ (∀ x, x ≠ 870 → x ≠ 871 → x ≠ 873 → x ≠ 884 → w.core.ptrs x = t.core.ptrs x) ∧
    (∀ r, r ≠ 874 → w.core.regs r = t.core.regs r) ∧ w.intMem = t.intMem ∧
    (∀ a, (∀ jr < j, a ≠ recA k p jr + 3 * k + 1 ∧ a ≠ recA k p jr + 3 * k + 2) → w.core.mem a = t.core.mem a) ∧
    (∀ jr < j, w.core.mem (recA k p jr + 3 * k + 1) = t.core.mem (FH + 2 * jr) ∧
      w.core.mem (recA k p jr + 3 * k + 2) = t.core.mem (FH + 2 * jr + 1))
  have hI0 : Inv 0 t2 := ⟨by simp [ht2, h12, recA], by simp [ht2, h862], by simp [ht2],
    fun x a1 a2 a3 a4 => by simp [ht2, Function.update_apply, a1, a2, a4], fun r _ => by simp [ht2],
    by simp [ht2], fun a _ => by simp [ht2], fun jr h => absurd h (by omega)⟩
  refine (Runs.forLoop (x := 14) (y := 870) (b := CPFb) Inv K 12
    (fun j w hw => ⟨by rw [hw.2.2.2.1 14 (by decide) (by decide) (by decide) (by decide), h14], hw.2.2.1⟩)
    (fun j hj w hw => ?_) t2 hI0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨w871, w884, w870, wp, wr, wi, wm, wv⟩ := hw
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := CPFb_fin (tick w)
    refine Runs.of_fin (by simp [CPFb, sq, Stmt2.NoLoop, Plain])  ?_
      ((Stmt2.steps_le_msteps _ _).trans (by simp [CPFb, sq, Stmt2.msteps]))
    have w18 : w.core.ptrs 18 = 3 * k + 3 := by rw [wp 18 (by decide) (by decide) (by decide) (by decide), h18]
    simp only [tick_ptrs, tick_mem, tick_regs, tick_intMem, w871, w884, w18] at c1 c2 c3 c4 c5 c6 c7
    have ea : recA k p j + (3 * (k : ℤ) + 3) - 1 - 1 = recA k p j + 3 * k + 1 := by ring
    rw [ea] at c3
    have hj1 := hlt j hj
    have hnv : ∀ c : ℤ, 0 ≤ c → ∀ jr < K, FH + c ≠ recA k p jr + 3 * k + 1 ∧ FH + c ≠ recA k p jr + 3 * k + 2 :=
      fun c hc jr h => by have := hlt jr h; omega
    have f0 : w.core.mem (FH + 2 * j) = t.core.mem (FH + 2 * j) :=
      wm _ (fun jr h => by have := hnv (2 * j) (by positivity) jr (by omega); exact this)
    have f1 : w.core.mem (FH + 2 * j + 1) = t.core.mem (FH + 2 * j + 1) :=
      wm _ (fun jr h => by have := hnv (2 * j + 1) (by positivity) jr (by omega); rw [← add_assoc] at this; exact this)
    refine ⟨by rw [tick_ptrs, c6, recA_succ], by rw [tick_ptrs, c7]; push_cast; ring,
      by rw [tick_ptrs, c5, w870]; push_cast; ring,
      fun x a1 a2 a3 a4 => by rw [tick_ptrs, c4 x a1 a2 a3 a4, wp x a1 a2 a3 a4],
      fun r hr => by rw [tick_regs, c2 r hr, wr r hr], by rw [tick_intMem, c1, wi], fun a ha => ?_, fun jr hjr => ?_⟩
    · obtain ⟨h1, h2⟩ := ha j (by omega)
      rw [tick_mem, c3, Function.update_apply, if_neg (by omega), Function.update_apply, if_neg h1,
        wm a (fun jr h => ha jr (by omega))]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hjr with h | rfl
      · have := hsep jr j h
        obtain ⟨e1, e2⟩ := wv jr h
        rw [tick_mem, c3, Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
          Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega)]
        exact ⟨e1, e2⟩
      · rw [tick_mem, c3, Function.update_apply, if_neg (by omega), Function.update_apply, if_pos rfl,
          Function.update_apply, if_pos (by ring), Function.update_apply, if_neg (by omega)]
        exact ⟨f0, f1⟩
  · obtain ⟨sT, ⟨-, -, -, wp, wr, wi, wm, wv⟩, rfl⟩ := hu
    refine ⟨wi, wr, fun x a1 a2 a3 a4 => by rw [tick_ptrs, wp x a1 a2 a3 a4], fun a ha => wm a ha,
      fun jr hjr => ?_⟩
    obtain ⟨e1, e2⟩ := wv jr hjr
    unfold cAt
    rw [tick_mem, e1, show recA k p jr + 3 * (k : ℤ) + 1 + 1 = recA k p jr + 3 * k + 2 by ring, e2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RLpre_fin (y : MState) :
    let u := (sq RLpreL).fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧
    (∀ x, x ∉ RLpreP → u.core.ptrs x = y.core.ptrs x) ∧
    u.core.ptrs 701 = y.core.ptrs 850 ∧ u.core.ptrs 702 = y.core.ptrs 851 ∧ u.core.ptrs 703 = y.core.ptrs 854 ∧
    u.core.ptrs 704 = y.core.ptrs 859 ∧ u.core.ptrs 705 = y.core.ptrs 858 ∧ u.core.ptrs 706 = y.core.ptrs 857 ∧
    u.core.ptrs 707 = y.core.ptrs 855 ∧ u.core.ptrs 708 = y.core.ptrs 856 ∧ u.core.ptrs 712 = y.core.ptrs 860 ∧
    u.core.ptrs 713 = y.core.ptrs 861 ∧ u.core.ptrs 871 = y.core.ptrs 12 + 1 ∧ u.core.ptrs 872 = -2 ∧
    u.core.ptrs 884 = y.core.ptrs 862 ∧ u.core.ptrs 870 = 0 := by
  intro u
  have E : u = (sq RLpreL).fin y := rfl
  simp only [RLpreL, sq, Stmt2.fin, pcp, pin, ps] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, fun x hx => ?_, ?_⟩
  · simp only [RLpreP, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hx
    rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]
  · rw [E]; simp [Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notROUNDp18 {q : ℕ} (hq : q ∉ ROUNDp) : q ∉ DFSp ∧ (q < 850 ∨ 863 ≤ q) ∧ q ≠ 899 ∧ q ≠ 830 ∧
    (q < 700 ∨ 714 ≤ q ∨ q = 709 ∨ q = 710 ∨ q = 711) ∧ (q < 870 ∨ 900 ≤ q) := by
  simp only [ROUNDp, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, not_or, not_exists, not_and] at hq
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
  refine ⟨h1, ?_, by omega, by omega, by omega, ?_⟩
  · by_contra h; exact h2 (q - 850) (by omega) (by omega)
  · by_contra h; exact h4 (q - 870) (by omega) (by omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notROUNDr18 {r : ℕ} (hr : r ∉ ROUNDr) : r ∉ DFSr ∧ r ≠ 600 ∧ r ≠ 850 ∧ r ≠ 851 ∧ r ≠ 852 ∧ r ≠ 874 ∧
    r ≠ 875 ∧ r ≠ 876 ∧ r ≠ 877 ∧ r ≠ 886 ∧ r ≠ 887 ∧ r ≠ 888 ∧ r ≠ 889 ∧ r ≠ 890 ∧ r ≠ 899 := by
  simp only [ROUNDr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨h1, h2⟩ := hr
  exact ⟨h1, h2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem ROUND18_run (s : MState) (n k K d m : ℕ) (β : ℝ) (hL : RLay n k K d m β s)
    (hwf : ∀ jr < K, facR s.core.mem jr ≠ 0 → RecWF18 n k s.intMem (recA k (s.core.ptrs 12) jr))
    (hact : ∀ jr < K, actR k s.core.mem (s.core.ptrs 12) jr → facR s.core.mem jr ≠ 0) :
    Runs ROUND18 s (fun u => u.output = s.output ∧ u.durations = s.durations ∧ u.core.pc = s.core.pc ∧
      (∀ q, q ∉ ROUNDp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ ROUNDr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < s.intMem (-2) → u.intMem a = s.intMem a) ∧
      (∀ a, a < s.intMem (-14) →
        (∀ jr < K, a ≠ recA k (s.core.ptrs 12) jr + 3 * k + 1 ∧ a ≠ recA k (s.core.ptrs 12) jr + 3 * k + 2) →
        u.core.mem a = s.core.mem a) ∧
      ∀ jr < K, cAt u.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) =
        if facR s.core.mem jr ≠ 0 ∧ degOK n k K d s.intMem s.core.mem (s.core.ptrs 12) then
          FhR n k K m s.intMem s.core.mem (s.core.ptrs 12) β jr else 0)
      (ROUNDcost n k K d m) := by
  set p := s.core.ptrs 12 with hp
  set SC := s.intMem (-2) with hSCd
  set SB := s.intMem (-3) with hSBd
  set LST := s.intMem (-4) with hLSTd
  set LCb := s.intMem (-7) with hLCbd
  set NLb := s.intMem (-8) with hNLbd
  set W := s.intMem (-9) with hWd
  set STK := s.intMem (-10) with hSTKd
  set FH := s.intMem (-14) with hFHd
  have hc : RCtx n k K d m s.intMem s.core.mem p SC SB LST LCb NLb FH W STK :=
    ⟨hL.p12, hL.c2, hL.c3, hL.c4, hL.c7, hL.c8, hL.c14,
      by show s.intMem (-9) = s.intMem (-14) + 2 * K; rw [hL.c9, hL.c14], hL.c10, hL.hm,
      hwf, hact, hL.tab⟩
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hc.SC_le
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  refine (Runs.pc18 (Q := fun u => (∀ q, q ∉ ROUNDp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q, q ∉ ROUNDr → u.core.regs q = s.core.regs q) ∧ (∀ a, a < SC → u.intMem a = s.intMem a) ∧
      (∀ a, a < FH → (∀ jr < K, a ≠ recA k p jr + 3 * k + 1 ∧ a ≠ recA k p jr + 3 * k + 2) →
        u.core.mem a = s.core.mem a) ∧
      ∀ jr < K, cAt u.core.mem (recA k p jr + 3 * k + 1) = expR18 n k K d m s.intMem s.core.mem p β jr)
      ?_).mono (fun u hu => ?_) le_rfl
  swap
  · obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, b2, b3⟩ := hu
    exact ⟨b2, b3, b1, a1, a2, a3, a4, a5⟩
  have hcost : 33 + (n * 21 + 23 + K * (k * 22 + 40) + ((15 + (K * (DFScost k d m + k * 4 + 32 + 2) + 1)) +
      (4 + (K * (12 + 2) + 1)))) ≤ ROUNDcost n k K d m := by
    unfold ROUNDcost; ring_nf; omega
  show Runs (sq ([LOADP, rcn 899 0] ++ [IDX, RL, CPF])) s _ _
  refine Runs.sq_app18 (by simp) (by simp) (Runs.of_fin (st := PREs) (Q := fun w => w = PREs.fin s) PREs_noLoop rfl
    (PREs_steps s)) (fun t0 ht0 => ?_) hcost
  subst ht0
  obtain ⟨e1, e2, e3, e4, p850, p851, p852, p853, p854, p855, p856, p857, p858, p859, p860, p861, p862,
    r850, r851, r852, r899⟩ := PREs_fin s
  set t0 := PREs.fin s with ht0
  have t0p : ∀ q, q ∉ PREp → q ∉ IDXp → q ∉ RLpreP → q ∉ RLp18 → True := fun _ _ _ _ _ => trivial
  have e3' : ∀ q, q < 850 → t0.core.ptrs q = s.core.ptrs q := fun q hq => e3 q (by
    simp only [PREp, Finset.mem_insert, Finset.mem_singleton]; omega)
  have hwf' : ∀ jr < K, actR k t0.core.mem p jr → RecWF18 n k t0.intMem (recA k p jr) := by
    rw [e1, e2]; exact fun jr hj ha => hwf jr hj (hact jr hj ha)
  show Runs (.seq IDX (.seq RL CPF)) t0 _ _
  refine Runs.seq_le (IDX_run t0 n k K d p SC SB LST (by rw [e3' 0 (by omega), hL.p0])
    (by rw [e3' 10 (by omega), hL.p10]) (by rw [e3' 12 (by omega)]) (by rw [e3' 14 (by omega), hL.p14])
    (by rw [e3' 18 (by omega), hL.p18]) p850 p851 p852 (by rw [p853, hL.c5]) hL.c2 hL.c3 hL.c4 hwf')
    (fun y1 hy1 => ?_) le_rfl
  obtain ⟨y1m, y1r, y1p, y1lo, y1f, y1x⟩ := hy1
  try rw [e1, e2] at y1f
  try rw [e1, e2] at y1x
  try rw [e1] at y1lo
  try rw [e2] at y1m
  
  show Runs (.seq (sq (RLpreL ++ [.loop 14 870 RB1R])) CPF) y1 _ _
  let RQ : MState → Prop := fun u =>
    (∀ jr < K, cAt u.core.mem (FH + 2 * jr) = expR18 n k K d m s.intMem s.core.mem p β jr) ∧
      (∀ a < FH, u.core.mem a = s.core.mem a) ∧ (∀ a < LCb, u.intMem a = ((sq RLpreL).fin y1).intMem a) ∧
      (∀ x, x ∉ RLp18 → u.core.ptrs x = ((sq RLpreL).fin y1).core.ptrs x) ∧
      (∀ r, r ∉ RLr18 → u.core.regs r = ((sq RLpreL).fin y1).core.regs r)
  refine Runs.seq_le (Q := RQ) (Runs.sq_app18 (R := RQ) (by simp [RLpreL]) (by simp)
    (Runs.of_fin (st := sq RLpreL) (Q := fun w => w = (sq RLpreL).fin y1)
      (by simp [RLpreL, sq, Stmt2.NoLoop, Plain]) rfl
      ((Stmt2.steps_le_msteps _ _).trans (by simp [RLpreL, sq, Stmt2.msteps] : (sq RLpreL).msteps ≤ 15)))
    (fun t1 ht1 => ?_) le_rfl) (fun y2 hy2 => ?_) le_rfl
  · subst ht1
    obtain ⟨f1, f2, f3, f4, q701, q702, q703, q704, q705, q706, q707, q708, q712, q713, q871, q872, q884, q870⟩ :=
      RLpre_fin y1
    set t1 := (sq RLpreL).fin y1 with ht1
    have y1p' : ∀ q, q < 850 → q ∉ IDXp → y1.core.ptrs q = s.core.ptrs q := fun q h1 h2 => by
      rw [y1p q h2, e3' q h1]
    have yP : ∀ q, q ∉ IDXp → q ∉ PREp → y1.core.ptrs q = t0.core.ptrs q := fun q h1 _ => y1p q h1
    have t1p : ∀ q, q < 700 → t1.core.ptrs q = s.core.ptrs q := fun q hq => by
      rw [f4 q (by simp only [RLpreP, Finset.mem_insert, Finset.mem_singleton]; omega),
        y1p' q (by omega) (by simp only [IDXp, Finset.mem_insert, Finset.mem_singleton]; omega)]
    have y1hi : ∀ q, 850 ≤ q → q ≤ 862 → y1.core.ptrs q = t0.core.ptrs q := fun q h1 h2 =>
      y1p q (by simp only [IDXp, Finset.mem_insert, Finset.mem_singleton]; omega)
    have y1rr : ∀ r, 850 ≤ r → 874 ≠ r → 875 ≠ r → 876 ≠ r → 877 ≠ r → y1.core.regs r = t0.core.regs r :=
      fun r _ a b c d => y1r r (Ne.symm a) (Ne.symm b) (Ne.symm c) (Ne.symm d)
    refine (RLloop_run t1 n k K d m β s.intMem s.core.mem p SC SB LST LCb NLb FH W STK hc
      (fun hd => by rw [f1]; exact y1x hd) (fun a ha => by rw [f1, y1lo a ha])
      (fun a ha => by rw [f2, y1m]) (by rw [t1p 10 (by omega), hL.p10]) (by rw [t1p 11 (by omega), hL.p11])
      (by rw [t1p 14 (by omega), hL.p14]) (by rw [t1p 18 (by omega), hL.p18]) (by rw [t1p 45 (by omega), hL.p45])
      (by rw [t1p 46 (by omega), hL.p46]) (by rw [t1p 47 (by omega), hL.p47])
      (by rw [q701, y1hi 850 (by omega) (by omega), p850])
      (by rw [q702, y1hi 851 (by omega) (by omega), p851])
      (by rw [q703, y1hi 854 (by omega) (by omega), p854, hL.c6])
      (by rw [q704, y1hi 859 (by omega) (by omega), p859, hL.c11])
      (by rw [q705, y1hi 858 (by omega) (by omega), p858])
      (by rw [q706, y1hi 857 (by omega) (by omega), p857])
      (by rw [q707, y1hi 855 (by omega) (by omega), p855])
      (by rw [q708, y1hi 856 (by omega) (by omega), p856])
      (by rw [q712, y1hi 860 (by omega) (by omega), p860, hL.c12])
      (by rw [q713, y1hi 861 (by omega) (by omega), p861, hL.c13])
      (by rw [q871, y1p' 12 (by omega) (by simp [IDXp])]; simp [recA, p])
      q872 (by rw [q884, y1hi 862 (by omega) (by omega), p862]) q870
      (by rw [f4 830 (by simp [RLpreP]), y1f])
      (by rw [f3, y1rr 850 le_rfl (by omega) (by omega) (by omega) (by omega), r850, hL.m4])
      (by rw [f3, y1rr 851 (by omega) (by omega) (by omega) (by omega) (by omega), r851, hL.m5])
      (by rw [f3, y1rr 852 (by omega) (by omega) (by omega) (by omega) (by omega), r852, hL.m6])
      (by rw [f3, y1rr 899 (by omega) (by omega) (by omega) (by omega) (by omega), r899])).mono
      (fun u hu => hu) (by omega)
  · obtain ⟨g1, g2, g3, g4, g5⟩ := hy2
    obtain ⟨f1, f2, f3, f4, q701, q702, q703, q704, q705, q706, q707, q708, q712, q713, q871, q872, q884, q870⟩ :=
      RLpre_fin y1
    set t1 := (sq RLpreL).fin y1 with ht1
    have nRL : ∀ q, q < 500 → q ∉ RLp18 := fun q hq => notRLp18 q (by omega)
    have nRLP : ∀ q, q < 700 → q ∉ RLpreP := fun q hq => by
      simp only [RLpreP, Finset.mem_insert, Finset.mem_singleton]; omega
    have nIDX : ∀ q, q < 700 → q ∉ IDXp := fun q hq => by
      simp only [IDXp, Finset.mem_insert, Finset.mem_singleton]; omega
    have y2lo : ∀ q, q < 500 → y2.core.ptrs q = s.core.ptrs q := fun q hq => by
      rw [g4 q (nRL q hq), f4 q (nRLP q (by omega)), y1p q (nIDX q (by omega)), e3' q (by omega)]
    have e862 : y2.core.ptrs 862 = FH := by
      rw [g4 862 (notRLp18 _ (by omega)), f4 862 (by simp [RLpreP]), y1p 862 (by simp [IDXp]), p862]
    refine (CPF_run y2 k K p FH SC (by rw [y2lo 12 (by omega)]) (by rw [y2lo 14 (by omega), hL.p14])
      (by rw [y2lo 18 (by omega), hL.p18]) e862 (le_of_eq hL.c2.symm) (by omega)).mono (fun u hu => ?_) le_rfl
    obtain ⟨ui, ur, up, um, uc⟩ := hu
    refine ⟨fun q hq => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha hv => ?_, fun jr hjr => ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := notROUNDp18 hq
      have hRL : q ∉ RLp18 := by
        intro h
        simp only [RLp18, RDp18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · exact h1 h
        · omega
        · omega
      rw [up q (by omega) (by omega) (by omega) (by omega), g4 q hRL,
        f4 q (by simp only [RLpreP, Finset.mem_insert, Finset.mem_singleton]; omega),
        y1p q (by simp only [IDXp, Finset.mem_insert, Finset.mem_singleton]; omega),
        e3 q (by simp only [PREp, Finset.mem_insert, Finset.mem_singleton]; omega)]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := notROUNDr18 hr
      have hRL : r ∉ RLr18 := by
        intro h
        simp only [RLr18, RDr18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · exact h1 h
        · omega
        · omega
      rw [ur r h6, g5 r hRL, f3, y1r r h6 h7 h8 h9, e4 r h3 h4 h5 h15]
    · rw [ui, g3 a (by omega), f1, y1lo a ha]
    · rw [um a hv, g2 a ha]
    · rw [uc jr hjr, g1 jr hjr]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (s : MState) (n k K d m : ℕ) (β : ℝ) (hL : RLay n k K d m β s)
    (hwf : ∀ jr < K, facR s.core.mem jr ≠ 0 → RecWF18 n k s.intMem (recA k (s.core.ptrs 12) jr))
    (hact : ∀ jr < K, actR k s.core.mem (s.core.ptrs 12) jr → facR s.core.mem jr ≠ 0),
    Runs ROUND18 s (fun u => u.output = s.output ∧ u.durations = s.durations ∧ u.core.pc = s.core.pc ∧
      (∀ q, q ∉ ROUNDp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ ROUNDr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < s.intMem (-2) → u.intMem a = s.intMem a) ∧
      (∀ a, a < s.intMem (-14) →
        (∀ jr < K, a ≠ recA k (s.core.ptrs 12) jr + 3 * k + 1 ∧ a ≠ recA k (s.core.ptrs 12) jr + 3 * k + 2) →
        u.core.mem a = s.core.mem a) ∧
      ∀ jr < K, cAt u.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) =
        if facR s.core.mem jr ≠ 0 ∧ degOK n k K d s.intMem s.core.mem (s.core.ptrs 12) then
          FhR n k K m s.intMem s.core.mem (s.core.ptrs 12) β jr else 0)
      (ROUNDcost n k K d m) :=
  @LindbladStructLearn.Mach.B.ROUND18_run
end LindbladStructLearn.Mach.B
