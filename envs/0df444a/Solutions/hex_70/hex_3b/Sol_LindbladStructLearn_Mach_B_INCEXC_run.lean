-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.INCEXC_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:39.023542+00:00
-- url     : https://prove2.me/submissions/4c228b48-aced-44aa-a083-c302b18a64a2

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_98.hex_4b.Thm_LindbladStructLearn_Mach_B_NEWL_run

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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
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
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCPb_noLoop : GCPb.NoLoop := by simp [GCPb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCPb_steps (y : MState) : GCPb.steps y ≤ 5 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [GCPb, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCPb_fin (y : MState) :
    let u := GCPb.fin y
    u.intMem = Function.update y.intMem (y.core.ptrs 718) (y.intMem (y.core.ptrs 717)) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 717 → q ≠ 718 → q ≠ 719 → q ≠ 739 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 717 = y.core.ptrs 717 + 1 ∧ u.core.ptrs 718 = y.core.ptrs 718 + 1 ∧
    u.core.ptrs 719 = y.core.ptrs 719 + 1 := by
  intro u
  have E : u = GCPb.fin y := rfl
  simp only [GCPb, sq, Stmt2.fin, ild, ist, pin] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨?_, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩
  · funext a; simp [Function.update_apply]
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCP_run (t : MState) (c cnt : ℕ) (src dst : ℤ) (hc : t.core.ptrs c = cnt) (hcne : c ∉ GCPp)
    (h717 : t.core.ptrs 717 = src) (h718 : t.core.ptrs 718 = dst) (hok : dst ≤ src ∨ src + cnt ≤ dst) :
    Runs (GCP c) t (fun u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧
      u.durations = t.durations ∧ (∀ q, q ∉ GCPp → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 717 = src + cnt ∧ u.core.ptrs 718 = dst + cnt ∧
      ∀ a, u.intMem a = if dst ≤ a ∧ a < dst + cnt then t.intMem (src + (a - dst)) else t.intMem a)
      (cnt * 7 + 2) := by
  simp only [GCPp, Finset.mem_insert, Finset.mem_singleton, not_or] at hcne
  obtain ⟨c1, c2, c3, c4⟩ := hcne
  refine Runs.ins_le (i := .core (.pset 719 0)) trivial ?_ (c := cnt * (5 + 2) + 1) (by omega)
  set t0 := ains (.core (.pset 719 0)) t with ht0
  let Inv : ℕ → MState → Prop := fun i u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
    u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ∉ GCPp → u.core.ptrs q = t.core.ptrs q) ∧ u.core.ptrs 719 = i ∧
    u.core.ptrs 717 = src + i ∧ u.core.ptrs 718 = dst + i ∧
    ∀ a, u.intMem a = if dst ≤ a ∧ a < dst + i then t.intMem (src + (a - dst)) else t.intMem a
  have hpq : ∀ q, q ∉ GCPp → t0.core.ptrs q = t.core.ptrs q := by
    intro q hq; simp only [GCPp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [ht0, ains, Function.update_apply, hq.2.2.1]
  have h0 : Inv 0 t0 := ⟨by simp [ht0, ains], by simp [ht0, ains], by simp [ht0, ains], by simp [ht0, ains],
    hpq, by simp [ht0, ains], by simp [ht0, ains, h717], by simp [ht0, ains, h718],
    fun a => by simp [ht0, ains]⟩
  have hGc : ∀ q, q ∉ GCPp → q = c ∨ True := fun _ _ => Or.inr trivial
  refine (Runs.forLoop (x := c) (y := 719) (b := GCPb) Inv cnt 5 (fun i u hu => ⟨?_, hu.2.2.2.2.2.1⟩)
    (fun i hi u hu => ?_) t0 h0).mono (fun u hu => ?_) le_rfl
  · rw [hu.2.2.2.2.1 c (by simp [GCPp, c1, c2, c3, c4]), hc]
  · obtain ⟨um, ur, uo, ud, up, u719, u717, u718, ui⟩ := hu
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := GCPb_fin (tick u)
    refine Runs.of_fin GCPb_noLoop ?_ (GCPb_steps _)
    refine ⟨by rw [tick_mem, e2, tick_mem, um], by rw [tick_regs, e3, tick_regs, ur],
      by rw [tick_output, e4, tick_output, uo], by rw [tick_durations, e5, tick_durations, ud],
      fun q hq => ?_, by rw [tick_ptrs, e9, tick_ptrs, u719]; push_cast; ring,
      by rw [tick_ptrs, e7, tick_ptrs, u717]; push_cast; ring,
      by rw [tick_ptrs, e8, tick_ptrs, u718]; push_cast; ring, fun a => ?_⟩
    · have hq' := hq; simp only [GCPp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      rw [tick_ptrs, e6 q hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2, tick_ptrs, up q hq]
    · rw [tick_intMem, e1]
      simp only [tick_ptrs, tick_intMem, u717, u718, Function.update_apply, ui]
      have hrd : ¬ (dst ≤ src + i ∧ src + i < dst + i) := by omega
      rw [if_neg hrd]
      by_cases ha : a = dst + i
      · rw [if_pos ha, if_pos (by push_cast; omega)]; congr 1; omega
      · rw [if_neg ha]
        by_cases h1 : dst ≤ a ∧ a < dst + i
        · rw [if_pos h1, if_pos (by push_cast; omega)]
        · rw [if_neg h1, if_neg (by push_cast; omega)]
  · obtain ⟨sT, ⟨um, ur, uo, ud, up, -, u717, u718, ui⟩, rfl⟩ := hu
    exact ⟨um, ur, uo, ud, fun q hq => by rw [tick_ptrs, up q hq], by rw [tick_ptrs, u717],
      by rw [tick_ptrs, u718], fun a => by rw [tick_intMem, ui]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_append {Q R : MState → Prop} {c1 c2 : ℕ} :
    ∀ (l1 l2 : List Stmt2) (s : MState), l1 ≠ [] → l2 ≠ [] → Runs (sq l1) s R c1 →
      (∀ s', R s' → Runs (sq l2) s' Q c2) → Runs (sq (l1 ++ l2)) s Q (c1 + c2) := by
  intro l1
  induction l1 generalizing c1 with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a t ih =>
    intro l2 s _ h2 ha hb
    cases t with
    | nil =>
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      exact Runs.seq ha hb
    | cons b t' =>
      obtain ⟨s', m, he, hm, hR⟩ := ha
      cases he with
      | seq he1 he2 =>
        rename_i s1 m1 m2
        obtain ⟨s'', m', he', hm', hQ⟩ := ih (c1 := m2) l2 s1 (List.cons_ne_nil _ _) h2 ⟨s', m2, he2, le_rfl, hR⟩ hb
        exact ⟨s'', m1 + m', Exec2.seq he1 he', by omega, hQ⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB1_noLoop : (sq IB1).NoLoop := by simp [IB1, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB1_steps (y : MState) : (sq IB1).steps y ≤ 16 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IB1, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB1_fin (y : MState) :
    let u := (sq IB1).fin y
    let fr := y.core.ptrs 710 + y.core.ptrs 704
    u.intMem = Function.update (Function.update (Function.update y.intMem fr (y.core.ptrs 741 + 1))
      (fr + 1) (y.core.ptrs 743 + y.core.ptrs 716 - 1)) (fr + 2) (y.core.ptrs 745) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 717 → q ≠ 718 → q ≠ 736 → q ≠ 737 → q ≠ 738 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 717 = y.core.ptrs 740 ∧ u.core.ptrs 718 = fr + 3 ∧ u.core.ptrs 736 = fr := by
  intro u fr
  have E : u = (sq IB1).fin y := rfl
  simp only [IB1, sq, Stmt2.fin, pad, pcp, pin, ist, pde] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨?_, rfl, rfl, rfl, rfl, fun q a b c d e => ?_, ?_, ?_, ?_⟩
  · funext a; simp only [Function.update_apply, fr]; split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply, *, fr]; try ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB2_noLoop : (sq IB2).NoLoop := by simp [IB2, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB2_steps (y : MState) : (sq IB2).steps y ≤ 6 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IB2, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB2_fin (y : MState) :
    let u := (sq IB2).fin y
    u.intMem = Function.update y.intMem (y.core.ptrs 718) (y.core.ptrs 720) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 717 → q ≠ 718 → q ≠ 737 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 717 = y.core.ptrs 742 + 1 ∧ u.core.ptrs 718 = y.core.ptrs 736 + y.core.ptrs 712 ∧
    u.core.ptrs 737 = y.core.ptrs 743 - 1 := by
  intro u
  have E : u = (sq IB2).fin y := rfl
  simp only [IB2, sq, Stmt2.fin, pad, pcp, pin, ist, pde] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c => ?_, ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB4_noLoop : (sq IB4).NoLoop := by simp [IB4, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB4_steps (y : MState) : (sq IB4).steps y ≤ 2 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IB4, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB4_fin (y : MState) :
    let u := (sq IB4).fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 717 → q ≠ 718 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 717 = y.core.ptrs 744 ∧ u.core.ptrs 718 = y.core.ptrs 736 + y.core.ptrs 713 := by
  intro u
  have E : u = (sq IB4).fin y := rfl
  simp only [IB4, sq, Stmt2.fin, pad, pcp] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b => ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB5_noLoop : (sq IB5).NoLoop := by simp [IB5, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB5_steps (y : MState) : (sq IB5).steps y ≤ 3 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IB5, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB5_fin (y : MState) :
    let u := (sq IB5).fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 717 → q ≠ 718 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 717 = y.core.ptrs 742 + 1 ∧ u.core.ptrs 718 = y.core.ptrs 742 := by
  intro u
  have E : u = (sq IB5).fin y := rfl
  simp only [IB5, sq, Stmt2.fin, pin, pcp] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b => ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB6_noLoop : (sq IB6).NoLoop := by simp [IB6, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB6_steps (y : MState) : (sq IB6).steps y ≤ 13 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IB6, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IB6_fin (y : MState) :
    let u := (sq IB6).fin y
    u.intMem = Function.update (Function.update (Function.update y.intMem
      (y.core.ptrs 744 + y.core.ptrs 745) (y.core.ptrs 720)) (y.core.ptrs 710 + 1) (y.core.ptrs 737))
      (y.core.ptrs 710 + 2) (y.core.ptrs 745 + 1) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 709 → q ≠ 710 → q ≠ 718 → q ≠ 737 → q ≠ 738 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 709 = y.core.ptrs 709 + 2 ∧ u.core.ptrs 710 = y.core.ptrs 710 + 2 * y.core.ptrs 704 := by
  intro u
  have E : u = (sq IB6).fin y := rfl
  simp only [IB6, sq, Stmt2.fin, pad, pcp, pin, ist] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨?_, rfl, rfl, rfl, rfl, fun q a b c d e => ?_, ?_, ?_⟩
  · funext a; simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply, *]; try ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma gb_app_left (L1 L2 : List ℤ) (i : ℕ) (h : i < L1.length) : (L1 ++ L2)[i]! = L1[i]! := by
  rw [getElem!_pos (L1 ++ L2) i (by simp; omega), getElem!_pos L1 i h, List.getElem_append_left]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma gb_app_right (L1 L2 : List ℤ) (i : ℕ) (h : L1.length ≤ i) (h2 : i < L1.length + L2.length) :
    (L1 ++ L2)[i]! = L2[i - L1.length]! := by
  rw [getElem!_pos (L1 ++ L2) i (by simp; omega), getElem!_pos L2 (i - L1.length) (by omega),
    List.getElem_append_right h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma gb_cons_succ (a : ℤ) (L : List ℤ) (i : ℕ) : (a :: L)[i + 1]! = L[i]! := by
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INQ0_N : ∀ q ∈ INQ0, q ∉ NEWLp := by
  intro q hq; simp only [INQ0, NEWLp, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INQ0_G : ∀ q ∈ INQ0, q ∉ GCPp := by
  intro q hq; simp only [INQ0, GCPp, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INQ0_B : ∀ q ∈ INQ0, q ≠ 717 ∧ q ≠ 718 ∧ q ≠ 720 ∧ q ≠ 736 ∧ q ≠ 737 ∧ q ≠ 738 := by
  intro q hq; simp only [INQ0, Finset.mem_insert, Finset.mem_singleton] at hq; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
set_option maxHeartbeats 4000000 in
lemma INC_mem (k d m B : ℕ) (fr FS NLb f : ℤ) (σ : St ℤ) (Ft L : List ℤ) (hF : σ.F = f :: Ft)
    (hFSe : FS = 3 + m + 2 * B) (hNL : NLb + k * d ≤ fr) (hlenL : L.length ≤ k * d)
    (hlF : σ.F.length = Ft.length + 1)
    (cC : σ.C.length + 1 ≤ m) (cF : Ft.length + L.length ≤ B) (cE : σ.E.length ≤ B)
    (cF2 : Ft.length ≤ B) (cE2 : σ.E.length + 1 ≤ B)
    (y0 M1 M2 M3 M4 M5 M7 M9 M11 M12 : ℤ → ℤ)
    (hfr : FrameAt y0 fr (3 + m) (3 + m + B) σ)
    (hM1o : ∀ a, (a < NLb ∨ NLb + ((k * d : ℕ) : ℤ) ≤ a) → M1 a = y0 a)
    (hM1L : ∀ i < L.length, M1 (NLb + i) = L[i]!)
    (hM2 : M2 = Function.update (Function.update (Function.update M1 (fr + FS) (σ.C.length + 1))
      (fr + FS + 1) (σ.F.length + L.length - 1)) (fr + FS + 2) σ.E.length)
    (hM3 : ∀ a, M3 a = if fr + FS + 3 ≤ a ∧ a < fr + FS + 3 + σ.C.length then M2 (fr + 3 + (a - (fr + FS + 3)))
      else M2 a)
    (hM4 : M4 = Function.update M3 (fr + FS + 3 + σ.C.length) f)
    (hM5 : ∀ a, M5 a = if fr + FS + (3 + m) ≤ a ∧ a < fr + FS + (3 + m) + Ft.length then
      M4 (fr + (3 + m) + 1 + (a - (fr + FS + (3 + m)))) else M4 a)
    (hM7 : ∀ a, M7 a = if fr + FS + (3 + m) + Ft.length ≤ a ∧ a < fr + FS + (3 + m) + Ft.length + L.length then
      M5 (NLb + (a - (fr + FS + (3 + m) + Ft.length))) else M5 a)
    (hM9 : ∀ a, M9 a = if fr + FS + (3 + m + B) ≤ a ∧ a < fr + FS + (3 + m + B) + σ.E.length then
      M7 (fr + (3 + m + B) + (a - (fr + FS + (3 + m + B)))) else M7 a)
    (hM11 : ∀ a, M11 a = if fr + (3 + m) ≤ a ∧ a < fr + (3 + m) + Ft.length then
      M9 (fr + (3 + m) + 1 + (a - (fr + (3 + m)))) else M9 a)
    (hM12 : M12 = Function.update (Function.update (Function.update M11 (fr + (3 + m + B) + σ.E.length) f)
      (fr + 1) Ft.length) (fr + 2) (σ.E.length + 1)) :
    (∀ a, (a < fr ∨ fr + 2 * FS ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) → M12 a = y0 a) ∧
    FrameAt M12 fr (3 + m) (3 + m + B) (excS σ f) ∧ FrameAt M12 (fr + FS) (3 + m) (3 + m + B) (incS σ f L) := by
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hB0 : (0 : ℤ) ≤ B := by positivity
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  have D2 : ∀ a, (a < fr + FS ∨ fr + 2 * FS ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) → M2 a = y0 a := by
    intro a h1 h2
    rw [hM2, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hM1o a (by push_cast; omega)
  have D3 : ∀ a, (a < fr + FS ∨ fr + 2 * FS ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) → M3 a = y0 a := by
    intro a h1 h2
    rw [hM3, if_neg (by omega)]; exact D2 a h1 h2
  have D4 : ∀ a, (a < fr + FS ∨ fr + 2 * FS ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) → M4 a = y0 a := by
    intro a h1 h2
    rw [hM4, Function.update_of_ne (by omega)]; exact D3 a h1 h2
  have D5 : ∀ a, (a < fr + FS ∨ fr + 2 * FS ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) → M5 a = y0 a := by
    intro a h1 h2
    rw [hM5, if_neg (by omega)]; exact D4 a h1 h2
  have D7 : ∀ a, (a < fr + FS ∨ fr + 2 * FS ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) → M7 a = y0 a := by
    intro a h1 h2
    rw [hM7, if_neg (by omega)]; exact D5 a h1 h2
  have D9 : ∀ a, (a < fr + FS ∨ fr + 2 * FS ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) → M9 a = y0 a := by
    intro a h1 h2
    rw [hM9, if_neg (by omega)]; exact D7 a h1 h2
  have D11 : ∀ a, (a < fr + (3 + m) ∨ fr + (3 + m) + Ft.length ≤ a) → (a < fr + FS ∨ fr + 2 * FS ≤ a) →
      (a < NLb ∨ NLb + k * d ≤ a) → M11 a = y0 a := by
    intro a h0 h1 h2
    rw [hM11, if_neg (by omega)]; exact D9 a h1 h2
  have DL : ∀ j : ℕ, j < L.length → M5 (NLb + j) = L[j]! := by
    intro j hj
    have hj' : (j : ℤ) < k * d := by push_cast at hlenL ⊢; exact_mod_cast (show j < k * d by omega)
    rw [hM5, if_neg (by omega), hM4, Function.update_of_ne (by omega), hM3, if_neg (by omega), hM2,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hM1L j hj
  
  have I9 : ∀ a, fr + FS ≤ a → M12 a = M9 a := by
    intro a h1
    rw [hM12, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hM11, if_neg (by omega)]
  have I7 : ∀ a, fr + FS ≤ a → (a < fr + FS + (3 + m + B)) → M12 a = M7 a := by
    intro a h1 h2
    rw [I9 a h1, hM9, if_neg (by omega)]
  have I5 : ∀ a, fr + FS ≤ a → (a < fr + FS + (3 + m) + Ft.length ∨
      fr + FS + (3 + m) + Ft.length + L.length ≤ a) → (a < fr + FS + (3 + m + B)) → M12 a = M5 a := by
    intro a h1 h2 h3
    rw [I7 a h1 h3, hM7, if_neg (by omega)]
  have I4 : ∀ a, fr + FS ≤ a → a < fr + FS + (3 + m) → M12 a = M4 a := by
    intro a h1 h2
    rw [I5 a h1 (Or.inl (by omega)) (by omega), hM5, if_neg (by omega)]
  have I2 : ∀ a, fr + FS ≤ a → a < fr + FS + 3 → M12 a = M2 a := by
    intro a h1 h2
    rw [I4 a h1 (by omega), hM4, Function.update_of_ne (by omega), hM3, if_neg (by omega)]
  refine ⟨fun a ha1 ha2 => ?_, ?_, ?_⟩
  · rw [hM12, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact D11 a (by omega) (by omega) (by push_cast at ha2; exact ha2)
  ·
    have hy : ∀ a, fr ≤ a → a < fr + FS → (a < NLb ∨ NLb + k * d ≤ a) := fun a h1 _ => Or.inr (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [excS]
      rw [hM12, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        D11 fr (by omega) (by omega) (hy fr le_rfl (by omega))]
      exact hfr.lc
    · simp only [excS, hF, List.tail_cons]
      rw [hM12, Function.update_of_ne (by omega), Function.update_self]
    · simp only [excS, List.length_append, List.length_singleton]
      rw [hM12, Function.update_self]; push_cast; ring
    · intro i hi
      simp only [excS] at hi ⊢
      rw [hM12, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        D11 _ (by omega) (by omega) (hy _ (by omega) (by omega))]
      exact hfr.c i hi
    · intro i hi
      simp only [excS, hF, List.tail_cons] at hi ⊢
      rw [hM12, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hM11, if_pos (by omega), D9 _ (by omega) (hy _ (by omega) (by omega))]
      have := hfr.f (i + 1) (by rw [hlF]; omega)
      rw [hF, gb_cons_succ] at this
      rw [← this]; congr 1; push_cast; ring
    · intro i hi
      simp only [excS, List.length_append, List.length_singleton] at hi ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rw [hM12, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          D11 _ (by omega) (by omega) (hy _ (by omega) (by omega)), gb_app_left _ _ _ hi]
        exact hfr.e i hi
      · subst hi
        rw [hM12, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
          gb_app_right _ _ _ le_rfl (by simp)]
        simp
  ·
    have hy : ∀ a, fr ≤ a → a < fr + FS → (a < NLb ∨ NLb + k * d ≤ a) := fun a h1 _ => Or.inr (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [incS, List.length_append, List.length_singleton]
      rw [I2 _ le_rfl (by omega), hM2, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
      push_cast; ring
    · simp only [incS, hF, List.tail_cons, List.length_append]
      rw [I2 _ (by omega) (by omega), hM2, Function.update_of_ne (by omega), Function.update_self, hlF]
      push_cast; ring
    · simp only [incS]
      rw [I2 _ (by omega) (by omega), hM2, Function.update_self]
    · intro i hi
      simp only [incS, List.length_append, List.length_singleton] at hi ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rw [I4 _ (by omega) (by omega), hM4, Function.update_of_ne (by omega), hM3, if_pos (by omega),
          D2 _ (by omega) (hy _ (by omega) (by omega)), gb_app_left _ _ _ hi]
        have := hfr.c i hi
        rw [← this]; congr 1; ring
      · subst hi
        rw [I4 _ (by omega) (by omega), hM4, show fr + FS + 3 + (σ.C.length : ℤ) = fr + FS + 3 + σ.C.length from rfl,
          Function.update_self, gb_app_right _ _ _ le_rfl (by simp)]
        simp
    · intro i hi
      simp only [incS, hF, List.tail_cons, List.length_append] at hi ⊢
      by_cases hiF : i < Ft.length
      · rw [I5 _ (by omega) (Or.inl (by omega)) (by omega), hM5, if_pos (by omega),
          D4 _ (by omega) (hy _ (by omega) (by omega)), gb_app_left _ _ _ hiF]
        have := hfr.f (i + 1) (by rw [hlF]; omega)
        rw [hF, gb_cons_succ] at this
        rw [← this]; congr 1; push_cast; ring
      · push Not at hiF
        rw [I7 _ (by omega) (by omega), hM7, if_pos (by omega)]
        have e : NLb + (fr + FS + (3 + (m : ℤ)) + (i : ℤ) - (fr + FS + (3 + (m : ℤ)) + (Ft.length : ℤ))) =
            NLb + ((i - Ft.length : ℕ) : ℤ) := by push_cast [hiF]; ring
        rw [e, DL _ (by omega), gb_app_right _ _ _ hiF hi]
    · intro i hi
      simp only [incS] at hi ⊢
      rw [I9 _ (by omega), hM9, if_pos (by omega), D7 _ (by omega) (hy _ (by omega) (by omega))]
      have := hfr.e i hi
      rw [← this]; congr 1; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
set_option maxHeartbeats 8000000 in
theorem INCEXC_run (y : MState) (k d m B : ℕ) (fr rA SC SB NLb : ℤ) (σ : St ℤ) (f : ℤ) (Ft : List ℤ)
    (hF : σ.F = f :: Ft)
    (h710 : y.core.ptrs 710 = fr) (h704 : y.core.ptrs 704 = ((3 + m + 2 * B : ℕ) : ℤ))
    (h712 : y.core.ptrs 712 = 3 + m) (h713 : y.core.ptrs 713 = 3 + m + B)
    (h740 : y.core.ptrs 740 = fr + 3) (h741 : y.core.ptrs 741 = σ.C.length)
    (h742 : y.core.ptrs 742 = fr + (3 + m)) (h743 : y.core.ptrs 743 = σ.F.length)
    (h744 : y.core.ptrs 744 = fr + (3 + m + B)) (h745 : y.core.ptrs 745 = σ.E.length)
    (h700 : y.core.ptrs 700 = rA) (h701 : y.core.ptrs 701 = SC) (h702 : y.core.ptrs 702 = SB)
    (h708 : y.core.ptrs 708 = NLb) (h10 : y.core.ptrs 10 = 0)
    (hfr : FrameAt y.intMem fr (3 + m) (3 + m + B) σ)
    (hcapI : CapOK m B (incS σ f (newLm y.intMem rA SC SB σ.C σ.F σ.E f)))
    (hcapE : CapOK m B (excS σ f))
    (hsz : 0 ≤ y.intMem (recOf rA f) ∧ y.intMem (recOf rA f) ≤ k)
    (hcnt : ∀ x ∈ sitesL y.intMem (recOf rA f), 0 ≤ y.intMem (SC + x) ∧ y.intMem (SC + x) ≤ d)
    (hNL : NLb + k * d ≤ fr)
    (hro : ∀ r : ℤ, 0 ≤ r → r ≤ k → recOf rA f + r < NLb)
    (hio : ∀ x ∈ sitesL y.intMem (recOf rA f), SC + x < NLb ∧ SB + x < NLb ∧
      ∀ j : ℤ, 0 ≤ j → j < y.intMem (SC + x) → y.intMem (SB + x) + j < NLb) :
    Runs INCEXC y (fun u => u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
      u.durations = y.durations ∧ (∀ q, q ∉ INCp → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 709 = y.core.ptrs 709 + 2 ∧ u.core.ptrs 710 = fr + 2 * ((3 + m + 2 * B : ℕ) : ℤ) ∧
      (∀ a, (a < fr ∨ fr + 2 * ((3 + m + 2 * B : ℕ) : ℤ) ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) →
        u.intMem a = y.intMem a) ∧
      FrameAt u.intMem fr (3 + m) (3 + m + B) (excS σ f) ∧
      FrameAt u.intMem (fr + ((3 + m + 2 * B : ℕ) : ℤ)) (3 + m) (3 + m + B)
        (incS σ f (newLm y.intMem rA SC SB σ.C σ.F σ.E f)))
      (INCcost k d σ.C.length σ.F.length σ.E.length) := by
  set L := newLm y.intMem rA SC SB σ.C σ.F σ.E f with hL
  set FS : ℤ := ((3 + m + 2 * B : ℕ) : ℤ) with hFS
  have hFSe : FS = 3 + m + 2 * B := by rw [hFS]; push_cast; ring
  obtain ⟨cC, cF, cE⟩ := hcapI
  obtain ⟨-, cF2, cE2⟩ := hcapE
  simp only [incS, excS, hF, List.tail_cons, List.length_append, List.length_singleton] at cC cF cE cF2 cE2
  have hlF : σ.F.length = Ft.length + 1 := by rw [hF]; simp
  have hf0 : y.intMem (fr + (3 + m)) = f := by
    have := hfr.f 0 (by rw [hlF]; omega); simp only [Nat.cast_zero, add_zero] at this
    rw [this, hF]; simp
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hB0 : (0 : ℤ) ≤ B := by positivity
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  have hlist : INCEXC = sq ([ild 720 742] ++ ([NEWL] ++ (IB1 ++ ([GCP 741] ++ (IB2 ++ ([GCP 737] ++
      ([pcp 717 708] ++ ([GCP 716] ++ (IB4 ++ ([GCP 745] ++ (IB5 ++ ([GCP 737] ++ IB6)))))))))))) := rfl
  rw [hlist]
  have nI : ∀ q, q ∉ INCp → q ∉ NEWLp ∧ q ≠ 709 ∧ q ≠ 710 ∧ q ≠ 720 ∧ q ≠ 736 ∧ q ≠ 737 ∧ q ≠ 738 ∧
      q ≠ 717 ∧ q ≠ 718 := by
    intro q hq
    simp only [INCp, GCPp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    tauto
  have nG : ∀ q, q ∉ INCp → q ∉ GCPp := by
    intro q hq h; apply hq; simp only [INCp, Finset.mem_union]; tauto
  have m704 : 704 ∈ INQ0 := by simp [INQ0]
  have m708 : 708 ∈ INQ0 := by simp [INQ0]
  have m709 : 709 ∈ INQ0 := by simp [INQ0]
  have m710 : 710 ∈ INQ0 := by simp [INQ0]
  have m712 : 712 ∈ INQ0 := by simp [INQ0]
  have m713 : 713 ∈ INQ0 := by simp [INQ0]
  have m740 : 740 ∈ INQ0 := by simp [INQ0]
  have m741 : 741 ∈ INQ0 := by simp [INQ0]
  have m742 : 742 ∈ INQ0 := by simp [INQ0]
  have m743 : 743 ∈ INQ0 := by simp [INQ0]
  have m744 : 744 ∈ INQ0 := by simp [INQ0]
  have m745 : 745 ∈ INQ0 := by simp [INQ0]
  have g716 : (716 : ℕ) ∉ GCPp := by simp [GCPp]
  have g720 : (720 : ℕ) ∉ GCPp := by simp [GCPp]
  have g736 : (736 : ℕ) ∉ GCPp := by simp [GCPp]
  have g737 : (737 : ℕ) ∉ GCPp := by simp [GCPp]
  refine Runs.mono (c := 1 + (k * (d * ((σ.C.length + σ.F.length + σ.E.length + k * d) * 9 + 24 + 2) + 9 + 2) + 12 +
    (16 + ((σ.C.length * 7 + 2) + (6 + ((Ft.length * 7 + 2) + (1 + ((k * d * 7 + 2) + (2 + ((σ.E.length * 7 + 2) +
    (3 + ((Ft.length * 7 + 2) + 13)))))))))))) ?_ (fun _ h => h) ?_
  swap
  · simp only [INCcost]; omega
  
  set y1 := ains (.integerLoad 720 742) y with hy1
  have hy1i : y1.intMem = y.intMem := by simp [hy1, ains]
  have y1p : ∀ q, q ≠ 720 → y1.core.ptrs q = y.core.ptrs q := fun q hq => by
    simp [hy1, ains, Function.update_apply, hq]
  have y1f : y1.core.ptrs 720 = f := by simp [hy1, ains, h742, hf0]
  have y1m : y1.core.mem = y.core.mem ∧ y1.core.regs = y.core.regs ∧ y1.output = y.output ∧
      y1.durations = y.durations := by simp [hy1, ains]
  refine Runs.sq_append [ild 720 742] _ y (by simp) (by simp) (R := fun u => u = y1)
    (Runs.ins (i := .integerLoad 720 742) trivial rfl) (fun u1 hu1 => ?_)
  subst hu1
  
  have hN := NEWL_run y1 rA SC SB NLb f σ.C σ.F σ.E k d (k * d)
    (by rw [y1p 700 (by decide), h700]) (by rw [y1p 701 (by decide), h701]) (by rw [y1p 702 (by decide), h702])
    (by rw [y1p 708 (by decide), h708]) y1f (by rw [y1p 10 (by decide), h10])
    (by rw [y1p 741 (by decide), h741]) (by rw [y1p 743 (by decide), h743]) (by rw [y1p 745 (by decide), h745])
    (fun i hi => by rw [y1p 740 (by decide), h740, hy1i]; exact hfr.c i hi)
    (fun i hi => by rw [y1p 742 (by decide), h742, hy1i]; exact hfr.f i hi)
    (fun i hi => by rw [y1p 744 (by decide), h744, hy1i]; exact hfr.e i hi)
    (by rw [hy1i]; exact hsz) (by rw [hy1i]; exact hcnt) le_rfl
    (fun i _ => Or.inr (by rw [y1p 740 (by decide), h740]; push_cast; omega))
    (fun i _ => Or.inr (by rw [y1p 742 (by decide), h742]; push_cast; omega))
    (fun i _ => Or.inr (by rw [y1p 744 (by decide), h744]; push_cast; omega))
    (fun r h0 h1 => Or.inl (hro r h0 h1))
    (fun x hx => by
      rw [hy1i] at hx ⊢
      exact ⟨Or.inl (hio x hx).1, Or.inl (hio x hx).2.1, fun j h0 h1 => Or.inl ((hio x hx).2.2 j h0 h1)⟩)
  refine Runs.sq_append [NEWL] _ y1 (by simp) (by simp) hN (fun z1 hz1 => ?_)
  obtain ⟨z1m, z1r, z1o, z1d, z1p, z1i, z1716, hlenL, hgetL⟩ := hz1
  rw [hy1i, ← hL] at z1716 hlenL hgetL
  rw [hy1i] at z1i
  have P1 : ∀ q ∈ INQ0, z1.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [z1p q (INQ0_N q hq), y1p q (INQ0_B q hq).2.2.1]
  have f1 : z1.core.ptrs 720 = f := by rw [z1p 720 (by simp [NEWLp]), y1f]
  
  refine Runs.sq_append IB1 _ z1 (by simp [IB1]) (by simp)
    (Runs.of_fin IB1_noLoop (Q := fun u => u = (sq IB1).fin z1) rfl (IB1_steps z1)) (fun z2 hz2 => ?_)
  obtain ⟨e2i, e2m, e2r, e2o, e2d, e2p, e2717, e2718, e2736⟩ := IB1_fin z1
  rw [← hz2] at e2i e2m e2r e2o e2d e2p e2717 e2718 e2736
  rw [P1 710 m710, P1 704 m704, P1 741 m741, P1 743 m743, P1 745 m745, z1716, h710, h704, h741, h743, h745] at e2i
  rw [P1 710 m710, P1 704 m704, h710, h704] at e2718 e2736
  rw [P1 740 m740, h740] at e2717
  have P2 : ∀ q ∈ INQ0, z2.core.ptrs q = y.core.ptrs q := fun q hq => by
    obtain ⟨b1, b2, -, b4, b5, b6⟩ := INQ0_B q hq
    rw [e2p q b1 b2 b4 b5 b6]; exact P1 q hq
  have f2 : z2.core.ptrs 720 = f := by rw [e2p 720 (by decide) (by decide) (by decide) (by decide) (by decide), f1]
  have n2 : z2.core.ptrs 716 = L.length := by
    rw [e2p 716 (by decide) (by decide) (by decide) (by decide) (by decide), z1716]
  
  refine Runs.sq_append [GCP 741] _ z2 (by simp) (by simp)
    (GCP_run z2 741 σ.C.length (fr + 3) (fr + FS + 3) (by rw [P2 741 m741, h741]) (by simp [GCPp])
      e2717 e2718 (Or.inr (by omega))) (fun z3 hz3 => ?_)
  obtain ⟨z3m, z3r, z3o, z3d, z3p, -, z3718, z3i⟩ := hz3
  have P3 : ∀ q ∈ INQ0, z3.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [z3p q (INQ0_G q hq)]; exact P2 q hq
  have f3 : z3.core.ptrs 720 = f := by rw [z3p 720 g720, f2]
  have n3 : z3.core.ptrs 716 = L.length := by rw [z3p 716 g716, n2]
  have a3 : z3.core.ptrs 736 = fr + FS := by rw [z3p 736 g736, e2736]
  
  refine Runs.sq_append IB2 _ z3 (by simp [IB2]) (by simp)
    (Runs.of_fin IB2_noLoop (Q := fun u => u = (sq IB2).fin z3) rfl (IB2_steps z3)) (fun z4 hz4 => ?_)
  obtain ⟨e4i, e4m, e4r, e4o, e4d, e4p, e4717, e4718, e4737⟩ := IB2_fin z3
  rw [← hz4] at e4i e4m e4r e4o e4d e4p e4717 e4718 e4737
  rw [z3718, f3] at e4i
  rw [P3 742 m742, h742] at e4717
  rw [a3, P3 712 m712, h712] at e4718
  rw [P3 743 m743, h743, hlF] at e4737
  have P4 : ∀ q ∈ INQ0, z4.core.ptrs q = y.core.ptrs q := fun q hq => by
    obtain ⟨b1, b2, -, -, b5, -⟩ := INQ0_B q hq
    rw [e4p q b1 b2 b5]; exact P3 q hq
  have f4 : z4.core.ptrs 720 = f := by rw [e4p 720 (by decide) (by decide) (by decide), f3]
  have n4 : z4.core.ptrs 716 = L.length := by rw [e4p 716 (by decide) (by decide) (by decide), n3]
  have a4 : z4.core.ptrs 736 = fr + FS := by rw [e4p 736 (by decide) (by decide) (by decide), a3]
  
  refine Runs.sq_append [GCP 737] _ z4 (by simp) (by simp)
    (GCP_run z4 737 Ft.length (fr + (3 + m) + 1) (fr + FS + (3 + m)) (by rw [e4737]; push_cast; ring)
      (by simp [GCPp]) e4717 e4718 (Or.inr (by omega))) (fun z5 hz5 => ?_)
  obtain ⟨z5m, z5r, z5o, z5d, z5p, -, z5718, z5i⟩ := hz5
  have P5 : ∀ q ∈ INQ0, z5.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [z5p q (INQ0_G q hq)]; exact P4 q hq
  have f5 : z5.core.ptrs 720 = f := by rw [z5p 720 g720, f4]
  have n5 : z5.core.ptrs 716 = L.length := by rw [z5p 716 g716, n4]
  have a5 : z5.core.ptrs 736 = fr + FS := by rw [z5p 736 g736, a4]
  have b5 : z5.core.ptrs 737 = Ft.length := by rw [z5p 737 g737, e4737]; push_cast; ring
  
  refine Runs.sq_append [pcp 717 708] _ z5 (by simp) (by simp)
    (Runs.ins (i := .core (.pcopy 717 708)) trivial (Q := fun u => u = ains (.core (.pcopy 717 708)) z5) rfl)
    (fun z6 hz6 => ?_)
  have e6i : z6.intMem = z5.intMem := by rw [hz6]; simp [ains]
  have e6p : ∀ q, q ≠ 717 → z6.core.ptrs q = z5.core.ptrs q := fun q hq => by
    rw [hz6]; simp [ains, Function.update_apply, hq]
  have e6717 : z6.core.ptrs 717 = NLb := by rw [hz6]; simp [ains]; rw [P5 708 m708, h708]
  have e6m : z6.core.mem = z5.core.mem ∧ z6.core.regs = z5.core.regs ∧ z6.output = z5.output ∧
      z6.durations = z5.durations := by rw [hz6]; simp [ains]
  have P6 : ∀ q ∈ INQ0, z6.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [e6p q (INQ0_B q hq).1]; exact P5 q hq
  
  refine Runs.sq_append [GCP 716] _ z6 (by simp) (by simp)
    ((GCP_run z6 716 L.length NLb (fr + FS + (3 + m) + Ft.length) (by rw [e6p 716 (by decide), n5])
      (by simp [GCPp]) e6717 (by rw [e6p 718 (by decide), z5718]) (Or.inr (by push_cast at hNL; omega))).mono
      (fun _ h => h) (by omega)) (fun z7 hz7 => ?_)
  obtain ⟨z7m, z7r, z7o, z7d, z7p, -, -, z7i⟩ := hz7
  have P7 : ∀ q ∈ INQ0, z7.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [z7p q (INQ0_G q hq)]; exact P6 q hq
  have f7 : z7.core.ptrs 720 = f := by rw [z7p 720 g720, e6p 720 (by decide), f5]
  have a7 : z7.core.ptrs 736 = fr + FS := by rw [z7p 736 g736, e6p 736 (by decide), a5]
  have b7 : z7.core.ptrs 737 = Ft.length := by rw [z7p 737 g737, e6p 737 (by decide), b5]
  
  refine Runs.sq_append IB4 _ z7 (by simp [IB4]) (by simp)
    (Runs.of_fin IB4_noLoop (Q := fun u => u = (sq IB4).fin z7) rfl (IB4_steps z7)) (fun z8 hz8 => ?_)
  obtain ⟨e8i, e8m, e8r, e8o, e8d, e8p, e8717, e8718⟩ := IB4_fin z7
  rw [← hz8] at e8i e8m e8r e8o e8d e8p e8717 e8718
  rw [P7 744 m744, h744] at e8717
  rw [a7, P7 713 m713, h713] at e8718
  have P8 : ∀ q ∈ INQ0, z8.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [e8p q (INQ0_B q hq).1 (INQ0_B q hq).2.1]; exact P7 q hq
  
  refine Runs.sq_append [GCP 745] _ z8 (by simp) (by simp)
    (GCP_run z8 745 σ.E.length (fr + (3 + m + B)) (fr + FS + (3 + m + B)) (by rw [P8 745 m745, h745])
      (by simp [GCPp]) e8717 e8718 (Or.inr (by omega))) (fun z9 hz9 => ?_)
  obtain ⟨z9m, z9r, z9o, z9d, z9p, -, -, z9i⟩ := hz9
  have P9 : ∀ q ∈ INQ0, z9.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [z9p q (INQ0_G q hq)]; exact P8 q hq
  have f9 : z9.core.ptrs 720 = f := by
    rw [z9p 720 g720, e8p 720 (by decide) (by decide), f7]
  have b9 : z9.core.ptrs 737 = Ft.length := by
    rw [z9p 737 g737, e8p 737 (by decide) (by decide), b7]
  
  refine Runs.sq_append IB5 _ z9 (by simp [IB5]) (by simp)
    (Runs.of_fin IB5_noLoop (Q := fun u => u = (sq IB5).fin z9) rfl (IB5_steps z9)) (fun z10 hz10 => ?_)
  obtain ⟨e10i, e10m, e10r, e10o, e10d, e10p, e10717, e10718⟩ := IB5_fin z9
  rw [← hz10] at e10i e10m e10r e10o e10d e10p e10717 e10718
  rw [P9 742 m742, h742] at e10717 e10718
  have P10 : ∀ q ∈ INQ0, z10.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [e10p q (INQ0_B q hq).1 (INQ0_B q hq).2.1]; exact P9 q hq
  
  refine Runs.sq_append [GCP 737] _ z10 (by simp) (by simp [IB6])
    (GCP_run z10 737 Ft.length (fr + (3 + m) + 1) (fr + (3 + m))
      (by rw [e10p 737 (by decide) (by decide), b9]) (by simp [GCPp]) e10717 e10718 (Or.inl (by omega)))
    (fun z11 hz11 => ?_)
  obtain ⟨z11m, z11r, z11o, z11d, z11p, -, -, z11i⟩ := hz11
  have P11 : ∀ q ∈ INQ0, z11.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [z11p q (INQ0_G q hq)]; exact P10 q hq
  have f11 : z11.core.ptrs 720 = f := by
    rw [z11p 720 g720, e10p 720 (by decide) (by decide), f9]
  have b11 : z11.core.ptrs 737 = Ft.length := by
    rw [z11p 737 g737, e10p 737 (by decide) (by decide), b9]
  
  refine Runs.of_fin IB6_noLoop ?_ (IB6_steps z11)
  obtain ⟨e12i, e12m, e12r, e12o, e12d, e12p, e12709, e12710⟩ := IB6_fin z11
  rw [P11 744 m744, P11 745 m745, P11 710 m710, f11, b11, h744, h745, h710] at e12i
  rw [P11 709 m709] at e12709
  rw [P11 710 m710, P11 704 m704, h710, h704] at e12710
  generalize (sq IB6).fin z11 = u at e12i e12m e12r e12o e12d e12p e12709 e12710 ⊢
  clear_value y1 L FS
  clear hlist hz2 hz4 hz6 hz8 hz10 hy1 hL hFS P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 hN
  rw [e6i] at z7i
  rw [e8i] at z9i
  rw [e10i] at z11i
  obtain ⟨Mp, Mx, Mi⟩ := INC_mem k d m B fr FS NLb f σ Ft L hF hFSe hNL hlenL hlF cC cF cE cF2 cE2
    y.intMem z1.intMem z2.intMem z3.intMem z4.intMem z5.intMem z7.intMem z9.intMem z11.intMem u.intMem
    hfr z1i hgetL e2i z3i e4i z5i z7i z9i z11i e12i
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, Mp, Mx, Mi⟩
  · rw [e12m, z11m, e10m, z9m, e8m, z7m, e6m.1, z5m, e4m, z3m, e2m, z1m, y1m.1]
  · rw [e12r, z11r, e10r, z9r, e8r, z7r, e6m.2.1, z5r, e4r, z3r, e2r, z1r, y1m.2.1]
  · rw [e12o, z11o, e10o, z9o, e8o, z7o, e6m.2.2.1, z5o, e4o, z3o, e2o, z1o, y1m.2.2.1]
  · rw [e12d, z11d, e10d, z9d, e8d, z7d, e6m.2.2.2, z5d, e4d, z3d, e2d, z1d, y1m.2.2.2]
  · obtain ⟨hqN, q709, q710, q720, q736, q737, q738, q717, q718⟩ := nI q hq
    have hG := nG q hq
    rw [e12p q q709 q710 q718 q737 q738, z11p q hG, e10p q q717 q718, z9p q hG, e8p q q717 q718, z7p q hG,
      e6p q q717, z5p q hG, e4p q q717 q718 q737, z3p q hG, e2p q q717 q718 q736 q737 q738, z1p q hqN, y1p q q720]
  · exact e12709
  · rw [e12710]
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
theorem _root_.solution :
    ∀ (y : MState) (k d m B : ℕ) (fr rA SC SB NLb : ℤ) (σ : St ℤ) (f : ℤ) (Ft : List ℤ)
    (hF : σ.F = f :: Ft)
    (h710 : y.core.ptrs 710 = fr) (h704 : y.core.ptrs 704 = ((3 + m + 2 * B : ℕ) : ℤ))
    (h712 : y.core.ptrs 712 = 3 + m) (h713 : y.core.ptrs 713 = 3 + m + B)
    (h740 : y.core.ptrs 740 = fr + 3) (h741 : y.core.ptrs 741 = σ.C.length)
    (h742 : y.core.ptrs 742 = fr + (3 + m)) (h743 : y.core.ptrs 743 = σ.F.length)
    (h744 : y.core.ptrs 744 = fr + (3 + m + B)) (h745 : y.core.ptrs 745 = σ.E.length)
    (h700 : y.core.ptrs 700 = rA) (h701 : y.core.ptrs 701 = SC) (h702 : y.core.ptrs 702 = SB)
    (h708 : y.core.ptrs 708 = NLb) (h10 : y.core.ptrs 10 = 0)
    (hfr : FrameAt y.intMem fr (3 + m) (3 + m + B) σ)
    (hcapI : CapOK m B (incS σ f (newLm y.intMem rA SC SB σ.C σ.F σ.E f)))
    (hcapE : CapOK m B (excS σ f))
    (hsz : 0 ≤ y.intMem (recOf rA f) ∧ y.intMem (recOf rA f) ≤ k)
    (hcnt : ∀ x ∈ sitesL y.intMem (recOf rA f), 0 ≤ y.intMem (SC + x) ∧ y.intMem (SC + x) ≤ d)
    (hNL : NLb + k * d ≤ fr)
    (hro : ∀ r : ℤ, 0 ≤ r → r ≤ k → recOf rA f + r < NLb)
    (hio : ∀ x ∈ sitesL y.intMem (recOf rA f), SC + x < NLb ∧ SB + x < NLb ∧
      ∀ j : ℤ, 0 ≤ j → j < y.intMem (SC + x) → y.intMem (SB + x) + j < NLb),
    Runs INCEXC y (fun u => u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
      u.durations = y.durations ∧ (∀ q, q ∉ INCp → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 709 = y.core.ptrs 709 + 2 ∧ u.core.ptrs 710 = fr + 2 * ((3 + m + 2 * B : ℕ) : ℤ) ∧
      (∀ a, (a < fr ∨ fr + 2 * ((3 + m + 2 * B : ℕ) : ℤ) ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) →
        u.intMem a = y.intMem a) ∧
      FrameAt u.intMem fr (3 + m) (3 + m + B) (excS σ f) ∧
      FrameAt u.intMem (fr + ((3 + m + 2 * B : ℕ) : ℤ)) (3 + m) (3 + m + B)
        (incS σ f (newLm y.intMem rA SC SB σ.C σ.F σ.E f)))
      (INCcost k d σ.C.length σ.F.length σ.E.length) :=
  @LindbladStructLearn.Mach.B.INCEXC_run
end LindbladStructLearn.Mach.B
