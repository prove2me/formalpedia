-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.PASS4_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:16:39.149951+00:00
-- url     : https://prove2.me/submissions/7cc7c548-a903-482c-a8b8-b6c39b99d1cb

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_79.hex_c8.Thm_LindbladStructLearn_Mach_M11_IDXT_run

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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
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
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_nil' : sq [] = skp := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_one' (a : Stmt2) : sq [a] = a := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_cc' (a b : Stmt2) (l : List Stmt2) : sq (a :: b :: l) = .seq a (sq (b :: l)) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.trans {p : ℤ} {s0 s1 s2 : MState} (h1 : Bs k n p s0 s1) (h2 : Bs k n p s1 s2) : Bs k n p s0 s2 :=
  ⟨fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), fun q hq => (h2.regs q hq).trans (h1.regs q hq),
    fun w hw => (h2.int w hw).trans (h1.int w hw), fun w hw => (h2.mem w hw).trans (h1.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.tick {p : ℤ} {s0 s : MState} (h : Bs k n p s0 s) : Bs k n p s0 (Mach.tick s) :=
  ⟨fun q hq => h.ptrs q hq, fun q hq => h.regs q hq, fun w hw => h.int w hw, fun w hw => h.mem w hw⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.trans {y1 y2 y3 : MState} (h1 : FrM k y1 y2) (h2 : FrM k y2 y3) : FrM k y1 y3 :=
  ⟨fun q hq => (h2.1 q hq).trans (h1.1 q hq), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.trans {p : ℤ} {Z : ℂ} {y1 y2 y3 : MState} {L1 L2 : List (ℕ × ℂ)} (h1 : WAcc k n p Z y1 y2 L1)
    (h2 : WAcc k n p Z y2 y3 L2) : WAcc k n p Z y1 y3 (L1 ++ L2) :=
  ⟨fun j hj => by rw [h2.1 j hj, h1.1 j hj, List.map_append, List.sum_append, add_assoc],
    fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.congr {p : ℤ} {Z : ℂ} {y1 y2 y1' y2' : MState} {L : List (ℕ × ℂ)} (h : WAcc k n p Z y1 y2 L)
    (e1 : y1'.core.mem = y1.core.mem) (e2 : y2'.core.mem = y2.core.mem) : WAcc k n p Z y1' y2' L :=
  ⟨fun j hj => by have := h.1 j hj; simp only [rdC, e1, e2] at this ⊢; exact this,
    fun a ha => by rw [e1, e2]; exact h.2 a ha⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma recA_gap (k : ℕ) (p : ℤ) {j j' : ℕ} (h : j < j') : recA k p j + (3 * k + 3) ≤ recA k p j' := by
  unfold recA
  have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (j' : ℤ) * (3 * k + 3) := by
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  nlinarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma recA_geE (k : ℕ) (p : ℤ) (j : ℕ) : p + 1 ≤ recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UCtx.congr {k n : ℕ} {p : ℤ} {t : ℝ} {s s' : MState} (h : UCtx k n p t s)
    (hp : ∀ q, (q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447) → s'.core.ptrs q = s.core.ptrs q)
    (hr1 : s'.core.regs 532 = s.core.regs 532) (hr2 : s'.core.regs 550 = s.core.regs 550)
    (hi : s'.intMem = s.intMem) : UCtx k n p t s' :=
  { p0 := (hp 0 (by norm_num)).trans h.p0, p10 := (hp 10 (by norm_num)).trans h.p10,
    p11 := (hp 11 (by norm_num)).trans h.p11, p12 := (hp 12 (by norm_num)).trans h.p12,
    p14 := (hp 14 (by norm_num)).trans h.p14, p18 := (hp 18 (by norm_num)).trans h.p18,
    p43 := (hp 43 (by norm_num)).trans h.p43, p45 := (hp 45 (by norm_num)).trans h.p45,
    p46 := (hp 46 (by norm_num)).trans h.p46, p47 := (hp 47 (by norm_num)).trans h.p47,
    p401 := (hp 401 (by norm_num)).trans h.p401, p402 := (hp 402 (by norm_num)).trans h.p402,
    p404 := (hp 404 (by norm_num)).trans h.p404, p405 := (hp 405 (by norm_num)).trans h.p405,
    p447 := (hp 447 (by norm_num)).trans h.p447, r532 := hr1.trans h.r532, r550 := hr2.trans h.r550,
    tab := hi ▸ h.tab, recs := hi ▸ h.recs, tabs := hi ▸ h.tabs, hp := h.hp }
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma recA_ltK (k n : ℕ) (p : ℤ) {j : ℕ} (h : j < Kc k n) : recA k p j + (3 * k + 3) ≤ recA k p (Kc k n) :=
  recA_gap k p h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma P4BODY_eq : P4BODY = .seq IDXT R4 := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma R4_noloop : R4.NoLoop := by simp [R4, P4COMP, P4STORE, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma R4_ms : R4.msteps ≤ 40 := by simp [R4, P4COMP, P4STORE, B.sq, Stmt2.msteps]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma R4_eq (y : MState) : R4.fin y = ST4.fin (ITE4.fin y) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma ITE4_fin (y : MState) :
    let v := ITE4.fin y
    let bk := y.core.ptrs 410 - y.core.ptrs 401
    let w := y.core.ptrs 410 - y.core.ptrs 402 + 4
    let X := x4 (¬ y.core.ptrs 430 ≤ y.core.ptrs 10) (y.core.mem bk - y.core.mem w)
      (y.core.mem (bk + 1) - y.core.mem (w + 1)) (y.core.mem (-3))
    v.intMem = y.intMem ∧ v.output = y.output ∧ v.durations = y.durations ∧ v.core.mem = y.core.mem ∧
    (∀ q < 600, v.core.ptrs q = y.core.ptrs q) ∧ (∀ q < 600, v.core.regs q = y.core.regs q) ∧
    v.core.regs 607 = X.1 ∧ v.core.regs 608 = X.2 := by
  intro v bk w X
  by_cases h1 : y.core.ptrs 430 ≤ y.core.ptrs 10
  · have hX : X = (0, 0) := by simp [X, x4, h1]
    have hv : v = (B.sq [rcn 607 0, rcn 608 0]).fin (tick y) := if_pos h1
    rw [hv, hX]
    simp only [B.sq, Stmt2.fin, rcn, ains_const, tick_ptrs, tick_regs, tick_mem, tick_intMem, tick_output,
      tick_durations]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | exact trivial | (intro _ _; exact trivial) | (intro q hq; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega | (subst_vars; rfl)) | simp [Function.update_apply, bk, w]
  · have hv : v = tick (P4COMP.fin (tick y)) := if_neg h1
    rw [hv]
    simp only [P4COMP, B.sq, Stmt2.fin, pad, rld, pin, psb, rcn, ps, rsu, rmu, B.rad, skp, pcp,
      ains_padd, ains_load, ains_pinc, ains_psub, ains_const, ains_pset, ains_sub, ains_mul,
      ains_add, ains_pcopy, tick_ptrs, tick_regs, tick_mem, tick_intMem, tick_output, tick_durations]
    simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, if_true, if_false, ite_true, ite_false]
    split_ifs with h2
    · have hX : X = (0, 0) := by simp only [X, x4, bk, w, if_pos h1, if_pos h2]
      simp only [hX, ains_const, tick_ptrs, tick_regs, tick_mem, tick_intMem, tick_output, tick_durations]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first | exact trivial | (intro _ _; exact trivial) | (intro q hq; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega | (subst_vars; rfl)) | simp [Function.update_apply, bk, w]
    · have hX : X = (y.core.mem bk - y.core.mem w, y.core.mem (bk + 1) - y.core.mem (w + 1)) := by
        simp only [X, x4, bk, w, if_pos h1, if_neg h2]
      simp only [hX, ains_pcopy, tick_ptrs, tick_regs, tick_mem, tick_intMem, tick_output, tick_durations]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first | exact trivial | (intro _ _; exact trivial) | (intro q hq; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega | (subst_vars; rfl)) | simp [Function.update_apply, bk, w]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma ST4_fin (v : MState) :
    let u := ST4.fin v
    let b := v.core.ptrs 410
    let bk := v.core.ptrs 410 - v.core.ptrs 401
    u.intMem = v.intMem ∧ u.output = v.output ∧ u.durations = v.durations ∧
    (∀ q, q ≠ 410 → q ≠ 411 → q < 600 → u.core.ptrs q = v.core.ptrs q) ∧
    u.core.ptrs 410 = b + v.core.ptrs 18 ∧ u.core.ptrs 411 = v.core.ptrs 411 + 1 ∧
    u.core.regs = v.core.regs ∧
    u.core.mem = Function.update (Function.update (Function.update (Function.update v.core.mem
      bk (v.core.regs 607)) (bk + 1) (v.core.regs 608)) (b + v.core.ptrs 18 - 1 - 1) (v.core.regs 607))
      (b + v.core.ptrs 18 - 1 - 1 + 1) (v.core.regs 608) := by
  intro u b bk
  simp only [u, ST4, P4STORE, B.sq, Stmt2.fin, pad, pde, pin, rst, psb, ains_padd, ains_pdec,
    ains_pinc, ains_psub, ains_store]
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, if_true, if_false, ite_true, ite_false]
  refine ⟨trivial, trivial, trivial, fun q q1 q2 q3 => ?_, rfl, trivial, trivial, rfl⟩
  have : q ≠ 611 ∧ q ≠ 600 := by omega
  simp only [q1, q2, this, if_false]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma x4_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a c ρ : ℝ) : x4 P a c ρ = x4 Q a c ρ := by
  unfold x4; split_ifs <;> first | rfl | (exfalso; tauto)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
theorem PASS4_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s) :
    Runs PASS4 s (fun u => UCtx k n p t u ∧ u.intMem = s.intMem ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q < 400, u.core.regs q = s.core.regs q) ∧
      (∀ j < Kc k n, u.core.mem (bkC k n p j) = (Xv k n p s j).1 ∧ u.core.mem (bkC k n p j + 1) = (Xv k n p s j).2 ∧
        u.core.mem (recA k p j + 3 * k + 1) = (Xv k n p s j).1 ∧
        u.core.mem (recA k p j + 3 * k + 2) = (Xv k n p s j).2) ∧
      (∀ w, (∀ j < Kc k n, w ≠ bkC k n p j ∧ w ≠ bkC k n p j + 1 ∧ w ≠ recA k p j + 3 * k + 1 ∧
        w ≠ recA k p j + 3 * k + 2) → u.core.mem w = s.core.mem w)) (Kc k n * (8 * k + 54) + 4) := by
  have hp := hU.hp
  let Inv : ℕ → MState → Prop := fun jr s' =>
    UCtx k n p t s' ∧ s'.intMem = s.intMem ∧ s'.output = s.output ∧ s'.durations = s.durations ∧
    (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) ∧
    s'.core.ptrs 410 = recA k p jr ∧ s'.core.ptrs 411 = jr ∧
    (∀ j < jr, s'.core.mem (bkC k n p j) = (Xv k n p s j).1 ∧ s'.core.mem (bkC k n p j + 1) = (Xv k n p s j).2 ∧
        s'.core.mem (recA k p j + 3 * k + 1) = (Xv k n p s j).1 ∧
        s'.core.mem (recA k p j + 3 * k + 2) = (Xv k n p s j).2) ∧
    (∀ w, (∀ j < jr, w ≠ bkC k n p j ∧ w ≠ bkC k n p j + 1 ∧ w ≠ recA k p j + 3 * k + 1 ∧
        w ≠ recA k p j + 3 * k + 2) → s'.core.mem w = s.core.mem w)
  simp only [PASS4, B.sq, pcp, pin, ps]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 14) (y := 411) Inv (Kc k n) (8 * k + 52)
    (fun jr s' hs => ⟨hs.1.p14, hs.2.2.2.2.2.2.2.1⟩) (fun jr hjr s' hs => ?_) _ ?_).mono (fun u hu => ?_)
    (by rw [show 8 * k + 52 + 2 = 8 * k + 54 by ring]; omega)
  ·
    obtain ⟨sU, si, so, sd, sp, sr, s410, s411, sdone, sfr⟩ := hs
    rw [P4BODY_eq]
    obtain ⟨s1, m1, he1, hm1, i430, -, i_int, i_mem, i_regs, i_ptrs⟩ :=
      IDXT_run k n hn (tick s') p jr hjr sU.recs (by rw [tick_ptrs, s410]) (by rw [tick_ptrs, sU.p46])
        (by rw [tick_ptrs, sU.p10])
    refine Runs.seq_le ⟨s1, m1, he1, hm1, rfl⟩ (fun s1' hs1 => ?_) (le_refl (8 * k + 12 + 40) |>.trans (by omega))
    subst hs1
    refine Runs.of_fin R4_noloop ?_ ((Stmt2.steps_le_msteps _ _).trans R4_ms)
    rw [R4_eq]
    have hps1 : ∀ q, q ≠ 430 → q ≠ 431 → q ≠ 465 → q ≠ 466 → q ≠ 467 → s1.core.ptrs q = s'.core.ptrs q :=
      fun q a b c d e => by rw [i_ptrs q a b c d e, tick_ptrs]
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := ITE4_fin s1
    set v := ITE4.fin s1 with hv
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := ST4_fin v
    set u := ST4.fin v with hu
    have hA := recA_ltK k n p hjr
    have hA0 := recA_geE k p jr
    have q410 : s1.core.ptrs 410 = recA k p jr := by rw [hps1 410 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), s410]
    have q401 : s1.core.ptrs 401 = Dn k n p := by rw [hps1 401 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), sU.p401]
    have q402 : s1.core.ptrs 402 = 2 * Dn k n p := by rw [hps1 402 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), sU.p402]
    have q10 : s1.core.ptrs 10 = 0 := by rw [hps1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), sU.p10]
    have q18 : s1.core.ptrs 18 = 3 * k + 3 := by rw [hps1 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), sU.p18]
    have q411 : s1.core.ptrs 411 = jr := by rw [hps1 411 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), s411]
    have hidx : (¬ s1.core.ptrs 430 ≤ s1.core.ptrs 10) ↔ isIdxD k (Dseq k n jr) := by
      rw [i430, q10]; split_ifs with h <;> simp [h]
    have rd : ∀ z, (∀ j < jr, z ≠ bkC k n p j ∧ z ≠ bkC k n p j + 1 ∧ z ≠ recA k p j + 3 * k + 1 ∧
        z ≠ recA k p j + 3 * k + 2) → s1.core.mem z = s.core.mem z := fun z hz => by
      rw [i_mem, tick_mem]; exact sfr z hz
    have hb0 : s1.core.mem (bkC k n p jr) = s.core.mem (bkC k n p jr) := rd _ fun j hj => by
      have := recA_gap k p hj; have := recA_geE k p j; unfold bkC Dn; omega
    have hb1 : s1.core.mem (bkC k n p jr + 1) = s.core.mem (bkC k n p jr + 1) := rd _ fun j hj => by
      have := recA_gap k p hj; have := recA_geE k p j; unfold bkC Dn; omega
    have hw0 : s1.core.mem (scC k n p jr + 4) = s.core.mem (scC k n p jr + 4) := rd _ fun j hj => by
      have := recA_gap k p hj; have := recA_geE k p j; unfold bkC scC Dn; omega
    have hw1 : s1.core.mem (scC k n p jr + 4 + 1) = s.core.mem (scC k n p jr + 4 + 1) := rd _ fun j hj => by
      have := recA_gap k p hj; have := recA_geE k p j; unfold bkC scC Dn; omega
    have hr3 : s1.core.mem (-3) = s.core.mem (-3) := rd _ fun j hj => by
      have := recA_gap k p hj; have := recA_geE k p j; unfold bkC Dn; omega
    have hX : x4 (¬ s1.core.ptrs 430 ≤ s1.core.ptrs 10)
        (s1.core.mem (s1.core.ptrs 410 - s1.core.ptrs 401) - s1.core.mem (s1.core.ptrs 410 - s1.core.ptrs 402 + 4))
        (s1.core.mem (s1.core.ptrs 410 - s1.core.ptrs 401 + 1) -
          s1.core.mem (s1.core.ptrs 410 - s1.core.ptrs 402 + 4 + 1)) (s1.core.mem (-3)) = Xv k n p s jr := by
      classical
      unfold Xv
      rw [x4_iff hidx, q410, q401, q402]
      rw [show recA k p jr - Dn k n p = bkC k n p jr from rfl,
        show recA k p jr - 2 * Dn k n p = scC k n p jr from rfl, hb0, hb1, hw0, hw1, hr3]
    rw [hX] at v7 v8
    have w410 : v.core.ptrs 410 = recA k p jr := by rw [v5 410 (by norm_num), q410]
    have w401 : v.core.ptrs 401 = Dn k n p := by rw [v5 401 (by norm_num), q401]
    have w18 : v.core.ptrs 18 = 3 * k + 3 := by rw [v5 18 (by norm_num), q18]
    rw [w410, w401, w18, v4, v7, v8, show recA k p jr - Dn k n p = bkC k n p jr from rfl,
      show recA k p jr + (3 * (k : ℤ) + 3) - 1 - 1 = recA k p jr + 3 * k + 1 by ring,
      show recA k p jr + 3 * (k : ℤ) + 1 + 1 = recA k p jr + 3 * k + 2 by ring] at u8
    have d01 : bkC k n p jr ≠ bkC k n p jr + 1 := by omega
    have d02 : bkC k n p jr ≠ recA k p jr + 3 * k + 1 := by unfold bkC Dn; omega
    have d03 : bkC k n p jr ≠ recA k p jr + 3 * k + 2 := by unfold bkC Dn; omega
    have d12 : bkC k n p jr + 1 ≠ recA k p jr + 3 * k + 1 := by unfold bkC Dn; omega
    have d13 : bkC k n p jr + 1 ≠ recA k p jr + 3 * k + 2 := by unfold bkC Dn; omega
    have d23 : recA k p jr + 3 * k + 1 ≠ recA k p jr + 3 * k + 2 := by omega
    have hupd : ∀ z, z ≠ bkC k n p jr → z ≠ bkC k n p jr + 1 → z ≠ recA k p jr + 3 * k + 1 →
        z ≠ recA k p jr + 3 * k + 2 → u.core.mem z = s1.core.mem z := by
      intro z h1 h2 h3 h4
      rw [u8, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
        Function.update_of_ne h1]
    have hptr : ∀ q, q ≠ 410 → q ≠ 411 → q ≠ 430 → q ≠ 431 → q ≠ 465 → q ≠ 466 → q ≠ 467 → q < 600 →
        u.core.ptrs q = s'.core.ptrs q := fun q a b c d e f g h => by
      rw [u4 q a b h, v5 q h, hps1 q c d e f g]
    have hreg : ∀ q < 600, u.core.regs q = s'.core.regs q := fun q hq => by
      rw [u7, v6 q hq, i_regs, tick_regs]
    refine ⟨sU.congr (fun q hq => by
        rw [tick_ptrs, hptr q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)])
        (by rw [tick_regs, hreg _ (by norm_num)]) (by rw [tick_regs, hreg _ (by norm_num)])
        (by rw [tick_intMem, u1, v1, i_int, tick_intMem]),
      by rw [tick_intMem, u1, v1, i_int, tick_intMem, si], by rw [tick_output, u2, v2, Exec2.output he1, tick_output, so],
      by rw [tick_durations, u3, v3, Exec2.durations he1, tick_durations, sd],
      fun q hq => by
        rw [tick_ptrs, hptr q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          sp q hq],
      fun q hq => by rw [tick_regs, hreg q (by omega), sr q hq], ?_, ?_, fun j hj => ?_, fun z hz => ?_⟩
    · rw [tick_ptrs, u5, w410, w18]; unfold recA; push_cast; ring
    · rw [tick_ptrs, u6, v5 411 (by norm_num), q411]; push_cast; ring
    · rw [tick_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hg : recA k p j + (3 * k + 3) ≤ recA k p jr := recA_gap k p hj
        have hgj := recA_geE k p j
        obtain ⟨a1, a2, a3, a4⟩ := sdone j hj
        have e : ∀ z, s'.core.mem z = s1.core.mem z := fun z => by rw [i_mem, tick_mem]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hupd _ (by unfold bkC; omega) (by unfold bkC; omega) (by unfold bkC Dn; omega)
            (by unfold bkC Dn; omega), ← e, a1]
        · rw [hupd _ (by unfold bkC; omega) (by unfold bkC; omega) (by unfold bkC Dn; omega)
            (by unfold bkC Dn; omega), ← e, a2]
        · rw [hupd _ (by unfold bkC Dn; omega) (by unfold bkC Dn; omega) (by omega) (by omega), ← e, a3]
        · rw [hupd _ (by unfold bkC Dn; omega) (by unfold bkC Dn; omega) (by omega) (by omega), ← e, a4]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [u8, Function.update_of_ne d03, Function.update_of_ne d02, Function.update_of_ne d01,
            Function.update_self]
        · rw [u8, Function.update_of_ne d13, Function.update_of_ne d12, Function.update_self]
        · rw [u8, Function.update_of_ne d23, Function.update_self]
        · rw [u8, Function.update_self]
    · rw [tick_mem]
      obtain ⟨z1, z2, z3, z4⟩ := hz jr (Nat.lt_succ_self _)
      rw [hupd z z1 z2 z3 z4]
      exact rd z fun j hj => hz j (Nat.lt_succ_of_lt hj)
  ·
    refine ⟨hU.congr (fun q hq => ?_) rfl rfl rfl, rfl, rfl, rfl, fun q hq => ?_, fun q hq => rfl, ?_, ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun w _ => rfl⟩
    · simp only [ains_pset, ains_pinc, ains_pcopy, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp only [ains_pset, ains_pinc, ains_pcopy, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp [ains_pset, ains_pinc, ains_pcopy, Function.update_apply, hU.p12, recA]
    · simp [ains_pset, ains_pinc, ains_pcopy, Function.update_apply]
  · obtain ⟨sT, ⟨a1, a2, a3, a4, a5, a6, -, -, a9, a10⟩, rfl⟩ := hu
    exact ⟨a1.congr (fun _ _ => rfl) rfl rfl rfl, a2, a3, a4, a5, a6, a9, a10⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.add {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem _root_.solution :
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s),
    Runs PASS4 s (fun u => UCtx k n p t u ∧ u.intMem = s.intMem ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q < 400, u.core.regs q = s.core.regs q) ∧
      (∀ j < Kc k n, u.core.mem (bkC k n p j) = (Xv k n p s j).1 ∧ u.core.mem (bkC k n p j + 1) = (Xv k n p s j).2 ∧
        u.core.mem (recA k p j + 3 * k + 1) = (Xv k n p s j).1 ∧
        u.core.mem (recA k p j + 3 * k + 2) = (Xv k n p s j).2) ∧
      (∀ w, (∀ j < Kc k n, w ≠ bkC k n p j ∧ w ≠ bkC k n p j + 1 ∧ w ≠ recA k p j + 3 * k + 1 ∧
        w ≠ recA k p j + 3 * k + 2) → u.core.mem w = s.core.mem w)) (Kc k n * (8 * k + 54) + 4) :=
  @LindbladStructLearn.Mach.M11.PASS4_run
end LindbladStructLearn.Mach.M11
