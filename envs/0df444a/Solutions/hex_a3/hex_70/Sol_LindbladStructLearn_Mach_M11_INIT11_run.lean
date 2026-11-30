-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.INIT11_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:40:35.425414+00:00
-- url     : https://prove2.me/submissions/745ec459-c434-481f-8eae-90c3140aab09

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11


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
variable {P : Program}
lemma Placed.left {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) : Placed P base l1 := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.right {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) :
    Placed P (base + l1.length) l2 := by
  intro i hi
  rw [add_assoc, h (l1.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp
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
lemma Runs.seq_pred {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R (c - c1)) (hc : c1 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_succ (k : ℕ) (p : ℤ) (j : ℕ) : recA k p (j + 1) = recA k p j + (3 * k + 3) := by
  unfold recA; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
end LindbladStructLearn.Mach.B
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m3 (k : ℕ) : (t3 k).length = (PRE18b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m4 (k : ℕ) : (t4 k).length = 1 := rfl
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
lemma recA_eq (p : ℤ) (j : ℕ) : recA k p j = p + 1 + j * (3 * k + 3) := rfl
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
lemma Runs.sq_app {Q R : MState → Prop} {c1 c2 : ℕ} :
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
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma recA_succ (p : ℤ) (b : ℕ) : recA k p (b + 1) = recA k p b + (3 * k + 3) := by
  rw [recA_eq, recA_eq]; push_cast; ring
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m3 (k : ℕ) : (t3 k).length = (PRE11b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma sq_app_aux (l2 : List Stmt2) (h2 : l2 ≠ []) (R : MState → Prop) : ∀ (l1 : List Stmt2), l1 ≠ [] →
    ∀ (s : MState) (Q : MState → Prop) (c1 c : ℕ), Runs (B.sq l1) s Q c1 →
      (∀ s', Q s' → Runs (B.sq l2) s' R (c - c1)) → c1 ≤ c → Runs (B.sq (l1 ++ l2)) s R c := by
  obtain ⟨b2, l2', rfl⟩ : ∃ b l', l2 = b :: l' := by
    cases l2 with
    | nil => exact absurd rfl h2
    | cons b l' => exact ⟨b, l', rfl⟩
  intro l1
  induction l1 with
  | nil => intro h1; exact absurd rfl h1
  | cons a l ih =>
    intro _ s Q c1 c ha hb hc
    cases l with
    | nil =>
      show Runs (.seq a (B.sq (b2 :: l2'))) s R c
      exact Runs.seq_pred ha hb hc
    | cons b l =>
      show Runs (.seq a (B.sq ((b :: l) ++ (b2 :: l2')))) s R c
      obtain ⟨s1, m, he, hm, hq⟩ := ha
      change Exec2 (.seq a (B.sq (b :: l))) s s1 m at he
      cases he with
      | seq e1 e2 =>
        rename_i smid m1 m2
        obtain ⟨s3, m3, e3, hm3, hq3⟩ := ih (List.cons_ne_nil _ _) smid Q m2 (c - m1)
          ⟨s1, m2, e2, le_rfl, hq⟩ (fun s' hs' => (hb s' hs').mono (fun _ h => h) (by omega)) (by omega)
        exact ⟨s3, m1 + m3, Exec2.seq e1 e3, by omega, hq3⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma Runs.sq_app {l1 l2 : List Stmt2} (h1 : l1 ≠ []) (h2 : l2 ≠ []) {s : MState} {Q R : MState → Prop}
    {c1 c : ℕ} (ha : Runs (B.sq l1) s Q c1) (hb : ∀ s', Q s' → Runs (B.sq l2) s' R (c - c1)) (hc : c1 ≤ c) :
    Runs (B.sq (l1 ++ l2)) s R c := sq_app_aux l2 h2 R l1 h1 s Q c1 c ha hb hc
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma addLoop_run (y : MState) (K : ℕ) (h14 : y.core.ptrs 14 = K) (h402 : y.core.ptrs 402 = 0) :
    Runs (.loop 14 402 (B.sq [B.pad 401 401 18, B.pin 402])) y (fun u =>
      u.core.ptrs = Function.update (Function.update y.core.ptrs 401 (y.core.ptrs 401 + K * y.core.ptrs 18))
        402 K ∧ u.core.regs = y.core.regs ∧ u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧
      u.output = y.output ∧ u.durations = y.durations) (K * (2 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs = Function.update (Function.update y.core.ptrs 401 (y.core.ptrs 401 + j * y.core.ptrs 18))
        402 j ∧ t.core.regs = y.core.regs ∧ t.core.mem = y.core.mem ∧ t.intMem = y.intMem ∧
      t.output = y.output ∧ t.durations = y.durations
  refine (Runs.forLoop (x := 14) (y := 402) Inv K 2 (fun j t ht => ?_) (fun j hj t ht => ?_) y ?_).mono
    (fun u hu => ?_) le_rfl
  · rw [ht.1]; simp [Function.update_apply, h14]
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ht
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    simp only [B.sq, Stmt2.fin, B.pad, B.pin, ains_padd, ains_pinc, tick_eq]
    refine ⟨?_, i2, i3, i4, i5, i6⟩
    rw [i1]; funext q; simp only [Function.update_apply]
    split_ifs <;> first | omega | (push_cast; ring) | simp_all
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    funext q; simp only [Function.update_apply]; split_ifs <;> simp_all
  · obtain ⟨sT, hT, rfl⟩ := hu; exact hT
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma subLoop_run (y : MState) (K : ℕ) (h422 : y.core.ptrs 422 = K) (h421 : y.core.ptrs 421 = 0) :
    Runs (.loop 422 421 (B.sq [B.psb 420 420 404, B.pin 421])) y (fun u =>
      u.core.ptrs = Function.update (Function.update y.core.ptrs 420 (y.core.ptrs 420 - K * y.core.ptrs 404))
        421 K ∧ u.core.regs = y.core.regs ∧ u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧
      u.output = y.output ∧ u.durations = y.durations) (K * (2 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs = Function.update (Function.update y.core.ptrs 420 (y.core.ptrs 420 - j * y.core.ptrs 404))
        421 j ∧ t.core.regs = y.core.regs ∧ t.core.mem = y.core.mem ∧ t.intMem = y.intMem ∧
      t.output = y.output ∧ t.durations = y.durations
  refine (Runs.forLoop (x := 422) (y := 421) Inv K 2 (fun j t ht => ?_) (fun j hj t ht => ?_) y ?_).mono
    (fun u hu => ?_) le_rfl
  · rw [ht.1]; simp [Function.update_apply, h422]
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ht
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    simp only [B.sq, Stmt2.fin, B.psb, B.pin, ains_psub, ains_pinc, tick_eq]
    refine ⟨?_, i2, i3, i4, i5, i6⟩
    rw [i1]; funext q; simp only [Function.update_apply]
    split_ifs <;> first | omega | (push_cast; ring) | simp_all
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    funext q; simp only [Function.update_apply]; split_ifs <;> simp_all
  · obtain ⟨sT, hT, rfl⟩ := hu; exact hT
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma powLoop_run (y : MState) (T : ℕ) (h408 : y.core.ptrs 408 = T) (h409 : y.core.ptrs 409 = 0)
    (r612 : y.core.regs 612 = 1) :
    Runs (.loop 408 409 (B.sq [B.rad 612 612 612, B.pin 409])) y (fun u =>
      u.core.ptrs = Function.update y.core.ptrs 409 T ∧ u.core.regs = Function.update y.core.regs 612 (2 ^ T) ∧
      u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧
      u.output = y.output ∧ u.durations = y.durations) (T * (2 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs = Function.update y.core.ptrs 409 j ∧ t.core.regs = Function.update y.core.regs 612 (2 ^ j) ∧
      t.core.mem = y.core.mem ∧ t.intMem = y.intMem ∧ t.output = y.output ∧ t.durations = y.durations
  refine (Runs.forLoop (x := 408) (y := 409) Inv T 2 (fun j t ht => ?_) (fun j hj t ht => ?_) y ?_).mono
    (fun u hu => ?_) le_rfl
  · rw [ht.1]; simp [Function.update_apply, h408]
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ht
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    simp only [B.sq, Stmt2.fin, B.rad, B.pin, ains_add, ains_pinc, tick_eq]
    refine ⟨?_, ?_, i3, i4, i5, i6⟩
    · rw [i1]; funext q; simp only [Function.update_apply]
      split_ifs <;> first | omega | (push_cast; ring) | simp_all
    · rw [i2]; funext q; simp only [Function.update_apply]
      split_ifs <;> first | (simp only [pow_succ]; ring) | simp_all
  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
    · funext q; simp only [Function.update_apply]; split_ifs <;> simp_all
    · funext q; simp only [Function.update_apply]; split_ifs <;> simp_all
  · obtain ⟨sT, hT, rfl⟩ := hu; exact hT
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma inZ_succ {k : ℕ} {p D : ℤ} {j : ℕ} {w : ℤ} : inZ k p D (j + 1) w ↔ inZ k p D j w ∨
    (w = recA k p j - D ∨ w = recA k p j - D + 1 ∨ w = recA k p j + 3 * k + 1 ∨ w = recA k p j + 3 * k + 2) := by
  constructor
  · rintro ⟨jr, hjr, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjr with h' | rfl
    · exact Or.inl ⟨jr, h', h⟩
    · exact Or.inr h
  · rintro (⟨jr, hjr, h⟩ | h)
    · exact ⟨jr, by omega, h⟩
    · exact ⟨j, by omega, h⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma recA_succ (k : ℕ) (p : ℤ) (j : ℕ) : recA k p (j + 1) = recA k p j + (3 * k + 3) := by
  unfold recA; push_cast; ring
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma upd0 {f : ℤ → ℝ} {a w : ℤ} (h : w = a ∨ f w = 0) : Function.update f a 0 w = 0 := by
  rcases h with rfl | h
  · simp
  · by_cases hw : w = a
    · simp [hw]
    · simp [hw, h]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 1000000 in
lemma I0_run (k : ℕ) (p D : ℤ) (K : ℕ) (y : MState) (h410 : y.core.ptrs 410 = recA k p 0)
    (h411 : y.core.ptrs 411 = 0) (h14 : y.core.ptrs 14 = K) (h18 : y.core.ptrs 18 = 3 * k + 3)
    (h401 : y.core.ptrs 401 = D) (r550 : y.core.regs 550 = 0) :
    Runs (.loop 14 411 I0BODY) y (fun u =>
      (∀ q, q ≠ 410 → q ≠ 411 → q ≠ 600 → q ≠ 611 → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.regs = y.core.regs ∧ u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ w, inZ k p D K w → u.core.mem w = 0) ∧ (∀ w, ¬ inZ k p D K w → u.core.mem w = y.core.mem w))
      (K * (12 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j t =>
    (∀ q, q ≠ 410 → q ≠ 411 → q ≠ 600 → q ≠ 611 → t.core.ptrs q = y.core.ptrs q) ∧
      t.core.ptrs 410 = recA k p j ∧ t.core.ptrs 411 = j ∧
      t.core.regs = y.core.regs ∧ t.intMem = y.intMem ∧ t.output = y.output ∧ t.durations = y.durations ∧
      (∀ w, inZ k p D j w → t.core.mem w = 0) ∧ (∀ w, ¬ inZ k p D j w → t.core.mem w = y.core.mem w)
  refine (Runs.forLoop (x := 14) (y := 411) Inv K 12 (fun j t ht => ?_) (fun j hj t ht => ?_) y ?_).mono
    (fun u hu => ?_) le_rfl
  · exact ⟨by rw [ht.1 14 (by omega) (by omega) (by omega) (by omega), h14], ht.2.2.1⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := ht
    have q401 : t.core.ptrs 401 = D := by rw [i1 401 (by omega) (by omega) (by omega) (by omega), h401]
    have q18 : t.core.ptrs 18 = 3 * k + 3 := by rw [i1 18 (by omega) (by omega) (by omega) (by omega), h18]
    have q550 : t.core.regs 550 = 0 := by rw [i4, r550]
    refine Runs.of_fin (by simp [I0BODY, B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [I0BODY, B.sq, Stmt2.steps])
    simp only [I0BODY, B.sq, Stmt2.fin, B.psb, B.pin, B.pde, B.pad, B.rst, ains_psub, ains_pinc, ains_pdec,
      ains_padd, ains_store, tick_eq]
    refine ⟨fun q h1 h2 h3 h4 => ?_, ?_, ?_, i4, i5, i6, i7, fun w hw => ?_, fun w hw => ?_⟩
    · simp [Function.update_apply, h1, h2, h3, h4, i1 q h1 h2 h3 h4]
    · simp [Function.update_apply, i2, q18, recA_succ]
    · simp [Function.update_apply, i3]
    · simp only [Function.update_apply, i2, q401, q18, q550, if_neg (show (600 : ℕ) ≠ 410 by omega),
        if_neg (show (611 : ℕ) ≠ 410 by omega), if_neg (show (611 : ℕ) ≠ 600 by omega), ite_true,
        if_neg (show (410 : ℕ) ≠ 600 by omega), if_neg (show (410 : ℕ) ≠ 611 by omega),
        if_neg (show (600 : ℕ) ≠ 611 by omega), if_neg (show (18 : ℕ) ≠ 600 by omega)]
      rw [← Function.update_apply, ← Function.update_apply, ← Function.update_apply, ← Function.update_apply]
      rcases inZ_succ.1 hw with hw | h | h | h | h
      · exact upd0 (Or.inr (upd0 (Or.inr (upd0 (Or.inr (upd0 (Or.inr (i8 w hw))))))))
      · exact upd0 (Or.inr (upd0 (Or.inr (upd0 (Or.inr (upd0 (Or.inl h)))))))
      · exact upd0 (Or.inr (upd0 (Or.inr (upd0 (Or.inl h)))))
      · exact upd0 (Or.inr (upd0 (Or.inl (by rw [h]; ring))))
      · exact upd0 (Or.inl (by rw [h]; ring))
    · have hw' : ¬ inZ k p D j w := fun h => hw (inZ_succ.2 (Or.inl h))
      have hn : ¬ (w = recA k p j - D ∨ w = recA k p j - D + 1 ∨ w = recA k p j + 3 * k + 1 ∨
          w = recA k p j + 3 * k + 2) := fun h => hw (inZ_succ.2 (Or.inr h))
      push Not at hn
      obtain ⟨n1, n2, n3, n4⟩ := hn
      simp only [Function.update_apply, i2, q401, q18, q550, if_neg (show (600 : ℕ) ≠ 410 by omega),
        if_neg (show (611 : ℕ) ≠ 410 by omega), if_neg (show (611 : ℕ) ≠ 600 by omega), ite_true,
        if_neg (show (410 : ℕ) ≠ 600 by omega), if_neg (show (410 : ℕ) ≠ 611 by omega),
        if_neg (show (600 : ℕ) ≠ 611 by omega), if_neg (show (18 : ℕ) ≠ 600 by omega)]
      rw [if_neg (by intro h; apply n4; rw [h]; ring), if_neg (by intro h; apply n3; rw [h]; ring),
        if_neg n2, if_neg n1, i9 w hw']
  · refine ⟨fun _ _ _ _ _ => rfl, h410, by rw [h411]; rfl, rfl, rfl, rfl, rfl, fun w hw => ?_, fun _ _ => rfl⟩
    obtain ⟨jr, hjr, -⟩ := hw; omega
  · obtain ⟨sT, ⟨i1, -, -, i4, i5, i6, i7, i8, i9⟩, rfl⟩ := hu
    exact ⟨i1, i4, i5, i6, i7, i8, i9⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma TBODY_eq (k : ℕ) : TBODY k = B.sq (TBpre k ++ [.loop 432 430 tFill, B.psb 423 429 423, B.pad 420 420 404,
    B.pin 425]) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 2000000 in
lemma TBpre_fin (k n : ℕ) (y : MState) (j : ℕ) (hj : j ≤ 3 * k) (h425 : y.core.ptrs 425 = j)
    (h46 : y.core.ptrs 46 = k) (h10 : y.core.ptrs 10 = 0) (h0 : y.core.ptrs 0 = n) :
    ((B.sq (TBpre k)).fin y).core.ptrs = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update y.core.ptrs 428 (3 * k - j)) 427 (Rec.rad k n (3 * k - j))) 429 0) 430 0)
        431 (y.core.ptrs 420)) 432 (Rec.rad k n (3 * k - j) + 1) := by
  simp only [TBpre, B.sq, Stmt2.fin, B.ps, B.psb, B.pcp, B.pin, B.skp, ains_pset, ains_psub, ains_pcopy,
    ains_pinc, tick_eq, Function.update_eq_self]
  funext q
  simp [Function.update_apply, h425, h46, h10, h0, Rec.rad]
  split_ifs <;> first | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma TBpre_rest (k : ℕ) (y : MState) (j n : ℕ) (h425 : y.core.ptrs 425 = j)
    (h46 : y.core.ptrs 46 = k) (h10 : y.core.ptrs 10 = 0) (h0 : y.core.ptrs 0 = n) :
    ((B.sq (TBpre k)).fin y).core.regs = y.core.regs ∧ ((B.sq (TBpre k)).fin y).core.mem = y.core.mem ∧
    ((B.sq (TBpre k)).fin y).intMem = y.intMem ∧ ((B.sq (TBpre k)).fin y).output = y.output ∧
    ((B.sq (TBpre k)).fin y).durations = y.durations := by
  simp only [TBpre, B.sq, Stmt2.fin, B.ps, B.psb, B.pcp, B.pin, B.skp, ains_pset, ains_psub, ains_pcopy,
    ains_pinc, tick_eq]
  simp [Function.update_apply, h425, h46, h10, h0]
  split_ifs <;> simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma TBpre_noLoop (k : ℕ) : (B.sq (TBpre k)).NoLoop := by
  simp [TBpre, B.sq, Stmt2.NoLoop, Plain, B.ps, B.psb, B.pcp, B.pin, B.skp]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma TBpre_steps (k : ℕ) (y : MState) : (B.sq (TBpre k)).steps y ≤ 14 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [TBpre, B.sq, Stmt2.msteps, B.ps, B.psb, B.pcp, B.pin, B.skp])
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma rad_le (k n i : ℕ) : Rec.rad k n i + 1 ≤ n + k + 5 := by
  unfold Rec.rad; split_ifs <;> omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma wt_top (k n : ℕ) : wt k n (3 * k) = 1 := by simp [wt]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma wt_succ (k n m : ℕ) (hm : m + 1 ≤ 3 * k) : wt k n m = Rec.rad k n (m + 1) * wt k n (m + 1) := by
  unfold wt
  have e : Finset.Ioc m (3 * k) = insert (m + 1) (Finset.Ioc (m + 1) (3 * k)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [e, Finset.prod_insert (by simp)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 1000000 in
lemma fill_run (y : MState) (R : ℕ) (b c : ℤ) (h432 : y.core.ptrs 432 = R + 1) (h430 : y.core.ptrs 430 = 0)
    (h429 : y.core.ptrs 429 = 0) (h431 : y.core.ptrs 431 = b) (h423 : y.core.ptrs 423 = c) :
    Runs (.loop 432 430 tFill) y (fun u =>
      (∀ q, q ≠ 429 → q ≠ 430 → q ≠ 431 → u.core.ptrs q = y.core.ptrs q) ∧ u.core.ptrs 429 = ((R + 1 : ℕ) : ℤ) * c ∧
      u.core.regs = y.core.regs ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ v : ℕ, v ≤ R → u.intMem (b - v) = v * c) ∧
      (∀ w, (b < w ∨ w ≤ b - ((R + 1 : ℕ) : ℤ)) → u.intMem w = y.intMem w)) ((R + 1) * (4 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j t =>
    (∀ q, q ≠ 429 → q ≠ 430 → q ≠ 431 → t.core.ptrs q = y.core.ptrs q) ∧ t.core.ptrs 430 = j ∧
      t.core.ptrs 429 = (j : ℤ) * c ∧ t.core.ptrs 431 = b - j ∧
      t.core.regs = y.core.regs ∧ t.core.mem = y.core.mem ∧ t.output = y.output ∧ t.durations = y.durations ∧
      (∀ v : ℕ, v < j → t.intMem (b - v) = v * c) ∧ (∀ w, (b < w ∨ w ≤ b - j) → t.intMem w = y.intMem w)
  refine (Runs.forLoop (x := 432) (y := 430) Inv (R + 1) 4 (fun j t ht => ?_) (fun j hj t ht => ?_) y ?_).mono
    (fun u hu => ?_) le_rfl
  · exact ⟨by rw [ht.1 432 (by omega) (by omega) (by omega), h432]; push_cast; ring, ht.2.1⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ht
    have q423 : t.core.ptrs 423 = c := by rw [i1 423 (by omega) (by omega) (by omega), h423]
    refine Runs.of_fin (by simp [tFill, B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [tFill, B.sq, Stmt2.steps])
    simp only [tFill, B.sq, Stmt2.fin, B.ist, B.pad, B.pde, B.pin, ains_istore, ains_padd, ains_pdec, ains_pinc,
      tick_eq]
    refine ⟨fun q h1 h2 h3 => ?_, ?_, ?_, ?_, i5, i6, i7, i8, fun v hv => ?_, fun w hw => ?_⟩
    · simp [Function.update_apply, h1, h2, h3, i1 q h1 h2 h3]
    · simp [Function.update_apply, i2]
    · simp [Function.update_apply, i3, q423]; ring
    · simp [Function.update_apply, i4]; ring
    · dsimp only; rw [i4, i3]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · rw [Function.update_of_ne (by omega), i9 v hv]
      · simp
    · dsimp only; rw [i4, Function.update_of_ne (by push_cast at hw; omega), i10 w (by push_cast at hw; omega)]
  · refine ⟨fun _ _ _ _ => rfl, by rw [h430]; rfl, by rw [h429]; simp, by rw [h431]; simp, rfl, rfl, rfl, rfl,
      fun v hv => absurd hv (by omega), fun _ _ => rfl⟩
  · obtain ⟨sT, ⟨i1, -, i3, -, i5, i6, i7, i8, i9, i10⟩, rfl⟩ := hu
    exact ⟨i1, i3, i5, i6, i7, i8, fun v hv => i9 v (by omega), i10⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 2000000 in
lemma TBODY_run (k n : ℕ) (y : MState) (j : ℕ) (hj : j ≤ 3 * k) (b c : ℤ)
    (h425 : y.core.ptrs 425 = j) (h46 : y.core.ptrs 46 = k) (h10 : y.core.ptrs 10 = 0) (h0 : y.core.ptrs 0 = n)
    (h420 : y.core.ptrs 420 = b) (h423 : y.core.ptrs 423 = c) :
    Runs (TBODY k) y (fun u =>
      (∀ q, q ≠ 420 → q ≠ 423 → q ≠ 425 → (q < 427 ∨ 432 < q) → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 425 = j + 1 ∧ u.core.ptrs 420 = b + y.core.ptrs 404 ∧
      u.core.ptrs 423 = (Rec.rad k n (3 * k - j) : ℤ) * c ∧
      u.core.regs = y.core.regs ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ v : ℕ, v ≤ Rec.rad k n (3 * k - j) → u.intMem (b - v) = v * c) ∧
      (∀ w, (b < w ∨ w ≤ b - ((Rec.rad k n (3 * k - j) + 1 : ℕ) : ℤ)) → u.intMem w = y.intMem w))
      (6 * (n + k) + 48) := by
  rw [TBODY_eq]
  have hpre := TBpre_fin k n y j hj h425 h46 h10 h0
  obtain ⟨e1, e2, e3, e4, e5⟩ := TBpre_rest k y j n h425 h46 h10 h0
  have hR := rad_le k n (3 * k - j)
  refine Runs.sq_app (c1 := 14) (by simp [TBpre]) (by simp)
    (Runs.of_fin (Q := fun u => u = (B.sq (TBpre k)).fin y) (TBpre_noLoop k) rfl (TBpre_steps k y))
    (fun s' hs' => ?_) (by omega)
  subst hs'
  set y1 := (B.sq (TBpre k)).fin y with hy1
  set R := Rec.rad k n (3 * k - j) with hRdef
  have f := fill_run y1 R b c (by rw [hpre]; simp [Function.update_apply])
    (by rw [hpre]; simp [Function.update_apply]) (by rw [hpre]; simp [Function.update_apply])
    (by rw [hpre]; simp [Function.update_apply, h420]) (by rw [hpre]; simp [Function.update_apply, h423])
  show Runs (.seq (.loop 432 430 tFill) (B.sq [B.psb 423 429 423, B.pad 420 420 404, B.pin 425])) y1 _ _
  refine Runs.seq_pred f (fun u hu => ?_) (by omega)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hu
  have fr : ∀ q, q ≠ 429 → q ≠ 430 → q ≠ 431 → (q < 427 ∨ 432 < q) → u.core.ptrs q = y.core.ptrs q := by
    intro q h1 h2 h3 h4
    rw [g1 q h1 h2 h3, hpre]; simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps]; omega)
  simp only [B.sq, Stmt2.fin, B.psb, B.pad, B.pin, ains_psub, ains_padd, ains_pinc, tick_eq]
  refine ⟨fun q h1 h2 h3 h4 => ?_, ?_, ?_, ?_, by rw [g3, e1], by rw [g4, e2], by rw [g5, e4], by rw [g6, e5],
    fun v hv => ?_, fun w hw => ?_⟩
  · simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3]
    exact fr q (by omega) (by omega) (by omega) h4
  · simp only [Function.update_apply]; simp
    rw [fr 425 (by omega) (by omega) (by omega) (by omega), h425]
  · simp only [Function.update_apply]; simp
    rw [fr 420 (by omega) (by omega) (by omega) (by omega), fr 404 (by omega) (by omega) (by omega) (by omega), h420]
  · simp only [Function.update_apply]; simp
    rw [g2, fr 423 (by omega) (by omega) (by omega) (by omega), h423]; push_cast; ring
  · rw [g7 v hv]
  · rw [g8 w hw, e3]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma TABS_eq (k : ℕ) : TABS k = B.sq ([B.ps 420 (zb k 5), B.ps 421 0, B.ps 422 (3 * k)] ++
    (.loop 422 421 (B.sq [B.psb 420 420 404, B.pin 421]) ::
      ([B.pcp 423 18, B.ps 425 0, B.ps 426 (3 * k + 1)] ++ [.loop 426 425 (TBODY k)]))) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 4000000 in
theorem TABS_run (k n : ℕ) (y : MState) (h0 : y.core.ptrs 0 = n) (h10 : y.core.ptrs 10 = 0)
    (h18 : y.core.ptrs 18 = 3 * k + 3) (h46 : y.core.ptrs 46 = k) (h404 : y.core.ptrs 404 = n + k + 6) :
    Runs (TABS k) y (fun u => (∀ q, (q < 420 ∨ 432 < q) → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.regs = y.core.regs ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      TabsOK k n u.intMem ∧ ∀ w, zb k 5 < w → u.intMem w = y.intMem w) (tabsCost k n) := by
  rw [TABS_eq]
  set N : ℤ := (n : ℤ) + k + 6 with hN
  refine Runs.sq_app (c1 := 3) (by simp) (by simp)
    (Runs.of_fin (Q := fun u => u = (B.sq [B.ps 420 (zb k 5), B.ps 421 0, B.ps 422 (3 * k)]).fin y)
      (by simp [B.sq, Stmt2.NoLoop, Plain]) rfl (by simp [B.sq, Stmt2.steps])) (fun s' hs' => ?_) (by unfold tabsCost; omega)
  subst hs'
  set y1 := (B.sq [B.ps 420 (zb k 5), B.ps 421 0, B.ps 422 (3 * k)]).fin y with hy1
  have hy1p : y1.core.ptrs = Function.update (Function.update (Function.update y.core.ptrs 420 (zb k 5)) 421 0)
      422 (3 * k) := by simp [hy1, B.sq, Stmt2.fin]
  have hy1o : y1.core.regs = y.core.regs ∧ y1.core.mem = y.core.mem ∧ y1.intMem = y.intMem ∧
      y1.output = y.output ∧ y1.durations = y.durations := by simp [hy1, B.sq, Stmt2.fin]
  show Runs (.seq _ (B.sq ([B.pcp 423 18, B.ps 425 0, B.ps 426 (3 * k + 1)] ++ [.loop 426 425 (TBODY k)]))) y1 _ _
  refine Runs.seq_pred (subLoop_run y1 (3 * k) (by rw [hy1p]; simp) (by rw [hy1p]; simp)) (fun y2 hy2 => ?_)
    (by unfold tabsCost; omega)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hy2
  refine Runs.sq_app (c1 := 3) (by simp) (by simp)
    (Runs.of_fin (Q := fun u => u = (B.sq [B.pcp 423 18, B.ps 425 0, B.ps 426 (3 * k + 1)]).fin y2)
      (by simp [B.sq, Stmt2.NoLoop, Plain]) rfl (by simp [B.sq, Stmt2.steps])) (fun s' hs' => ?_) (by unfold tabsCost; omega)
  subst hs'
  set z := (B.sq [B.pcp 423 18, B.ps 425 0, B.ps 426 (3 * k + 1)]).fin y2 with hz
  have hzp : z.core.ptrs = Function.update (Function.update (Function.update y2.core.ptrs 423 (y2.core.ptrs 18))
      425 0) 426 (3 * k + 1) := by simp [hz, B.sq, Stmt2.fin]
  have hzo : z.core.regs = y2.core.regs ∧ z.core.mem = y2.core.mem ∧ z.intMem = y2.intMem ∧
      z.output = y2.output ∧ z.durations = y2.durations := by simp [hz, B.sq, Stmt2.fin]
  
  have zfr : ∀ q, (q < 420 ∨ 432 < q) → z.core.ptrs q = y.core.ptrs q := by
    intro q hq
    rw [hzp, a1, hy1p]; simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have z404 : z.core.ptrs 404 = N := by rw [zfr 404 (by omega), h404]
  have hcost : tabsCost k n - 3 - (3 * k * (2 + 2) + 1) - 3 = (3 * k + 1) * (6 * (n + k) + 48 + 2) + 1 := by
    unfold tabsCost; omega
  rw [hcost]
  show Runs (.loop 426 425 (TBODY k)) z _ _
  let Inv : ℕ → MState → Prop := fun j t =>
    (∀ q, (q < 420 ∨ 432 < q) → t.core.ptrs q = z.core.ptrs q) ∧ t.core.ptrs 426 = 3 * k + 1 ∧
      t.core.ptrs 425 = j ∧ t.core.ptrs 420 = zb k 5 - ((3 * k : ℤ) - j) * N ∧
      (j ≤ 3 * k → t.core.ptrs 423 = ((wt k n (3 * k - j) * (3 * k + 3) : ℕ) : ℤ)) ∧
      t.core.regs = z.core.regs ∧ t.core.mem = z.core.mem ∧ t.output = z.output ∧ t.durations = z.durations ∧
      (∀ i : ℕ, i ≤ 3 * k → 3 * k < i + j → ∀ v : ℕ, v ≤ Rec.rad k n i →
        t.intMem (zb k 5 - (i : ℤ) * N - v) = ((v * wt k n i * (3 * k + 3) : ℕ) : ℤ)) ∧
      (∀ w, zb k 5 - ((3 * k + 1 : ℤ) - j) * N < w → t.intMem w = z.intMem w)
  refine (Runs.forLoop (x := 426) (y := 425) Inv (3 * k + 1) (6 * (n + k) + 48) (fun j t ht => ?_)
    (fun j hj t ht => ?_) z ?_).mono (fun u hu => ?_) le_rfl
  · exact ⟨by rw [ht.2.1]; push_cast; ring, ht.2.2.1⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := ht
    have hj' : j ≤ 3 * k := by omega
    have hR := rad_le k n (3 * k - j)
    refine (TBODY_run k n (tick t) j hj' (zb k 5 - ((3 * k : ℤ) - j) * N)
      ((wt k n (3 * k - j) * (3 * k + 3) : ℕ) : ℤ) i3
      (by rw [tick_ptrs, i1 46 (by omega), zfr 46 (by omega), h46])
      (by rw [tick_ptrs, i1 10 (by omega), zfr 10 (by omega), h10])
      (by rw [tick_ptrs, i1 0 (by omega), zfr 0 (by omega), h0]) i4 (i5 hj')).mono (fun u hu => ?_) le_rfl
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hu
    simp only [tick_ptrs, tick_regs, tick_mem, tick_intMem, tick_output, tick_durations] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
    have q404 : t.core.ptrs 404 = N := by rw [i1 404 (by omega), z404]
    refine ⟨fun q hq => ?_, ?_, ?_, ?_, fun hj2 => ?_, by rw [tick_regs, g5, i6], by rw [tick_mem, g6, i7],
      by rw [tick_output, g7, i8], by rw [tick_durations, g8, i9], fun i hi1 hi2 v hv => ?_, fun w hw => ?_⟩
    · rw [tick_ptrs, g1 q (by omega) (by omega) (by omega) (by omega), i1 q hq]
    · rw [tick_ptrs, g1 426 (by omega) (by omega) (by omega) (by omega), i2]
    · rw [tick_ptrs, g2]; push_cast; ring
    · rw [tick_ptrs, g3, q404]; push_cast; ring
    · rw [tick_ptrs, g4, wt_succ k n (3 * k - (j + 1)) (by omega), show 3 * k - (j + 1) + 1 = 3 * k - j by omega]
      push_cast; ring
    · rw [tick_intMem]
      rcases Nat.lt_or_ge (3 * k) (i + j) with hij | hij
      ·
        have hle : ((3 * k - j : ℕ) : ℤ) + 1 ≤ i := by push_cast [hj']; omega
        have hNn : (0 : ℤ) ≤ N := by rw [hN]; positivity
        have hm : (((3 * k - j : ℕ) : ℤ) + 1) * N ≤ (i : ℤ) * N := mul_le_mul_of_nonneg_right hle hNn
        rw [g10 _ (Or.inr ?_), i10 i hi1 hij v hv]
        push_cast [hj'] at hm hR ⊢
        have : (v : ℤ) ≥ 0 := by positivity
        rw [hN] at hm ⊢; nlinarith
      ·
        have hi : i = 3 * k - j := by omega
        subst hi
        have e : zb k 5 - ((3 * k - j : ℕ) : ℤ) * N - v = zb k 5 - ((3 * k : ℤ) - j) * N - v := by
          push_cast [hj']; ring
        rw [e, g9 v hv]; push_cast; ring
    · rw [tick_intMem, g10 w (Or.inl (by push_cast at hw; linarith)), i11 w (by
        have hNn : (0 : ℤ) ≤ N := by rw [hN]; positivity
        push_cast at hw ⊢; nlinarith)]
  · refine ⟨fun _ _ => rfl, by rw [hzp]; simp, by rw [hzp]; simp, ?_, fun _ => ?_, rfl, rfl, rfl, rfl,
      fun i hi1 hi2 => absurd hi2 (by omega), fun _ _ => rfl⟩
    · rw [hzp, a1, hy1p]; simp only [Function.update_apply]; simp only [if_neg (show (420:ℕ) ≠ 426 by omega),
        if_neg (show (420:ℕ) ≠ 425 by omega), if_neg (show (420:ℕ) ≠ 423 by omega), if_neg (show (420:ℕ) ≠ 421 by omega),
        if_neg (show (420:ℕ) ≠ 422 by omega), if_neg (show (404:ℕ) ≠ 421 by omega), if_neg (show (404:ℕ) ≠ 422 by omega),
        if_neg (show (404:ℕ) ≠ 420 by omega), ite_true, h404]; push_cast; ring
    · rw [hzp, a1, hy1p]; simp [Function.update_apply, h18, wt_top]; try simp
  · obtain ⟨sT, ⟨i1, -, -, -, -, i6, i7, i8, i9, i10, i11⟩, rfl⟩ := hu
    refine ⟨fun q hq => by rw [tick_ptrs, i1 q hq, zfr q hq], by rw [tick_regs, i6, hzo.1, a2, hy1o.1],
      by rw [tick_mem, i7, hzo.2.1, a3, hy1o.2.1], by rw [tick_output, i8, hzo.2.2.2.1, a5, hy1o.2.2.2.1],
      by rw [tick_durations, i9, hzo.2.2.2.2, a6, hy1o.2.2.2.2], fun i hi v hv => ?_, fun w hw => ?_⟩
    · rw [tick_intMem]; exact i10 i hi (by omega) v hv
    · rw [tick_intMem, i11 w (by push_cast; linarith), hzo.2.2.1, a4, hy1o.2.2.1]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma Exec2.sq_app {l1 l2 : List Stmt2} (h1 : l1 ≠ []) (h2 : l2 ≠ []) {s u1 u2 : MState} {m1 m2 : ℕ}
    (e1 : Exec2 (B.sq l1) s u1 m1) (e2 : Exec2 (B.sq l2) u1 u2 m2) :
    ∃ m, m ≤ m1 + m2 ∧ Exec2 (B.sq (l1 ++ l2)) s u2 m := by
  obtain ⟨u, m, e, hm, rfl⟩ := Runs.sq_app (Q := (· = u1)) (R := (· = u2)) (c1 := m1) (c := m1 + m2) h1 h2
    ⟨u1, m1, e1, le_rfl, rfl⟩ (fun s' hs' => hs' ▸ ⟨u2, m2, e2, by omega, rfl⟩) (by omega)
  exact ⟨m, hm, e⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma INIT11_eq (k : ℕ) : INIT11 k = B.sq (P1L ++ (TABS k :: (P3L ++ P4L k))) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 2000000 in
lemma P1_run (k n : ℕ) (s : MState) (p : ℤ) (h12 : s.core.ptrs 12 = p) (h14 : s.core.ptrs 14 = Kc k n)
    (h18 : s.core.ptrs 18 = 3 * k + 3) :
    Runs (B.sq P1L) s (fun u => (∀ q, q < 400 → u.core.ptrs q = s.core.ptrs q) ∧ u.core.ptrs 401 = Dn k n p ∧
      u.core.ptrs 404 = s.core.ptrs 0 + s.core.ptrs 46 + 6 ∧ u.core.regs = Function.update s.core.regs 550 0 ∧
      u.core.mem = s.core.mem ∧
      u.intMem = Function.update (Function.update s.intMem (-2) (Dn k n p)) (-3) (s.core.ptrs 0 + s.core.ptrs 46 + 6) ∧
      u.output = s.output ∧ u.durations = s.durations) (4 + (Kc k n * (2 + 2) + 1 + 10)) := by
  unfold P1L
  refine Runs.sq_app (c1 := 4) (by simp) (by simp)
    (Runs.of_fin (Q := fun u => u = (B.sq [B.rcn 550 0, B.pcp 401 12, B.pin 401, B.ps 402 0]).fin s)
      (by simp [B.sq, Stmt2.NoLoop, Plain]) rfl (by simp [B.sq, Stmt2.steps])) (fun s' hs' => ?_) (by omega)
  subst hs'
  set y1 := (B.sq [B.rcn 550 0, B.pcp 401 12, B.pin 401, B.ps 402 0]).fin s with hy1
  have hp : y1.core.ptrs = Function.update (Function.update s.core.ptrs 401 (p + 1)) 402 0 := by
    rw [hy1]; simp only [B.sq, Stmt2.fin, B.rcn, B.pcp, B.pin, B.ps, ains_const, ains_pcopy, ains_pinc, ains_pset]
    funext q; simp [Function.update_apply, h12]
  have ho : y1.core.regs = Function.update s.core.regs 550 0 ∧ y1.core.mem = s.core.mem ∧ y1.intMem = s.intMem ∧
      y1.output = s.output ∧ y1.durations = s.durations := by simp [hy1, B.sq, Stmt2.fin]
  show Runs (.seq _ (B.sq _)) y1 _ _
  refine Runs.seq_pred (addLoop_run y1 (Kc k n) (by rw [hp]; simp [h14]) (by rw [hp]; simp)) (fun y2 hy2 => ?_)
    (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hy2
  refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
  simp only [B.sq, Stmt2.fin, B.ps, B.pad, B.ist, B.pcp, ains_pset, ains_padd, ains_istore, ains_pcopy]
  have e401 : y2.core.ptrs 401 = p + 1 + Kc k n * (3 * k + 3) := by
    rw [a1, hp]; simp [Function.update_apply, h18]
  have efr : ∀ q, q < 400 → y2.core.ptrs q = s.core.ptrs q := by
    intro q hq; rw [a1, hp]; simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  refine ⟨fun q hq => ?_, ?_, ?_, by rw [a2, ho.1], by rw [a3, ho.2.1], ?_, by rw [a5, ho.2.2.2.1],
    by rw [a6, ho.2.2.2.2]⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), efr q hq]
  · simp [Function.update_apply, e401, Dn, recA]
  · simp [Function.update_apply, efr 0 (by omega), efr 46 (by omega)]
  · simp [Function.update_apply, e401, Dn, recA, a4, ho.2.2.1, efr 0 (by omega), efr 46 (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 1000000 in
lemma P3_run (k : ℕ) (K : ℕ) (y : MState) (p D : ℤ) (h12 : y.core.ptrs 12 = p) (h14 : y.core.ptrs 14 = K)
    (h18 : y.core.ptrs 18 = 3 * k + 3) (h401 : y.core.ptrs 401 = D) (r550 : y.core.regs 550 = 0) :
    Runs (B.sq P3L) y (fun u =>
      (∀ q, q ≠ 410 → q ≠ 411 → q ≠ 600 → q ≠ 611 → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.regs = y.core.regs ∧ u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ w, inZ k p D K w → u.core.mem w = 0) ∧ (∀ w, ¬ inZ k p D K w → u.core.mem w = y.core.mem w))
      (3 + (K * (12 + 2) + 1)) := by
  unfold P3L
  refine Runs.sq_app (c1 := 3) (by simp) (by simp)
    (Runs.of_fin (Q := fun u => u = (B.sq [B.pcp 410 12, B.pin 410, B.ps 411 0]).fin y)
      (by simp [B.sq, Stmt2.NoLoop, Plain]) rfl (by simp [B.sq, Stmt2.steps])) (fun s' hs' => ?_) (by omega)
  subst hs'
  set y1 := (B.sq [B.pcp 410 12, B.pin 410, B.ps 411 0]).fin y with hy1
  have hp : y1.core.ptrs = Function.update (Function.update y.core.ptrs 410 (p + 1)) 411 0 := by
    rw [hy1]; simp only [B.sq, Stmt2.fin, B.pcp, B.pin, B.ps, ains_pcopy, ains_pinc, ains_pset]
    funext q; simp [Function.update_apply, h12]
  have ho : y1.core.regs = y.core.regs ∧ y1.core.mem = y.core.mem ∧ y1.intMem = y.intMem ∧
      y1.output = y.output ∧ y1.durations = y.durations := by simp [hy1, B.sq, Stmt2.fin]
  have := I0_run k p D K y1 (by rw [hp]; simp [recA]) (by rw [hp]; simp) (by rw [hp]; simp [h14])
    (by rw [hp]; simp [h18]) (by rw [hp]; simp [h401]) (by rw [ho.1, r550])
  refine this.mono (fun u hu => ?_) (by omega)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hu
  refine ⟨fun q h1 h2 h3 h4 => ?_, by rw [g2, ho.1], by rw [g3, ho.2.2.1], by rw [g4, ho.2.2.2.1],
    by rw [g5, ho.2.2.2.2], g6, fun w hw => by rw [g7 w hw, ho.2.1]⟩
  rw [g1 q h1 h2 h3 h4, hp]; simp [Function.update_apply, h1, h2]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 2000000 in
lemma P4_run (k : ℕ) (y : MState) (η : ℝ) (T : ℕ) (hη : y.core.mem 2 = η) (hT : y.intMem 1 = T) :
    Runs (B.sq (P4L k)) y (fun u => (∀ q, q < 400 → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q < 400 → u.core.regs q = y.core.regs q) ∧ u.intMem = Function.update y.intMem (-1) 0 ∧
      u.core.mem = Function.update (Function.update y.core.mem (-2)
        (η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / (800 * 16 ^ k))))
        (-3) (η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / 4)) ∧
      u.output = y.output ∧ u.durations = y.durations) (11 + (T * (2 + 2) + 1 + 9)) := by
  unfold P4L
  set L := [B.ps 400 (-1), B.ps 406 0, B.ist 400 406, B.ps 407 2, B.rld 610 407,
    B.rcn 611 (C1K11 k * c0K11 k), B.rmu 610 610 611, B.ps 407 1, B.ild 408 407, B.rcn 612 1, B.ps 409 0] with hL
  refine Runs.sq_app (c1 := 11) (by simp [hL]) (by simp)
    (Runs.of_fin (Q := fun u => u = (B.sq L).fin y)
      (by simp [hL, B.sq, Stmt2.NoLoop, Plain]) rfl (by simp [hL, B.sq, Stmt2.steps])) (fun s' hs' => ?_) (by omega)
  subst hs'
  set y1 := (B.sq L).fin y with hy1
  have hp : y1.core.ptrs = Function.update (Function.update (Function.update (Function.update (Function.update
      y.core.ptrs 400 (-1)) 406 0) 407 1) 408 T) 409 0 := by
    rw [hy1, hL]; simp only [B.sq, Stmt2.fin, B.ps, B.ist, B.rld, B.rcn, B.rmu, B.ild, ains_pset, ains_istore,
      ains_load, ains_const, ains_mul, ains_iload]
    funext q; simp [Function.update_apply, hT]
  have hr : y1.core.regs = Function.update (Function.update (Function.update y.core.regs 610
      (η * (C1K11 k * c0K11 k))) 611 (C1K11 k * c0K11 k)) 612 1 := by
    rw [hy1, hL]; simp only [B.sq, Stmt2.fin, B.ps, B.ist, B.rld, B.rcn, B.rmu, B.ild, ains_pset, ains_istore,
      ains_load, ains_const, ains_mul, ains_iload]
    funext q; simp [Function.update_apply, hη]; split_ifs <;> simp_all
  have ho : y1.core.mem = y.core.mem ∧ y1.intMem = Function.update y.intMem (-1) 0 ∧
      y1.output = y.output ∧ y1.durations = y.durations := by
    rw [hy1, hL]; simp [B.sq, Stmt2.fin]
  show Runs (.seq _ (B.sq _)) y1 _ _
  refine Runs.seq_pred (powLoop_run y1 T (by rw [hp]; simp) (by rw [hp]; simp) (by rw [hr]; simp))
    (fun y2 hy2 => ?_) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hy2
  refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
  simp only [B.sq, Stmt2.fin, B.ps, B.rcn, B.rmu, B.rst, ains_pset, ains_const, ains_mul, ains_store]
  refine ⟨fun q hq => ?_, fun q hq => ?_, by rw [a4, ho.2.1], ?_, by rw [a5, ho.2.2.1], by rw [a6, ho.2.2.2]⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), a1, hp]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), a2, hr]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp [Function.update_apply, a1, a2, a3, hp, hr, ho.1]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma tabsCost_le (k n : ℕ) : tabsCost k n ≤ 1000 * (k + 1) * (n + k + 10) := by
  unfold tabsCost; nlinarith [Nat.zero_le (k * n), Nat.zero_le (k * k)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma zb5_le (k : ℕ) : zb k 5 ≤ -50 := by unfold zb; push_cast; nlinarith [Nat.zero_le k]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma tabsOK_upd {k n : ℕ} {im : ℤ → ℤ} (h : TabsOK k n im) (a b : ℤ) (ha : zb k 5 < a) :
    TabsOK k n (Function.update im a b) := by
  intro i hi v hv
  have : (0 : ℤ) ≤ (i : ℤ) * ((n : ℤ) + k + 6) := by positivity
  rw [Function.update_of_ne (by intro h'; have : (0 : ℤ) ≤ v := by positivity
                                linarith), h i hi v hv]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma bk_neg (k n : ℕ) (p : ℤ) (jr : ℕ) (hjr : jr < Kc k n) : recA k p jr - Dn k n p ≤ -100 := by
  unfold Dn recA
  have h1 : (jr : ℤ) + 1 ≤ (Kc k n : ℤ) := by exact_mod_cast hjr
  have : ((jr : ℤ) + 1) * (3 * k + 3) ≤ (Kc k n : ℤ) * (3 * k + 3) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  push_cast; nlinarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma recA_geH (k : ℕ) (p : ℤ) (jr : ℕ) : p + 1 ≤ recA k p jr := by
  unfold recA; have : (0 : ℤ) ≤ (jr : ℤ) * (3 * k + 3) := by positivity
  push_cast; linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
lemma inZ_bound {k n : ℕ} {p w : ℤ} (hp : 36 ≤ p) (h : inZ k p (Dn k n p) (Kc k n) w) : w ≤ -99 ∨ 37 ≤ w := by
  obtain ⟨jr, hjr, h | h | h | h⟩ := h
  · left; have := bk_neg k n p jr hjr; omega
  · left; have := bk_neg k n p jr hjr; omega
  · right; have := recA_geH k p jr; omega
  · right; have := recA_geH k p jr; omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] B.ps B.pcp B.pin B.pde B.pad B.psb B.ild B.ist B.rld B.rst B.rcn B.rad B.rsu B.rmu B.rdi
  B.skp
set_option maxHeartbeats 4000000 in
theorem INIT11_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (s : MState) (p : ℤ) (η : ℝ) (T : ℕ)
    (h0 : s.core.ptrs 0 = n) (h10 : s.core.ptrs 10 = 0) (h12 : s.core.ptrs 12 = p)
    (h14 : s.core.ptrs 14 = Kc k n) (h18 : s.core.ptrs 18 = 3 * k + 3) (h46 : s.core.ptrs 46 = k)
    (hp : 36 ≤ p) (hη : s.core.mem 2 = η) (hT : s.intMem 1 = T) :
    ∃ u m, Exec2 (INIT11 k) s u m ∧ m ≤ initCost11 k n (Kc k n) T ∧
      u.intMem (-2) = Dn k n p ∧ u.intMem (-3) = n + k + 6 ∧ TabsOK k n u.intMem ∧ u.intMem (-1) = 0 ∧
      (∀ jr < Kc k n, rdC u (bkC k n p jr) = 0 ∧ rdC u (recA k p jr + 3 * k + 1) = 0) ∧
      u.core.mem (-2) = η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / (800 * 16 ^ k)) ∧
      u.core.mem (-3) = η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / 4) ∧
      (∀ w, 0 ≤ w → u.intMem w = s.intMem w) ∧
      (∀ w, 0 ≤ w → (∀ jr < Kc k n, w ≠ recA k p jr + 3 * k + 1 ∧ w ≠ recA k p jr + 3 * k + 2) →
        u.core.mem w = s.core.mem w) ∧
      (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = s.core.regs q) := by
  have hz5 := zb5_le k
  
  obtain ⟨u1, m1, e1, hm1, b1, b2, b3, b4, b5, b6, b7, b8⟩ := P1_run k n s p h12 h14 h18
  rw [h0, h46] at b3 b6
  
  obtain ⟨u2, m2, e2, hm2, c1, c2, c3, c4, c5, c6, c7⟩ := TABS_run k n u1 (by rw [b1 0 (by omega), h0])
    (by rw [b1 10 (by omega), h10]) (by rw [b1 18 (by omega), h18]) (by rw [b1 46 (by omega), h46]) b3
  
  obtain ⟨u3, m3, e3, hm3, d1, d2, d3, d4, d5, d6, d7⟩ := P3_run k (Kc k n) u2 p (Dn k n p)
    (by rw [c1 12 (by omega), b1 12 (by omega), h12]) (by rw [c1 14 (by omega), b1 14 (by omega), h14])
    (by rw [c1 18 (by omega), b1 18 (by omega), h18]) (by rw [c1 401 (by omega), b2])
    (by rw [c2, b4]; simp)
  
  have hm2' : u3.core.mem 2 = η := by
    rw [d7 2 (fun h => by have := inZ_bound hp h; omega), c3, b5, hη]
  obtain ⟨u4, m4, e4, hm4, f1, f2, f3, f4, f5, f6⟩ := P4_run k u3 η T hm2'
    (by rw [d3, c7 1 (by omega), b6]; simp [Function.update_apply, hT])
  
  obtain ⟨m34, hm34, e34⟩ := Exec2.sq_app (by simp [P3L]) (by simp [P4L]) e3 e4
  have e234 : Exec2 (B.sq (TABS k :: (P3L ++ P4L k))) u1 u4 (m2 + m34) := by
    have : B.sq (TABS k :: (P3L ++ P4L k)) = .seq (TABS k) (B.sq (P3L ++ P4L k)) := rfl
    rw [this]; exact Exec2.seq e2 e34
  obtain ⟨m, hm, e⟩ := Exec2.sq_app (by simp [P1L]) (by simp) e1 e234
  have hzero : ∀ w, inZ k p (Dn k n p) (Kc k n) w → u4.core.mem w = 0 := by
    intro w hw
    have := inZ_bound hp hw
    rw [f4, Function.update_of_ne (by omega), Function.update_of_ne (by omega), d6 w hw]
  have htc := tabsCost_le k n
  rw [INIT11_eq]
  refine ⟨u4, m, e, ?_, ?_, ?_, ?_, ?_, fun jr hjr => ⟨?_, ?_⟩, ?_, ?_, fun w hw => ?_, fun w hw hv => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · unfold initCost11; omega
  · rw [f3, Function.update_of_ne (by omega), d3, c7 (-2) (by omega), b6]; simp [Function.update_apply]
  · rw [f3, Function.update_of_ne (by omega), d3, c7 (-3) (by omega), b6]; simp [Function.update_apply]
  · rw [f3, d3]; exact tabsOK_upd c6 (-1) 0 (by omega)
  · rw [f3]; simp
  · show (⟨u4.core.mem _, u4.core.mem _⟩ : ℂ) = 0
    rw [hzero (bkC k n p jr) ⟨jr, hjr, Or.inl rfl⟩, hzero (bkC k n p jr + 1) ⟨jr, hjr, Or.inr (Or.inl rfl)⟩]; rfl
  · show (⟨u4.core.mem _, u4.core.mem _⟩ : ℂ) = 0
    rw [hzero _ ⟨jr, hjr, Or.inr (Or.inr (Or.inl rfl))⟩,
      hzero _ ⟨jr, hjr, Or.inr (Or.inr (Or.inr (by ring)))⟩]; rfl
  · rw [f4, Function.update_of_ne (by norm_num), Function.update_self]
  · rw [f4, Function.update_self]
  · rw [f3, Function.update_of_ne (by omega), d3, c7 w (by omega), b6, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · have hnz : ¬ inZ k p (Dn k n p) (Kc k n) w := by
      rintro ⟨jr, hjr, h | h | h | h⟩
      · have := bk_neg k n p jr hjr; omega
      · have := bk_neg k n p jr hjr; omega
      · exact (hv jr hjr).1 h
      · exact (hv jr hjr).2 h
    rw [f4, Function.update_of_ne (by omega), Function.update_of_ne (by omega), d7 w hnz, c3, b5]
  · rw [f1 q hq, d1 q (by omega) (by omega) (by omega) (by omega), c1 q (Or.inl (by omega)), b1 q hq]
  · rw [f2 q hq, d2, c2, b4, Function.update_of_ne (by omega)]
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
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (s : MState) (p : ℤ) (η : ℝ) (T : ℕ)
    (h0 : s.core.ptrs 0 = n) (h10 : s.core.ptrs 10 = 0) (h12 : s.core.ptrs 12 = p)
    (h14 : s.core.ptrs 14 = Kc k n) (h18 : s.core.ptrs 18 = 3 * k + 3) (h46 : s.core.ptrs 46 = k)
    (hp : 36 ≤ p) (hη : s.core.mem 2 = η) (hT : s.intMem 1 = T),
    ∃ u m, Exec2 (INIT11 k) s u m ∧ m ≤ initCost11 k n (Kc k n) T ∧
      u.intMem (-2) = Dn k n p ∧ u.intMem (-3) = n + k + 6 ∧ TabsOK k n u.intMem ∧ u.intMem (-1) = 0 ∧
      (∀ jr < Kc k n, rdC u (bkC k n p jr) = 0 ∧ rdC u (recA k p jr + 3 * k + 1) = 0) ∧
      u.core.mem (-2) = η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / (800 * 16 ^ k)) ∧
      u.core.mem (-3) = η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / 4) ∧
      (∀ w, 0 ≤ w → u.intMem w = s.intMem w) ∧
      (∀ w, 0 ≤ w → (∀ jr < Kc k n, w ≠ recA k p jr + 3 * k + 1 ∧ w ≠ recA k p jr + 3 * k + 2) →
        u.core.mem w = s.core.mem w) ∧
      (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = s.core.regs q) :=
  @LindbladStructLearn.Mach.M11.INIT11_run
end LindbladStructLearn.Mach.M11
