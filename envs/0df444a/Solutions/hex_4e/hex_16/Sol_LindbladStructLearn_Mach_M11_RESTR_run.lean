-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.RESTR_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:48:18.839206+00:00
-- url     : https://prove2.me/submissions/b35177b3-4e15-4c9c-afa9-9467796620b9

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
lemma Runs.ite_t {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : s.core.ptrs x ≤ s.core.ptrs y) (ha : Runs a (tick s) Q c) : Runs (.ite x y a b) s Q (c + 1) := by
  obtain ⟨s1, m, he, hm, hq⟩ := ha
  exact ⟨s1, m + 1, Exec2.iteT hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_f {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) (hb : Runs b (tick s) (fun s' => Q (tick s')) c) :
    Runs (.ite x y a b) s Q (c + 2) := by
  obtain ⟨s1, m, he, hm, hq⟩ := hb
  exact ⟨tick s1, m + 2, Exec2.iteF hc he, by omega, hq⟩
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

lemma Runs.loopV {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T : ℕ) (cost : ℕ → ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) (cost j))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT)
      (∑ j ∈ Finset.range T, (cost j + 2) + 1) := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT)
        (∑ i ∈ Finset.range r, (cost (j + i) + 2) + 1) by
    have := H T 0 (by ring) s h0; simpa using this
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨tick s, 1, Exec2.loopDone (hend s hs), by simp, s, hs, rfl⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', he, hm', hT⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, Exec2.loopStep hc hb he, ?_, hT⟩
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ Finset.range r, (cost (j + (i + 1)) + 2) = ∑ i ∈ Finset.range r, (cost (j + 1 + i) + 2) := by
      refine Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring]
    rw [this]; simp only [add_zero]; omega
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_pred {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R (c - c1)) (hc : c1 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.last {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma recCell_D (j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma rec_cells (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (i : ℕ) (hi : i ≤ 3 * k) : im (recA k p j + i) = Dseq k n j i := by
  rw [h j hj i hi, recCell_D j hv]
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
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma Runs.toEx {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    ∃ s' m, Exec2 st s s' m ∧ m ≤ c ∧ Q s' := h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma Lp_succ (u r : ℕ) : Lp u (r + 1) = Lp u r ++ (if bit u r = 1 then [r] else []) := by
  unfold Lp; rw [List.range_succ, List.filter_append]; congr 1
  by_cases h : bit u r = 1 <;> simp [h]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma Lp_len_le (u r : ℕ) : (Lp u r).length ≤ r := by
  unfold Lp; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma getD_append_lt (L M : List ℕ) (m : ℕ) (h : m < L.length) : (L ++ M).getD m 0 = L.getD m 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma getD_append_len (L : List ℕ) (r : ℕ) : (L ++ [r]).getD L.length 0 = r := by
  simp [List.getD_eq_getElem?_getD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma iteFlag (t : MState) (x q : ℕ) (hq : q ≠ 0) (h10 : t.core.ptrs 10 = 0) :
    Runs (.ite x 10 skp (ps q 0)) t (fun u => u.core.ptrs = Function.update t.core.ptrs q
      (if t.core.ptrs x ≤ 0 then t.core.ptrs q else 0) ∧ u.intMem = t.intMem ∧
      u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs) 3 := by
  by_cases hx : t.core.ptrs x ≤ 0
  · refine Runs.ite_t (c := 2) (by rw [h10]; exact hx) (Runs.last (by trivial) ?_ (by omega))
    simp only [skp, pcp, ains_pcopy, tick_eq, if_pos hx]
    refine ⟨?_, by simp, by simp, by simp⟩
    funext w; simp only [Function.update_apply]; split_ifs <;> subst_vars <;> rfl
  · refine Runs.ite_f (c := 1) (by rw [h10]; exact hx) (Runs.last (by trivial) ?_ le_rfl)
    simp only [ps, ains_pset, tick_eq, if_neg hx]
    exact ⟨by simp, by simp, by simp, by simp⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma rCopy_run (t : MState) (h10 : t.core.ptrs 10 = 0) (d21 : t.core.ptrs 454 ≠ t.core.ptrs 456)
    (d31 : t.core.ptrs 455 ≠ t.core.ptrs 456) (d32 : t.core.ptrs 455 ≠ t.core.ptrs 457) :
    Runs rCopy t (RC t) 16 := by
  simp only [rCopy, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (c1 := 3) (iteFlag _ 462 436 (by norm_num) (by simp [Function.update_apply, h10]))
    (fun u1 hu1 => ?_) (by omega)
  obtain ⟨u1p, u1i, u1m, u1r⟩ := hu1
  simp only [ild, ist, ains_iload, ains_istore] at u1p u1i u1m u1r
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (c1 := 3) (iteFlag _ 462 437 (by norm_num) (by simp [Function.update_apply, u1p, h10]))
    (fun u2 hu2 => ?_) (by omega)
  obtain ⟨u2p, u2i, u2m, u2r⟩ := hu2
  simp only [ild, ist, ains_iload, ains_istore] at u2p u2i u2m u2r
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.last (by trivial) ?_ (by omega)
  simp only [pde, pin, ains_pdec, ains_pinc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q h1 h2 h3 h4 h5 h6 h7 => ?_, by simp [u2m, u1m],
    by simp [u2r, u1r]⟩
  · simp [u2i, u2p, u1i, u1p, Function.update_apply, d21, d31, d32]
  · simp [u2p, u1p, Function.update_apply]
  · simp [u2p, u1p, Function.update_apply, u1i, d21]
  · simp [u2p, u1p, Function.update_apply, u1i, d31, d32]
  · simp [u2p, u1p, Function.update_apply]
  · simp [u2p, u1p, Function.update_apply]
  · simp [u2p, u1p, Function.update_apply]
  · simp [u2p, u1p, Function.update_apply, h1, h2, h3, h4, h5, h6, h7]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma cost_sum (u : ℕ) : ∀ T : ℕ,
    ∑ j ∈ Finset.range T, ((if bit u j = 1 then 24 else 8) + 2) = 10 * T + 16 * (Lp u T).length
  | 0 => by simp [Lp]
  | T + 1 => by
      rw [Finset.sum_range_succ, cost_sum u T, Lp_succ]
      by_cases h : bit u T = 1 <;> simp [h] <;> ring
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma upd3_ne (f : ℤ → ℤ) (a b c x va vb vc : ℤ) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    Function.update (Function.update (Function.update f a va) b vb) c vc x = f x := by
  simp [Function.update_apply, ha, hb, hc]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma upd3_a (f : ℤ → ℤ) (a b c va vb vc : ℤ) (hb : a ≠ b) (hc : a ≠ c) :
    Function.update (Function.update (Function.update f a va) b vb) c vc a = va := by
  simp [Function.update_apply, hb, hc]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma upd3_b (f : ℤ → ℤ) (a b c va vb vc : ℤ) (hc : b ≠ c) :
    Function.update (Function.update (Function.update f a va) b vb) c vc b = vb := by
  simp [Function.update_apply, hc]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma upd3_c (f : ℤ → ℤ) (a b c va vb vc : ℤ) :
    Function.update (Function.update (Function.update f a va) b vb) c vc c = vc := by
  simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma bit_lt (u r : ℕ) : bit u r < 2 := Nat.mod_lt _ (by norm_num)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
set_option maxHeartbeats 1000000 in
theorem rLoop_run (k z : ℕ) (hz : z = 1 ∨ z = 2) (D : ℕ → ℕ) (u : ℕ) (A : ℤ) (s : MState)
    (hkd : D 0 ≤ k) (hA : 1 ≤ A) (hrd : ∀ i ≤ 3 * k, s.intMem (A + i) = D i)
    (hb : ∀ r < D 0, s.intMem (zb k z - r) = bit u r)
    (h431 : s.core.ptrs 431 = D 0) (h10 : s.core.ptrs 10 = 0) (t0 : MState)
    (h0 : RInv k z D u A s 0 t0) :
    Runs (.loop 431 460 rBody) t0 (fun s' => ∃ sT, RInv k z D u A s (D 0) sT ∧ s' = tick sT)
      (10 * D 0 + 16 * (Lp u (D 0)).length + 1) := by
  have hzb : zb k z ≤ -10 - (4 * k + 8) := by
    rcases hz with rfl | rfl <;> simp [zb] <;> linarith
  have hz0 : zb k 0 = -10 := by simp [zb]
  rw [← cost_sum u (D 0)]
  refine Runs.loopV (RInv k z D u A s) (D 0) (fun j => if bit u j = 1 then 24 else 8)
    (fun r hr t ht => ?_) (fun t ht => ?_) t0 h0
  swap
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, t460, tp, -⟩ := ht
    rw [t460, tp 431 (by omega), h431]
  obtain ⟨t435, t436, t437, t453, t454, t455, t456, t457, t458, t459, t460, tp, tv, tw, tm, tr⟩ := ht
  have hc : (Lp u r).length ≤ r := Lp_len_le u r
  have t10 : t.core.ptrs 10 = 0 := (tp 10 (by omega)).trans h10
  have t431 : t.core.ptrs 431 = D 0 := (tp 431 (by omega)).trans h431
  refine ⟨by rw [t431, t460]; push_cast; omega, ?_⟩
  have hbit : t.intMem (t.core.ptrs 459) = bit u r := by
    rw [t459, tw _ (fun m hm => by omega), hb r hr]
  have hrec : ∀ i, i ≤ 3 * k → t.intMem (A + i) = D i := fun i hi => by
    rw [tw _ (fun m hm => by omega), hrd i hi]
  have v1 : t.intMem (t.core.ptrs 453) = D (1 + r) := by
    rw [t453, show A + 1 + (r : ℤ) = A + ((1 + r : ℕ) : ℤ) by push_cast; ring, hrec _ (by omega)]
  have v2 : t.intMem (t.core.ptrs 454) = D (1 + k + r) := by
    rw [t454, show A + 1 + k + (r : ℤ) = A + ((1 + k + r : ℕ) : ℤ) by push_cast; ring, hrec _ (by omega)]
  have v3 : t.intMem (t.core.ptrs 455) = D (1 + 2 * k + r) := by
    rw [t455, show A + 1 + 2 * k + (r : ℤ) = A + ((1 + 2 * k + r : ℕ) : ℤ) by push_cast; ring,
      hrec _ (by omega)]
  simp only [rBody, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by split_ifs <;> omega)
  by_cases hk : bit u r = 1
  · rw [if_pos hk]
    have hL : Lp u (r + 1) = Lp u r ++ [r] := by rw [Lp_succ, if_pos hk]
    set t1 := ains (.integerLoad 461 459) (tick t) with ht1
    refine Runs.seq_pred (c1 := 18) (Q := fun v => ∃ w, RC (tick t1) w ∧ v = tick w)
      (Runs.ite_f ?_ ((rCopy_run (tick t1) ?_ ?_ ?_ ?_).mono (fun w hw => ⟨w, hw, rfl⟩) le_rfl))
      (fun v hv => ?_) (by omega)
    · simp [ht1, Function.update_apply, hbit, hk, t10]
    · simp [ht1, Function.update_apply, t10]
    · simp [ht1, Function.update_apply, t454, t456]; omega
    · simp [ht1, Function.update_apply, t455, t456]; omega
    · simp [ht1, Function.update_apply, t455, t457]; omega
    obtain ⟨w, ⟨wi, w435, w436, w437, w456, w457, w458, wp, wm, wr⟩, rfl⟩ := hv
    simp only [ht1, tick_ptrs, tick_intMem, tick_mem, tick_regs, ild, ains_iload, Function.update_apply]
      at wi w435 w436 w437 w456 w457 w458 wp wm wr
    simp only [show (453:ℕ) ≠ 461 by norm_num, show (454:ℕ) ≠ 461 by norm_num,
      show (455:ℕ) ≠ 461 by norm_num, show (456:ℕ) ≠ 461 by norm_num, show (457:ℕ) ≠ 461 by norm_num,
      show (458:ℕ) ≠ 461 by norm_num, show (435:ℕ) ≠ 461 by norm_num, show (436:ℕ) ≠ 461 by norm_num,
      show (437:ℕ) ≠ 461 by norm_num, if_false, v1, v2, v3, t435, t436, t437, t456, t457, t458] at wi w435 w436 w437 w456 w457 w458
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.last (by trivial) ?_ (by omega)
    have wq : ∀ q, q ≠ 435 → q ≠ 436 → q ≠ 437 → q ≠ 456 → q ≠ 457 → q ≠ 458 → q ≠ 462 → q ≠ 461 →
        w.core.ptrs q = t.core.ptrs q := fun q h1 h2 h3 h4 h5 h6 h7 h8 => by
      have := wp q h1 h2 h3 h4 h5 h6 h7; simpa [h8] using this
    have hlen : ((Lp u (r + 1)).length : ℤ) = (Lp u r).length + 1 := by rw [hL]; simp
    simp only [pin, pde, ains_pinc, ains_pdec, tick_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, fun m hm => ?_, fun a ha => ?_,
      by simp [wm, tm], by simp [wr, tr]⟩
    · rw [hlen]; simp [Function.update_apply, w435]
    · have e : (∀ x ∈ Lp u (r + 1), D (1 + k + x) = 0) ↔
          ((∀ x ∈ Lp u r, D (1 + k + x) = 0) ∧ D (1 + k + r) = 0) := by
        rw [hL]; simp [or_imp, forall_and]
      simp only [Function.update_apply]; simp only [w436, e]
      by_cases h1 : D (1 + k + r) = 0 <;> by_cases h2 : ∀ x ∈ Lp u r, D (1 + k + x) = 0 <;> simp [h1, h2]
    · have e : (∀ x ∈ Lp u (r + 1), D (1 + 2 * k + x) = 0) ↔
          ((∀ x ∈ Lp u r, D (1 + 2 * k + x) = 0) ∧ D (1 + 2 * k + r) = 0) := by
        rw [hL]; simp [or_imp, forall_and]
      simp only [Function.update_apply]; simp only [w437, e]
      by_cases h1 : D (1 + 2 * k + r) = 0 <;> by_cases h2 : ∀ x ∈ Lp u r, D (1 + 2 * k + x) = 0 <;> simp [h1, h2]
    · simp [Function.update_apply, wq 453 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), t453]; ring
    · simp [Function.update_apply, wq 454 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), t454]; ring
    · simp [Function.update_apply, wq 455 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), t455]; ring
    · rw [hlen]; simp [Function.update_apply, w456]; ring
    · rw [hlen]; simp [Function.update_apply, w457]; ring
    · rw [hlen]; simp [Function.update_apply, w458]; ring
    · simp [Function.update_apply, wq 459 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), t459]; ring
    · simp [Function.update_apply, wq 460 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), t460]
    · have : q ≠ 435 ∧ q ≠ 436 ∧ q ≠ 437 ∧ q ≠ 453 ∧ q ≠ 454 ∧ q ≠ 455 ∧ q ≠ 456 ∧ q ≠ 457 ∧ q ≠ 458 ∧
          q ≠ 459 ∧ q ≠ 460 ∧ q ≠ 461 ∧ q ≠ 462 := by omega
      simp [Function.update_apply, this, wq q this.1 this.2.1 this.2.2.1 this.2.2.2.2.2.2.1
        this.2.2.2.2.2.2.2.1 this.2.2.2.2.2.2.2.2.1 this.2.2.2.2.2.2.2.2.2.2.2.2 this.2.2.2.2.2.2.2.2.2.2.2.1,
        tp q hq]
    · have hk1 : 1 ≤ k := by omega
      have hm' : m < (Lp u r).length + 1 := by rw [hL] at hm; simpa using hm
      clear hm
      simp only [wi, hL]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with hlt | heq
      · rw [getD_append_lt _ _ _ hlt]
        obtain ⟨e1, e2, e3⟩ := tv m hlt
        refine ⟨?_, ?_, ?_⟩
        · rw [upd3_ne]; exact e1; all_goals omega
        · rw [upd3_ne]; exact e2; all_goals omega
        · rw [upd3_ne]; exact e3; all_goals omega
      · subst heq
        rw [getD_append_len]
        refine ⟨?_, ?_, ?_⟩
        · rw [upd3_a]; all_goals omega
        · rw [upd3_b]; omega
        · rw [upd3_c]
    · have hlen' : (Lp u (r + 1)).length = (Lp u r).length + 1 := by rw [hL]; simp
      obtain ⟨a1, a2, a3⟩ := ha (Lp u r).length (by rw [hlen']; exact Nat.lt_succ_self _)
      simp only [wi]
      rw [upd3_ne _ _ _ _ _ _ _ _ a1 a2 a3]
      exact tw a (fun m hm => ha m (by rw [hlen']; omega))
  · have hb0 : bit u r = 0 := by have := bit_lt u r; omega
    rw [if_neg hk]
    have hL : Lp u (r + 1) = Lp u r := by rw [Lp_succ, if_neg hk]; simp
    refine Runs.seq_pred (c1 := 2) (Runs.ite_t ?_ (Runs.last (by trivial) rfl le_rfl))
      (fun v hv => ?_) (by omega)
    · simp [Function.update_apply, hbit, hb0, t10]
    subst hv
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.last (by trivial) ?_ (by omega)
    unfold RInv; rw [hL]
    simp only [pin, pde, skp, pcp, ild, ains_pinc, ains_pdec, ains_pcopy, ains_iload, tick_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, fun m hm => ?_, fun a ha => ?_,
      by simp [tm], by simp [tr]⟩
    · simp [Function.update_apply, t435]
    · simp [Function.update_apply, t436]
    · simp [Function.update_apply, t437]
    · simp [Function.update_apply, t453]; ring
    · simp [Function.update_apply, t454]; ring
    · simp [Function.update_apply, t455]; ring
    · simp [Function.update_apply, t456]
    · simp [Function.update_apply, t457]
    · simp [Function.update_apply, t458]
    · simp [Function.update_apply, t459]; ring
    · simp [Function.update_apply, t460]
    · have : q ≠ 453 ∧ q ≠ 454 ∧ q ≠ 455 ∧ q ≠ 459 ∧ q ≠ 460 ∧ q ≠ 461 := by omega
      rw [← tp q hq]
      by_cases h0 : q = 0 <;> simp [Function.update_apply, this, h0]
    · simpa using tv m hm
    · simpa using tw a ha
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma keepL_eq (D : ℕ → ℕ) (u : ℕ) : keepL D (fun r => bit u r == 1) = Lp u (D 0) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma getD_eq (L : List ℕ) (r : ℕ) (hr : r < L.length) : L.getD r 0 = L[r] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma restrD_zero (k : ℕ) (D : ℕ → ℕ) (u : ℕ) : restrD k D u 0 = (Lp u (D 0)).length := by
  simp [restrD, compD, keepL_eq]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma restrD_l1 (k : ℕ) (D : ℕ → ℕ) (u : ℕ) (hc : (Lp u (D 0)).length ≤ k) (r : ℕ)
    (hr : r < (Lp u (D 0)).length) : restrD k D u (1 + k + r) = D (1 + k + (Lp u (D 0)).getD r 0) := by
  simp only [restrD, compD, keepL_eq]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp [show 1 + k + r - 1 - k = r by omega, hr]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma restrD_l2 (k : ℕ) (D : ℕ → ℕ) (u : ℕ) (hc : (Lp u (D 0)).length ≤ k) (r : ℕ)
    (hr : r < (Lp u (D 0)).length) :
    restrD k D u (1 + 2 * k + r) = D (1 + 2 * k + (Lp u (D 0)).getD r 0) := by
  simp only [restrD, compD, keepL_eq]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp [show 1 + 2 * k + r - 1 - 2 * k = r by omega, hr]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma l1Z_iffA (k : ℕ) (D : ℕ → ℕ) (u : ℕ) (hc : (Lp u (D 0)).length ≤ k) :
    l1Z k (restrD k D u) = true ↔ ∀ x ∈ Lp u (D 0), D (1 + k + x) = 0 := by
  simp only [l1Z, List.all_eq_true, List.mem_range, beq_iff_eq, restrD_zero]
  constructor
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    have := h r hr
    rw [restrD_l1 k D u hc r hr, getD_eq _ _ hr] at this
    exact this
  · intro h r hr
    rw [restrD_l1 k D u hc r hr, getD_eq _ _ hr]
    exact h _ (List.getElem_mem hr)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma l2Z_iff (k : ℕ) (D : ℕ → ℕ) (u : ℕ) (hc : (Lp u (D 0)).length ≤ k) :
    l2Z k (restrD k D u) = true ↔ ∀ x ∈ Lp u (D 0), D (1 + 2 * k + x) = 0 := by
  simp only [l2Z, List.all_eq_true, List.mem_range, beq_iff_eq, restrD_zero]
  constructor
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    have := h r hr
    rw [restrD_l2 k D u hc r hr, getD_eq _ _ hr] at this
    exact this
  · intro h r hr
    rw [restrD_l2 k D u hc r hr, getD_eq _ _ hr]
    exact h _ (List.getElem_mem hr)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma restr_cells (k : ℕ) (D : ℕ → ℕ) (u : ℕ) (F : ℤ → ℤ)
    (hF0 : F (zb k 0) = (Lp u (D 0)).length)
    (hFv : ∀ m < (Lp u (D 0)).length, F (zb k 0 - 1 - m) = D (1 + (Lp u (D 0)).getD m 0) ∧
      F (zb k 0 - 1 - k - m) = D (1 + k + (Lp u (D 0)).getD m 0) ∧
      F (zb k 0 - 1 - 2 * k - m) = D (1 + 2 * k + (Lp u (D 0)).getD m 0))
    (hFz : ∀ m, (Lp u (D 0)).length ≤ m → m < k → F (zb k 0 - 1 - m) = 0 ∧
      F (zb k 0 - 1 - k - m) = 0 ∧ F (zb k 0 - 1 - 2 * k - m) = 0) :
    ∀ i ≤ 3 * k, F (zb k 0 - i) = restrD k D u i := by
  intro i hi
  rw [← keepL_eq] at hF0 hFv hFz
  simp only [restrD, compD]
  by_cases h0 : i = 0
  · subst h0; simp [hF0]
  rw [if_neg h0]
  by_cases h1 : i ≤ k
  · rw [if_pos h1]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show zb k 0 - ((m + 1 : ℕ) : ℤ) = zb k 0 - 1 - m by push_cast; ring]
    by_cases hm : m < (keepL D (fun r => bit u r == 1)).length
    · rw [if_pos hm]; exact (hFv m hm).1
    · rw [if_neg hm]; exact_mod_cast (hFz m (by omega) (by omega)).1
  rw [if_neg h1]
  by_cases h2 : i ≤ 2 * k
  · rw [if_pos h2]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 + k := ⟨i - 1 - k, by omega⟩
    rw [show m + 1 + k - 1 - k = m by omega]
    rw [show zb k 0 - ((m + 1 + k : ℕ) : ℤ) = zb k 0 - 1 - k - m by push_cast; ring]
    by_cases hm : m < (keepL D (fun r => bit u r == 1)).length
    · rw [if_pos hm]; exact (hFv m hm).2.1
    · rw [if_neg hm]; exact_mod_cast (hFz m (by omega) (by omega)).2.1
  rw [if_neg h2]
  rw [if_pos hi]
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 + 2 * k := ⟨i - 1 - 2 * k, by omega⟩
  rw [show m + 1 + 2 * k - 1 - 2 * k = m by omega]
  rw [show zb k 0 - ((m + 1 + 2 * k : ℕ) : ℤ) = zb k 0 - 1 - 2 * k - m by push_cast; ring]
  by_cases hm : m < (keepL D (fun r => bit u r == 1)).length
  · rw [if_pos hm]; exact (hFv m hm).2.2
  · rw [if_neg hm]; exact_mod_cast (hFz m (by omega) (by omega)).2.2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
theorem zFill_run (k c : ℕ) (hc : c ≤ k) (s : MState) (h10 : s.core.ptrs 10 = 0)
    (h46 : s.core.ptrs 46 = k) (h463 : s.core.ptrs 463 = c) (h456 : s.core.ptrs 456 = zb k 0 - 1 - c)
    (h457 : s.core.ptrs 457 = zb k 0 - 1 - k - c) (h458 : s.core.ptrs 458 = zb k 0 - 1 - 2 * k - c) :
    Runs (zFill 456 457 458 463) s (fun s' =>
      (∀ m, c ≤ m → m < k → s'.intMem (zb k 0 - 1 - m) = 0 ∧ s'.intMem (zb k 0 - 1 - k - m) = 0 ∧
        s'.intMem (zb k 0 - 1 - 2 * k - m) = 0) ∧
      (∀ w, (∀ m, c ≤ m → m < k → w ≠ zb k 0 - 1 - m ∧ w ≠ zb k 0 - 1 - k - m ∧
        w ≠ zb k 0 - 1 - 2 * k - m) → s'.intMem w = s.intMem w) ∧
      (∀ q, q ≠ 456 → q ≠ 457 → q ≠ 458 → q ≠ 463 → s'.core.ptrs q = s.core.ptrs q) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs) ((k - c) * 9 + 1) := by
  classical
  let Z : ℕ → ℤ → Prop := fun i w => ∃ m, c ≤ m ∧ m < c + i ∧
    (w = zb k 0 - 1 - m ∨ w = zb k 0 - 1 - k - m ∨ w = zb k 0 - 1 - 2 * k - m)
  let Inv : ℕ → MState → Prop := fun i t =>
    t.core.ptrs 463 = c + i ∧ t.core.ptrs 456 = zb k 0 - 1 - (c + i) ∧
    t.core.ptrs 457 = zb k 0 - 1 - k - (c + i) ∧ t.core.ptrs 458 = zb k 0 - 1 - 2 * k - (c + i) ∧
    (∀ q, q ≠ 456 → q ≠ 457 → q ≠ 458 → q ≠ 463 → t.core.ptrs q = s.core.ptrs q) ∧
    (∀ w, t.intMem w = if Z i w then 0 else s.intMem w) ∧
    t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs
  refine (Runs.loop Inv (k - c) 7 (fun i hi t ht => ⟨?_, ?_⟩) (fun t ht => ?_) s ?_).mono
    (fun u hu => ?_) le_rfl
  · obtain ⟨t463, -, -, -, tp, -⟩ := ht
    rw [tp 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h46, t463]; push_cast; omega
  · obtain ⟨t463, t456, t457, t458, tp, ti, tm, tr⟩ := ht
    have t10 : t.core.ptrs 10 = 0 := (tp 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h10
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    simp only [B.sq, Stmt2.fin, ist, pde, pin, ains_istore, ains_pdec, ains_pinc, tick_eq]
    refine ⟨?_, ?_, ?_, ?_, fun q h1 h2 h3 h4 => ?_, fun w => ?_, by simp [tm], by simp [tr]⟩
    · simp [Function.update_apply, t463]; ring
    · simp [Function.update_apply, t456]; ring
    · simp [Function.update_apply, t457]; ring
    · simp [Function.update_apply, t458]; ring
    · simp [Function.update_apply, h1, h2, h3, h4, tp q h1 h2 h3 h4]
    · simp only [Function.update_apply, t10, t456, t457, t458, show (457:ℕ) ≠ 456 by norm_num,
        show (458:ℕ) ≠ 456 by norm_num, show (458:ℕ) ≠ 457 by norm_num, if_false]
      have hZ : Z (i + 1) w ↔ Z i w ∨ w = zb k 0 - 1 - (c + i) ∨ w = zb k 0 - 1 - k - (c + i) ∨
          w = zb k 0 - 1 - 2 * k - (c + i) := by
        constructor
        · rintro ⟨m, h1, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < c + i + 1 by omega) with h | h
          · exact Or.inl ⟨m, h1, h, h3⟩
          · subst h; right; push_cast at h3; exact h3
        · rintro (⟨m, h1, h2, h3⟩ | h | h | h)
          · exact ⟨m, h1, by omega, h3⟩
          · exact ⟨c + i, by omega, by omega, Or.inl (by push_cast; exact h)⟩
          · exact ⟨c + i, by omega, by omega, Or.inr (Or.inl (by push_cast; exact h))⟩
          · exact ⟨c + i, by omega, by omega, Or.inr (Or.inr (by push_cast; exact h))⟩
      by_cases e3 : w = zb k 0 - 1 - 2 * k - (c + i)
      · rw [if_pos e3, if_pos (hZ.2 (Or.inr (Or.inr (Or.inr e3))))]
      rw [if_neg e3]
      by_cases e2 : w = zb k 0 - 1 - k - (c + i)
      · rw [if_pos e2, if_pos (hZ.2 (Or.inr (Or.inr (Or.inl e2))))]
      rw [if_neg e2]
      by_cases e1 : w = zb k 0 - 1 - (c + i)
      · rw [if_pos e1, if_pos (hZ.2 (Or.inr (Or.inl e1)))]
      rw [if_neg e1, ti w]
      by_cases hz : Z i w
      · rw [if_pos hz, if_pos (hZ.2 (Or.inl hz))]
      · rw [if_neg hz, if_neg]
        intro h; rcases hZ.1 h with h | h | h | h
        · exact hz h
        · exact e1 h
        · exact e2 h
        · exact e3 h
  · obtain ⟨t463, -, -, -, tp, -⟩ := ht
    rw [tp 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h46, t463]; push_cast; omega
  · refine ⟨by simp [h463], by simp [h456], by simp [h457], by simp [h458], fun q _ _ _ _ => rfl,
      fun w => ?_, rfl, rfl⟩
    rw [if_neg]; rintro ⟨m, h1, h2, -⟩; omega
  · obtain ⟨sT, ⟨-, -, -, -, tp, ti, tm, tr⟩, rfl⟩ := hu
    refine ⟨fun m h1 h2 => ?_, fun w hw => ?_, fun q h1 h2 h3 h4 => by rw [tick_ptrs, tp q h1 h2 h3 h4],
      by rw [tick_mem, tm], by rw [tick_regs, tr]⟩
    · simp only [tick_intMem, ti]
      refine ⟨if_pos ⟨m, h1, by omega, Or.inl rfl⟩, if_pos ⟨m, h1, by omega, Or.inr (Or.inl rfl)⟩,
        if_pos ⟨m, h1, by omega, Or.inr (Or.inr rfl)⟩⟩
    · rw [tick_intMem, ti, if_neg]
      rintro ⟨m, h1, h2, h3⟩
      obtain ⟨a1, a2, a3⟩ := hw m h1 (by omega)
      rcases h3 with h | h | h
      · exact a1 h
      · exact a2 h
      · exact a3 h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
set_option maxHeartbeats 1000000 in
theorem RESTR_run_fix (k n z : ℕ) (hn : 1 ≤ n) (hz : z = 1 ∨ z = 2) (s : MState) (p : ℤ) (hp : 0 ≤ p)
    (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (hrec : RecMem n k s.intMem p) (h410 : s.core.ptrs 410 = recA k p j)
    (h431 : s.core.ptrs 431 = Dseq k n j 0) (h46 : s.core.ptrs 46 = k) (h10 : s.core.ptrs 10 = 0) (u : ℕ)
    (hb : ∀ r < Dseq k n j 0, s.intMem (zb k z - r) = bit u r) :
    ∃ s' m, Exec2 (RESTR k z) s s' m ∧ m ≤ 30 * k + 30 ∧
      (∀ i ≤ 3 * k, s'.intMem (zb k 0 - i) = restrD k (Dseq k n j) u i) ∧
      s'.core.ptrs 435 = restrD k (Dseq k n j) u 0 ∧
      s'.core.ptrs 436 = (if l1Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      s'.core.ptrs 437 = (if l2Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      (∀ w, (∀ i ≤ 3 * k, w ≠ zb k 0 - i) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, (q < 435 ∨ (437 < q ∧ q < 453) ∨ 464 < q) → s'.core.ptrs q = s.core.ptrs q := by
  classical
  set D := Dseq k n j with hDdef
  have hR : InRange k n D := Dseq_inRange k n hn j
  have hd : D 0 ≤ k := by have := hR 0 (by omega); simp [Rec.rad] at this; omega
  set A := recA k p j with hAdef
  have hA : 1 ≤ A := by
    have : 0 ≤ (j : ℤ) * (3 * k + 3) := by positivity
    simp only [hAdef, recA]; linarith
  have hrd : ∀ i ≤ 3 * k, s.intMem (A + i) = D i := fun i hi => rec_cells s.intMem p hrec j hj hv i hi
  have hcL : (Lp u (D 0)).length ≤ D 0 := Lp_len_le _ _
  set c := (Lp u (D 0)).length with hcdef
  refine Runs.toEx ?_
  simp only [RESTR, B.sq]
  iterate 12 refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (rLoop_run k z hz D u A s hd hA hrd hb h431 h10 _ ?_) (fun sL hL => ?_)
    (by omega)
  · unfold RInv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, fun m hm => ?_, fun w _ => by simp,
      by simp, by simp⟩
    · simp [Lp]
    · simp [Lp]
    · simp [Lp]
    · simp [Function.update_apply, h410]
    · simp [Function.update_apply, h410, h46]
    · simp [Function.update_apply, h410, h46]; ring
    · simp [Function.update_apply, Lp]
    · simp [Function.update_apply, Lp]
    · simp [Function.update_apply, Lp]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · have : q ≠ 435 ∧ q ≠ 436 ∧ q ≠ 437 ∧ q ≠ 453 ∧ q ≠ 454 ∧ q ≠ 455 ∧ q ≠ 456 ∧ q ≠ 457 ∧ q ≠ 458 ∧
          q ≠ 459 ∧ q ≠ 460 := by omega
      simp [Function.update_apply, this]
    · simp [Lp] at hm
  obtain ⟨sT, ⟨t435, t436, t437, -, -, -, t456, t457, t458, -, -, tp, tv, tw, tm, tr⟩, rfl⟩ := hL
  rw [← hcdef] at t435 t456 t457 t458 tv tw
  have hck : c ≤ k := by omega
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (zFill_run k c hck _ ?_ ?_ ?_ ?_ ?_ ?_) (fun sZ hZ => ?_) (by omega)
  · simp [Function.update_apply, tp 10 (by omega), h10]
  · simp [Function.update_apply, tp 46 (by omega), h46]
  · simp [Function.update_apply, t435]
  · simp [Function.update_apply, t456]
  · simp [Function.update_apply, t457]
  · simp [Function.update_apply, t458]
  obtain ⟨zz, zw, zp, zm, zr⟩ := hZ
  simp only [pcp, ains_pcopy, tick_intMem, tick_ptrs, tick_mem, tick_regs] at zz zw zp zm zr
  have z435 : sZ.core.ptrs 435 = c := by
    rw [zp 435 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp [Function.update_apply, t435]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.last (by trivial) ?_ (by omega)
  simp only [ps, ist, ains_pset, ains_istore]
  simp only [Function.update_self, Function.update_of_ne (show (435:ℕ) ≠ 464 by norm_num),
    Function.update_of_ne (show (436:ℕ) ≠ 464 by norm_num), Function.update_of_ne (show (437:ℕ) ≠ 464 by norm_num)]
  have hF : ∀ w, w ≠ zb k 0 → Function.update sZ.intMem (zb k 0) (sZ.core.ptrs 435) w = sZ.intMem w :=
    fun w hw => Function.update_of_ne hw _ _
  refine ⟨?_, ?_, ?_, ?_, fun w hw => ?_, by simp [zm, tm], by simp [zr, tr], fun q hq => ?_⟩
  · refine restr_cells k D u _ (by rw [z435, hcdef, Function.update_self]) (fun m hm => ?_) (fun m h1 h2 => ?_)
    · obtain ⟨e1, e2, e3⟩ := tv m hm
      have ne : ∀ m', c ≤ m' → m' < k → ∀ x : ℤ, (x = zb k 0 - 1 - m ∨ x = zb k 0 - 1 - k - m ∨
          x = zb k 0 - 1 - 2 * k - m) → x ≠ zb k 0 - 1 - m' ∧ x ≠ zb k 0 - 1 - k - m' ∧
          x ≠ zb k 0 - 1 - 2 * k - m' := by
        intro m' h1 h2 x hx; rcases hx with rfl | rfl | rfl <;> omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hF _ (by omega), zw _ (fun m' h1 h2 => ne m' h1 h2 _ (Or.inl rfl))]; exact e1
      · rw [hF _ (by omega), zw _ (fun m' h1 h2 => ne m' h1 h2 _ (Or.inr (Or.inl rfl)))]; exact e2
      · rw [hF _ (by omega), zw _ (fun m' h1 h2 => ne m' h1 h2 _ (Or.inr (Or.inr rfl)))]; exact e3
    · obtain ⟨e1, e2, e3⟩ := zz m h1 h2
      exact ⟨by rw [hF _ (by omega)]; exact e1, by rw [hF _ (by omega)]; exact e2,
        by rw [hF _ (by omega)]; exact e3⟩
  · rw [restrD_zero, z435, hcdef]
  · rw [show sZ.core.ptrs 436 = sT.core.ptrs 436 by
      rw [zp 436 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp [Function.update_apply]]
    rw [t436]
    by_cases h : ∀ x ∈ Lp u (D 0), D (1 + k + x) = 0
    · rw [if_pos h, if_pos ((l1Z_iffA k D u (by omega)).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((l1Z_iffA k D u (by omega)).1 h'))]
  · rw [show sZ.core.ptrs 437 = sT.core.ptrs 437 by
      rw [zp 437 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp [Function.update_apply]]
    rw [t437]
    by_cases h : ∀ x ∈ Lp u (D 0), D (1 + 2 * k + x) = 0
    · rw [if_pos h, if_pos ((l2Z_iff k D u (by omega)).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((l2Z_iff k D u (by omega)).1 h'))]
  · have w0 : w ≠ zb k 0 := by have := hw 0 (by omega); simpa using this
    have hz3 : ∀ m < k, w ≠ zb k 0 - 1 - m ∧ w ≠ zb k 0 - 1 - k - m ∧ w ≠ zb k 0 - 1 - 2 * k - m := by
      intro m hm
      refine ⟨?_, ?_, ?_⟩
      · have := hw (1 + m) (by omega); push_cast at this; convert this using 1; ring
      · have := hw (1 + k + m) (by omega); push_cast at this; convert this using 1; ring
      · have := hw (1 + 2 * k + m) (by omega); push_cast at this; convert this using 1; ring
    simp only [Function.update_apply, if_neg w0]
    rw [zw w (fun m _ h2 => hz3 m h2)]
    exact tw w (fun m hm => hz3 m (by omega))
  · have : q ≠ 456 ∧ q ≠ 457 ∧ q ≠ 458 ∧ q ≠ 463 ∧ q ≠ 464 := by omega
    simp only [Function.update_apply, if_neg this.2.2.2.2]
    rw [zp q this.1 this.2.1 this.2.2.1 this.2.2.2.1]
    simp [Function.update_apply, this.2.2.2.1, tp q (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem RESTR_run (k n z : ℕ) (hn : 1 ≤ n) (hz : z = 1 ∨ z = 2) (s : MState) (p : ℤ) (hp : 0 ≤ p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (hrec : RecMem n k s.intMem p) (h410 : s.core.ptrs 410 = recA k p j)
    (h431 : s.core.ptrs 431 = Dseq k n j 0) (h46 : s.core.ptrs 46 = k) (h10 : s.core.ptrs 10 = 0) (u : ℕ)
    (hb : ∀ r < Dseq k n j 0, s.intMem (zb k z - r) = bit u r) :
    ∃ s' m, Exec2 (RESTR k z) s s' m ∧ m ≤ 30 * k + 30 ∧
      (∀ i ≤ 3 * k, s'.intMem (zb k 0 - i) = restrD k (Dseq k n j) u i) ∧
      s'.core.ptrs 435 = restrD k (Dseq k n j) u 0 ∧
      s'.core.ptrs 436 = (if l1Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      s'.core.ptrs 437 = (if l2Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      (∀ w, (∀ i ≤ 3 * k, w ≠ zb k 0 - i) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, (q < 435 ∨ (437 < q ∧ q < 453) ∨ 464 < q) → s'.core.ptrs q = s.core.ptrs q :=
  RESTR_run_fix k n z hn hz s p hp j hj hv hrec h410 h431 h46 h10 u hb
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_zero : compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11.PB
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
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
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
lemma restrD_zero (D : ℕ → ℕ) (w : ℕ) : restrD k D w 0 = (keepL D (fun r => bit w r == 1)).length := by
  unfold restrD; exact compD_zero _ _ _ _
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
    ∀ (k n z : ℕ) (hn : 1 ≤ n) (hz : z = 1 ∨ z = 2) (s : MState) (p : ℤ) (hp : 0 ≤ p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (hrec : RecMem n k s.intMem p) (h410 : s.core.ptrs 410 = recA k p j)
    (h431 : s.core.ptrs 431 = Dseq k n j 0) (h46 : s.core.ptrs 46 = k) (h10 : s.core.ptrs 10 = 0) (u : ℕ)
    (hb : ∀ r < Dseq k n j 0, s.intMem (zb k z - r) = bit u r),
    ∃ s' m, Exec2 (RESTR k z) s s' m ∧ m ≤ 30 * k + 30 ∧
      (∀ i ≤ 3 * k, s'.intMem (zb k 0 - i) = restrD k (Dseq k n j) u i) ∧
      s'.core.ptrs 435 = restrD k (Dseq k n j) u 0 ∧
      s'.core.ptrs 436 = (if l1Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      s'.core.ptrs 437 = (if l2Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      (∀ w, (∀ i ≤ 3 * k, w ≠ zb k 0 - i) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, (q < 435 ∨ (437 < q ∧ q < 453) ∨ 464 < q) → s'.core.ptrs q = s.core.ptrs q :=
  @LindbladStructLearn.Mach.M11.RESTR_run
end LindbladStructLearn.Mach.M11
