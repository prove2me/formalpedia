-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.PASS2_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:27.93145+00:00
-- url     : https://prove2.me/submissions/1a24fcb2-2ebc-491f-ba6b-52d41a0200ec

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_79.hex_c8.Thm_LindbladStructLearn_Mach_M11_IDXT_run
import Theorems.hex_43.hex_60.Thm_LindbladStructLearn_Mach_M11_EPP_run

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
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma recCell_valid (k n j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h
  · subst h; rfl
  · rfl
end LindbladStructLearn.Mach.A1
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
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma recA_inj (p : ℤ) (j j' : ℕ) (c c' : ℤ) (hc : 0 ≤ c) (hc' : c ≤ 3 * k + 2) (hd : 0 ≤ c') (hd' : c' ≤ 3 * k + 2)
    (h : recA k p j + c = recA k p j' + c') : j = j' ∧ c = c' := by
  unfold recA at h
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with hl | hl | hl
    · exfalso
      have : (j : ℤ) + 1 ≤ j' := by exact_mod_cast hl
      have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (j' : ℤ) * (3 * k + 3) := by
        apply mul_le_mul_of_nonneg_right this; positivity
      nlinarith
    · exact hl
    · exfalso
      have : (j' : ℤ) + 1 ≤ j := by exact_mod_cast hl
      have : ((j' : ℤ) + 1) * (3 * k + 3) ≤ (j : ℤ) * (3 * k + 3) := by
        apply mul_le_mul_of_nonneg_right this; positivity
      nlinarith
  subst hjj
  exact ⟨rfl, by linarith⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma p_lt_recA (p : ℤ) (j : ℕ) : p < recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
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
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
lemma digit_get (b : ℕ) (hb : 0 < b) : ∀ (m : ℕ) (d : ℕ → ℕ), (∀ r, d r < b) → ∀ j : ℕ,
    (∑ r ∈ Finset.range m, d r * b ^ r) / b ^ j % b = if j < m then d j else 0
  | 0, d, _, j => by simp
  | m + 1, d, hd, j => by
    rw [Finset.sum_range_succ']
    have e : ∑ r ∈ Finset.range m, d (r + 1) * b ^ (r + 1) = b * ∑ r ∈ Finset.range m, d (r + 1) * b ^ r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; rw [pow_succ']; ring
    rw [e]
    simp only [pow_zero, mul_one]
    have h0 := hd 0
    rcases j with _ | j
    · simp only [pow_zero, Nat.div_one, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, if_true]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · have hdiv : (b * ∑ r ∈ Finset.range m, d (r + 1) * b ^ r + d 0) / b =
          ∑ r ∈ Finset.range m, d (r + 1) * b ^ r := by
        rw [add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv,
        digit_get b hb m (fun r => d (r + 1)) (fun r => hd _) j]
      simp only [Nat.add_lt_add_iff_right]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma bit_lt_two (u r : ℕ) : bit u r < 2 := Nat.mod_lt _ (by norm_num)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma bit_full (r : ℕ) (hr : r < D 0) : bit (2 ^ D 0 - 1) r = 1 := by
  have hs : ∀ m, ∑ r ∈ Finset.range m, 1 * 2 ^ r = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have := Nat.one_le_two_pow (n := m)
      omega
  rw [← hs (D 0)]
  exact (digit_get 2 (by norm_num) (D 0) (fun _ => 1) (fun _ => by norm_num) r).trans (if_pos hr)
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
theorem CLR_run (k z : ℕ) (s : MState) (h10 : s.core.ptrs 10 = 0) (h46 : s.core.ptrs 46 = k) :
    ∃ s' m, Exec2 (CLR k z) s s' m ∧ m ≤ 5 * k + 10 ∧ (∀ r ≤ k, s'.intMem (zb k z - r) = 0) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k z - r) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 450 → q ≠ 451 → s'.core.ptrs q = s.core.ptrs q := by
  classical
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs 450 = zb k z - j ∧ t.core.ptrs 451 = j ∧
    (∀ q, q ≠ 450 → q ≠ 451 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.mem = s.core.mem ∧
    t.core.regs = s.core.regs ∧
    (∀ w, t.intMem w = if ∃ r < j, w = zb k z - r then 0 else s.intMem w)
  refine Runs.toEx ?_
  simp only [CLR, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (Runs.forLoop (x := 46) (y := 451) Inv k 3 (fun j t ht => ⟨?_, ht.2.1⟩)
    (fun j hj t ht => ?_) _ ?_) (fun u hu => ?_) (by norm_num; omega)
  · rw [ht.2.2.1 46 (by norm_num) (by norm_num), h46]
  · obtain ⟨t450, t451, tp, tm, tr, ti⟩ := ht
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    have t10 : t.core.ptrs 10 = 0 := (tp 10 (by norm_num) (by norm_num)).trans h10
    simp only [B.sq, Stmt2.fin, ist, pde, pin, ains_istore, ains_pdec, ains_pinc, tick_eq]
    refine ⟨?_, ?_, fun q h1 h2 => ?_, tm, tr, fun w => ?_⟩
    · simp [Function.update_apply, t450]; ring
    · simp [Function.update_apply, t451]
    · simp [Function.update_apply, h1, h2, tp q h1 h2]
    · simp only [Function.update_apply, t450, t10]
      by_cases hw : w = zb k z - j
      · rw [if_pos hw, if_pos ⟨j, by omega, hw⟩]
      · rw [if_neg hw, ti w]
        by_cases hx : ∃ r < j, w = zb k z - r
        · rw [if_pos hx, if_pos (by obtain ⟨r, hr, e⟩ := hx; exact ⟨r, by omega, e⟩)]
        · rw [if_neg hx, if_neg]
          rintro ⟨r, hr, e⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
          · exact hx ⟨r, h, e⟩
          · exact hw (by rw [e, h])
  · refine ⟨by simp, by simp, fun q h1 h2 => by simp [h1, h2], rfl, rfl, fun w => by simp⟩
  · obtain ⟨sT, ⟨t450, t451, tp, tm, tr, ti⟩, rfl⟩ := hu
    refine Runs.last (by trivial) ?_ (by omega)
    have t10 : sT.core.ptrs 10 = 0 := (tp 10 (by norm_num) (by norm_num)).trans h10
    simp only [ist, ains_istore, tick_eq]
    refine ⟨fun r hr => ?_, fun w hw => ?_, tm, tr, fun q h1 h2 => tp q h1 h2⟩
    · simp only [Function.update_apply, t450, t10]
      rcases Nat.lt_or_ge r k with h | h
      · have : zb k z - (r : ℤ) ≠ zb k z - k := by omega
        rw [if_neg this, ti, if_pos ⟨r, h, rfl⟩]
      · have : r = k := by omega
        subst this; simp
    · simp only [Function.update_apply, t450]
      rw [if_neg (hw k le_rfl), ti, if_neg]
      rintro ⟨r, hr, e⟩; exact hw r hr.le e
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma dig_zero (B x : ℕ) : dig B x 0 = x % B := by simp [dig]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma dig_succ (B x r : ℕ) : dig B x (r + 1) = dig B (x / B) r := by
  unfold dig; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma dig_inc (B : ℕ) (hB : 2 ≤ B) : ∀ (m x : ℕ), (∀ r < m, dig B x r = B - 1) → dig B x m < B - 1 →
    ∀ r, dig B (x + 1) r = if r < m then 0 else if r = m then dig B x m + 1 else dig B x r := by
  intro m
  induction m with
  | zero =>
    intro x _ hm r
    rw [dig_zero] at hm
    have hBp : 0 < B := by omega
    have e : x + 1 = B * (x / B) + (x % B + 1) := by have := Nat.div_add_mod x B; omega
    have hx : (x + 1) / B = x / B := by
      rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ hBp, Nat.div_eq_of_lt (by omega), zero_add]
    rcases r with _ | r
    · simp only [lt_irrefl, if_false, if_true, dig_zero]
      rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [Nat.not_lt_zero, if_false, show r + 1 ≠ 0 by omega, dig_succ, hx]
  | succ m ih =>
    intro x hr hm r
    have h0 := hr 0 (by omega)
    rw [dig_zero] at h0
    have hx : (x + 1) / B = x / B + 1 := by
      have := Nat.div_add_mod x B
      have e : x + 1 = B * (x / B + 1) := by rw [h0] at this; zify [show 1 ≤ B by omega] at this ⊢; linarith
      rw [e, Nat.mul_div_cancel_left _ (by omega)]
    have hr' : ∀ r < m, dig B (x / B) r = B - 1 := fun r h => by rw [← dig_succ]; exact hr _ (by omega)
    have hm' : dig B (x / B) m < B - 1 := by rw [← dig_succ]; exact hm
    rcases r with _ | r
    · simp only [show 0 < m + 1 by omega, if_true, dig_zero]
      have := Nat.div_add_mod x B
      have e : x + 1 = B * (x / B + 1) := by rw [h0] at this; zify [show 1 ≤ B by omega] at this ⊢; linarith
      rw [e]; simp
    · rw [dig_succ, hx, ih (x / B) hr' hm' r, dig_succ, dig_succ]
      simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma mod_all (B : ℕ) (hB : 1 ≤ B) : ∀ (n x : ℕ), (∀ r < n, dig B x r = B - 1) → x % B ^ n = B ^ n - 1 := by
  intro n
  induction n with
  | zero => intro x _; simp [Nat.mod_one]
  | succ n ih =>
    intro x h
    have h0 := h 0 (by omega); rw [dig_zero] at h0
    have h1 := ih (x / B) (fun r hr => by rw [← dig_succ]; exact h _ (by omega))
    rw [pow_succ, mul_comm, Nat.mod_mul, h0, h1]
    have : 1 ≤ B ^ n := Nat.one_le_pow _ _ hB
    zify [hB, this, Nat.one_le_pow (n+1) B hB, show 1 ≤ B * B ^ n from Nat.one_le_iff_ne_zero.2 (by positivity)]
    ring
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma exists_low (B : ℕ) (hB : 2 ≤ B) (k x : ℕ) (hx : x + 1 < B ^ (k + 1)) :
    ∃ m ≤ k, (∀ r < m, dig B x r = B - 1) ∧ dig B x m < B - 1 := by
  classical
  have hex : ∃ m, dig B x m < B - 1 ∧ m ≤ k := by
    by_contra hc
    push Not at hc
    have hall : ∀ r < k + 1, dig B x r = B - 1 := fun r hr => by
      have := hc r; have h2 : dig B x r < B := Nat.mod_lt _ (by omega)
      have := this; by_contra hne
      exact absurd (hc r) (by intro h; have := h; omega)
    have := mod_all B (by omega) (k + 1) x hall
    have hle := Nat.mod_le x (B ^ (k + 1))
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).2, fun r hr => ?_, (Nat.find_spec hex).1⟩
  have hn := Nat.find_min hex hr
  have h2 : dig B x r < B := Nat.mod_lt _ (by omega)
  have hrk : r ≤ k := by have := (Nat.find_spec hex).2; omega
  by_contra hne
  exact hn ⟨by omega, hrk⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem carry_run (k z : ℕ) (Bs : ℕ) (hB : 2 ≤ Bs) (lim : ℕ) (hlim : (lim : ℤ) = Bs - 2)
    (s : MState) (stop : Stmt2) (hstopE : ∀ t : MState,
      (∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → t.core.ptrs q = s.core.ptrs q) → 0 ≤ t.core.ptrs 452 →
      t.core.ptrs 452 ≤ (lim : ℤ) →
      Runs stop t (fun u => u.core.ptrs 450 = 0 ∧ u.core.ptrs 451 = t.core.ptrs 451 ∧
        u.intMem = Function.update t.intMem (t.core.ptrs 451) (t.core.ptrs 452 + 1) ∧
        u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
        ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → u.core.ptrs q = t.core.ptrs q) 3)
    (X : ℕ) (hX450 : X ≠ 450) (hX451 : X ≠ 451) (hX452 : X ≠ 452)
    (h10 : s.core.ptrs 10 = 0) (hX : s.core.ptrs X = lim) (c : ℕ)
    (hc : c + 1 < Bs ^ (k + 1)) (hb : ∀ r ≤ k, s.intMem (zb k z - r) = (dig Bs c r : ℤ)) :
    ∃ s' m, Exec2 (sq [ps 450 1, ps 451 (zb k z),
        .loop 450 10 (sq [ild 452 451, .ite 452 X stop (sq [ist 451 10, pde 451])])]) s s' m ∧
      m ≤ 10 * k + 20 ∧ (∀ r ≤ k, s'.intMem (zb k z - r) = (dig Bs (c + 1) r : ℤ)) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k z - r) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → s'.core.ptrs q = s.core.ptrs q := by
  classical
  obtain ⟨m, hmk, hlow, hm⟩ := exists_low Bs hB k c hc
  have hinc := dig_inc Bs hB m c hlow hm
  let Inv : ℕ → MState → Prop := fun j t =>
    (∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.mem = s.core.mem ∧
    t.core.regs = s.core.regs ∧
    (j ≤ m → t.core.ptrs 450 = 1 ∧ t.core.ptrs 451 = zb k z - j ∧
      ∀ w, t.intMem w = if ∃ r < j, w = zb k z - r then 0 else s.intMem w) ∧
    (j = m + 1 → t.core.ptrs 450 = 0 ∧ ∀ w, t.intMem w =
      if w = zb k z - m then ((dig Bs c m + 1 : ℕ) : ℤ) else if ∃ r < m, w = zb k z - r then 0 else s.intMem w)
  refine Runs.toEx ?_
  simp only [B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.loop (x := 450) (y := 10) Inv (m + 1) 6 (fun j hj t ht => ⟨?_, ?_⟩) (fun t ht => ?_) _ ?_).mono
    (fun u hu => ?_) (by have : (m + 1) * (6 + 2) + 1 ≤ 8 * k + 9 := by nlinarith
                         omega)
  · obtain ⟨tp, -, -, hA, -⟩ := ht
    rw [(hA (by omega)).1, tp 10 (by norm_num) (by norm_num) (by norm_num), h10]; norm_num
  · obtain ⟨tp, tm, tr, hA, -⟩ := ht
    obtain ⟨t450, t451, ti⟩ := hA (by omega)
    have tX : t.core.ptrs X = lim := by rw [tp X hX450 hX451 hX452, hX]
    have t10 : t.core.ptrs 10 = 0 := by rw [tp 10 (by norm_num) (by norm_num) (by norm_num), h10]
    have hdj : t.intMem (zb k z - j) = (dig Bs c j : ℤ) := by
      rw [ti, if_neg (by rintro ⟨r, hr, e⟩; omega), hb j (by omega)]
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    set t1 := ains (.integerLoad 452 451) (tick t) with ht1
    have t1p : ∀ q, q ≠ 452 → t1.core.ptrs q = t.core.ptrs q := fun q hq => by
      simp [ht1, Function.update_apply, hq]
    have t1452 : t1.core.ptrs 452 = (dig Bs c j : ℤ) := by simp [ht1, t451, hdj]
    have t1i : t1.intMem = t.intMem := rfl
    have t1m : t1.core.mem = t.core.mem := rfl
    have t1r : t1.core.regs = t.core.regs := rfl
    rcases Nat.lt_or_ge j m with hjm | hjm
    ·
      have hd : dig Bs c j = Bs - 1 := hlow j hjm
      refine (Runs.ite_f (c := 3) ?_ ?_).mono (fun u hu => hu) (by omega)
      · rw [t1452, t1p X hX452, tX, hlim, hd]; push_cast [show 1 ≤ Bs by omega]; omega
      · refine Runs.ins_pred (by trivial) ?_ (by omega)
        refine Runs.last (by trivial) ?_ (by omega)
        simp only [ains_istore, ains_pdec, tick_eq]
        refine ⟨fun q h1 h2 h3 => ?_, tm, tr, fun _ => ⟨?_, ?_, fun w => ?_⟩, fun h => absurd h (by omega)⟩
        · simp [Function.update_apply, h1, h2, h3, t1p q h3, tp q h1 h2 h3]
        · simp [Function.update_apply, t1p 450 (by norm_num), t450]
        · simp [Function.update_apply, t1p 451 (by norm_num), t451]; ring
        · simp only [Function.update_apply, t1p 451 (by norm_num), t451, t1p 10 (by norm_num), t10, t1i]
          by_cases hw : w = zb k z - j
          · rw [if_pos hw, if_pos ⟨j, by omega, hw⟩]
          · rw [if_neg hw, ti w]
            by_cases hx : ∃ r < j, w = zb k z - r
            · rw [if_pos hx, if_pos (by obtain ⟨r, hr, e⟩ := hx; exact ⟨r, by omega, e⟩)]
            · rw [if_neg hx, if_neg]
              rintro ⟨r, hr, e⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
              · exact hx ⟨r, h, e⟩
              · exact hw (by rw [e, h])
    ·
      have hjm' : j = m := by omega
      subst hjm'
      refine (Runs.ite_t (c := 3) ?_ ?_).mono (fun u hu => hu) (by omega)
      · rw [t1452, t1p X hX452, tX, hlim]; push_cast [show 1 ≤ Bs by omega] at hm ⊢; omega
      · refine (hstopE (tick t1) (fun q h1 h2 h3 => (t1p q h3).trans (tp q h1 h2 h3))
          (by show 0 ≤ t1.core.ptrs 452; rw [t1452]; positivity) (by
          show t1.core.ptrs 452 ≤ (lim : ℤ)
          rw [t1452, hlim]; push_cast [show 1 ≤ Bs by omega] at hm ⊢; omega)).mono (fun u hu => ?_) le_rfl
        obtain ⟨u450, u451, ui, um, ur, up⟩ := hu
        refine ⟨fun q h1 h2 h3 => ?_, by rw [tick_mem, um]; exact tm, by rw [tick_regs, ur]; exact tr,
          fun h => absurd h (by omega), fun _ => ⟨by rw [tick_ptrs, u450], fun w => ?_⟩⟩
        · rw [tick_ptrs, up q h1 h2 h3]; exact (t1p q h3).trans (tp q h1 h2 h3)
        · rw [tick_intMem, ui]
          show Function.update t1.intMem (t1.core.ptrs 451) (t1.core.ptrs 452 + 1) w = _
          rw [t1p 451 (by norm_num), t451, t1452, t1i, Function.update_apply]
          by_cases hw : w = zb k z - j
          · rw [if_pos hw, if_pos hw]; push_cast; ring
          · rw [if_neg hw, if_neg hw, ti]
  · obtain ⟨tp, -, -, -, hB'⟩ := ht
    rw [(hB' rfl).1, tp 10 (by norm_num) (by norm_num) (by norm_num), h10]
  · refine ⟨fun q h1 h2 h3 => by simp [Function.update_apply, h1, h2, h3], rfl, rfl,
      fun _ => ⟨by simp, by simp, fun w => by simp⟩, fun h => absurd h (by omega)⟩
  · obtain ⟨sT, ⟨tp, tm, tr, -, hB'⟩, rfl⟩ := hu
    obtain ⟨-, ti⟩ := hB' rfl
    refine ⟨fun r hr => ?_, fun w hw => ?_, tm, tr, fun q h1 h2 h3 => tp q h1 h2 h3⟩
    · rw [tick_intMem, ti, hinc r]
      rcases lt_trichotomy r m with h | h | h
      · rw [if_neg (by omega), if_pos ⟨r, h, rfl⟩, if_pos h]; rfl
      · subst h; simp
      · rw [if_neg (by omega), if_neg (by rintro ⟨r', hr', e⟩; omega), if_neg (by omega),
          if_neg (by omega), hb r hr]
    · rw [tick_intMem, ti, if_neg (hw m hmk), if_neg]
      rintro ⟨r, hr, e⟩; exact hw r (by omega) e
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem INC_run (k z : ℕ) (s : MState) (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (u : ℕ)
    (hu : u + 1 < 2 ^ (k + 1)) (hb : ∀ r ≤ k, s.intMem (zb k z - r) = bit u r) :
    ∃ s' m, Exec2 (INC k z) s s' m ∧ m ≤ 10 * k + 20 ∧ (∀ r ≤ k, s'.intMem (zb k z - r) = bit (u + 1) r) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k z - r) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → s'.core.ptrs q = s.core.ptrs q := by
  have := carry_run k z 2 le_rfl 0 (by norm_num) s (sq [ist 451 11, ps 450 0]) (fun t tp h0 hl => by
      have t11 : t.core.ptrs 11 = 1 := by rw [tp 11 (by norm_num) (by norm_num) (by norm_num), h11]
      have e : t.core.ptrs 452 = 0 := by push_cast at hl; omega
      simp only [B.sq]
      refine Runs.ins_pred (by trivial) ?_ (by omega)
      refine Runs.last (by trivial) ?_ (by omega)
      simp only [ist, ps, ains_istore, ains_pset]
      refine ⟨by simp, by simp [Function.update_apply], ?_, by simp, by simp, fun q h1 h2 h3 => by
        simp [Function.update_apply, h1]⟩
      simp [e, t11])
    10 (by norm_num) (by norm_num) (by norm_num) h10 (by rw [h10]; rfl) u hu (fun r hr => hb r hr)
  exact this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma KUm_eq (s : ℕ) (E : ℕ → ℂ) (u : ℕ) :
    KUm s E u = if bit u 0 = 1 then E u - ∑ v ∈ Finset.range u,
      (if bit v 0 = 1 ∧ ∀ r < s, bit v r ≤ bit u r then KUm s E v * E (u - v) else 0) else 0 := by
  rw [KUm]
  split_ifs with h
  · congr 1
    rw [Finset.sum_filter]
    exact Finset.sum_attach (Finset.range u)
      (fun v => if bit v 0 = 1 ∧ ∀ r < s, bit v r ≤ bit u r then KUm s E v * E (u - v) else 0)
  · rfl
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma subBody_noloop : subBody.NoLoop := by simp [subBody, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma subBody_steps (y : MState) : subBody.steps y ≤ 9 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [subBody, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma subBody_fin (y : MState) :
    let w := subBody.fin y
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, (q < 508 ∨ 514 < q) → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 509 = y.core.ptrs 509 - 1 ∧ w.core.ptrs 510 = y.core.ptrs 510 - 1 ∧
    w.core.ptrs 511 = y.core.ptrs 511 + 1 ∧
    w.core.ptrs 508 = (if y.intMem (y.core.ptrs 510) - y.intMem (y.core.ptrs 509) ≤ y.core.ptrs 10
      then y.core.ptrs 508 else 0) := by
  intro w
  simp only [w, subBody, B.sq, Stmt2.fin]
  by_cases h : y.intMem (y.core.ptrs 510) - y.intMem (y.core.ptrs 509) ≤ y.core.ptrs 10 <;>
  · simp [Stmt2.fin, Function.update_apply, h]
    try (intro q hq; rcases hq with hq | hq <;> simp [show q ≠ 508 by omega, show q ≠ 509 by omega,
      show q ≠ 510 by omega, show q ≠ 511 by omega, show q ≠ 512 by omega, show q ≠ 513 by omega,
      show q ≠ 514 by omega] <;> (intro h0; subst h0; rfl))
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
theorem SUBCHK_run (k : ℕ) (s : MState) (sz u v : ℕ) (hs : sz ≤ k) (h431 : s.core.ptrs 431 = sz)
    (h10 : s.core.ptrs 10 = 0)
    (hu : ∀ r ≤ k, s.intMem (zb k 1 - r) = bit u r) (hv : ∀ r ≤ k, s.intMem (zb k 2 - r) = bit v r) :
    Runs (SUBCHK k) s (fun s' => s'.intMem = s.intMem ∧ s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      (∀ q, (q < 508 ∨ 514 < q) → s'.core.ptrs q = s.core.ptrs q) ∧
      s'.core.ptrs 508 = if (∀ r < sz, bit v r ≤ bit u r) then 1 else 0) (15 * k + 10) := by
  let Inv : ℕ → MState → Prop := fun r y =>
    y.intMem = s.intMem ∧ y.core.mem = s.core.mem ∧ y.core.regs = s.core.regs ∧
    (∀ q, (q < 508 ∨ 514 < q) → y.core.ptrs q = s.core.ptrs q) ∧
    y.core.ptrs 509 = zb k 1 - r ∧ y.core.ptrs 510 = zb k 2 - r ∧ y.core.ptrs 511 = r ∧
    y.core.ptrs 508 = if (∀ r' < r, bit v r' ≤ bit u r') then 1 else 0
  simp only [SUBCHK, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 431) (y := 511) Inv sz 9 (fun j y hy => ⟨?_, hy.2.2.2.2.2.2.1⟩)
    (fun j hj y hy => ?_) _ ?_).mono (fun y hy => ?_) (by omega)
  · rw [hy.2.2.2.1 431 (by norm_num)]; simp [Function.update_apply, h431]
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
    refine Runs.of_fin subBody_noloop ?_ (subBody_steps _)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := subBody_fin (tick y)
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at c1 c2 c3 c4 c5 c6 c7 c8
    simp only [Inv, tick_ptrs, tick_intMem, tick_mem, tick_regs]
    refine ⟨by rw [c1, y1], by rw [c2, y2], by rw [c3, y3], fun q hq => by rw [c4 q hq, y4 q hq], ?_, ?_, ?_, ?_⟩
    · rw [c5, y5]; push_cast; ring
    · rw [c6, y6]; push_cast; ring
    · rw [c7, y7]; push_cast; ring
    · have h10' : y.core.ptrs 10 = 0 := by rw [y4 10 (by norm_num)]; simp [Function.update_apply, h10]
      rw [c8]; simp only [y5, y6, y1, hu j (by omega), hv j (by omega), h10', y8]
      by_cases hall : ∀ r' < j, bit v r' ≤ bit u r'
      · by_cases hj' : bit v j ≤ bit u j
        · have : ∀ r' < j + 1, bit v r' ≤ bit u r' := fun r' hr' => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
            · exact hall r' h
            · exact hj'
          rw [if_pos hall, if_pos this, if_pos (by omega)]
        · have : ¬ ∀ r' < j + 1, bit v r' ≤ bit u r' := fun h => hj' (h j (by omega))
          rw [if_neg this, if_neg (by omega)]
      · have : ¬ ∀ r' < j + 1, bit v r' ≤ bit u r' := fun h => hall fun r' hr' => h r' (by omega)
        rw [if_neg hall, if_neg this]; split_ifs <;> rfl
  · refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Function.update_apply]
    rcases hq with hq | hq <;> simp [show q ≠ 508 by omega, show q ≠ 509 by omega, show q ≠ 510 by omega,
      show q ≠ 511 by omega]
  · obtain ⟨sT, ⟨y1, y2, y3, y4, -, -, -, y8⟩, rfl⟩ := hy
    exact ⟨y1, y2, y3, y4, y8⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma runs_of {st : Stmt2} {s : MState} {c : ℕ} {Q : MState → Prop}
    (h : ∃ s' m, Exec2 st s s' m ∧ m ≤ c ∧ Q s') : Runs st s Q c := h
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma VCOMP_noloop : VCOMP.NoLoop := by simp [VCOMP, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma VCOMP_steps (y : MState) : VCOMP.steps y ≤ 48 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [VCOMP, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma VCOMP_fin (y : MState) :
    let w := VCOMP.fin y
    let A := y.core.ptrs 505
    let Bq := y.core.ptrs 434 - y.core.ptrs 505 + y.core.ptrs 404
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧
    (∀ q, q ≠ 515 → q ≠ 539 → w.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, (q < 500 ∨ 526 < q) → w.core.regs q = y.core.regs q) ∧
    rC w 500 = rC y 500 - rdC y (A + 4) * rdC y Bq ∧ rC w 502 = rC y 502 - rdC y (A + 6) * rdC y (Bq + 2) := by
  intro w A Bq
  simp only [w, VCOMP, B.sq, Stmt2.fin]
  refine ⟨by simp [Stmt2.fin], by simp [Stmt2.fin], fun q h1 h2 => by simp [Stmt2.fin, Function.update_apply, h1, h2], fun q hq => ?_, ?_, ?_⟩
  · rcases hq with hq | hq <;> simp [Stmt2.fin, Function.update_apply, show q ≠ 500 by omega, show q ≠ 501 by omega,
      show q ≠ 502 by omega, show q ≠ 503 by omega, show q ≠ 516 by omega, show q ≠ 517 by omega,
      show q ≠ 518 by omega, show q ≠ 519 by omega, show q ≠ 520 by omega, show q ≠ 521 by omega,
      show q ≠ 522 by omega, show q ≠ 523 by omega, show q ≠ 524 by omega, show q ≠ 525 by omega,
      show q ≠ 526 by omega]
  · apply Complex.ext <;> simp [Stmt2.fin, rC, rdC, Function.update_apply, A, Bq, add_assoc]
  · apply Complex.ext <;> simp [Stmt2.fin, rC, rdC, Function.update_apply, A, Bq, add_assoc]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma skp_run {y : MState} {Q : MState → Prop} {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ y' : MState, y'.core.ptrs = y.core.ptrs → y'.core.regs = y.core.regs → y'.core.mem = y.core.mem →
      y'.intMem = y.intMem → Q y') : Runs skp y Q c :=
  Runs.last (by trivial) (h _ (by simp) (by simp) (by simp) (by simp)) hc
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma bit_lt_two (u r : ℕ) : bit u r < 2 := by unfold bit; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma bit_zero_of_ne {u r : ℕ} (h : ¬ bit u r = 1) : bit u r = 0 := by have := bit_lt_two u r; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
theorem VIF_run (k sz u v : ℕ) (y : MState) (a1 a2 b1 b2 : ℂ) (hs : sz ≤ k)
    (h507 : y.core.ptrs 507 = bit v 0) (h10 : y.core.ptrs 10 = 0) (h431 : y.core.ptrs 431 = sz)
    (hu : ∀ r ≤ k, y.intMem (zb k 1 - r) = bit u r) (hv : ∀ r ≤ k, y.intMem (zb k 2 - r) = bit v r)
    (hab : (bit v 0 = 1 ∧ ∀ r < sz, bit v r ≤ bit u r) →
      rdC y (y.core.ptrs 505 + 4) = a1 ∧ rdC y (y.core.ptrs 505 + 6) = a2 ∧
      rdC y (y.core.ptrs 434 - y.core.ptrs 505 + y.core.ptrs 404) = b1 ∧
      rdC y (y.core.ptrs 434 - y.core.ptrs 505 + y.core.ptrs 404 + 2) = b2) :
    Runs (.ite 507 10 skp (sq [SUBCHK k, .ite 508 10 skp VCOMP])) y (fun y' =>
      y'.intMem = y.intMem ∧ y'.core.mem = y.core.mem ∧
      (∀ q, (q < 508 ∨ 515 < q) → q ≠ 539 → y'.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, (q < 500 ∨ 526 < q) → y'.core.regs q = y.core.regs q) ∧
      rC y' 500 = rC y 500 - (if bit v 0 = 1 ∧ ∀ r < sz, bit v r ≤ bit u r then a1 * b1 else 0) ∧
      rC y' 502 = rC y 502 - (if bit v 0 = 1 ∧ ∀ r < sz, bit v r ≤ bit u r then a2 * b2 else 0))
      (15 * k + 70) := by
  by_cases hb : bit v 0 = 1
  · have hc : ¬ y.core.ptrs 507 ≤ y.core.ptrs 10 := by rw [h507, h10, hb]; norm_num
    refine (Runs.ite_f (c := 15 * k + 68) hc ?_).mono (fun _ h => h) (by omega)
    simp only [B.sq]
    refine Runs.seq_pred (SUBCHK_run k (tick y) sz u v hs h431 h10 hu hv) (fun y1 hy1 => ?_) (by omega)
    obtain ⟨d1, d2, d3, d4, d5⟩ := hy1
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at d1 d2 d3 d4 d5
    by_cases hsub : ∀ r < sz, bit v r ≤ bit u r
    · rw [if_pos hsub] at d5
      have hc2 : ¬ y1.core.ptrs 508 ≤ y1.core.ptrs 10 := by
        rw [d5, d4 10 (by omega), h10]; norm_num
      refine (Runs.ite_f (c := 15 * k + 68 - (15 * k + 10) - 2) hc2 ?_).mono (fun _ h => h) (by omega)
      refine Runs.of_fin VCOMP_noloop ?_ ((VCOMP_steps _).trans (by omega))
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := VCOMP_fin (tick y1)
      simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at e1 e2 e3 e4 e5 e6
      have r1 : ∀ w, rdC (tick y1) w = rdC y w := fun w => by simp only [rdC, tick_mem, d2]
      have q505 := d4 505 (by omega); have q434 := d4 434 (by omega); have q404 := d4 404 (by omega)
      obtain ⟨g1, g2, g3, g4⟩ := hab ⟨hb, hsub⟩
      simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs]
      refine ⟨by rw [e1, d1], by rw [e2, d2], fun q h1 h2 => ?_, fun q hq => ?_, ?_, ?_⟩
      · rw [e3 q (by omega) h2, d4 q (by omega)]
      · rw [e4 q hq, d3]
      · rw [if_pos ⟨hb, hsub⟩]
        have : rC (VCOMP.fin (tick y1)) 500 = rC (tick y1) 500 - rdC (tick y1) (y1.core.ptrs 505 + 4) *
          rdC (tick y1) (y1.core.ptrs 434 - y1.core.ptrs 505 + y1.core.ptrs 404) := e5
        simp only [rC, tick_regs] at this ⊢
        rw [this, r1, r1, q505, q434, q404, g1, g3, d3]
      · rw [if_pos ⟨hb, hsub⟩]
        have : rC (VCOMP.fin (tick y1)) 502 = rC (tick y1) 502 - rdC (tick y1) (y1.core.ptrs 505 + 6) *
          rdC (tick y1) (y1.core.ptrs 434 - y1.core.ptrs 505 + y1.core.ptrs 404 + 2) := e6
        simp only [rC, tick_regs] at this ⊢
        rw [this, r1, r1, q505, q434, q404, g2, g4, d3]
    · rw [if_neg hsub] at d5
      have hc2 : y1.core.ptrs 508 ≤ y1.core.ptrs 10 := by rw [d5, d4 10 (by omega), h10]
      refine (Runs.ite_t hc2 (skp_run (c := 15 * k + 70 - 2 - (15 * k + 10) - 1) (by omega)
        (fun y' p1 p2 p3 p4 => ?_))).mono (fun _ h => h) (by omega)
      have hn : ¬ (bit v 0 = 1 ∧ ∀ r < sz, bit v r ≤ bit u r) := fun h => hsub h.2
      simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at p1 p2 p3 p4
      simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs, if_neg hn, sub_zero]
      refine ⟨by rw [p4, d1], by rw [p3, d2], fun q h1 _ => by rw [p1, d4 q (by omega)],
        fun q _ => by rw [p2, d3], by simp only [rC, tick_regs, p2, d3], by simp only [rC, tick_regs, p2, d3]⟩
  · have hc : y.core.ptrs 507 ≤ y.core.ptrs 10 := by rw [h507, h10, bit_zero_of_ne hb]; norm_num
    refine (Runs.ite_t hc (skp_run (c := 15 * k + 69) (by omega) (fun y' p1 p2 p3 p4 => ?_))).mono
      (fun _ h => h) (by omega)
    have hn : ¬ (bit v 0 = 1 ∧ ∀ r < sz, bit v r ≤ bit u r) := fun h => hb h.1
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at p1 p2 p3 p4
    simp only [if_neg hn, sub_zero]
    refine ⟨p4, p3, fun q _ _ => by rw [p1], fun q _ => by rw [p2], by simp only [rC, p2],
      by simp only [rC, p2]⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma Runs.ins_eq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : ∀ s', s' = ains i s → Runs b s' Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  Runs.ins_pred hp (h _ rfl) hc
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma bit_zero_left (r : ℕ) : bit 0 r = 0 := by simp [bit]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma zone12_ne (k r r' : ℕ) (hr : r ≤ k) (hr' : r' ≤ k) : zb k 1 - (r : ℤ) ≠ zb k 2 - (r' : ℤ) := by
  unfold zb; push_cast; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma VI.tick' {k sz u : ℕ} {M0 : ℤ} {E1 E2 K1 K2 : ℕ → ℂ} {y0 : MState} {v : ℕ} {y : MState}
    (h : VI k sz u M0 E1 E2 K1 K2 y0 v y) : VI k sz u M0 E1 E2 K1 K2 y0 v (tick y) :=
  ⟨h.p504, h.p505, h.z1, h.z2, h.int, h.mem, h.ptrs, h.regs, h.a1, h.a2⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable (k sz u : ℕ) (M0 : ℤ) (E1 E2 K1 K2 : ℕ → ℂ) (y0 : MState)
theorem VBODY_step (hs : sz ≤ k) (hu : u < 2 ^ sz)
    (h433 : y0.core.ptrs 433 = u) (h434 : y0.core.ptrs 434 = M0 - 8 * (u : ℤ)) (h404 : y0.core.ptrs 404 = M0)
    (h431 : y0.core.ptrs 431 = sz) (h10 : y0.core.ptrs 10 = 0) (h11 : y0.core.ptrs 11 = 1)
    (hK : ∀ v' < u, (bit v' 0 = 1 ∧ ∀ r < sz, bit v' r ≤ bit u r) →
      rdC y0 (M0 - 8 * (v' : ℤ) + 4) = K1 v' ∧ rdC y0 (M0 - 8 * (v' : ℤ) + 6) = K2 v')
    (hE : ∀ w : ℕ, w < 2 ^ sz → rdC y0 (M0 - 8 * (w : ℤ)) = E1 w ∧ rdC y0 (M0 - 8 * (w : ℤ) + 2) = E2 w)
    (v : ℕ) (hv : v < u) (y : MState) (hy : VI k sz u M0 E1 E2 K1 K2 y0 v y) :
    Runs (VBODY k) (tick y) (fun y1 => VI k sz u M0 E1 E2 K1 K2 y0 (v + 1) (tick y1)) (25 * k + 95) := by
  have P : ∀ q, VF q → y.core.ptrs q = y0.core.ptrs q := hy.ptrs
  have e505 := hy.p505
  have e504 := hy.p504
  have e434 : y.core.ptrs 434 = M0 - 8 * (u : ℤ) := by rw [P 434 (by unfold VF; omega), h434]
  have e404 : y.core.ptrs 404 = M0 := by rw [P 404 (by unfold VF; omega), h404]
  have e431 : y.core.ptrs 431 = sz := by rw [P 431 (by unfold VF; omega), h431]
  have e10 : y.core.ptrs 10 = 0 := by rw [P 10 (by unfold VF; omega), h10]
  have e11 : y.core.ptrs 11 = 1 := by rw [P 11 (by unfold VF; omega), h11]
  have z20 : y.intMem (zb k 2) = bit v 0 := by simpa using hy.z2 0 (by omega)
  have hvk : v + 1 < 2 ^ (k + 1) := by
    have h1 : (2 : ℕ) ^ sz ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hs
    have h2 : (2 : ℕ) ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  simp only [VBODY, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_eq (by trivial) (fun y2 ey2 => ?_) (by omega)
  have f_int : y2.intMem = y.intMem := by rw [ey2]; simp
  have f_mem : y2.core.mem = y.core.mem := by rw [ey2]; simp
  have f_regs : y2.core.regs = y.core.regs := by rw [ey2]; simp
  have f507 : y2.core.ptrs 507 = bit v 0 := by rw [ey2]; simp [Function.update_apply, z20]
  have f_p : ∀ q, q ≠ 506 → q ≠ 507 → y2.core.ptrs q = y.core.ptrs q := fun q h1 h2 => by
    rw [ey2]; simp [Function.update_apply, h1, h2]
  have rd2 : ∀ w, rdC y2 w = rdC y0 w := fun w => by simp only [rdC, f_mem, hy.mem]
  refine Runs.seq_pred (VIF_run k sz u v y2 (K1 v) (K2 v) (E1 (u - v)) (E2 (u - v)) hs f507
    (by rw [f_p 10 (by omega) (by omega), e10]) (by rw [f_p 431 (by omega) (by omega), e431])
    (fun r hr => by rw [f_int, hy.z1 r hr]) (fun r hr => by rw [f_int, hy.z2 r hr]) ?_)
    (fun y3 hy3 => ?_) (by omega)
  · intro hc
    obtain ⟨g1, g2⟩ := hK v hv hc
    obtain ⟨g3, g4⟩ := hE (u - v) (by omega)
    have hw : (((u - v : ℕ) : ℤ)) = (u : ℤ) - v := by push_cast [Nat.cast_sub hv.le]; ring
    have b0 : y2.core.ptrs 434 - y2.core.ptrs 505 + y2.core.ptrs 404 = M0 - 8 * ((u - v : ℕ) : ℤ) := by
      rw [f_p 434 (by omega) (by omega), f_p 505 (by omega) (by omega), f_p 404 (by omega) (by omega),
        e434, e505, e404, hw]; ring
    rw [b0, f_p 505 (by omega) (by omega), e505, rd2, rd2, rd2, rd2]
    exact ⟨g1, g2, g3, g4⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hy3
  refine Runs.seq_pred (runs_of (INC_run k 2 y3 (by rw [d3 10 (by omega) (by omega), f_p 10 (by omega) (by omega), e10])
    (by rw [d3 11 (by omega) (by omega), f_p 11 (by omega) (by omega), e11]) v hvk
    (fun r hr => by rw [d1, f_int, hy.z2 r hr]))) (fun y4 hy4 => ?_) (by omega)
  obtain ⟨i1, i2, i3, i4, i5⟩ := hy4
  have PT : ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → (q < 506 ∨ 515 < q) → q ≠ 539 →
      y4.core.ptrs q = y.core.ptrs q := fun q n1 n2 n3 n4 n5 => by
    rw [i5 q n1 n2 n3, d3 q (by omega) n5, f_p q (by omega) (by omega)]
  have IT : ∀ w, (∀ r ≤ k, w ≠ zb k 2 - r) → y4.intMem w = y.intMem w := fun w hw => by
    rw [i2 w hw, d1, f_int]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.last (by trivial) ?_ (by omega)
  constructor
  · simp [Function.update_apply, PT 504 (by omega) (by omega) (by omega) (by omega) (by omega), e504]
  · simp [Function.update_apply, PT 505 (by omega) (by omega) (by omega) (by omega) (by omega), e505]; ring
  · intro r hr
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [IT _ (fun r' hr' => zone12_ne k r r' hr hr'), hy.z1 r hr]
  · intro r hr
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    exact i1 r hr
  · intro w hw
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [IT w hw, hy.int w hw]
  · simp only [tick_eq, ains_pinc, ains_pset, ains_psub]; rw [i3, d2, f_mem, hy.mem]
  · intro q hq
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hq
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      PT q n1 n2 n3 (by omega) n6, P q ⟨n1, n2, n3, n4, n5, n6⟩]
  · intro q hq
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [i4, d4 q hq, f_regs, hy.regs q hq]
  · have : rC (tick (ains (.pointerSub 505 505 468) (ains (.core (.pset 468 8)) (ains (.core (.pinc 504)) y4)))) 500
        = rC y3 500 := by simp [rC, i4]
    rw [this, d5, Finset.sum_range_succ]
    have : rC y2 500 = rC y 500 := by simp only [rC, f_regs]
    rw [this, hy.a1]; ring
  · have : rC (tick (ains (.pointerSub 505 505 468) (ains (.core (.pset 468 8)) (ains (.core (.pinc 504)) y4)))) 502
        = rC y3 502 := by simp [rC, i4]
    rw [this, d6, Finset.sum_range_succ]
    have : rC y2 502 = rC y 502 := by simp only [rC, f_regs]
    rw [this, hy.a2]; ring
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable (k sz u : ℕ) (M0 : ℤ) (E1 E2 K1 K2 : ℕ → ℂ) (y0 : MState)
theorem VLOOP_run (hs : sz ≤ k) (hu : u < 2 ^ sz)
    (h433 : y0.core.ptrs 433 = u) (h434 : y0.core.ptrs 434 = M0 - 8 * (u : ℤ)) (h404 : y0.core.ptrs 404 = M0)
    (h431 : y0.core.ptrs 431 = sz) (h10 : y0.core.ptrs 10 = 0) (h11 : y0.core.ptrs 11 = 1)
    (hK : ∀ v' < u, (bit v' 0 = 1 ∧ ∀ r < sz, bit v' r ≤ bit u r) →
      rdC y0 (M0 - 8 * (v' : ℤ) + 4) = K1 v' ∧ rdC y0 (M0 - 8 * (v' : ℤ) + 6) = K2 v')
    (hE : ∀ w : ℕ, w < 2 ^ sz → rdC y0 (M0 - 8 * (w : ℤ)) = E1 w ∧ rdC y0 (M0 - 8 * (w : ℤ) + 2) = E2 w)
    (hz1 : ∀ r ≤ k, y0.intMem (zb k 1 - r) = bit u r) (hz2 : ∀ r ≤ k, y0.intMem (zb k 2 - r) = 0)
    (h504 : y0.core.ptrs 504 = 0) (h505 : y0.core.ptrs 505 = M0) :
    Runs (.loop 433 504 (VBODY k)) y0 (fun y => VI k sz u M0 E1 E2 K1 K2 y0 u y) (u * (25 * k + 97) + 1) := by
  refine (Runs.forLoop (x := 433) (y := 504) (VI k sz u M0 E1 E2 K1 K2 y0) u (25 * k + 95)
    (fun j y hy => ⟨by rw [hy.ptrs 433 (by unfold VF; omega), h433], hy.p504⟩)
    (fun j hj y hy => VBODY_step k sz u M0 E1 E2 K1 K2 y0 hs hu h433 h434 h404 h431 h10 h11 hK hE j hj y hy)
    y0 ?_).mono (fun y ⟨sT, hT, e⟩ => e ▸ hT.tick') (le_of_eq (by ring))
  exact ⟨h504, by simp [h505], hz1, fun r hr => by simp [hz2 r hr, bit_zero_left], fun _ _ => rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl, by simp, by simp⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UTAIL_noloop : UTAIL.NoLoop := by simp [UTAIL, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UTAIL_steps (y : MState) : UTAIL.steps y ≤ 12 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [UTAIL, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UTAIL_fin (y : MState) (P : ℤ) (hP : y.core.ptrs 434 = P) :
    let z := UTAIL.fin y
    rdC z (P + 4) = rC y 500 ∧ rdC z (P + 6) = rC y 502 ∧
    (∀ w, w ≠ P + 4 → w ≠ P + 5 → w ≠ P + 6 → w ≠ P + 7 → z.core.mem w = y.core.mem w) ∧
    z.intMem = y.intMem ∧ z.core.regs = y.core.regs ∧ (∀ q, q ≠ 539 → z.core.ptrs q = y.core.ptrs q) := by
  intro z
  simp only [z, UTAIL, B.sq, Stmt2.fin]
  refine ⟨?_, ?_, fun w h4 h5 h6 h7 => ?_, by simp [Stmt2.fin], by simp [Stmt2.fin],
    fun q hq => by simp [Stmt2.fin, Function.update_apply, hq]⟩
  · apply Complex.ext <;> simp [Stmt2.fin, rdC, rC, Function.update_apply, hP, add_assoc]
  · apply Complex.ext <;> simp [Stmt2.fin, rdC, rC, Function.update_apply, hP, add_assoc]
  · simp [Stmt2.fin, Function.update_apply, hP, add_assoc]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
theorem UCOMP_run (k sz u : ℕ) (M0 : ℤ) (E1 E2 : ℕ → ℂ) (x : MState) (hs : sz ≤ k) (hu : u < 2 ^ sz)
    (hb : bit u 0 = 1)
    (h433 : x.core.ptrs 433 = u) (h434 : x.core.ptrs 434 = M0 - 8 * (u : ℤ)) (h404 : x.core.ptrs 404 = M0)
    (h431 : x.core.ptrs 431 = sz) (h10 : x.core.ptrs 10 = 0) (h11 : x.core.ptrs 11 = 1)
    (h46 : x.core.ptrs 46 = k)
    (hz1 : ∀ r ≤ k, x.intMem (zb k 1 - r) = bit u r)
    (hK : ∀ v' < u, (bit v' 0 = 1 ∧ ∀ r < sz, bit v' r ≤ bit u r) →
      rdC x (M0 - 8 * (v' : ℤ) + 4) = KUm sz E1 v' ∧ rdC x (M0 - 8 * (v' : ℤ) + 6) = KUm sz E2 v')
    (hE : ∀ w : ℕ, w < 2 ^ sz → rdC x (M0 - 8 * (w : ℤ)) = E1 w ∧ rdC x (M0 - 8 * (w : ℤ) + 2) = E2 w) :
    Runs (UCOMP k) x (fun x' =>
      rdC x' (M0 - 8 * (u : ℤ) + 4) = KUm sz E1 u ∧ rdC x' (M0 - 8 * (u : ℤ) + 6) = KUm sz E2 u ∧
      (∀ w, w ≠ M0 - 8 * (u : ℤ) + 4 → w ≠ M0 - 8 * (u : ℤ) + 5 → w ≠ M0 - 8 * (u : ℤ) + 6 →
        w ≠ M0 - 8 * (u : ℤ) + 7 → x'.core.mem w = x.core.mem w) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k 2 - r) → x'.intMem w = x.intMem w) ∧
      (∀ q, VF q → x'.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, (q < 500 ∨ 526 < q) → x'.core.regs q = x.core.regs q)) (2 ^ k * (25 * k + 97) + 5 * k + 40) := by
  obtain ⟨g1, g2⟩ := hE u hu
  have hu2 : u < 2 ^ k := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hs)
  have hcost : u * (25 * k + 97) ≤ 2 ^ k * (25 * k + 97) := Nat.mul_le_mul_right _ hu2.le
  simp only [UCOMP, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_eq (by trivial) (fun x1 e1 => ?_) (by omega)
  have a_int : x1.intMem = x.intMem := by rw [e1]; simp
  have a_mem : x1.core.mem = x.core.mem := by rw [e1]; simp
  have a_p : ∀ q, q ≠ 539 → x1.core.ptrs q = x.core.ptrs q := fun q hq => by
    rw [e1]; simp [Function.update_apply, hq]
  have a_r : ∀ q, (q < 500 ∨ 526 < q) → x1.core.regs q = x.core.regs q := fun q hq => by
    rw [e1]; rcases hq with hq | hq <;> simp [Function.update_apply, show q ≠ 500 by omega, show q ≠ 501 by omega,
      show q ≠ 502 by omega, show q ≠ 503 by omega]
  have a500 : rC x1 500 = E1 u := by
    rw [← g1, e1]; apply Complex.ext <;> simp [rC, rdC, Function.update_apply, h434, add_assoc]
  have a502 : rC x1 502 = E2 u := by
    rw [← g2, e1]; apply Complex.ext <;> simp [rC, rdC, Function.update_apply, h434, add_assoc]
  refine Runs.seq_pred (runs_of (CLR_run k 2 x1 (by rw [a_p 10 (by omega), h10]) (by rw [a_p 46 (by omega), h46])))
    (fun x2 hx2 => ?_) (by omega)
  obtain ⟨c1, c2, c3, c4, c5⟩ := hx2
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_eq (by trivial) (fun x3 e3 => ?_) (by omega)
  have b_int : x3.intMem = x2.intMem := by rw [e3]; simp
  have b_mem : x3.core.mem = x2.core.mem := by rw [e3]; simp
  have b_regs : x3.core.regs = x2.core.regs := by rw [e3]; simp
  have b504 : x3.core.ptrs 504 = 0 := by rw [e3]; simp [Function.update_apply]
  have b505 : x3.core.ptrs 505 = M0 := by
    rw [e3]; simp [Function.update_apply, c5 404 (by omega) (by omega), a_p 404 (by omega), h404]
  have b_p : ∀ q, q ≠ 504 → q ≠ 505 → q ≠ 450 → q ≠ 451 → q ≠ 539 → x3.core.ptrs q = x.core.ptrs q :=
    fun q n1 n2 n3 n4 n5 => by
      rw [e3]; simp [Function.update_apply, n1, n2, c5 q n3 n4, a_p q n5]
  have m3 : x3.core.mem = x.core.mem := by rw [b_mem, c3, a_mem]
  have rd3 : ∀ w, rdC x3 w = rdC x w := fun w => by simp only [rdC, m3]
  have i3 : ∀ w, (∀ r ≤ k, w ≠ zb k 2 - r) → x3.intMem w = x.intMem w := fun w hw => by
    rw [b_int, c2 w hw, a_int]
  refine Runs.seq_pred (VLOOP_run k sz u M0 E1 E2 (KUm sz E1) (KUm sz E2) x3 hs hu
    (by rw [b_p 433 (by omega) (by omega) (by omega) (by omega) (by omega), h433])
    (by rw [b_p 434 (by omega) (by omega) (by omega) (by omega) (by omega), h434])
    (by rw [b_p 404 (by omega) (by omega) (by omega) (by omega) (by omega), h404])
    (by rw [b_p 431 (by omega) (by omega) (by omega) (by omega) (by omega), h431])
    (by rw [b_p 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10])
    (by rw [b_p 11 (by omega) (by omega) (by omega) (by omega) (by omega), h11])
    (fun v' hv' hc => by rw [rd3, rd3]; exact hK v' hv' hc)
    (fun w hw => by rw [rd3, rd3]; exact hE w hw)
    (fun r hr => by rw [i3 _ (fun r' hr' => zone12_ne k r r' hr hr'), hz1 r hr])
    (fun r hr => by rw [b_int, c1 r hr]) b504 b505) (fun y hy => ?_) (by omega)
  have y434 : y.core.ptrs 434 = M0 - 8 * (u : ℤ) := by
    rw [hy.ptrs 434 (by unfold VF; omega), b_p 434 (by omega) (by omega) (by omega) (by omega) (by omega), h434]
  have y500 : rC y 500 = KUm sz E1 u := by
    rw [hy.a1, KUm_eq, if_pos hb]
    have : rC x3 500 = rC x1 500 := by simp only [rC, b_regs, c4]
    rw [this, a500]
  have y502 : rC y 502 = KUm sz E2 u := by
    rw [hy.a2, KUm_eq, if_pos hb]
    have : rC x3 502 = rC x1 502 := by simp only [rC, b_regs, c4]
    rw [this, a502]
  refine Runs.of_fin (st := UTAIL) UTAIL_noloop ?_ ((UTAIL_steps _).trans (by omega))
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := UTAIL_fin y _ y434
  refine ⟨by rw [t1, y500], by rw [t2, y502], fun w h4 h5 h6 h7 => by rw [t3 w h4 h5 h6 h7, hy.mem, m3],
    fun w hw => by rw [t4, hy.int w hw, i3 w hw], fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hq
    rw [t6 q n6, hy.ptrs q ⟨n1, n2, n3, n4, n5, n6⟩, b_p q (by omega) (by omega) n1 n2 n6]
  · rw [t5, hy.regs q hq, b_regs, c4, a_r q hq]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UI.tick' {k sz : ℕ} {M0 : ℤ} {E1 E2 : ℕ → ℂ} {x0 : MState} {u : ℕ} {x : MState}
    (h : UI k sz M0 E1 E2 x0 u x) : UI k sz M0 E1 E2 x0 u (tick x) :=
  ⟨h.p433, h.p434, h.z1, h.int, h.kv, h.mem, h.ptrs, h.regs⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable (k sz : ℕ) (M0 : ℤ) (E1 E2 : ℕ → ℂ) (x0 : MState)
theorem UIF_run (hs : sz ≤ k) (u : ℕ) (hu : u < 2 ^ sz) (x : MState)
    (h433 : x.core.ptrs 433 = u) (h434 : x.core.ptrs 434 = M0 - 8 * (u : ℤ)) (h404 : x.core.ptrs 404 = M0)
    (h431 : x.core.ptrs 431 = sz) (h10 : x.core.ptrs 10 = 0) (h11 : x.core.ptrs 11 = 1)
    (h46 : x.core.ptrs 46 = k) (h498 : x.core.ptrs 498 = bit u 0)
    (hz1 : ∀ r ≤ k, x.intMem (zb k 1 - r) = bit u r)
    (hK : ∀ v' < u, bit v' 0 = 1 →
      rdC x (M0 - 8 * (v' : ℤ) + 4) = KUm sz E1 v' ∧ rdC x (M0 - 8 * (v' : ℤ) + 6) = KUm sz E2 v')
    (hE : ∀ w : ℕ, w < 2 ^ sz → rdC x (M0 - 8 * (w : ℤ)) = E1 w ∧ rdC x (M0 - 8 * (w : ℤ) + 2) = E2 w) :
    Runs (.ite 498 10 skp (UCOMP k)) x (fun x' =>
      (bit u 0 = 1 → rdC x' (M0 - 8 * (u : ℤ) + 4) = KUm sz E1 u ∧ rdC x' (M0 - 8 * (u : ℤ) + 6) = KUm sz E2 u) ∧
      (∀ w, w ≠ M0 - 8 * (u : ℤ) + 4 → w ≠ M0 - 8 * (u : ℤ) + 5 → w ≠ M0 - 8 * (u : ℤ) + 6 →
        w ≠ M0 - 8 * (u : ℤ) + 7 → x'.core.mem w = x.core.mem w) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k 2 - r) → x'.intMem w = x.intMem w) ∧
      (∀ q, VF q → x'.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, (q < 500 ∨ 526 < q) → x'.core.regs q = x.core.regs q)) (cU k + 2) := by
  by_cases hb : bit u 0 = 1
  · have hc : ¬ x.core.ptrs 498 ≤ x.core.ptrs 10 := by rw [h498, h10, hb]; norm_num
    refine Runs.ite_f hc ((UCOMP_run k sz u M0 E1 E2 (tick x) hs hu hb h433 h434 h404 h431 h10 h11 h46 hz1
      (fun v' hv' hc => hK v' hv' hc.1) hE).mono (fun y hy => ?_) (le_refl _))
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
    exact ⟨fun _ => ⟨y1, y2⟩, y3, y4, y5, y6⟩
  · have hc : x.core.ptrs 498 ≤ x.core.ptrs 10 := by rw [h498, h10, bit_zero_of_ne hb]; norm_num
    refine Runs.ite_t hc (skp_run (by unfold cU; omega) (fun y p1 p2 p3 p4 => ?_))
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at p1 p2 p3 p4
    exact ⟨fun h => absurd h hb, fun w _ _ _ _ => by rw [p3], fun w _ => by rw [p4], fun q _ => by rw [p1],
      fun q _ => by rw [p2]⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable (k sz : ℕ) (M0 : ℤ) (E1 E2 : ℕ → ℂ) (x0 : MState)
theorem UBODY_step (hs : sz ≤ k)
    (h404 : x0.core.ptrs 404 = M0) (h431 : x0.core.ptrs 431 = sz) (h10 : x0.core.ptrs 10 = 0)
    (h11 : x0.core.ptrs 11 = 1) (h46 : x0.core.ptrs 46 = k)
    (hE : ∀ w : ℕ, w < 2 ^ sz → rdC x0 (M0 - 8 * (w : ℤ)) = E1 w ∧ rdC x0 (M0 - 8 * (w : ℤ) + 2) = E2 w)
    (u : ℕ) (hu : u < 2 ^ sz) (x : MState) (hx : UI k sz M0 E1 E2 x0 u x) :
    Runs (UBODY k) (tick x) (fun x1 => UI k sz M0 E1 E2 x0 (u + 1) (tick x1)) (cU k + 10 * k + 30) := by
  have P : ∀ q, UF q → x.core.ptrs q = x0.core.ptrs q := hx.ptrs
  have z10 : x.intMem (zb k 1) = bit u 0 := by simpa using hx.z1 0 (by omega)
  have huk : u + 1 < 2 ^ (k + 1) := by
    have h1 : (2 : ℕ) ^ sz ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hs
    have h2 : (2 : ℕ) ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have rdx : ∀ w : ℕ, w < 2 ^ sz → ∀ j : ℤ, 0 ≤ j → j ≤ 3 →
      x.core.mem (M0 - 8 * (w : ℤ) + j) = x0.core.mem (M0 - 8 * (w : ℤ) + j) := fun w _ j hj0 hj3 =>
    hx.mem _ (fun v _ i hi4 hi8 => by
      have : (i : ℤ) < 8 := by exact_mod_cast hi8
      have : (4 : ℤ) ≤ i := by exact_mod_cast hi4
      omega)
  simp only [UBODY, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_eq (by trivial) (fun x2 e2 => ?_) (by omega)
  have f_int : x2.intMem = x.intMem := by rw [e2]; simp
  have f_mem : x2.core.mem = x.core.mem := by rw [e2]; simp
  have f_regs : x2.core.regs = x.core.regs := by rw [e2]; simp
  have f498 : x2.core.ptrs 498 = bit u 0 := by rw [e2]; simp [Function.update_apply, z10]
  have f_p : ∀ q, q ≠ 497 → q ≠ 498 → x2.core.ptrs q = x.core.ptrs q := fun q h1 h2 => by
    rw [e2]; simp [Function.update_apply, h1, h2]
  have fP : ∀ q, UF q → x2.core.ptrs q = x0.core.ptrs q := fun q hq => by
    rw [f_p q hq.2.2.2.1 hq.2.2.2.2, P q hq]
  have rd2 : ∀ w, rdC x2 w = rdC x w := fun w => by simp only [rdC, f_mem]
  refine Runs.seq_pred (UIF_run k sz M0 E1 E2 hs u hu x2 (by rw [f_p 433 (by omega) (by omega), hx.p433])
    (by rw [f_p 434 (by omega) (by omega), hx.p434]) (by rw [fP 404 (by unfold UF VF; omega), h404])
    (by rw [fP 431 (by unfold UF VF; omega), h431]) (by rw [fP 10 (by unfold UF VF; omega), h10])
    (by rw [fP 11 (by unfold UF VF; omega), h11]) (by rw [fP 46 (by unfold UF VF; omega), h46]) f498
    (fun r hr => by rw [f_int, hx.z1 r hr]) (fun v' hv' hb => by rw [rd2, rd2]; exact hx.kv v' hv' hb)
    (fun w hw => by
      rw [rd2, rd2]
      have e0 : rdC x (M0 - 8 * (w : ℤ)) = rdC x0 (M0 - 8 * (w : ℤ)) := by
        have a0 := rdx w hw 0 (le_refl _) (by norm_num)
        rw [add_zero] at a0
        simp only [rdC]; rw [a0, rdx w hw 1 (by norm_num) (by norm_num)]
      have e2' : rdC x (M0 - 8 * (w : ℤ) + 2) = rdC x0 (M0 - 8 * (w : ℤ) + 2) := by
        simp only [rdC]; rw [rdx w hw 2 (by norm_num) (by norm_num), add_assoc,
          show (2 : ℤ) + 1 = 3 by norm_num, rdx w hw 3 (by norm_num) (by norm_num)]
      rw [e0, e2']; exact hE w hw)) (fun x3 hx3 => ?_) (by omega)
  obtain ⟨d1, d2, d3, d4, d5⟩ := hx3
  have zone1_x3 : ∀ r ≤ k, x3.intMem (zb k 1 - r) = bit u r := fun r hr => by
    rw [d3 _ (fun r' hr' => zone12_ne k r r' hr hr'), f_int, hx.z1 r hr]
  refine Runs.seq_pred (runs_of (INC_run k 1 x3
    (by rw [d4 10 (by unfold VF; omega), f_p 10 (by omega) (by omega), P 10 (by unfold UF VF; omega), h10])
    (by rw [d4 11 (by unfold VF; omega), f_p 11 (by omega) (by omega), P 11 (by unfold UF VF; omega), h11])
    u huk zone1_x3)) (fun x4 hx4 => ?_) (by unfold cU; omega)
  obtain ⟨i1, i2, i3, i4, i5⟩ := hx4
  have m4 : ∀ w, w ≠ M0 - 8 * (u : ℤ) + 4 → w ≠ M0 - 8 * (u : ℤ) + 5 → w ≠ M0 - 8 * (u : ℤ) + 6 →
      w ≠ M0 - 8 * (u : ℤ) + 7 → x4.core.mem w = x.core.mem w := fun w h4 h5 h6 h7 => by
    rw [i3, d2 w h4 h5 h6 h7, f_mem]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.last (by trivial) ?_ (by omega)
  constructor
  · simp [Function.update_apply, i5 433 (by omega) (by omega) (by omega), d4 433 (by unfold VF; omega),
      f_p 433 (by omega) (by omega), hx.p433]
  · simp [Function.update_apply, i5 434 (by omega) (by omega) (by omega), d4 434 (by unfold VF; omega),
      f_p 434 (by omega) (by omega), hx.p434]; ring
  · intro r hr; simp only [tick_eq, ains_pinc, ains_pset, ains_psub]; exact i1 r hr
  · intro w hw1 hw2
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [i2 w hw1, d3 w hw2, f_int, hx.int w hw1 hw2]
  · intro v hv hb
    simp only [rdC, tick_eq, ains_pinc, ains_pset, ains_psub]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · have hne : (v : ℤ) ≠ u := by exact_mod_cast hv.ne
      have hlt : (v : ℤ) < u := by exact_mod_cast hv
      obtain ⟨g1, g2⟩ := hx.kv v hv hb
      simp only [rdC] at g1 g2
      rw [m4 _ (by omega) (by omega) (by omega) (by omega), m4 _ (by omega) (by omega) (by omega) (by omega),
        m4 _ (by omega) (by omega) (by omega) (by omega), m4 _ (by omega) (by omega) (by omega) (by omega)]
      exact ⟨g1, g2⟩
    · obtain ⟨g1, g2⟩ := d1 hb
      simp only [rdC] at g1 g2
      rw [i3]; exact ⟨g1, g2⟩
  · intro w hw
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [m4 w (fun h => hw u (by omega) 4 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring))
      (fun h => hw u (by omega) 5 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring))
      (fun h => hw u (by omega) 6 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring))
      (fun h => hw u (by omega) 7 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring))]
    exact hx.mem w (fun v hv i hi4 hi8 => hw v (by omega) i hi4 hi8)
  · intro q hq
    obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, n7, n8, n9, n10⟩ := hq
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [Function.update_of_ne n8, Function.update_of_ne n4, Function.update_of_ne n7, i5 q n1 n2 n3,
      d4 q ⟨n1, n2, n3, n4, n5, n6⟩, f_p q n9 n10, P q ⟨⟨n1, n2, n3, n4, n5, n6⟩, n7, n8, n9, n10⟩]
  · intro q hq
    simp only [tick_eq, ains_pinc, ains_pset, ains_psub]
    rw [i4, d5 q hq, f_regs, hx.regs q hq]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma FZ_noloop : FZ.NoLoop := by simp [FZ, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma FZ_steps (y : MState) : FZ.steps y ≤ 40 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [FZ, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma round_eq (x : ℂ) (τ : ℝ) (hτ0 : 0 ≤ τ) :
    roundVec τ (fun _ : Unit => x) () = if x.re * x.re + x.im * x.im - τ * τ ≤ 0 then 0 else x := by
  have hn : ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h0 := norm_nonneg x
  unfold roundVec
  by_cases h : ‖x‖ ≤ τ
  · rw [if_pos h, if_pos (by nlinarith)]
  · push Not at h
    rw [if_neg (not_le.mpr h), if_neg (by nlinarith)]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma div_real_eq (z : ℂ) (t : ℝ) : z / (t : ℂ) = ⟨z.re / t, z.im / t⟩ := by
  apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma FZ_fin (y : MState) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : y.core.mem (-2) = τ) :
    let z := FZ.fin y
    let Q := y.core.ptrs 434 + 8
    let S := y.core.ptrs 410 - y.core.ptrs 402
    rdC z (S + 2) = roundVec τ (fun _ : Unit => (rdC y (Q + 4) - rdC y (Q + 6)) / (y.core.regs 532 : ℂ)) () ∧
    (∀ w, w ≠ S + 2 → w ≠ S + 3 → z.core.mem w = y.core.mem w) ∧
    z.intMem = y.intMem ∧
    (∀ q, q ≠ 468 → q ≠ 527 → q ≠ 533 → q ≠ 535 → z.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, (q < 528 ∨ q = 532 ∨ (535 ≤ q ∧ q < 540) ∨ 543 < q) → z.core.regs q = y.core.regs q) := by
  intro z Q S
  rw [round_eq _ τ hτ0, div_real_eq]
  simp only [z, Q, S, FZ, B.sq, Stmt2.fin]
  split_ifs with hc h2 h2
  · refine ⟨?_, fun w h1 h2 => ?_, by simp [Stmt2.fin], fun q h1 h2 h3 h4 => ?_, fun q hq => ?_⟩
    · apply Complex.ext <;> simp [Stmt2.fin, rdC, Function.update_apply, add_assoc]
    · simp [Stmt2.fin, Function.update_apply, add_assoc]; rw [if_neg (by omega), if_neg (by omega)]
    · simp [Stmt2.fin, Function.update_apply, h1, h2, h3, h4]
    · rcases hq with hq | hq | hq | hq <;> simp [Stmt2.fin, Function.update_apply, show q ≠ 528 by omega,
        show q ≠ 529 by omega, show q ≠ 530 by omega, show q ≠ 531 by omega, show q ≠ 534 by omega,
        show q ≠ 540 by omega, show q ≠ 541 by omega, show q ≠ 542 by omega, show q ≠ 543 by omega]
  · exfalso; apply h2; simp [Stmt2.fin, rdC, Function.update_apply, add_assoc, hτ] at hc ⊢; linarith
  · exfalso; apply hc; simp [Stmt2.fin, rdC, Function.update_apply, add_assoc, hτ] at h2 ⊢; linarith
  · refine ⟨?_, fun w h1 h2 => ?_, by simp [Stmt2.fin], fun q h1 h2 h3 h4 => ?_, fun q hq => ?_⟩
    · apply Complex.ext <;> simp [Stmt2.fin, rdC, Function.update_apply, add_assoc]
    · simp [Stmt2.fin, Function.update_apply, add_assoc]; rw [if_neg (by omega), if_neg (by omega)]
    · (simp [Stmt2.fin, Function.update_apply, h1, h2, h3, h4]; try (intro h0; subst h0; rfl))
    · rcases hq with hq | hq | hq | hq <;> simp [Stmt2.fin, Function.update_apply, show q ≠ 528 by omega,
        show q ≠ 529 by omega, show q ≠ 530 by omega, show q ≠ 531 by omega, show q ≠ 534 by omega,
        show q ≠ 540 by omega, show q ≠ 541 by omega, show q ≠ 542 by omega, show q ≠ 543 by omega]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
theorem URSP_run (k sz : ℕ) (M0 : ℤ) (E1 E2 : ℕ → ℂ) (s : MState) (hs : sz ≤ k)
    (h404 : s.core.ptrs 404 = M0) (h431 : s.core.ptrs 431 = sz) (h432 : s.core.ptrs 432 = 2 ^ sz)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h46 : s.core.ptrs 46 = k)
    (hE : ∀ w : ℕ, w < 2 ^ sz → rdC s (M0 - 8 * (w : ℤ)) = E1 w ∧ rdC s (M0 - 8 * (w : ℤ) + 2) = E2 w) :
    Runs (URSP k) s (fun s' =>
      (∀ u < 2 ^ sz, bit u 0 = 1 →
        rdC s' (M0 - 8 * (u : ℤ) + 4) = KUm sz E1 u ∧ rdC s' (M0 - 8 * (u : ℤ) + 6) = KUm sz E2 u) ∧
      s'.core.ptrs 434 = M0 - 8 * ((2 ^ sz : ℕ) : ℤ) ∧
      (∀ w, (∀ u : ℕ, u < 2 ^ sz → ∀ i : ℕ, 4 ≤ i → i < 8 → w ≠ M0 - 8 * (u : ℤ) + i) →
        s'.core.mem w = s.core.mem w) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k 1 - r) → (∀ r ≤ k, w ≠ zb k 2 - r) → s'.intMem w = s.intMem w) ∧
      (∀ q, UF q → s'.core.ptrs q = s.core.ptrs q) ∧
      (∀ q, (q < 500 ∨ 526 < q) → s'.core.regs q = s.core.regs q)) (cURSP k) := by
  have hsk : 2 ^ sz ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hs
  have hcost : 2 ^ sz * (cUB k + 2) ≤ 2 ^ k * (cUB k + 2) := Nat.mul_le_mul_right _ hsk
  simp only [URSP, B.sq]
  refine Runs.seq_pred (runs_of (CLR_run k 1 s h10 h46)) (fun s1 hs1 => ?_) (by unfold cURSP; omega)
  obtain ⟨c1, c2, c3, c4, c5⟩ := hs1
  refine Runs.ins_pred (by trivial) ?_ (by unfold cURSP; omega)
  refine Runs.ins_eq (by trivial) (fun x0 e0 => ?_) (by unfold cURSP; omega)
  have b_int : x0.intMem = s1.intMem := by rw [e0]; simp
  have b_mem : x0.core.mem = s.core.mem := by rw [e0, ← c3]; simp
  have b_regs : x0.core.regs = s.core.regs := by rw [e0, ← c4]; simp
  have b433 : x0.core.ptrs 433 = 0 := by rw [e0]; simp [Function.update_apply]
  have b434 : x0.core.ptrs 434 = M0 := by rw [e0]; simp [Function.update_apply, c5 404 (by omega) (by omega), h404]
  have b_p : ∀ q, q ≠ 433 → q ≠ 434 → q ≠ 450 → q ≠ 451 → x0.core.ptrs q = s.core.ptrs q :=
    fun q n1 n2 n3 n4 => by rw [e0]; simp [Function.update_apply, n1, n2, c5 q n3 n4]
  have rd0 : ∀ w, rdC x0 w = rdC s w := fun w => by simp only [rdC, b_mem]
  refine (Runs.forLoop (x := 432) (y := 433) (UI k sz M0 E1 E2 x0) (2 ^ sz) (cUB k)
    (fun j y hy => ⟨by rw [hy.ptrs 432 (by unfold UF VF; omega), b_p 432 (by omega) (by omega) (by omega)
      (by omega), h432]; push_cast; rfl, hy.p433⟩)
    (fun j hj y hy => UBODY_step k sz M0 E1 E2 x0 hs
      (by rw [b_p 404 (by omega) (by omega) (by omega) (by omega), h404])
      (by rw [b_p 431 (by omega) (by omega) (by omega) (by omega), h431])
      (by rw [b_p 10 (by omega) (by omega) (by omega) (by omega), h10])
      (by rw [b_p 11 (by omega) (by omega) (by omega) (by omega), h11])
      (by rw [b_p 46 (by omega) (by omega) (by omega) (by omega), h46])
      (fun w hw => by rw [rd0, rd0]; exact hE w hw) j hj y hy) x0 ?_).mono (fun y hy => ?_)
      (by unfold cURSP; omega)
  · exact ⟨b433, by rw [b434]; ring, fun r hr => by rw [b_int, c1 r hr, bit_zero_left]; rfl,
      fun _ _ _ => rfl, fun v hv => absurd hv (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨sT, hT, rfl⟩ := hy
    refine ⟨fun u hu hb => hT.kv u hu hb, hT.p434, fun w hw => by rw [tick_mem, hT.mem w hw, b_mem],
      fun w hw1 hw2 => by rw [tick_intMem, hT.int w hw1 hw2, b_int, c2 w hw1], fun q hq => ?_,
      fun q hq => by rw [tick_regs, hT.regs q hq, b_regs]⟩
    obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, n7, n8, n9, n10⟩ := hq
    rw [tick_ptrs, hT.ptrs q ⟨⟨n1, n2, n3, n4, n5, n6⟩, n7, n8, n9, n10⟩, b_p q n7 n8 n1 n2]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma Dn_gt' (k n : ℕ) (p : ℤ) : p + 100 < Dn k n p := by
  unfold Dn; have := p_lt_recA (k := k) p (Kc k n); omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma recA_le_K' (k n : ℕ) (p : ℤ) (j : ℕ) (hj : j ≤ Kc k n) : recA k p j ≤ recA k p (Kc k n) := by
  unfold recA
  have : (j : ℤ) ≤ Kc k n := by exact_mod_cast hj
  have : (0 : ℤ) ≤ 3 * k + 3 := by positivity
  nlinarith
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma recA_lt_Dn (k n : ℕ) (p : ℤ) (j : ℕ) (hj : j ≤ Kc k n) : recA k p j < Dn k n p := by
  have := recA_le_K' k n p j hj; unfold Dn; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma recA_diff_ne (k : ℕ) (hk : 1 ≤ k) (p : ℤ) (a b : ℕ) (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 5) :
    recA k p a ≠ recA k p b + d := by
  unfold recA; intro h
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt a b with hab | hab
  · have : (a : ℤ) ≤ b := by exact_mod_cast hab
    nlinarith
  · have : (b : ℤ) + 1 ≤ a := by exact_mod_cast hab
    nlinarith
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma not_wr_of (k n : ℕ) (p : ℤ) (j : ℕ) (w : ℤ) (h1 : ∀ j' < j, w ≠ scC k n p j' + 2 ∧ w ≠ scC k n p j' + 3)
    (h2 : ∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) : ¬ Wr k n p j w := by
  rintro (⟨j', hj', h | h⟩ | ⟨u, hu, i, hi, h⟩)
  · exact (h1 j' hj').1 h
  · exact (h1 j' hj').2 h
  · exact h2 u hu i hi h
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma notMb_gt (k n : ℕ) (p : ℤ) (w : ℤ) (h : -3 * Dn k n p + 7 < w) :
    ∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i := by
  intro u _ i hi e; subst e; unfold mbC at h
  have : (0 : ℤ) ≤ 8 * (u : ℤ) := by positivity
  have : (i : ℤ) < 8 := by exact_mod_cast hi
  omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma not_wr_sc (k n : ℕ) (hk : 1 ≤ k) (p : ℤ) (hp : 36 ≤ p) (j j' : ℕ) (_hj : j ≤ Kc k n) (i : ℤ) (hi0 : 0 ≤ i)
    (hi1 : i ≤ 1) : ¬ Wr k n p j (scC k n p j' + i) := by
  apply not_wr_of
  · intro j'' _
    unfold scC
    constructor
    · intro h; exact recA_diff_ne k hk p j' j'' (2 - i) (by omega) (by omega) (by linarith)
    · intro h; exact recA_diff_ne k hk p j' j'' (3 - i) (by omega) (by omega) (by linarith)
  · apply notMb_gt; unfold scC
    have := p_lt_recA (k := k) p j'; have := Dn_gt' k n p; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma not_wr_rec (k n : ℕ) (p : ℤ) (hp : 36 ≤ p) (j j' : ℕ) (hj : j ≤ Kc k n) (i : ℤ) (hi0 : 0 ≤ i) :
    ¬ Wr k n p j (recA k p j' + i) := by
  apply not_wr_of
  · intro j'' hj''
    have := recA_lt_Dn k n p j'' (by omega); have := p_lt_recA (k := k) p j'; have := Dn_gt' k n p
    unfold scC; constructor <;> omega
  · apply notMb_gt
    have := p_lt_recA (k := k) p j'; have := Dn_gt' k n p; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma not_wr_m2 (k n : ℕ) (p : ℤ) (hp : 36 ≤ p) (j : ℕ) (hj : j ≤ Kc k n) : ¬ Wr k n p j (-2) := by
  apply not_wr_of
  · intro j'' hj''
    have := recA_lt_Dn k n p j'' (by omega); have := p_lt_recA (k := k) p j''; have := Dn_gt' k n p
    unfold scC; constructor <;> omega
  · apply notMb_gt; have := Dn_gt' k n p; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma exOf_eq_of (k n : ℕ) (hk : 1 ≤ k) (p : ℤ) (hp : 36 ≤ p) (j : ℕ) (hj : j ≤ Kc k n) (y s : MState)
    (h : ∀ w, ¬ Wr k n p j w → y.core.mem w = s.core.mem w) :
    exOf k n p y = exOf k n p s ∧ elOf k p y = elOf k p s ∧ y.core.mem (-2) = s.core.mem (-2) := by
  refine ⟨funext fun j' => ?_, funext fun j' => ?_, h _ (not_wr_m2 k n p hp j hj)⟩
  · simp only [exOf, rdC]
    rw [h _ (by simpa using not_wr_sc k n hk p hp j j' hj 0 le_rfl (by norm_num)),
      h _ (not_wr_sc k n hk p hp j j' hj 1 (by norm_num) le_rfl)]
  · simp only [elOf, rdC]
    rw [h _ (not_wr_rec k n p hp j j' hj 1 (by norm_num)),
      show recA k p j' + 1 + 1 = recA k p j' + 2 by ring, h _ (not_wr_rec k n p hp j j' hj 2 (by norm_num))]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UCtx_frame {k n : ℕ} {p : ℤ} {t : ℝ} {y y' : MState} (hU : UCtx k n p t y)
    (P : ∀ q, KP q → y'.core.ptrs q = y.core.ptrs q) (R : ∀ q, KR q → y'.core.regs q = y.core.regs q)
    (I : ∀ w, ¬ InZones k w → y'.intMem w = y.intMem w) : UCtx k n p t y' := by
  have hI : ∀ w : ℤ, 0 ≤ w → y'.intMem w = y.intMem w := fun w hw =>
    I w (fun hz => by unfold InZones at hz; omega)
  refine ⟨by rw [P 0 (by unfold KP; omega)]; exact hU.p0, by rw [P 10 (by unfold KP; omega)]; exact hU.p10,
    by rw [P 11 (by unfold KP; omega)]; exact hU.p11, by rw [P 12 (by unfold KP; omega)]; exact hU.p12,
    by rw [P 14 (by unfold KP; omega)]; exact hU.p14, by rw [P 18 (by unfold KP; omega)]; exact hU.p18,
    by rw [P 43 (by unfold KP; omega)]; exact hU.p43, by rw [P 45 (by unfold KP; omega)]; exact hU.p45,
    by rw [P 46 (by unfold KP; omega)]; exact hU.p46, by rw [P 47 (by unfold KP; omega)]; exact hU.p47,
    by rw [P 401 (by unfold KP; omega)]; exact hU.p401, by rw [P 402 (by unfold KP; omega)]; exact hU.p402,
    by rw [P 404 (by unfold KP; omega)]; exact hU.p404, by rw [P 405 (by unfold KP; omega)]; exact hU.p405,
    by rw [P 447 (by unfold KP; omega)]; exact hU.p447,
    by rw [R 532 (by unfold KR; omega)]; exact hU.r532, by rw [R 550 (by unfold KR; omega)]; exact hU.r550,
    ?_, ?_, ?_, hU.hp⟩
  · intro x z
    rw [hI _ (by positivity), hI _ (by positivity)]; exact hU.tab x z
  · intro j hj i hi
    rw [hI _ (by have := p_lt_recA (k := k) p j; have := hU.hp; omega)]; exact hU.recs j hj i hi
  · intro i hi v hv
    rw [I _ (fun hz => by
      unfold InZones at hz
      have : (0 : ℤ) ≤ (i : ℤ) * ((n : ℤ) + k + 6) := by positivity
      omega)]
    exact hU.tabs i hi v hv
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma zone_in (k z r : ℕ) (hz1 : 1 ≤ z) (hz : z ≤ 4) (hr : r ≤ k) : InZones k (zb k z - r) := by
  unfold InZones zb
  push_cast
  have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
  have : (1 : ℤ) ≤ z := by exact_mod_cast hz1
  have : (r : ℤ) ≤ k := by exact_mod_cast hr
  constructor <;> nlinarith
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma bit_full (sz : ℕ) (h : 1 ≤ sz) : bit (2 ^ sz - 1) 0 = 1 := by
  unfold bit
  obtain ⟨m, rfl⟩ : ∃ m, sz = m + 1 := ⟨sz - 1, by omega⟩
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ]; simp; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma ZZERO_noloop : ZZERO.NoLoop := by simp [ZZERO, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma ZZERO_steps (y : MState) : ZZERO.steps y ≤ 6 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [ZZERO, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma ZZERO_fin (y : MState) (h550 : y.core.regs 550 = 0) :
    let z := ZZERO.fin y
    let S := y.core.ptrs 410 - y.core.ptrs 402
    rdC z (S + 2) = 0 ∧ (∀ w, w ≠ S + 2 → w ≠ S + 3 → z.core.mem w = y.core.mem w) ∧
    z.intMem = y.intMem ∧ z.core.regs = y.core.regs ∧ (∀ q, q ≠ 535 → z.core.ptrs q = y.core.ptrs q) := by
  intro z S
  simp only [z, S, ZZERO, B.sq, Stmt2.fin]
  refine ⟨?_, fun w h1 h2 => ?_, by simp [Stmt2.fin], by simp [Stmt2.fin],
    fun q hq => by simp [Stmt2.fin, Function.update_apply, hq]⟩
  · apply Complex.ext <;> simp [Stmt2.fin, rdC, Function.update_apply, add_assoc, h550]
  · simp [Stmt2.fin, Function.update_apply, add_assoc]; rw [if_neg (by omega), if_neg (by omega)]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma recA_inj (k : ℕ) (p : ℤ) (a b : ℕ) (h : recA k p a = recA k p b) : a = b := by
  unfold recA at h
  have h' : (a : ℤ) * (3 * k + 3) = b * (3 * k + 3) := by linarith
  have := mul_right_cancel₀ (by positivity : ((3 : ℤ) * k + 3) ≠ 0) h'
  exact_mod_cast this
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UCtx_tick {k n : ℕ} {p : ℤ} {t : ℝ} {y : MState} (h : UCtx k n p t y) : UCtx k n p t (tick y) :=
  UCtx_frame h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma MR.tick' {k n : ℕ} {p : ℤ} {t τ : ℝ} {ex el : ℕ → ℂ} {j : ℕ} {y y3 : MState}
    (h : MR k n p t τ ex el j y y3) : MR k n p t τ ex el j y (tick y3) :=
  ⟨UCtx_tick h.U, h.p410, h.p411, h.z, h.mem, h.int, h.ptrs, h.regs⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
theorem IDXB_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t τ : ℝ) (hτ0 : 0 ≤ τ) (ex el : ℕ → ℂ)
    (j : ℕ) (hj : j < Kc k n) (hidx : isIdxD k (Dseq k n j)) (y : MState) (hU : UCtx k n p t y)
    (h410 : y.core.ptrs 410 = recA k p j) (h431 : y.core.ptrs 431 = Dseq k n j 0)
    (hex : exOf k n p y = ex) (hel : elOf k p y = el) (hτ : y.core.mem (-2) = τ) :
    Runs (sq [EPP k, URSP k, FZ]) y (fun z => MR k n p t τ ex el j y z) (cEP k + cURSP k + 40) := by
  set D := Dseq k n j with hD
  have hsk : D 0 ≤ k := hidx.2.1
  have hs1 : 1 ≤ D 0 := by obtain ⟨r, hr, -⟩ := hidx.2.2; omega
  have hpow : 2 ^ D 0 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hsk
  have hDn := Dn_gt' k n p
  have hp := hU.hp
  simp only [B.sq]
  refine Runs.seq_pred (runs_of (EPP_run k n hk hn p t y hU j hj hidx h410 h431)) (fun y2 hy2 => ?_)
    (by omega)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hy2
  rw [hex, hel] at e6
  refine Runs.seq_pred (URSP_run k (D 0) (-3 * Dn k n p) (EPm k n ex D) (EPm k n el D) y2 hsk
    e1.p404 (by rw [e4, h431]) e5 e1.p10 e1.p11 e1.p46 (fun w hw => e6 w hw)) (fun y3 hy3 => ?_) (by omega)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hy3
  have m3 : y3.core.mem (-2) = τ := by
    rw [f3 _ (fun u _ i _ hi8 => by
      have : (i : ℤ) < 8 := by exact_mod_cast hi8
      have : (0 : ℤ) ≤ u := by positivity
      omega), e7 _ (notMb_gt k n p _ (by omega)), hτ]
  refine Runs.of_fin FZ_noloop ?_ ((FZ_steps _).trans (by omega))
  obtain ⟨g1, g2, g3, g4, g5⟩ := FZ_fin y3 τ hτ0 m3
  have P3 : ∀ q, UF q → y3.core.ptrs q = y2.core.ptrs q := f5
  have S3 : y3.core.ptrs 410 - y3.core.ptrs 402 = scC k n p j := by
    rw [P3 410 (by unfold UF VF; omega), P3 402 (by unfold UF VF; omega), e2, e1.p402, h410]; unfold scC; ring
  have hu1 : 2 ^ D 0 - 1 < 2 ^ D 0 := by have : 1 ≤ 2 ^ D 0 := Nat.one_le_two_pow; omega
  obtain ⟨k1, k2⟩ := f1 (2 ^ D 0 - 1) hu1 (bit_full _ hs1)
  have Q3 : y3.core.ptrs 434 + 8 = -3 * Dn k n p - 8 * ((2 ^ D 0 - 1 : ℕ) : ℤ) := by
    rw [f2]; have : 1 ≤ 2 ^ D 0 := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]; ring
  have r3 : y3.core.regs 532 = t := by rw [f6 532 (by omega), e1.r532]
  
  have zP : ∀ q, q < 400 ∨ q = 410 ∨ q = 411 ∨ KP q → (FZ.fin y3).core.ptrs q = y2.core.ptrs q := fun q hq => by
    rw [g4 q (by unfold KP at hq; omega) (by unfold KP at hq; omega) (by unfold KP at hq; omega)
      (by unfold KP at hq; omega), P3 q (by unfold UF VF KP at *; omega)]
  have zR : ∀ q, KR q → (FZ.fin y3).core.regs q = y2.core.regs q := fun q hq => by
    rw [g5 q (by unfold KR at hq; omega), f6 q (by unfold KR at hq; omega)]
  have zI : ∀ w, ¬ InZones k w → (FZ.fin y3).intMem w = y2.intMem w := fun w hw => by
    rw [g3, f4 w (fun r hr e => hw (e ▸ zone_in k 1 r (by norm_num) (by norm_num) hr))
      (fun r hr e => hw (e ▸ zone_in k 2 r (by norm_num) (by norm_num) hr))]
  refine ⟨UCtx_frame e1 (fun q hq => zP q (Or.inr (Or.inr (Or.inr hq)))) zR zI,
    by rw [zP 410 (by omega), e2], by rw [zP 411 (by omega), e3], ?_, fun w h2 h3 hmb => ?_,
    fun w hw => by rw [zI w hw, e8 w hw], fun q hq => by rw [zP q (Or.inl hq), e9 q hq],
    fun q hq => by rw [zR q (Or.inl hq), e10 q hq]⟩
  · rw [← S3, g1, Q3]
    have hk1 : rdC y3 (-3 * Dn k n p - 8 * ((2 ^ D 0 - 1 : ℕ) : ℤ) + 4) = KUm (D 0) (EPm k n ex D) (2 ^ D 0 - 1) := k1
    have hk2 : rdC y3 (-3 * Dn k n p - 8 * ((2 ^ D 0 - 1 : ℕ) : ℤ) + 6) = KUm (D 0) (EPm k n el D) (2 ^ D 0 - 1) := k2
    rw [hk1, hk2, r3]
    unfold Zspec; rw [if_pos hidx]
  · rw [g2 w (by rw [S3]; exact h2) (by rw [S3]; exact h3), f3 w (fun u hu i _ hi8 => hmb u (by omega) i (by exact_mod_cast hi8)),
      e7 w hmb]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma not_wr_succ {k n : ℕ} {p : ℤ} {j : ℕ} {w : ℤ} (h : ¬ Wr k n p (j + 1) w) :
    ¬ Wr k n p j w ∧ w ≠ scC k n p j + 2 ∧ w ≠ scC k n p j + 3 ∧
      (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) := by
  refine ⟨fun h' => h ?_, fun e => h (Or.inl ⟨j, by omega, Or.inl e⟩), fun e => h (Or.inl ⟨j, by omega, Or.inr e⟩),
    fun u hu i hi e => h (Or.inr ⟨u, hu, i, hi, e⟩)⟩
  rcases h' with ⟨j', hj', hh⟩ | hh
  · exact Or.inl ⟨j', by omega, hh⟩
  · exact Or.inr hh
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma MR_of {k n : ℕ} {p : ℤ} {t τ : ℝ} {ex el : ℕ → ℂ} {j : ℕ} {x y z : MState}
    (h : MR k n p t τ ex el j x z) (h410 : x.core.ptrs 410 = y.core.ptrs 410)
    (h411 : x.core.ptrs 411 = y.core.ptrs 411) (hm : x.core.mem = y.core.mem) (hi : x.intMem = y.intMem)
    (hp : ∀ q < 400, x.core.ptrs q = y.core.ptrs q) (hr : ∀ q < 400, x.core.regs q = y.core.regs q) :
    MR k n p t τ ex el j y (tick z) :=
  ⟨UCtx_tick h.U, h.p410.trans h410, h.p411.trans h411, h.z,
    fun w h2 h3 hmb => (h.mem w h2 h3 hmb).trans (by rw [hm]), fun w hw => (h.int w hw).trans (by rw [hi]),
    fun q hq => (h.ptrs q hq).trans (hp q hq), fun q hq => (h.regs q hq).trans (hr q hq)⟩
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
theorem P2_step (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t τ : ℝ) (hτ0 : 0 ≤ τ) (s : MState)
    (hτ : s.core.mem (-2) = τ) (j : ℕ) (hj : j < Kc k n) (y : MState) (hy : PI k n p t τ s j y) :
    Runs (P2BODY k) (tick y) (fun y' => PI k n p t τ s (j + 1) (tick y')) (cB k) := by
  have hp := hy.U.hp
  have hDn := Dn_gt' k n p
  have hU1 : UCtx k n p t (tick y) := UCtx_tick hy.U
  simp only [P2BODY, B.sq]
  refine Runs.seq_pred (runs_of (IDXT_run k n hn (tick y) p j hj hy.U.recs hy.p410 hy.U.p46 hy.U.p10))
    (fun y1 hy1 => ?_) (by unfold cB; omega)
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hy1
  have U1 : UCtx k n p t y1 := UCtx_frame hU1 (fun q hq => q6 q (by unfold KP at hq; omega)
    (by unfold KP at hq; omega) (by unfold KP at hq; omega) (by unfold KP at hq; omega)
    (by unfold KP at hq; omega)) (fun q _ => by rw [q5]) (fun w _ => by rw [q3])
  have y410 : y1.core.ptrs 410 = y.core.ptrs 410 := q6 410 (by omega) (by omega) (by omega) (by omega) (by omega)
  have y411 : y1.core.ptrs 411 = y.core.ptrs 411 := q6 411 (by omega) (by omega) (by omega) (by omega) (by omega)
  have yP : ∀ q < 400, y1.core.ptrs q = y.core.ptrs q := fun q hq =>
    q6 q (by omega) (by omega) (by omega) (by omega) (by omega)
  have hexy := exOf_eq_of k n hk p hp j hj.le (tick y1) s (fun w hw => by rw [tick_mem, q4]; exact hy.mem w hw)
  refine Runs.seq_pred (Q := fun y3 => MR k n p t τ (exOf k n p s) (elOf k p s) j y y3)
    (c1 := cEP k + cURSP k + 42) ?_ (fun y3 hy3 => ?_) (by unfold cB; omega)
  · by_cases hidx : isIdxD k (Dseq k n j)
    · have hc : ¬ y1.core.ptrs 430 ≤ y1.core.ptrs 10 := by rw [q1, if_pos hidx, U1.p10]; norm_num
      have h431 : (tick y1).core.ptrs 431 = Dseq k n j 0 := by
        rw [tick_ptrs, q2, A1.recCell_valid k n j hidx.1 0]
      refine Runs.ite_f hc ((IDXB_run k n hk hn p t τ hτ0 _ _ j hj hidx (tick y1) (UCtx_tick U1)
        (by rw [tick_ptrs, y410]; exact hy.p410) h431 hexy.1 hexy.2.1 (hexy.2.2.trans hτ)).mono
        (fun z hz => ?_) le_rfl)
      exact MR_of hz y410 y411 (by rw [tick_mem, q4]; rfl) (by rw [tick_intMem, q3]; rfl) yP
        (fun q _ => by rw [tick_regs, q5]; rfl)
    · have hc : y1.core.ptrs 430 ≤ y1.core.ptrs 10 := by rw [q1, if_neg hidx, U1.p10]
      refine Runs.ite_t hc (Runs.of_fin ZZERO_noloop ?_ ((ZZERO_steps _).trans (by omega)))
      obtain ⟨g1, g2, g3, g4, g5⟩ := ZZERO_fin (tick y1) U1.r550
      have S1 : (tick y1).core.ptrs 410 - (tick y1).core.ptrs 402 = scC k n p j := by
        rw [tick_ptrs, y410, hy.p410, U1.p402]; unfold scC; ring
      rw [S1] at g1 g2
      refine ⟨UCtx_frame (UCtx_tick U1) (fun q hq => g5 q (by unfold KP at hq; omega)) (fun q _ => by rw [g4])
        (fun w _ => by rw [g3]), by rw [g5 410 (by omega), tick_ptrs, y410],
        by rw [g5 411 (by omega), tick_ptrs, y411], ?_, fun w h2 h3 _ => ?_, fun w _ => ?_,
        fun q hq => by rw [g5 q (by omega), tick_ptrs, yP q hq], fun q _ => by rw [g4, tick_regs, q5]; rfl⟩
      · rw [g1]; unfold Zspec; rw [if_neg hidx]
      · rw [g2 w h2 h3, tick_mem, q4]; rfl
      · rw [g3, tick_intMem, q3]; rfl
  · have U3 := hy3.U
    refine Runs.ins_pred (by trivial) ?_ (by unfold cB; omega)
    refine Runs.last (by trivial) ?_ (by unfold cB; omega)
    constructor
    · exact UCtx_frame U3 (fun q hq => by
        simp [Function.update_apply, show q ≠ 410 by unfold KP at hq; omega, show q ≠ 411 by unfold KP at hq; omega])
        (fun q _ => by simp) (fun w _ => by simp)
    · simp [Function.update_apply, hy3.p410, hy.p410, U3.p18]; unfold recA; push_cast; ring
    · simp [Function.update_apply, hy3.p411, hy.p411]
    · intro j' hj'
      simp only [tick_eq, ains_pinc, ains_padd]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · have hne : j' ≠ j := hj'.ne
        have a1 : recA k p j' ≠ recA k p j := fun e => hne (recA_inj k p j' j e)
        have a2 := recA_diff_ne k hk p j' j 1 (by norm_num) (by norm_num)
        have a3 := recA_diff_ne k hk p j j' 1 (by norm_num) (by norm_num)
        have mb := fun (i : ℤ) (hi : 0 ≤ i) => notMb_gt k n p (scC k n p j' + i) (by
          unfold scC; have := p_lt_recA (k := k) p j'; omega)
        rw [← hy.z j' hj']
        simp only [rdC]
        rw [hy3.mem _ (by unfold scC; omega) (by unfold scC; omega) (by simpa using mb 2 (by norm_num)),
          hy3.mem _ (by unfold scC; omega) (by unfold scC; omega) (by simpa [add_assoc] using mb 3 (by norm_num))]
      · exact hy3.z
    · intro w hw
      obtain ⟨n1, n2, n3, n4⟩ := not_wr_succ hw
      simp only [tick_eq, ains_pinc, ains_padd]
      rw [hy3.mem w n2 n3 n4, hy.mem w n1]
    · intro w hw; simp only [tick_eq, ains_pinc, ains_padd]; rw [hy3.int w hw, hy.int w hw]
    · intro q hq
      simp only [tick_eq, ains_pinc, ains_padd]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy3.ptrs q hq, hy.ptrs q hq]
    · intro q hq; simp only [tick_eq, ains_pinc, ains_padd]; rw [hy3.regs q hq, hy.regs q hq]
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma PC.cost_ok (k : ℕ) : PC.cB k + 2 ≤ cP2 k := by
  unfold PC.cB PC.cURSP PC.cUB PC.cU cEP cP2
  have ha : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h8 : 8 ^ (k + 1) = 8 * (2 ^ k) ^ 3 := by
    rw [pow_succ, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, show 3 * k = k * 3 by ring, pow_mul]; ring
  rw [h8]
  generalize 2 ^ k = a at ha ⊢
  have hA2 : a * a ≤ a ^ 3 := by nlinarith
  have hA1 : a ≤ a ^ 3 := by nlinarith
  have hA0 : 1 ≤ a ^ 3 := by nlinarith
  generalize a ^ 3 = A at hA2 hA1 hA0 ⊢
  have e1 : a * (a * (25 * k + 97) + 5 * k + 40 + 10 * k + 30 + 2) =
      a * a * (25 * k + 97) + a * (15 * k + 72) := by ring
  have b1 : a * a * (25 * k + 97) ≤ A * (25 * k + 97) := Nat.mul_le_mul_right _ hA2
  have b2 : a * (15 * k + 72) ≤ A * (15 * k + 72) := Nat.mul_le_mul_right _ hA1
  have b3 : 13 * k + 73 ≤ A * (13 * k + 73) := Nat.le_mul_of_pos_left _ (by omega)
  have b4 : A * (53 * k + 242) ≤ 20000 * (k + 1) ^ 2 * (8 * A) := by
    have : 53 * k + 242 ≤ 160000 * (k + 1) ^ 2 := by nlinarith
    calc A * (53 * k + 242) ≤ A * (160000 * (k + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = 20000 * (k + 1) ^ 2 * (8 * A) := by ring
  have : A * (25 * k + 97) + A * (15 * k + 72) + A * (13 * k + 73) = A * (53 * k + 242) := by ring
  nlinarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
theorem PASS2_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t τ : ℝ) (s : MState) (hU : UCtx k n p t s)
    (hτ : s.core.mem (-2) = τ) (hτ0 : 0 ≤ τ) :
    ∃ s' m, Exec2 (PASS2 k) s s' m ∧ m ≤ cP2 k * (Kc k n + 1) ∧ UCtx k n p t s' ∧
      (∀ j < Kc k n, rdC s' (scC k n p j + 2) = Zspec k n t τ (exOf k n p s) (elOf k p s) (Dseq k n j)) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j + 2 ∧ w ≠ scC k n p j + 3) →
        (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) := by
  have hcP : 4 ≤ cP2 k := by
    unfold cP2
    have : 1 ≤ (k + 1) ^ 2 * 8 ^ (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hcost := PC.cost_ok k
  have h1 : Kc k n * (PC.cB k + 2) ≤ Kc k n * cP2 k := Nat.mul_le_mul_left _ (by omega)
  have h2 : cP2 k * (Kc k n + 1) = Kc k n * cP2 k + cP2 k := by ring
  suffices H : Runs (PASS2 k) s (fun s' => UCtx k n p t s' ∧
      (∀ j < Kc k n, rdC s' (scC k n p j + 2) = Zspec k n t τ (exOf k n p s) (elOf k p s) (Dseq k n j)) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j + 2 ∧ w ≠ scC k n p j + 3) →
        (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q))
      (cP2 k * (Kc k n + 1)) from H
  simp only [PASS2, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine PC.Runs.ins_eq (by trivial) (fun y0 e0 => ?_) (by omega)
  have f_mem : y0.core.mem = s.core.mem := by rw [e0]; simp
  have f_int : y0.intMem = s.intMem := by rw [e0]; simp
  have f_regs : y0.core.regs = s.core.regs := by rw [e0]; simp
  have f410 : y0.core.ptrs 410 = p + 1 := by rw [e0]; simp [Function.update_apply, hU.p12]
  have f411 : y0.core.ptrs 411 = 0 := by rw [e0]; simp [Function.update_apply]
  have f_p : ∀ q, q ≠ 410 → q ≠ 411 → y0.core.ptrs q = s.core.ptrs q := fun q h1 h2 => by
    rw [e0]; simp [Function.update_apply, h1, h2]
  refine (Runs.forLoop (x := 14) (y := 411) (PC.PI k n p t τ s) (Kc k n) (PC.cB k)
    (fun j y hy => ⟨hy.U.p14, hy.p411⟩)
    (fun j hj y hy => PC.P2_step k n hk hn p t τ hτ0 s hτ j hj y hy) y0 ?_).mono (fun y hy => ?_) (by omega)
  · refine ⟨PC.UCtx_frame hU (fun q hq => f_p q (by unfold PC.KP at hq; omega) (by unfold PC.KP at hq; omega))
      (fun q _ => by rw [f_regs]) (fun w _ => by rw [f_int]), by rw [f410]; simp [recA], f411,
      fun j hj => absurd hj (by omega), fun w _ => by rw [f_mem], fun w _ => by rw [f_int],
      fun q hq => f_p q (by omega) (by omega), fun q _ => by rw [f_regs]⟩
  · obtain ⟨sT, hT, rfl⟩ := hy
    exact ⟨PC.UCtx_tick hT.U, fun j hj => hT.z j hj, fun w hw1 hw2 => hT.mem w (PC.not_wr_of k n p _ w hw1 hw2),
      fun w hw => hT.int w hw, fun q hq => hT.ptrs q hq, fun q hq => hT.regs q hq⟩
end LindbladStructLearn.Mach.M11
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
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma UCtx.tick' {p : ℤ} {t : ℝ} {s : MState} (h : UCtx k n p t s) : UCtx k n p t (Mach.tick s) :=
  ⟨h.p0, h.p10, h.p11, h.p12, h.p14, h.p18, h.p43, h.p45, h.p46, h.p47, h.p401, h.p402, h.p404, h.p405, h.p447,
    h.r532, h.r550, h.tab, h.recs, h.tabs, h.hp⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma round_eq (ρ : ℝ) (hρ : 0 ≤ ρ) (a c : ℝ) :
    roundVec ρ (fun _ : Unit => (⟨a, c⟩ : ℂ)) () =
      ⟨if a * a + c * c - ρ * ρ ≤ 0 then 0 else a, if a * a + c * c - ρ * ρ ≤ 0 then 0 else c⟩ := by
  unfold roundVec
  have hn : ‖(⟨a, c⟩ : ℂ)‖ ≤ ρ ↔ a * a + c * c - ρ * ρ ≤ 0 := by
    have h1 : ‖(⟨a, c⟩ : ℂ)‖ ^ 2 = a * a + c * c := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hρ two_ne_zero, h1]
    constructor <;> intro h <;> nlinarith
  by_cases h : a * a + c * c - ρ * ρ ≤ 0
  · rw [if_pos (hn.2 h), if_pos h, if_pos h]; rfl
  · rw [if_neg (fun h' => h (hn.1 h')), if_neg h, if_neg h]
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
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m3 (k : ℕ) : (t3 k).length = (PRE11b k).len := Stmt2.comp_length _ _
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
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t τ : ℝ) (s : MState) (hU : UCtx k n p t s)
    (hτ : s.core.mem (-2) = τ) (hτ0 : 0 ≤ τ),
    ∃ s' m, Exec2 (PASS2 k) s s' m ∧ m ≤ cP2 k * (Kc k n + 1) ∧ UCtx k n p t s' ∧
      (∀ j < Kc k n, rdC s' (scC k n p j + 2) = Zspec k n t τ (exOf k n p s) (elOf k p s) (Dseq k n j)) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j + 2 ∧ w ≠ scC k n p j + 3) →
        (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) :=
  @LindbladStructLearn.Mach.M11.PASS2_run
end LindbladStructLearn.Mach.M11
