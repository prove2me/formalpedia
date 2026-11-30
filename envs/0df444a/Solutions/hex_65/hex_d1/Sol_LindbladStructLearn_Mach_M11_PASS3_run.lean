-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.PASS3_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:28.401162+00:00
-- url     : https://prove2.me/submissions/e2944fef-7ab2-46e3-bda7-937c4868a6ea

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_79.hex_c8.Thm_LindbladStructLearn_Mach_M11_IDXT_run
import Theorems.hex_4e.hex_16.Thm_LindbladStructLearn_Mach_M11_RESTR_run
import Theorems.hex_cb.hex_f2.Thm_LindbladStructLearn_Mach_M11_PD_XCOMP_run

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.refl (s : MState) : DetRun P 0 s s := ⟨fun i hi => absurd hi (by omega), rfl⟩
end LindbladStructLearn.Mach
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
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.refl (s : MState) : Same s s := ⟨rfl, rfl, rfl, rfl⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.refl (s : MState) (S : Finset ℕ) : RegFix s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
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
lemma FrP.refl (s : MState) (S : Set ℕ) : FrP s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_succ (k : ℕ) (p : ℤ) (j : ℕ) : recA k p (j + 1) = recA k p j + (3 * k + 3) := by
  unfold recA; push_cast; ring
end LindbladStructLearn.Mach.B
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma p_lt_recA (p : ℤ) (j : ℕ) : p < recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : InRange k n D) (i : ℕ) (h1 : k + 1 ≤ i) (h2 : i ≤ 3 * k) : D i < 4 := by
  have := hD i h2; simp only [Rec.rad, show i ≠ 0 by omega, if_false, show ¬ i ≤ k by omega] at this; exact this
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
lemma m7 (k : ℕ) : (t7 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m8 (k : ℕ) : (t8 k).length = ROUND18.len := Stmt2.comp_length _ _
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
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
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
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL
  exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if h : r < (keepL D keep).length then D (1 + (keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega)]
  have e : 1 + r - 1 = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if h : r < (keepL D keep).length then f1 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + k + r - 1 - k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if h : r < (keepL D keep).length then f2 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + 2 * k + r - 1 - 2 * k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma mem_keepL {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} : r ∈ keepL D keep ↔ r < D 0 ∧ keep r = true := by
  simp [keepL]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_length_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get (D : ℕ → ℕ) (keep : ℕ → Bool) (r' : ℕ) (h : r' < (keepL D keep).length) :
    (keepL D keep)[r'] < D 0 ∧ keep (keepL D keep)[r'] = true :=
  mem_keepL.1 (List.getElem_mem h)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_zeroG : compD k D keep f1 f2 0 = (keepL D keep).length := by
  simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_siteG (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + r') =
      if h : r' < (keepL D keep).length then D (1 + (keepL D keep)[r']) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + r' - 1 = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l1G (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + k + r') =
      if h : r' < (keepL D keep).length then f1 (keepL D keep)[r'] else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + k + r' - 1 - k = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l2G (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + 2 * k + r') =
      if h : r' < (keepL D keep).length then f2 (keepL D keep)[r'] else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + 2 * k + r' - 1 - 2 * k = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
variable {D keep f1 f2}
lemma compD_inRangeG (hn : 1 ≤ n) (hD : InRange k n D) (hf1 : ∀ r < D 0, f1 r < 4)
    (hf2 : ∀ r < D 0, f2 r < 4) : InRange k n (compD k D keep f1 f2) := by
  have hs := s_le hD
  have hL := keepL_length_le D keep
  intro i hi
  rcases pos_cases (k := k) i hi with h | ⟨r', hr, rfl⟩ | ⟨r', hr, rfl⟩ | ⟨r', hr, rfl⟩
  · subst h; rw [compD_zeroG]; simp [rad]; omega
  · rw [compD_siteG D keep f1 f2 r' hr, rad, if_neg (by omega), if_pos (by omega)]
    split_ifs with h
    · exact site_lt hD _ (by have := (keepL_get D keep r' h).1; omega)
    · omega
  · rw [compD_l1G D keep f1 f2 r' hr, rad, if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · exact hf1 _ (keepL_get D keep r' h).1
    · omega
  · rw [compD_l2G D keep f1 f2 r' hr, rad, if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · exact hf2 _ (keepL_get D keep r' h).1
    · omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma bit_zero_or_one (u r : ℕ) : bit u r = 0 ∨ bit u r = 1 := by
  unfold bit; omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma L1_eq_f4 (D : ℕ → ℕ) (r : ℕ) : L1 k D r = f4 (D (1 + k + r)) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma L2_eq_f4 (D : ℕ → ℕ) (r : ℕ) : L2 k D r = f4 (D (1 + 2 * k + r)) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma mem_posSet_site (u r : ℕ) (hr : r < D 0) (i : Fin n) (hi : (i : ℕ) = D (1 + r)) :
    i ∈ posSet k n D u ↔ bit u r = 1 := by
  have hs := s_le hD
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r', hr', hb, he⟩
    rwa [site_inj hv hs hr hr' (hi.symm.trans he.symm)]
  · intro hb; exact ⟨r, hr, hb, hi.symm⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma restrD_hyps :
    (∀ r < D 0, D (1 + k + r) < 4) ∧ (∀ r < D 0, D (1 + 2 * k + r) < 4) ∧
    ∀ (keep : ℕ → Bool), ∀ r < D 0, keep r = true → ¬ (D (1 + k + r) = 0 ∧ D (1 + 2 * k + r) = 0) := by
  have hs := s_le hD
  exact ⟨fun r hr => l1_lt hD r (by omega), fun r hr => l2_lt hD r (by omega),
    fun _ r hr _ => ((hv r (by omega)).2 hr).1⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma restrD_inRange (hn : 1 ≤ n) (u : ℕ) : InRange k n (restrD k D u) :=
  compD_inRangeG hn hD (restrD_hyps hD hv).1 (restrD_hyps hD hv).2.1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma eqOut_iff (u : ℕ) : eqOut k D u = true ↔
    ∀ i ∉ posSet k n D u, (pairOf n k D).1 i = (pairOf n k D).2 i := by
  have hs := s_le hD
  unfold eqOut
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h i hi
    by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have b := pairOf_site hD hv r hr i he.symm
      have m := mem_posSet_site hD hv u r hr i he.symm
      rcases h r hr with h1 | h1
      · exact absurd (m.2 h1) hi
      · rw [b.1, b.2, L1_eq_f4, L2_eq_f4, h1]
    · push Not at hex
      have b := pairOf_off (k := k) i hex
      rw [b.1, b.2]
  · intro h r hr
    rcases bit_zero_or_one u r with hb | hb
    · right
      have hlt : D (1 + r) < n := site_lt hD r (by omega)
      have hni : (⟨D (1 + r), hlt⟩ : Fin n) ∉ posSet k n D u := by
        rw [mem_posSet_site hD hv u r hr _ rfl]; omega
      have := h _ hni
      rw [(pairOf_site hD hv r hr _ rfl).1, (pairOf_site hD hv r hr _ rfl).2] at this
      have := congrArg Fin.val this
      rwa [L1_val hD r (by omega), L2_val hD r (by omega)] at this
    · left; exact hb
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
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
theorem POW2_run (s : MState) (e : ℕ) (h431 : s.core.ptrs 431 = e) :
    ∃ s' m, Exec2 POW2 s s' m ∧ m ≤ 4 * e + 4 ∧ s'.core.ptrs 432 = 2 ^ e ∧
      s'.intMem = s.intMem ∧ s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 432 → q ≠ 536 → s'.core.ptrs q = s.core.ptrs q := by
  classical
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs 432 = 2 ^ j ∧ t.core.ptrs 536 = j ∧
    (∀ q, q ≠ 432 → q ≠ 536 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.mem = s.core.mem ∧
    t.core.regs = s.core.regs ∧ t.intMem = s.intMem
  refine Runs.toEx ?_
  simp only [POW2, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 431) (y := 536) Inv e 2 (fun j t ht => ⟨?_, ht.2.1⟩)
    (fun j hj t ht => ?_) _ ?_).mono (fun u hu => ?_) (by omega)
  · rw [ht.2.2.1 431 (by norm_num) (by norm_num), h431]
  · obtain ⟨t1, t2, tp, tm, tr, ti⟩ := ht
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    simp only [B.sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq, Function.update_apply]
    refine ⟨?_, ?_, fun q h1 h2 => ?_, tm, tr, ti⟩
    · simp [t1, pow_succ]; ring
    · simp [t2]
    · simp [h1, h2, tp q h1 h2]
  · refine ⟨by simp, by simp, fun q h1 h2 => by simp [h1, h2], rfl, rfl, rfl⟩
  · obtain ⟨sT, ⟨t1, t2, tp, tm, tr, ti⟩, rfl⟩ := hu
    exact ⟨t1, ti, tm, tr, tp⟩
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
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma oval_sum (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ),
    ∑ i ∈ Finset.range (q + 1), D i * ∏ i' ∈ Finset.Ioc i q, Rec.rad k n i' = Rec.oval k n q D
  | 0, D => by simp [Rec.oval]
  | q + 1, D => by
      rw [Finset.sum_range_succ, Rec.oval, ← oval_sum k n q D, Finset.sum_mul]
      simp only [Finset.Ioc_self, Finset.prod_empty, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.prod_Ioc_succ_top (by simp at hi; omega), mul_assoc]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma wt_sum (k n : ℕ) (D : ℕ → ℕ) :
    ∑ i ∈ Finset.range (3 * k + 1), D i * wt k n i * (3 * k + 3) = oN k n D * (3 * k + 3) := by
  rw [← Finset.sum_mul]; unfold oN wt; rw [← oval_sum]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
theorem LOOK_run (k n z : ℕ) (hn : 1 ≤ n) (hz : z ≤ 4) (s : MState) (p : ℤ) (h12 : s.core.ptrs 12 = p)
    (h405 : s.core.ptrs 405 = n + k + 6) (h447 : s.core.ptrs 447 = 3 * k + 1) (htabs : TabsOK k n s.intMem)
    (D : ℕ → ℕ) (hD : InRange k n D) (hDV : ∀ i ≤ 3 * k, s.intMem (zb k z - i) = D i) :
    ∃ s' m, Exec2 (LOOK k z) s s' m ∧ m ≤ 30 * k + 20 ∧ s'.core.ptrs 440 = recA k p (oN k n D) ∧
      s'.intMem = s.intMem ∧ s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, (q < 440 ∨ 446 < q) → s'.core.ptrs q = s.core.ptrs q := by
  classical
  let S : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, D i * wt k n i * (3 * k + 3)
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs 440 = p + 1 + (S j : ℤ) ∧ t.core.ptrs 441 = zb k 5 - (j : ℤ) * ((n : ℤ) + k + 6) ∧
    t.core.ptrs 442 = zb k z - j ∧ t.core.ptrs 446 = j ∧
    (∀ q, (q < 440 ∨ 446 < q) → t.core.ptrs q = s.core.ptrs q) ∧ t.intMem = s.intMem ∧
    t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs
  refine Runs.toEx ?_
  simp only [LOOK, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 447) (y := 446) Inv (3 * k + 1) 7 (fun j t ht => ⟨?_, ht.2.2.2.1⟩)
    (fun j hj t ht => ?_) _ ?_).mono (fun u hu => ?_) (by norm_num; omega)
  · rw [ht.2.2.2.2.1 447 (by norm_num), h447]; push_cast; ring
  · obtain ⟨t440, t441, t442, t446, tp, ti, tm, tr⟩ := ht
    have hj' : j ≤ 3 * k := by omega
    have hDj : t.intMem (t.core.ptrs 442) = D j := by rw [ti, t442, hDV j hj']
    have hT : t.intMem (t.core.ptrs 441 - (D j : ℤ)) = ((D j * wt k n j * (3 * k + 3) : ℕ) : ℤ) := by
      rw [ti, t441, htabs j hj' (D j) (hD j hj').le]
    have t405 : t.core.ptrs 405 = n + k + 6 := by rw [tp 405 (by norm_num), h405]
    refine Runs.of_fin (by simp [lookBody, B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [lookBody, B.sq, Stmt2.steps])
    simp only [lookBody, B.sq, Stmt2.fin, ild, psb, pad, pde, pin, ains_iload, ains_psub, ains_padd,
      ains_pdec, ains_pinc, tick_eq]
    refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ti, tm, tr⟩
    · simp only [Function.update_apply]; simp only [if_true, if_false, show (444:ℕ) ≠ 443 by norm_num,
        show (445:ℕ) ≠ 443 by norm_num, show (445:ℕ) ≠ 444 by norm_num, show (440:ℕ) ≠ 443 by norm_num,
        show (440:ℕ) ≠ 444 by norm_num, show (440:ℕ) ≠ 445 by norm_num, show (440:ℕ) ≠ 441 by norm_num,
        show (440:ℕ) ≠ 442 by norm_num, show (440:ℕ) ≠ 446 by norm_num, show (444:ℕ) ≠ 441 by norm_num, show (441:ℕ) ≠ 443 by norm_num,
        hDj, t440]
      rw [hT]; simp only [S, Finset.sum_range_succ]; push_cast; ring
    · simp [Function.update_apply, t441, t405]; ring
    · simp [Function.update_apply, t442]; ring
    · simp [Function.update_apply, t446]
    · have : q ≠ 440 ∧ q ≠ 441 ∧ q ≠ 442 ∧ q ≠ 443 ∧ q ≠ 444 ∧ q ≠ 445 ∧ q ≠ 446 := by omega
      simp [Function.update_apply, this, tp q hq]
  · refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, rfl, rfl, rfl⟩
    · simp [S, h12]
    · simp
    · simp
    · simp
    · have : q ≠ 440 ∧ q ≠ 441 ∧ q ≠ 442 ∧ q ≠ 446 := by omega
      simp [Function.update_apply, this]
  · obtain ⟨sT, ⟨t440, -, -, -, tp, ti, tm, tr⟩, rfl⟩ := hu
    refine ⟨?_, ti, tm, tr, fun q hq => by rw [tick_ptrs, tp q hq]⟩
    rw [tick_ptrs, t440]
    simp only [S, recA]; rw [wt_sum]; push_cast; ring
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
lemma restrD_zero (k : ℕ) (D : ℕ → ℕ) (u : ℕ) : restrD k D u 0 = (Lp u (D 0)).length := by
  simp [restrD, compD, keepL_eq]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_mem_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_getD_lt (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (hr : r < (keepL D keep).length) :
    (keepL D keep).getD r 0 < D 0 := by
  apply keepL_mem_lt (keep := keep)
  rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
end LindbladStructLearn.Mach.M11.PB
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
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_site (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + r) =
    if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega), show 1 + r - 1 = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l1 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + k + r) =
    if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l2 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + 2 * k + r) =
    if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_inRange (n : ℕ) (hn : 1 ≤ n) (h0 : D 0 ≤ k) (hs : ∀ r < D 0, D (1 + r) < n)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : InRange k n (compD k D keep f1 f2) := by
  intro i hi
  have hL := keepL_len_le D keep
  rcases pos_cases (k := k) i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; simp only [Rec.rad, if_pos]; omega
  · rw [compD_site k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + r) = n := by simp only [Rec.rad]; rw [if_neg (by omega), if_pos (by omega)]
    rw [this]; split_ifs with h
    · exact hs _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l1 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h1 _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l2 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + 2 * k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h2 _ (keepL_getD_lt D keep r h)
    · omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_s {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) : D 0 ≤ k := by
  have := hD 0 (by omega); simp only [Rec.rad, if_pos] at this; omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_site {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega); simp only [Rec.rad] at this; rwa [if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_l1 {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + k + r) < 4 := by
  have := hD (1 + k + r) (by omega); simp only [Rec.rad] at this; rwa [if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_l2 {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) :
    D (1 + 2 * k + r) < 4 := by
  have := hD (1 + 2 * k + r) (by omega); simp only [Rec.rad] at this
  rwa [if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma restrD_inRange (k n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (hD : InRange k n D) (u : ℕ) :
    InRange k n (restrD k D u) := by
  have hs := inRange_s hD
  exact compD_inRange k D _ _ _ n hn hs (fun r hr => inRange_site hD r (by omega))
    (fun r hr => inRange_l1 hD r (by omega)) (fun r hr => inRange_l2 hD r (by omega))
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma oN_lt (k n : ℕ) (D : ℕ → ℕ) (hD : InRange k n D) : oN k n D < Kc k n := by
  rw [Kc_eq_oW]; exact oval_lt k n _ D hD
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.refl (k n : ℕ) (p : ℤ) (s : MState) : EF k n p s s := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.step {k n : ℕ} {p : ℤ} {s0 s s' : MState} (h : EF k n p s0 s)
    (hP : ∀ q, Kp q → s'.core.ptrs q = s.core.ptrs q) (hR : ∀ q, Kr q → s'.core.regs q = s.core.regs q)
    (hI : ∀ w, ¬ InZones k w → s'.intMem w = s.intMem w)
    (hM : ∀ w, NotMb k n p w → s'.core.mem w = s.core.mem w) : EF k n p s0 s' :=
  ⟨fun q hq => (hP q hq).trans (h.ptrs q hq), fun q hq => (hR q hq).trans (h.regs q hq),
    fun w hw => (hI w hw).trans (h.int w hw), fun w hw => (hM w hw).trans (h.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PB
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
lemma VI.tick' {k sz u : ℕ} {M0 : ℤ} {E1 E2 K1 K2 : ℕ → ℂ} {y0 : MState} {v : ℕ} {y : MState}
    (h : VI k sz u M0 E1 E2 K1 K2 y0 v y) : VI k sz u M0 E1 E2 K1 K2 y0 v (tick y) :=
  ⟨h.p504, h.p505, h.z1, h.z2, h.int, h.mem, h.ptrs, h.regs, h.a1, h.a2⟩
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
lemma keepL_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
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
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_pos (by omega)]; simp
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : Rec.InRange k n (compD k D keep f1 f2) := by
  have hs : D 0 ≤ k := Rec.s_le hD
  intro i hi
  rcases Rec.pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; unfold Rec.rad; simp; have := keepL_len D keep; omega
  · rw [compD_site _ _ _ _ _ hr]
    split_ifs with h
    · have hm := keepL_lt (getD_mem' h)
      have := hD (1 + (keepL D keep).getD r 0) (by omega)
      unfold Rec.rad at this ⊢; rwa [if_neg (by omega), if_pos (by omega)] at this ⊢
    · exact Rec.rad_pos k n hn _
  · unfold Rec.rad
    rw [if_neg (show 1 + k + r ≠ 0 by omega), if_neg (show ¬ 1 + k + r ≤ k by omega), compD_l1 _ _ _ _ _ hr]
    split_ifs with h
    · exact h1 _ (keepL_lt (getD_mem' h))
    · norm_num
  · unfold Rec.rad
    rw [if_neg (show 1 + 2 * k + r ≠ 0 by omega), if_neg (show ¬ 1 + 2 * k + r ≤ k by omega),
      compD_l2 _ _ _ _ _ hr]
    split_ifs with h
    · exact h2 _ (keepL_lt (getD_mem' h))
    · norm_num
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : Rec.InRange k n D) (r : ℕ) (hr : r < D 0) :
    D (1 + k + r) < 4 ∧ D (1 + 2 * k + r) < 4 := by
  have hs : D 0 ≤ k := Rec.s_le hD
  have a := hD (1 + k + r) (by omega)
  have b := hD (1 + 2 * k + r) (by omega)
  unfold Rec.rad at a b
  rw [if_neg (by omega), if_neg (by omega)] at a b
  exact ⟨a, b⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma oN_lt {D : ℕ → ℕ} (hD : Rec.InRange k n D) : oN k n D < Rec.Kc k n := by
  rw [Rec.Kc_eq_oW]; exact Rec.oval_lt k n _ D hD
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma restrD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (w : ℕ) :
    Rec.InRange k n (restrD k D w) :=
  compD_inRange hn hD _ _ _ (fun r hr => (letter_lt hD r hr).1) (fun r hr => (letter_lt hD r hr).2)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma transD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (w : ℕ) :
    Rec.InRange k n (compD k D (fun r => bit w r == 1) (fun r => D (1 + 2 * k + r)) (fun _ => 0)) :=
  compD_inRange hn hD _ _ _ (fun r hr => (letter_lt hD r hr).2) (fun _ _ => by norm_num)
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
lemma scC_ne (hk : 1 ≤ k) (p : ℤ) {j j' : ℕ} (h : j ≠ j') (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 5) (hb : 0 ≤ b)
    (hb' : b ≤ 5) : scC k n p j + a ≠ scC k n p j' + b := by
  intro e
  unfold scC at e; rw [recA_eq, recA_eq] at e
  have e2 : ((j : ℤ) - j') * (3 * k + 3) = b - a := by linarith
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hk' : (6 : ℤ) ≤ 3 * k + 3 := by linarith
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : (j : ℤ) - j' ≤ -1 := by omega
    nlinarith
  · have : (1 : ℤ) ≤ (j : ℤ) - j' := by omega
    nlinarith
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.refl (p : ℤ) (s : MState) : Bs k n p s s := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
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
lemma recA_pos (p : ℤ) (hp : 36 ≤ p) (j : ℕ) (i : ℕ) : ¬ InZones k (recA k p j + i) := by
  unfold InZones; rw [recA_eq]; intro h; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tab_noZone (x y : ℕ) (hx : x < 4) (hy : y < 4) :
    ¬ InZones k (4 + 4 * (x : ℤ) + y) ∧ ¬ InZones k (20 + 4 * (x : ℤ) + y) := by
  unfold InZones; constructor <;> omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tabs_noZone (i v : ℕ) : ¬ InZones k (zb k 5 - (i : ℤ) * ((n : ℤ) + k + 6) - (v : ℤ)) := by
  unfold InZones; intro h
  have : (0 : ℤ) ≤ (i : ℤ) * ((n : ℤ) + k + 6) := by positivity
  omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma UCtx.of_Bs {p : ℤ} {t : ℝ} {s0 s : MState} (hU : UCtx k n p t s0) (h : Bs k n p s0 s) :
    UCtx k n p t s := by
  have P := fun q (hq : q < 410 ∨ q = 447) => h.ptrs q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hU.hp⟩
  · rw [P 0 (by omega)]; exact hU.p0
  · rw [P 10 (by omega)]; exact hU.p10
  · rw [P 11 (by omega)]; exact hU.p11
  · rw [P 12 (by omega)]; exact hU.p12
  · rw [P 14 (by omega)]; exact hU.p14
  · rw [P 18 (by omega)]; exact hU.p18
  · rw [P 43 (by omega)]; exact hU.p43
  · rw [P 45 (by omega)]; exact hU.p45
  · rw [P 46 (by omega)]; exact hU.p46
  · rw [P 47 (by omega)]; exact hU.p47
  · rw [P 401 (by omega)]; exact hU.p401
  · rw [P 402 (by omega)]; exact hU.p402
  · rw [P 404 (by omega)]; exact hU.p404
  · rw [P 405 (by omega)]; exact hU.p405
  · rw [P 447 (by omega)]; exact hU.p447
  · rw [h.regs 532 (by omega)]; exact hU.r532
  · rw [h.regs 550 (by omega)]; exact hU.r550
  · intro x y
    have hx := (tab_noZone (k := k) x y x.isLt y.isLt)
    rw [h.int _ hx.1, h.int _ hx.2]; exact hU.tab x y
  · intro j hj i hi
    rw [h.int _ (recA_pos p hU.hp j i)]; exact hU.recs j hj i hi
  · intro i hi v hv
    rw [h.int _ (tabs_noZone i v)]; exact hU.tabs i hi v hv
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma ADDW_noloop : ADDW.NoLoop := by simp [ADDW, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma ADDW_steps (y : MState) : ADDW.steps y ≤ 12 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [ADDW, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma ADDW_fin (y : MState) :
    let w := ADDW.fin y
    let A := y.core.ptrs 440 - y.core.ptrs 402 + 4
    w.intMem = y.intMem ∧
    (∀ q, q ≠ 557 → q ≠ 558 → w.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, q ≠ 559 → q ≠ 560 → w.core.regs q = y.core.regs q) ∧
    (∀ a, w.core.mem a = if a = A then y.core.mem A + y.core.regs 555 * y.core.regs 541
      else if a = A + 1 then y.core.mem (A + 1) + y.core.regs 555 * y.core.regs 542 else y.core.mem a) := by
  intro w A
  simp only [w, ADDW, B.sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, B.rad, rsu, rmu, Stmt2.fin]
  refine ⟨by simp, fun q h1 h2 => by simp [Function.update_apply, h1, h2],
    fun q h1 h2 => by simp [Function.update_apply, h1, h2], fun a => ?_⟩
  simp only [ains_psub, ains_pset, ains_padd, ains_load, ains_mul, ains_add, ains_store, ains_pinc,
    Function.update_apply]
  simp only [show (558 : ℕ) = 557 ↔ False by decide, if_false, if_true, show (560 : ℕ) = 559 ↔ False by decide,
    show (559 : ℕ) = 560 ↔ False by decide, show (557 : ℕ) = 558 ↔ False by decide]
  have hA : y.core.ptrs 440 - y.core.ptrs 402 + 4 = A := rfl
  simp only [hA, show A + 1 = A ↔ False by constructor <;> intro h <;> [omega; exact h.elim], if_false]
  by_cases h1 : a = A + 1
  · subst h1; simp
  · by_cases h2 : a = A
    · subst h2; simp
    · simp [h1, h2]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma TRANS_eq (k : ℕ) : TRANS k = sq [ps 561 (zb k 0 - 1 - k), ps 562 (zb k 0 - 1 - 2 * k), ps 563 0,
    .loop 435 563 tBody] := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma tBody_noloop : tBody.NoLoop := by simp [tBody, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma tBody_steps (y : MState) : tBody.steps y ≤ 6 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [tBody, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma tBody_fin (y : MState) :
    let w := tBody.fin y
    (∀ a, w.intMem a = if a = y.core.ptrs 562 then y.core.ptrs 10 else
      if a = y.core.ptrs 561 then y.intMem (y.core.ptrs 562) else y.intMem a) ∧
    w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, (q < 561 ∨ 564 < q) → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 561 = y.core.ptrs 561 - 1 ∧ w.core.ptrs 562 = y.core.ptrs 562 - 1 ∧
    w.core.ptrs 563 = y.core.ptrs 563 + 1 := by
  intro w
  simp only [w, tBody, B.sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, B.rad, rsu, rmu, Stmt2.fin]
  refine ⟨fun a => ?_, by simp, by simp, fun q hq => ?_, by simp [Function.update_apply],
    by simp [Function.update_apply], by simp [Function.update_apply]⟩
  · simp [Function.update_apply]
  · rcases hq with hq | hq <;> simp [Function.update_apply, show q ≠ 561 by omega, show q ≠ 562 by omega,
      show q ≠ 563 by omega, show q ≠ 564 by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
theorem TRANS_run (y0 : MState) (R0 : ℕ) (hR : R0 ≤ k) (h435 : y0.core.ptrs 435 = R0)
    (h10 : y0.core.ptrs 10 = 0) (V : ℕ → ℤ) (hV : ∀ i ≤ 3 * k, y0.intMem (zb k 0 - i) = V i) :
    Runs (TRANS k) y0 (fun y => (∀ i ≤ 3 * k, y.intMem (zb k 0 - i) = Vr k R0 V i) ∧
      (∀ a, (∀ i ≤ 3 * k, a ≠ zb k 0 - i) → y.intMem a = y0.intMem a) ∧
      y.core.mem = y0.core.mem ∧ y.core.regs = y0.core.regs ∧
      (∀ q, (q < 561 ∨ 564 < q) → y.core.ptrs q = y0.core.ptrs q)) (8 * k + 10) := by
  let Inv : ℕ → MState → Prop := fun r y =>
    (∀ i ≤ 3 * k, y.intMem (zb k 0 - i) = Vr k r V i) ∧
    (∀ a, (∀ i ≤ 3 * k, a ≠ zb k 0 - i) → y.intMem a = y0.intMem a) ∧
    y.core.mem = y0.core.mem ∧ y.core.regs = y0.core.regs ∧
    (∀ q, (q < 561 ∨ 564 < q) → y.core.ptrs q = y0.core.ptrs q) ∧
    y.core.ptrs 561 = zb k 0 - 1 - k - r ∧ y.core.ptrs 562 = zb k 0 - 1 - 2 * k - r ∧ y.core.ptrs 563 = r
  rw [TRANS_eq]; simp only [B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 435) (y := 563) Inv R0 6 (fun j y hy => ⟨?_, hy.2.2.2.2.2.2.2⟩)
    (fun j hj y hy => ?_) _ ?_).mono (fun y hy => ?_) ?_
  · rw [hy.2.2.2.2.1 435 (by norm_num), h435]
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
    refine Runs.of_fin tBody_noloop ?_ (tBody_steps _)
    obtain ⟨c1, c2, c3, c5, c6, c7, c8⟩ := tBody_fin (tick y)
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at c1 c2 c3 c5 c6 c7 c8
    simp only [Inv, tick_ptrs, tick_intMem, tick_mem, tick_regs]
    have e10 : y.core.ptrs 10 = 0 := by rw [y5 10 (by norm_num), h10]
    have ev : y.intMem (y.core.ptrs 562) = V (1 + 2 * k + j) := by
      rw [y7, show zb k 0 - 1 - 2 * (k : ℤ) - j = zb k 0 - ((1 + 2 * k + j : ℕ) : ℤ) by push_cast; ring,
        y1 _ (by omega)]
      simp only [Vr]; rw [if_neg (by omega), if_neg (by omega)]
    refine ⟨fun i hi => ?_, fun a ha => ?_, by rw [c2, y3], by rw [c3, y4],
      fun q hq => by rw [c5 q hq, y5 q hq], by rw [c6, y6]; push_cast; ring, by rw [c7, y7]; push_cast; ring,
      by rw [c8, y8]; push_cast; ring⟩
    · rw [c1, ev]; simp only [e10, y6, y7, y1 i hi]
      by_cases hi1 : i = 1 + 2 * k + j
      · subst hi1; rw [if_pos (by push_cast; ring)]; simp only [Vr]
        rw [if_neg (by omega), if_pos (by omega)]
      · rw [if_neg (by intro h; apply hi1; omega)]
        by_cases hi2 : i = 1 + k + j
        · subst hi2; rw [if_pos (by push_cast; ring)]; simp only [Vr]
          rw [if_pos (by omega)]; congr 1; omega
        · rw [if_neg (by intro h; apply hi2; omega)]
          simp only [Vr]
          split_ifs <;> first | rfl | omega
    · have h1 : a ≠ y.core.ptrs 562 := by
        rw [y7, show zb k 0 - 1 - 2 * (k : ℤ) - j = zb k 0 - ((1 + 2 * k + j : ℕ) : ℤ) by push_cast; ring]
        exact ha _ (by omega)
      have h2 : a ≠ y.core.ptrs 561 := by
        rw [y6, show zb k 0 - 1 - (k : ℤ) - j = zb k 0 - ((1 + k + j : ℕ) : ℤ) by push_cast; ring]
        exact ha _ (by omega)
      rw [c1]; simp only [h1, h2, if_false]; exact y2 a ha
  · refine ⟨fun i hi => ?_, fun a _ => by simp, by simp, by simp, fun q hq => ?_, ?_, ?_, ?_⟩
    · simp only [tick_eq, ains_pset, Vr]; rw [hV i hi]; split_ifs <;> first | rfl | omega
    · rcases hq with hq | hq <;> simp [Function.update_apply, show q ≠ 561 by omega, show q ≠ 562 by omega,
        show q ≠ 563 by omega]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
  · obtain ⟨sT, ⟨y1, y2, y3, y4, y5, -, -, -⟩, rfl⟩ := hy
    exact ⟨y1, y2, y3, y4, y5⟩
  · have : R0 * (6 + 2) ≤ k * 8 := Nat.mul_le_mul_right _ hR
    omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma EQCHK_eq (k : ℕ) : EQCHK k = sq [ps 543 1, rcn 544 1, pcp 545 410, pin 545, pad 545 545 46,
    pad 546 545 46, ps 547 (zb k 2), ps 548 0, .loop 431 548 eqBody] := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma eqBody_noloop : eqBody.NoLoop := by simp [eqBody, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma eqBody_steps (y : MState) : eqBody.steps y ≤ 17 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [eqBody, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
set_option maxHeartbeats 1000000 in
lemma eqBody_fin (y : MState) :
    let w := eqBody.fin y
    let b := y.intMem (y.core.ptrs 547)
    let a1 := y.intMem (y.core.ptrs 545)
    let a2 := y.intMem (y.core.ptrs 546)
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧
    (∀ q, (q < 543 ∨ 553 < q) → w.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, q ≠ 544 → w.core.regs q = y.core.regs q) ∧
    w.core.ptrs 545 = y.core.ptrs 545 + 1 ∧ w.core.ptrs 546 = y.core.ptrs 546 + 1 ∧
    w.core.ptrs 547 = y.core.ptrs 547 - 1 ∧ w.core.ptrs 548 = y.core.ptrs 548 + 1 ∧
    w.core.regs 544 = (if b ≤ y.core.ptrs 10 then y.core.regs 550 - y.core.regs 544 else y.core.regs 544) ∧
    w.core.ptrs 543 = (if b ≤ y.core.ptrs 10 then
      (if a1 - a2 ≤ y.core.ptrs 10 ∧ a2 - a1 ≤ y.core.ptrs 10 then y.core.ptrs 543 else 0)
      else y.core.ptrs 543) := by
  intro w b a1 a2
  simp only [w, eqBody, B.sq, Stmt2.fin]
  by_cases h1 : b ≤ y.core.ptrs 10 <;> by_cases h2 : a1 - a2 ≤ y.core.ptrs 10 <;>
    by_cases h3 : a2 - a1 ≤ y.core.ptrs 10 <;>
    refine ⟨?_, ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Stmt2.fin, Function.update_apply, h1, h2, h3, b, a1, a2] <;>
    (try split_ifs) <;> first | rfl | omega | (subst_vars; rfl)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma bit_lt2 (w r : ℕ) : bit w r < 2 := Nat.mod_lt _ (by norm_num)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma nz_succ (w r : ℕ) : nz w (r + 1) = nz w r + (if bit w r = 1 then 0 else 1) := by
  unfold nz; rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : bit w r = 1 <;> simp [h]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma nz_add_keep (D : ℕ → ℕ) (w : ℕ) : nz w (D 0) + (keepL D (fun r => bit w r == 1)).length = D 0 := by
  unfold nz keepL
  have := List.length_eq_length_filter_add (l := List.range (D 0)) (fun r => bit w r == 1)
  simp only [List.length_range] at this
  have e : (List.range (D 0)).filter (fun r' => bit w r' != 1) =
      (List.range (D 0)).filter (fun r => !(bit w r == 1)) := by
    congr 1
  rw [e]; omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma restrD_zero (D : ℕ → ℕ) (w : ℕ) : restrD k D w 0 = (keepL D (fun r => bit w r == 1)).length := by
  unfold restrD; exact compD_zero _ _ _ _
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma eqOut_iff (D : ℕ → ℕ) (w : ℕ) : eqOut k D w = true ↔
    ∀ r < D 0, bit w r = 1 ∨ D (1 + k + r) = D (1 + 2 * k + r) := by
  simp [eqOut, List.all_eq_true]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
theorem EQCHK_run (y0 : MState) (D : ℕ → ℕ) (w : ℕ) (a0 : ℤ)
    (h410 : y0.core.ptrs 410 = a0) (h46 : y0.core.ptrs 46 = k) (h10 : y0.core.ptrs 10 = 0)
    (h431 : y0.core.ptrs 431 = D 0) (hs : D 0 ≤ k) (h550 : y0.core.regs 550 = 0)
    (hrec : ∀ i ≤ 3 * k, y0.intMem (a0 + (i : ℤ)) = D i)
    (hb : ∀ r < D 0, y0.intMem (zb k 2 - r) = bit w r) :
    Runs (EQCHK k) y0 (fun y => y.intMem = y0.intMem ∧ y.core.mem = y0.core.mem ∧
      (∀ q, q < 543 → y.core.ptrs q = y0.core.ptrs q) ∧ (∀ q, q ≠ 544 → y.core.regs q = y0.core.regs q) ∧
      y.core.ptrs 543 = (if eqOut k D w then 1 else 0) ∧
      y.core.regs 544 = (-1) ^ (D 0 - restrD k D w 0)) (20 * k + 20) := by
  let P : ℕ → Prop := fun r => ∀ r' < r, bit w r' = 1 ∨ D (1 + k + r') = D (1 + 2 * k + r')
  let Inv : ℕ → MState → Prop := fun r y =>
    y.intMem = y0.intMem ∧ y.core.mem = y0.core.mem ∧
    (∀ q, q < 543 → y.core.ptrs q = y0.core.ptrs q) ∧ (∀ q, q ≠ 544 → y.core.regs q = y0.core.regs q) ∧
    y.core.ptrs 545 = a0 + 1 + k + r ∧ y.core.ptrs 546 = a0 + 1 + 2 * k + r ∧
    y.core.ptrs 547 = zb k 2 - r ∧ y.core.ptrs 548 = r ∧
    (y.core.ptrs 543 = if P r then 1 else 0) ∧ y.core.regs 544 = (-1) ^ nz w r
  rw [EQCHK_eq]; simp only [B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 431) (y := 548) Inv (D 0) 17 (fun j y hy => ⟨?_, hy.2.2.2.2.2.2.2.1⟩)
    (fun j hj y hy => ?_) _ ?_).mono (fun y hy => ?_) ?_
  · rw [hy.2.2.1 431 (by norm_num), h431]
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10⟩ := hy
    refine Runs.of_fin eqBody_noloop ?_ (eqBody_steps _)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := eqBody_fin (tick y)
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    simp only [Inv, tick_ptrs, tick_intMem, tick_mem, tick_regs]
    have e10 : y.core.ptrs 10 = 0 := by rw [y3 10 (by norm_num), h10]
    have eb : y.intMem (y.core.ptrs 547) = bit w j := by rw [y7, y1, hb j hj]
    have e1 : y.intMem (y.core.ptrs 545) = D (1 + k + j) := by
      rw [y5, y1, ← hrec (1 + k + j) (by omega)]; push_cast; ring_nf
    have e2 : y.intMem (y.core.ptrs 546) = D (1 + 2 * k + j) := by
      rw [y6, y1, ← hrec (1 + 2 * k + j) (by omega)]; push_cast; ring_nf
    simp only [eb, e1, e2, e10] at c9 c10
    refine ⟨by rw [c1, y1], by rw [c2, y2], fun q hq => by rw [c3 q (Or.inl hq), y3 q hq],
      fun q hq => by rw [c4 q hq, y4 q hq], by rw [c5, y5]; push_cast; ring, by rw [c6, y6]; push_cast; ring,
      by rw [c7, y7]; push_cast; ring, by rw [c8, y8]; push_cast; ring, ?_, ?_⟩
    · rw [c10, y9]
      have hb2 := bit_lt2 w j
      by_cases hbj : bit w j = 1
      · have : P (j + 1) ↔ P j := ⟨fun h r' hr' => h r' (by omega), fun h r' hr' => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h' | rfl
          · exact h r' h'
          · exact Or.inl hbj⟩
        rw [if_neg (by rw [hbj]; norm_num)]; simp only [this]
      · have hb0 : bit w j = 0 := by omega
        rw [if_pos (by rw [hb0]; norm_num)]
        have : P (j + 1) ↔ P j ∧ D (1 + k + j) = D (1 + 2 * k + j) := ⟨fun h => ⟨fun r' hr' => h r' (by omega),
          (h j (by omega)).resolve_left hbj⟩, fun h r' hr' => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h' | rfl
          · exact h.1 r' h'
          · exact Or.inr h.2⟩
        have hiff : ((D (1 + k + j) : ℤ) - D (1 + 2 * k + j) ≤ 0 ∧ (D (1 + 2 * k + j) : ℤ) - D (1 + k + j) ≤ 0)
            ↔ D (1 + k + j) = D (1 + 2 * k + j) := by omega
        simp only [this, hiff]
        by_cases hP : P j <;> by_cases he : D (1 + k + j) = D (1 + 2 * k + j) <;> simp [hP, he]
    · rw [c9, nz_succ, y10, y4 550 (by norm_num), h550]
      by_cases hbj : bit w j = 1
      · rw [if_neg (by rw [hbj]; norm_num), if_pos hbj, add_zero]
      · have hb0 : bit w j = 0 := by have := bit_lt2 w j; omega
        rw [if_pos (by rw [hb0]; norm_num), if_neg hbj, pow_succ]; ring
  · refine ⟨by simp, by simp, fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, show q ≠ 548 by omega, show q ≠ 547 by omega, show q ≠ 546 by omega,
        show q ≠ 545 by omega, show q ≠ 543 by omega]
    · simp [Function.update_apply, hq]
    · simp [Function.update_apply, h410, h46]
    · simp [Function.update_apply, h410, h46]; ring
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply, P]
    · simp [Function.update_apply, nz]
  · obtain ⟨sT, ⟨y1, y2, y3, y4, -, -, -, -, y9, y10⟩, rfl⟩ := hy
    refine ⟨y1, y2, y3, y4, ?_, ?_⟩
    · simp only [tick_ptrs]; rw [y9]
      by_cases h : eqOut k D w = true
      · rw [if_pos ((eqOut_iff D w).1 h), if_pos h]
      · rw [if_neg (fun h' => h ((eqOut_iff D w).2 h')), if_neg h]
    · simp only [tick_regs]; rw [y10, restrD_zero]
      have := nz_add_keep D w
      congr 1; omega
  · have : D 0 * (17 + 2) ≤ k * 19 := Nat.mul_le_mul_right _ hs
    omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zone0_inZones (i : ℕ) (hi : i ≤ 3 * k) : InZones k (zb k 0 - i) := by
  unfold InZones zb; push_cast; constructor <;> omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma UCtx.of_fr {p : ℤ} {t : ℝ} {s0 s : MState} (hU : UCtx k n p t s0)
    (hp : ∀ q, (q < 410 ∨ q = 447) → s.core.ptrs q = s0.core.ptrs q)
    (hr : ∀ q, (q < 541 ∨ q = 550) → s.core.regs q = s0.core.regs q)
    (hi : ∀ w, ¬ InZones k w → s.intMem w = s0.intMem w) : UCtx k n p t s :=
  UCtx.of_Bs hU (s := ⟨⟨s.core.pc, s.core.regs, s.core.ptrs, s0.core.mem⟩, s.intMem, s.output, s.durations,
    s.work⟩) ⟨hp, hr, hi, fun _ _ => rfl⟩ |> fun h => ⟨h.p0, h.p10, h.p11, h.p12, h.p14, h.p18, h.p43, h.p45,
      h.p46, h.p47, h.p401, h.p402, h.p404, h.p405, h.p447, h.r532, h.r550, h.tab, h.recs, h.tabs, h.hp⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.refl (y : MState) : FrM k y y := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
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
lemma FrM.uctx {p : ℤ} {t : ℝ} {y1 y2 : MState} (hU : UCtx k n p t y1) (h : FrM k y1 y2) :
    UCtx k n p t y2 :=
  UCtx.of_fr hU (fun q hq => h.1 q (by omega)) (fun q hq => h.2.1 q (by omega))
    (fun a ha => h.2.2 a (fun i hi e => ha (e ▸ zone0_inZones i hi)))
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
lemma WAcc.of_mem {p : ℤ} {Z : ℂ} {y1 y2 : MState} (h : y2.core.mem = y1.core.mem) : WAcc k n p Z y1 y2 [] :=
  ⟨fun j _ => by simp [rdC, h], fun a _ => by rw [h]⟩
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
lemma isW_of {p : ℤ} {a : ℤ} (ha : ¬ IsW k n p a) (j : ℕ) (hj : j < Rec.Kc k n) :
    a ≠ scC k n p j + 4 ∧ a ≠ scC k n p j + 4 + 1 :=
  ⟨fun e => ha ⟨j, hj, Or.inl e⟩, fun e => ha ⟨j, hj, Or.inr (by rw [e]; ring)⟩⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem ADDW_W (hk : 1 ≤ k) (p : ℤ) (y : MState) (j' : ℕ) (hj' : j' < Rec.Kc k n)
    (h440 : y.core.ptrs 440 = recA k p j') (h402 : y.core.ptrs 402 = 2 * Dn k n p) :
    WAcc k n p ⟨y.core.regs 541, y.core.regs 542⟩ y (ADDW.fin y) [(j', (y.core.regs 555 : ℂ))] := by
  obtain ⟨-, -, -, c4⟩ := ADDW_fin y
  have hA : y.core.ptrs 440 - y.core.ptrs 402 + 4 = scC k n p j' + 4 := by rw [h440, h402]; rfl
  simp only [hA] at c4
  refine ⟨fun j hj => ?_, fun a ha => ?_⟩
  · by_cases hjj : j' = j
    · subst hjj
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true, add_zero]
      apply Complex.ext <;> simp [rdC, c4]
    · have n1 : scC k n p j + 4 ≠ scC k n p j' + 4 := scC_ne hk p (Ne.symm hjj) 4 4 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have n2 : scC k n p j + 4 ≠ scC k n p j' + 4 + 1 := by
        have := scC_ne (n := n) hk p (Ne.symm hjj) 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        intro e; apply this; linarith
      have n3 : scC k n p j + 4 + 1 ≠ scC k n p j' + 4 := by
        have := scC_ne (n := n) hk p (Ne.symm hjj) 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        intro e; apply this; linarith
      have n4 : scC k n p j + 4 + 1 ≠ scC k n p j' + 4 + 1 := by
        have := scC_ne (n := n) hk p (Ne.symm hjj) 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        intro e; apply this; linarith
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_neg hjj, add_zero]
      simp only [rdC, c4, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
  · obtain ⟨n1, n2⟩ := isW_of ha j' hj'
    rw [c4, if_neg n1, if_neg n2]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Runs.pt {st : Stmt2} {s s' : MState} {m c : ℕ} (he : Exec2 st s s' m) (hm : m ≤ c) :
    Runs st s (fun x => x = s') c := ⟨s', m, he, hm, rfl⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WLOOK_eq (k : ℕ) : WLOOK k = sq [LOOK k 0, B.rad 555 544 550, wIte, ADDW] := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma wIte_noloop : wIte.NoLoop := by simp [wIte, B.sq, skp, pcp, psb, rcn, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma wIte_steps (y : MState) : wIte.steps y ≤ 6 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [wIte, B.sq, skp, pcp, psb, rcn, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma wIte_fin (y : MState) :
    let w := wIte.fin y
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ (∀ q, q ≠ 556 → w.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, q ≠ 555 → w.core.regs q = y.core.regs q) ∧
    w.core.regs 555 = (if y.core.ptrs 437 ≤ y.core.ptrs 10 then y.core.regs 555
      else if y.core.ptrs 431 - y.core.ptrs 435 ≤ y.core.ptrs 10 then 2 else y.core.regs 555) := by
  intro w
  simp only [w, wIte, B.sq, skp, pcp, psb, rcn, Stmt2.fin]
  by_cases h1 : y.core.ptrs 437 ≤ y.core.ptrs 10 <;>
    by_cases h2 : y.core.ptrs 431 - y.core.ptrs 435 ≤ y.core.ptrs 10 <;>
    refine ⟨?_, ?_, fun q hq => ?_, fun q hq => ?_, ?_⟩ <;>
    simp [Stmt2.fin, Function.update_apply, h1, h2] <;>
    (try split_ifs) <;> first | rfl | omega | (subst_vars; rfl) | simp_all
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma restrD_zero_le (D : ℕ → ℕ) (w : ℕ) : restrD k D w 0 ≤ D 0 := by
  rw [restrD_zero]; exact keepL_len _ _
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem WLOOK_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y : MState) (hU : UCtx k n p t y)
    (D : ℕ → ℕ) (hD : Rec.InRange k n D) (w : ℕ)
    (hR : ∀ i ≤ 3 * k, y.intMem (zb k 0 - i) = restrD k D w i)
    (h431 : y.core.ptrs 431 = D 0) (h435 : y.core.ptrs 435 = restrD k D w 0)
    (h437 : y.core.ptrs 437 = if l2Z k (restrD k D w) then 1 else 0)
    (h544 : y.core.regs 544 = (-1) ^ (D 0 - restrD k D w 0)) :
    Runs (WLOOK k) y (fun y2 => WAcc k n p ⟨y.core.regs 541, y.core.regs 542⟩ y y2
      [(oN k n (restrD k D w), if l2Z k (restrD k D w) && restrD k D w 0 == D 0 then 2
        else (-1) ^ (D 0 - restrD k D w 0))] ∧ FrM k y y2) (30 * k + 40) := by
  have hRr := restrD_inRange hn hD w
  obtain ⟨y1, m1, he1, hm1, l1, l2, l3, l4, l5⟩ :=
    LOOK_run k n 0 hn (by norm_num) y p hU.p12 hU.p405 hU.p447 hU.tabs (restrD k D w) hRr hR
  rw [WLOOK_eq]; simp only [B.sq]
  refine Runs.seq_pred (Runs.pt he1 hm1) (fun s hs => ?_) (by omega)
  rw [hs]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  set y2 := ains (.core (.add 555 544 550)) y1 with hy2
  refine Runs.seq_le (Runs.fin wIte_noloop y2) (fun s hs => ?_) (c2 := 12) ?_
  · rw [hs]
    refine Runs.of_fin ADDW_noloop ?_ (ADDW_steps _)
    obtain ⟨c1, c2, c3, c4, c5⟩ := wIte_fin y2
    set y3 := wIte.fin y2
    have e2p : ∀ q, y2.core.ptrs q = y1.core.ptrs q := fun q => rfl
    have e2r : ∀ q, q ≠ 555 → y2.core.regs q = y1.core.regs q := fun q hq => by
      simp [hy2, Function.update_apply, hq]
    have h440 : y3.core.ptrs 440 = recA k p (oN k n (restrD k D w)) := by rw [c3 440 (by norm_num), e2p, l1]
    have h402 : y3.core.ptrs 402 = 2 * Dn k n p := by
      rw [c3 402 (by norm_num), e2p, l5 402 (by norm_num), hU.p402]
    have hA := ADDW_W (n := n) hk p y3 _ (oN_lt hRr) h440 h402
    have r541 : y3.core.regs 541 = y.core.regs 541 := by
      rw [c4 541 (by norm_num), e2r 541 (by norm_num), l4]
    have r542 : y3.core.regs 542 = y.core.regs 542 := by
      rw [c4 542 (by norm_num), e2r 542 (by norm_num), l4]
    rw [r541, r542] at hA
    have hm3 : y3.core.mem = y.core.mem := by rw [c2]; simp [hy2, l3]
    obtain ⟨a1, a2, a3, -⟩ := ADDW_fin y3
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hw : (y3.core.regs 555 : ℂ) = if l2Z k (restrD k D w) && restrD k D w 0 == D 0 then 2
          else (-1) ^ (D 0 - restrD k D w 0) := by
        rw [c5, e2p, e2p, e2p, e2p, l5 437 (by norm_num), l5 10 (by norm_num), l5 431 (by norm_num),
          l5 435 (by norm_num), h437, hU.p10, h431, h435]
        have r555 : y2.core.regs 555 = y.core.regs 544 + y.core.regs 550 := by simp [hy2, l4]
        rw [r555, h544, hU.r550, add_zero]
        have hle := restrD_zero_le (k := k) D w
        cases hl : l2Z k (restrD k D w)
        · simp
        · by_cases h0 : restrD k D w 0 = D 0
          · simp [h0]
          · have : ¬ ((D 0 : ℤ) - (restrD k D w 0 : ℤ) ≤ 0) := by omega
            simp [h0, this]
      rw [hw] at hA
      exact hA.congr hm3.symm rfl
    · intro q hq
      rw [a2 q (by omega) (by omega), c3 q (by omega), e2p, l5 q (by omega)]
    · intro q hq
      rw [a3 q (by omega) (by omega), c4 q (by omega), e2r q (by omega), l4]
    · intro a _
      rw [a1, c1]; simp [hy2, l2]
  · exact Nat.add_le_add_right (wIte_steps y2) 12 |>.trans (by omega)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Vr_restr (D : ℕ → ℕ) (w : ℕ) (hs : D 0 ≤ k) (i : ℕ) (hi : i ≤ 3 * k) :
    Vr k (restrD k D w 0) (fun i => (restrD k D w i : ℤ)) i = (tD k D w i : ℤ) := by
  have hL := keepL_len D (fun r => bit w r == 1)
  have h0 : restrD k D w 0 = (keepL D (fun r => bit w r == 1)).length := restrD_zero D w
  rw [h0]
  rcases Rec.pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · unfold Vr; rw [if_neg (by omega), if_neg (by omega)]
    unfold restrD tD; dsimp only; rw [compD_zero, compD_zero]
  · unfold Vr; rw [if_neg (by omega), if_neg (by omega)]
    unfold restrD tD; dsimp only; rw [compD_site _ _ _ _ _ hr, compD_site _ _ _ _ _ hr]
  · unfold Vr
    by_cases h : r < (keepL D (fun r => bit w r == 1)).length
    · rw [if_pos (by omega), show 1 + k + r + k = 1 + 2 * k + r by ring]
      unfold restrD tD; dsimp only; rw [compD_l2 _ _ _ _ _ hr, compD_l1 _ _ _ _ _ hr]
    · rw [if_neg (by omega), if_neg (by omega)]
      unfold restrD tD; dsimp only; rw [compD_l1 _ _ _ _ _ hr, compD_l1 _ _ _ _ _ hr]; simp only [if_neg h]
  · unfold Vr
    rw [if_neg (by omega)]
    by_cases h : r < (keepL D (fun r => bit w r == 1)).length
    · rw [if_pos (by omega)]
      unfold tD; rw [compD_l2 _ _ _ _ _ hr, if_pos h]; rfl
    · rw [if_neg (by omega)]
      unfold restrD tD; dsimp only; rw [compD_l2 _ _ _ _ _ hr, compD_l2 _ _ _ _ _ hr]; simp only [if_neg h]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (w : ℕ) : Rec.InRange k n (tD k D w) :=
  transD_inRange hn hD w
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WTRANS_eq (k : ℕ) : WTRANS k = .ite 435 10 skp (sq [TRANS k, LOOK k 0, rsu 555 550 544, ADDW]) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem WTRANS_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y : MState) (hU : UCtx k n p t y)
    (D : ℕ → ℕ) (hD : Rec.InRange k n D) (w : ℕ)
    (hR : ∀ i ≤ 3 * k, y.intMem (zb k 0 - i) = restrD k D w i)
    (h435 : y.core.ptrs 435 = restrD k D w 0)
    (h544 : y.core.regs 544 = (-1) ^ (D 0 - restrD k D w 0)) :
    Runs (WTRANS k) y (fun y2 => WAcc k n p ⟨y.core.regs 541, y.core.regs 542⟩ y y2
      (if restrD k D w 0 = 0 then [] else [(oN k n (tD k D w), -(-1) ^ (D 0 - restrD k D w 0))]) ∧
      FrM k y y2) (40 * k + 50) := by
  have hsk : D 0 ≤ k := Rec.s_le hD
  have hle := restrD_zero_le (k := k) D w
  rw [WTRANS_eq]
  by_cases h0 : restrD k D w 0 = 0
  · rw [if_pos h0]
    refine (Runs.ite_t (c := 1) (by rw [h435, hU.p10, h0]; rfl) (Runs.ins (by trivial) ?_)).mono (fun _ h => h) (by omega)
    refine ⟨WAcc.of_mem (by simp), fun q _ => by simp [Function.update_apply], fun q _ => by simp,
      fun a _ => by simp⟩
  · rw [if_neg h0]
    refine Runs.ite_f (c := 40 * k + 48) (by rw [h435, hU.p10]; omega) ?_ |>.mono (fun _ h => h) (by omega)
    simp only [B.sq]
    obtain ⟨y1, m1, he1, hm1, t1, t2, t3, t4, t5⟩ := TRANS_run (k := k) (tick y) (restrD k D w 0) (by omega)
      (by exact h435) (by exact hU.p10) (fun i => (restrD k D w i : ℤ)) (fun i hi => hR i hi)
    refine Runs.seq_pred (Runs.pt he1 hm1) (fun s hs => ?_) (by omega)
    rw [hs]
    have F1 : FrM k y y1 := ⟨fun q hq => t5 q (by omega), fun q _ => by rw [t4]; rfl, fun a ha => t2 a ha⟩
    have U1 := F1.uctx hU
    have hDV : ∀ i ≤ 3 * k, y1.intMem (zb k 0 - i) = tD k D w i := fun i hi => by
      rw [t1 i hi, Vr_restr D w hsk i hi]
    have hT := tD_inRange hn hD w
    obtain ⟨y2, m2, he2, hm2, l1, l2, l3, l4, l5⟩ :=
      LOOK_run k n 0 hn (by norm_num) y1 p U1.p12 U1.p405 U1.p447 U1.tabs (tD k D w) hT hDV
    refine Runs.seq_pred (Runs.pt he2 hm2) (fun s hs => ?_) (by omega)
    rw [hs]
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    set y3 := ains (.core (.sub 555 550 544)) y2 with hy3
    refine Runs.of_fin ADDW_noloop ?_ ((ADDW_steps _).trans (by omega))
    have e3p : ∀ q, y3.core.ptrs q = y2.core.ptrs q := fun q => rfl
    have e3r : ∀ q, q ≠ 555 → y3.core.regs q = y2.core.regs q := fun q hq => by
      simp [hy3, Function.update_apply, hq]
    have h440 : y3.core.ptrs 440 = recA k p (oN k n (tD k D w)) := by rw [e3p, l1]
    have h402 : y3.core.ptrs 402 = 2 * Dn k n p := by rw [e3p, l5 402 (by norm_num), U1.p402]
    have hA := ADDW_W (n := n) hk p y3 _ (oN_lt hT) h440 h402
    have r541 : y3.core.regs 541 = y.core.regs 541 := by rw [e3r 541 (by norm_num), l4, t4]; rfl
    have r542 : y3.core.regs 542 = y.core.regs 542 := by rw [e3r 542 (by norm_num), l4, t4]; rfl
    rw [r541, r542] at hA
    have hm3 : y3.core.mem = y.core.mem := by simp [hy3, l3, t3]
    have hw : (y3.core.regs 555 : ℂ) = -(-1) ^ (D 0 - restrD k D w 0) := by
      have : y3.core.regs 555 = y2.core.regs 550 - y2.core.regs 544 := by simp [hy3]
      rw [this, l4, t4]
      change ((y.core.regs 550 - y.core.regs 544 : ℝ) : ℂ) = _
      rw [hU.r550, h544]; push_cast; ring
    rw [hw] at hA
    obtain ⟨a1, a2, a3, -⟩ := ADDW_fin y3
    refine ⟨hA.congr hm3.symm rfl, fun q hq => ?_, fun q hq => ?_, fun a ha => ?_⟩
    · change (ADDW.fin y3).core.ptrs q = y.core.ptrs q
      rw [a2 q (by omega) (by omega), e3p, l5 q (by omega), F1.1 q hq]
    · change (ADDW.fin y3).core.regs q = y.core.regs q
      rw [a3 q (by omega) (by omega), e3r q (by omega), l4, F1.2.1 q hq]
    · change (ADDW.fin y3).intMem a = y.intMem a
      rw [a1]; simp only [hy3, ains_sub]; rw [l2, F1.2.2 a ha]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma EXTRA_eq (k : ℕ) : EXTRA k = sq [ps 565 0, ps 566 1, pcp 567 410, pin 567, pad 567 567 46,
    pad 568 567 46, ps 569 0, .loop 431 569 xcBody, XSEL k] := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xcBody_noloop : xcBody.NoLoop := by
  simp [xcBody, xcB, xcC, B.sq, ps, pcp, pin, pde, pad, psb, ild, skp, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xcBody_steps (y : MState) : xcBody.steps y ≤ 20 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [xcBody, xcB, xcC, B.sq, ps, pcp, pin, pde, pad, psb, ild, skp,
    Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xcBody_fin_eq (y : MState) : xcBody.fin y = (sq [pin 567, pin 568, pin 569]).fin
    (xcC.fin (xcB.fin ((ild 571 568).fin ((ild 570 567).fin y)))) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xcB_fin (y : MState) :
    let w := xcB.fin y
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, q ≠ 565 → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 565 = if y.core.ptrs 571 ≤ y.core.ptrs 10 then y.core.ptrs 565 else 1 := by
  intro w
  simp only [w, xcB, skp, pcp, ps, Stmt2.fin]
  by_cases h : y.core.ptrs 571 ≤ y.core.ptrs 10 <;>
  refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_⟩ <;> simp [h, Function.update_apply] <;>
  (try split_ifs) <;> first | rfl | (subst_vars; rfl) | simp_all
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xcC_fin (y : MState) :
    let w := xcC.fin y
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, q ≠ 566 → q ≠ 572 → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 566 = if y.core.ptrs 570 ≤ y.core.ptrs 10 then y.core.ptrs 566 else
      if y.core.ptrs 570 - y.core.ptrs 571 ≤ y.core.ptrs 10 ∧ y.core.ptrs 571 - y.core.ptrs 570 ≤ y.core.ptrs 10
      then 0 else y.core.ptrs 566 := by
  intro w
  simp only [w, xcC, B.sq, skp, pcp, ps, psb, Stmt2.fin]
  by_cases h1 : y.core.ptrs 570 ≤ y.core.ptrs 10 <;>
  by_cases h2 : y.core.ptrs 570 - y.core.ptrs 571 ≤ y.core.ptrs 10 <;>
  by_cases h3 : y.core.ptrs 571 - y.core.ptrs 570 ≤ y.core.ptrs 10 <;>
  refine ⟨?_, ?_, ?_, fun q hq hq' => ?_, ?_⟩ <;> simp [h1, h2, h3, Function.update_apply] <;>
  (try split_ifs) <;> first | rfl | (subst_vars; rfl) | simp_all | omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
open Classical in
theorem XCHK_run (y0 : MState) (D : ℕ → ℕ) (a0 : ℤ) (h410 : y0.core.ptrs 410 = a0)
    (h46 : y0.core.ptrs 46 = k) (h10 : y0.core.ptrs 10 = 0) (h431 : y0.core.ptrs 431 = D 0) (hs : D 0 ≤ k)
    (hrec : ∀ i ≤ 3 * k, y0.intMem (a0 + (i : ℤ)) = D i) :
    Runs (sq [ps 565 0, ps 566 1, pcp 567 410, pin 567, pad 567 567 46, pad 568 567 46, ps 569 0,
      .loop 431 569 xcBody]) y0 (fun y => y.intMem = y0.intMem ∧ y.core.mem = y0.core.mem ∧
      y.core.regs = y0.core.regs ∧ (∀ q, q < 565 → y.core.ptrs q = y0.core.ptrs q) ∧
      (y.core.ptrs 565 = if anyP k D (D 0) then 1 else 0) ∧
      (y.core.ptrs 566 = if allP k D (D 0) then 1 else 0)) (25 * k + 10) := by
  let Inv : ℕ → MState → Prop := fun r y =>
    y.intMem = y0.intMem ∧ y.core.mem = y0.core.mem ∧ y.core.regs = y0.core.regs ∧
    (∀ q, q < 565 → y.core.ptrs q = y0.core.ptrs q) ∧
    y.core.ptrs 567 = a0 + 1 + k + r ∧ y.core.ptrs 568 = a0 + 1 + 2 * k + r ∧ y.core.ptrs 569 = r ∧
    (y.core.ptrs 565 = if anyP k D r then 1 else 0) ∧ (y.core.ptrs 566 = if allP k D r then 1 else 0)
  simp only [B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 431) (y := 569) Inv (D 0) 20 (fun j y hy => ⟨?_, hy.2.2.2.2.2.2.1⟩)
    (fun j hj y hy => ?_) _ ?_).mono (fun y hy => ?_) ?_
  · rw [hy.2.2.2.1 431 (by norm_num), h431]
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := hy
    refine Runs.of_fin xcBody_noloop ?_ (xcBody_steps _)
    rw [xcBody_fin_eq]
    set z := (ild 571 568).fin ((ild 570 567).fin (tick y)) with hz
    have z570 : z.core.ptrs 570 = D (1 + k + j) := by
      simp only [hz, ild, Stmt2.fin, ains_iload, tick_eq, Function.update_apply]
      simp only [show (570 : ℕ) = 571 ↔ False by decide, if_false, if_true]
      rw [y5, y1, ← hrec (1 + k + j) (by omega)]; push_cast; ring_nf
    have z571 : z.core.ptrs 571 = D (1 + 2 * k + j) := by
      simp only [hz, ild, Stmt2.fin, ains_iload, tick_eq, Function.update_apply, if_true]
      rw [y6, y1, ← hrec (1 + 2 * k + j) (by omega)]; push_cast; ring_nf
    have zp : ∀ q, q ≠ 570 → q ≠ 571 → z.core.ptrs q = y.core.ptrs q := fun q h1 h2 => by
      simp [hz, ild, Stmt2.fin, Function.update_apply, h1, h2]
    have zi : z.intMem = y.intMem := by simp [hz, ild, Stmt2.fin]
    have zm : z.core.mem = y.core.mem := by simp [hz, ild, Stmt2.fin]
    have zr : z.core.regs = y.core.regs := by simp [hz, ild, Stmt2.fin]
    obtain ⟨b1, b2, b3, b4, b5⟩ := xcB_fin z
    set z2 := xcB.fin z
    obtain ⟨c1, c2, c3, c4, c5⟩ := xcC_fin z2
    set z3 := xcC.fin z2
    have e10 : z.core.ptrs 10 = 0 := by rw [zp 10 (by norm_num) (by norm_num), y4 10 (by norm_num), h10]
    simp only [Inv, B.sq, pin, Stmt2.fin, ains_pinc, tick_eq, Function.update_apply]
    refine ⟨by rw [c1, b1, zi, y1], by rw [c2, b2, zm, y2], by rw [c3, b3, zr, y3], fun q hq => ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · simp only [show q ≠ 569 by omega, show q ≠ 568 by omega, show q ≠ 567 by omega, if_false]
      rw [c4 q (by omega) (by omega), b4 q (by omega), zp q (by omega) (by omega), y4 q hq]
    · simp only [show (567 : ℕ) ≠ 569 by decide, show (567 : ℕ) ≠ 568 by decide, if_false, if_true]
      rw [c4 567 (by norm_num) (by norm_num), b4 567 (by norm_num), zp 567 (by norm_num) (by norm_num), y5]
      push_cast; ring
    · simp only [show (568 : ℕ) ≠ 569 by decide, if_false, if_true]
      rw [c4 568 (by norm_num) (by norm_num), b4 568 (by norm_num), zp 568 (by norm_num) (by norm_num), y6]
      push_cast; ring
    · simp only [if_true]
      rw [c4 569 (by norm_num) (by norm_num), b4 569 (by norm_num), zp 569 (by norm_num) (by norm_num), y7]
      push_cast; ring
    · simp only [show (565 : ℕ) ≠ 569 by decide, show (565 : ℕ) ≠ 568 by decide,
        show (565 : ℕ) ≠ 567 by decide, if_false]
      rw [c4 565 (by norm_num) (by norm_num), b5, z571, e10, zp 565 (by norm_num) (by norm_num), y8]
      have hiff : anyP k D (j + 1) ↔ anyP k D j ∨ D (1 + 2 * k + j) ≠ 0 := by
        constructor
        · rintro ⟨r', hr', h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h' | rfl
          · exact Or.inl ⟨r', h', h⟩
          · exact Or.inr h
        · rintro (⟨r', hr', h⟩ | h)
          · exact ⟨r', by omega, h⟩
          · exact ⟨j, by omega, h⟩
      by_cases hA : anyP k D j <;> by_cases hd : D (1 + 2 * k + j) = 0 <;>
        simp [hiff, hA, hd] <;> omega
    · simp only [show (566 : ℕ) ≠ 569 by decide, show (566 : ℕ) ≠ 568 by decide,
        show (566 : ℕ) ≠ 567 by decide, if_false]
      rw [c5]
      simp only [b4 570 (by norm_num), b4 571 (by norm_num), b4 10 (by norm_num),
        b4 566 (by norm_num), z570, z571, e10, zp 566 (by norm_num) (by norm_num), y9]
      have hiff : allP k D (j + 1) ↔ allP k D j ∧ (D (1 + k + j) = 0 ∨ D (1 + k + j) ≠ D (1 + 2 * k + j)) := by
        constructor
        · intro h; exact ⟨fun r' hr' => h r' (by omega), h j (by omega)⟩
        · rintro ⟨h1, h2⟩ r' hr'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h' | rfl
          · exact h1 r' h'
          · exact h2
      have q1 : ((D (1 + k + j) : ℤ) - D (1 + 2 * k + j) ≤ 0 ∧ (D (1 + 2 * k + j) : ℤ) - D (1 + k + j) ≤ 0) ↔
          D (1 + k + j) = D (1 + 2 * k + j) := by omega
      have q2 : ((D (1 + k + j) : ℤ) ≤ 0) ↔ D (1 + k + j) = 0 := by omega
      simp only [q1, q2, hiff]
      by_cases hA : allP k D j <;> by_cases h0 : D (1 + k + j) = 0 <;>
        by_cases he : D (1 + k + j) = D (1 + 2 * k + j) <;> simp [hA, h0, he]
  · refine ⟨by simp, by simp, by simp, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, show q ≠ 569 by omega, show q ≠ 568 by omega, show q ≠ 567 by omega,
        show q ≠ 566 by omega, show q ≠ 565 by omega]
    · simp [Function.update_apply, h410, h46]
    · simp [Function.update_apply, h410, h46]; ring
    · simp [Function.update_apply]
    · simp [Function.update_apply, anyP]
    · simp [Function.update_apply, allP]
  · obtain ⟨sT, ⟨y1, y2, y3, y4, -, -, -, y8, y9⟩, rfl⟩ := hy
    exact ⟨y1, y2, y3, y4, y8, y9⟩
  · have : D 0 * (20 + 2) ≤ k * 22 := Nat.mul_le_mul_right _ hs
    omega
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
lemma UCtx.tick' {p : ℤ} {t : ℝ} {s : MState} (h : UCtx k n p t s) : UCtx k n p t (Mach.tick s) :=
  ⟨h.p0, h.p10, h.p11, h.p12, h.p14, h.p18, h.p43, h.p45, h.p46, h.p47, h.p401, h.p402, h.p404, h.p405, h.p447,
    h.r532, h.r550, h.tab, h.recs, h.tabs, h.hp⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WBODY_eq (k : ℕ) : WBODY k = sq [EQCHK k, MID k, INC k 2, pin 433] := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pushW_eq1 (D : ℕ → ℕ) (w : ℕ) (he : eqOut k D w = false) : pushW k n D w = [] := by
  simp [pushW, he]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pushW_eq2 (D : ℕ → ℕ) (w : ℕ) (he : eqOut k D w = true) (hl : l1Z k (restrD k D w) = false) :
    pushW k n D w = [(oN k n (restrD k D w), if l2Z k (restrD k D w) && restrD k D w 0 == D 0 then 2
      else (-1) ^ (D 0 - restrD k D w 0))] := by
  simp only [pushW, he, hl, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pushW_eq3 (D : ℕ → ℕ) (w : ℕ) (he : eqOut k D w = true) (hl : l1Z k (restrD k D w) = true) :
    pushW k n D w = if restrD k D w 0 = 0 then [] else
      [(oN k n (tD k D w), -(-1) ^ (D 0 - restrD k D w 0))] := by
  simp only [pushW, he, hl, Bool.not_true, Bool.false_eq_true, if_false, tD]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zone2_ne_zone0 (r i : ℕ) (hr : r ≤ k) (hi : i ≤ 3 * k) : zb k 2 - r ≠ zb k 0 - i := by
  unfold zb; push_cast; omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zone2_inZones (r : ℕ) (hr : r ≤ k) : InZones k (zb k 2 - r) := by
  unfold InZones zb; push_cast; constructor <;> omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem MID_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y : MState) (hU : UCtx k n p t y)
    (b : ℕ) (hb : b < Rec.Kc k n) (hidx : isIdxD k (Rec.Dseq k n b)) (w : ℕ)
    (h410 : y.core.ptrs 410 = recA k p b) (h431 : y.core.ptrs 431 = Rec.Dseq k n b 0)
    (hbits : ∀ r < Rec.Dseq k n b 0, y.intMem (zb k 2 - r) = bit w r)
    (h543 : y.core.ptrs 543 = if eqOut k (Rec.Dseq k n b) w then 1 else 0)
    (h544 : y.core.regs 544 = (-1) ^ (Rec.Dseq k n b 0 - restrD k (Rec.Dseq k n b) w 0)) :
    Runs (MID k) y (fun y2 => WAcc k n p ⟨y.core.regs 541, y.core.regs 542⟩ y y2
      (pushW k n (Rec.Dseq k n b) w) ∧ FrM k y y2) (100 * k + 100) := by
  set D := Rec.Dseq k n b with hDdef
  have hD : Rec.InRange k n D := Rec.Dseq_inRange k n hn b
  unfold MID
  by_cases he : eqOut k D w = true
  · rw [if_pos he] at h543
    refine Runs.ite_f (c := 100 * k + 98) (by rw [h543, hU.p10]; omega) ?_ |>.mono (fun _ h => h) (by omega)
    simp only [B.sq]
    obtain ⟨y1, m1, he1, hm1, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
      RESTR_run k n 2 hn (Or.inr rfl) (tick y) p (by linarith [hU.hp]) b hb hidx.1 hU.recs h410 h431 hU.p46
        hU.p10 w hbits
    refine Runs.seq_pred (Runs.pt he1 hm1) (fun s hs => ?_) (by omega)
    rw [hs]
    have F1 : FrM k y y1 := ⟨fun q hq => r8 q (by omega), fun q _ => by rw [r7]; rfl, fun a ha => r5 a ha⟩
    have U1 := F1.uctx hU
    by_cases hl : l1Z k (restrD k D w) = true
    · rw [if_pos hl] at r3
      refine Runs.ite_f (c := 40 * k + 50) (by rw [r3, U1.p10]; omega) ?_ |>.mono (fun _ h => h) (by omega)
      refine (WTRANS_run hk hn (tick y1) (UCtx.tick' U1) D hD w r1 r2 (by change y1.core.regs 544 = _; rw [r7]; exact h544)).mono
        (fun y2 h2 => ?_) le_rfl
      obtain ⟨hW, hF⟩ := h2
      have e541 : (tick y1).core.regs 541 = y.core.regs 541 := by
        change y1.core.regs 541 = _; rw [r7]; rfl
      have e542 : (tick y1).core.regs 542 = y.core.regs 542 := by
        change y1.core.regs 542 = _; rw [r7]; rfl
      rw [e541, e542] at hW
      rw [pushW_eq3 D w he hl]
      exact ⟨hW.congr r6.symm rfl, F1.trans hF⟩
    · have hl' : l1Z k (restrD k D w) = false := by simpa using hl
      rw [if_neg hl] at r3
      refine Runs.ite_t (c := 40 * k + 50) (by rw [r3, U1.p10]) ?_ |>.mono (fun _ h => h) (by omega)
      refine (WLOOK_run hk hn (tick y1) (UCtx.tick' U1) D hD w r1 (by change y1.core.ptrs 431 = _; rw [r8 431 (by omega)]; exact h431) r2 r4
        (by change y1.core.regs 544 = _; rw [r7]; exact h544)).mono (fun y2 h2 => ?_) (by omega)
      obtain ⟨hW, hF⟩ := h2
      have e541 : (tick y1).core.regs 541 = y.core.regs 541 := by
        change y1.core.regs 541 = _; rw [r7]; rfl
      have e542 : (tick y1).core.regs 542 = y.core.regs 542 := by
        change y1.core.regs 542 = _; rw [r7]; rfl
      rw [e541, e542] at hW
      rw [pushW_eq2 D w he hl']
      exact ⟨hW.congr r6.symm rfl, F1.trans hF⟩
  · have he' : eqOut k D w = false := by simpa using he
    rw [if_neg he] at h543
    refine (Runs.ite_t (c := 1) (by rw [h543, hU.p10]) (Runs.ins (by trivial) ?_)).mono (fun _ h => h)
      (by omega)
    rw [pushW_eq1 D w he']
    exact ⟨WAcc.of_mem (by simp), fun q _ => by simp [Function.update_apply], fun q _ => by simp,
      fun a _ => by simp⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pow_lt_succ (w s : ℕ) (hs : s ≤ k) (hw : w < 2 ^ s) : w + 1 < 2 ^ (k + 1) := by
  have : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hs
  rw [pow_succ]; omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem WBODY_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y : MState) (hU : UCtx k n p t y)
    (b : ℕ) (hb : b < Rec.Kc k n) (hidx : isIdxD k (Rec.Dseq k n b)) (w : ℕ)
    (hw : w < 2 ^ Rec.Dseq k n b 0)
    (h410 : y.core.ptrs 410 = recA k p b) (h431 : y.core.ptrs 431 = Rec.Dseq k n b 0)
    (hbits : ∀ r ≤ k, y.intMem (zb k 2 - r) = bit w r) (h433 : y.core.ptrs 433 = w) :
    Runs (WBODY k) y (fun y2 => WAcc k n p ⟨y.core.regs 541, y.core.regs 542⟩ y y2
      (pushW k n (Rec.Dseq k n b) w) ∧
      (∀ q, (q < 433 ∨ q = 447) → y2.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, (q < 543 ∨ q = 550) → y2.core.regs q = y.core.regs q) ∧
      (∀ a, ¬ InZones k a → y2.intMem a = y.intMem a) ∧
      (∀ r ≤ k, y2.intMem (zb k 2 - r) = bit (w + 1) r) ∧ y2.core.ptrs 433 = w + 1) (200 * k + 200) := by
  set D := Rec.Dseq k n b with hDdef
  have hD : Rec.InRange k n D := Rec.Dseq_inRange k n hn b
  have hsk : D 0 ≤ k := Rec.s_le hD
  have hsk2 : Rec.Dseq k n b 0 ≤ k := Rec.s_le hD
  have hrec : ∀ i ≤ 3 * k, y.intMem (recA k p b + (i : ℤ)) = D i := fun i hi =>
    B.rec_cells y.intMem p hU.recs b hb hidx.1 i hi
  rw [WBODY_eq]; simp only [B.sq]
  obtain ⟨y1, m1, he1, hm1, e1, e2, e3, e4, e5, e6⟩ :=
    EQCHK_run y D w (recA k p b) h410 hU.p46 hU.p10 h431 hsk hU.r550 hrec
      (fun r hr => hbits r (by omega))
  refine Runs.seq_pred (Runs.pt he1 hm1) (fun s hs => ?_) (by omega)
  rw [hs]
  have U1 : UCtx k n p t y1 := UCtx.of_fr hU (fun q hq => e3 q (by omega)) (fun q hq => e4 q (by omega))
    (fun a _ => by rw [e1])
  obtain ⟨y2, m2, he2, hm2, hW, F2⟩ := MID_run hk hn y1 U1 b hb hidx w (by rw [e3 410 (by omega), h410])
    (by rw [e3 431 (by omega), h431]) (fun r hr => by rw [e1]; exact hbits r (by omega)) e5 e6
  refine Runs.seq_pred (Runs.pt he2 hm2) (fun s hs => ?_) (by omega)
  rw [hs]
  have U2 := F2.uctx U1
  have hb2 : ∀ r ≤ k, y2.intMem (zb k 2 - r) = bit w r := fun r hr => by
    rw [F2.2.2 _ (fun i hi => zone2_ne_zone0 r i hr hi), e1, hbits r hr]
  obtain ⟨y3, m3, he3, hm3, i1, i2, i3, i4, i5⟩ :=
    INC_run k 2 y2 U2.p10 U2.p11 w (pow_lt_succ w (D 0) hsk hw) hb2
  refine Runs.seq_pred (Runs.pt he3 hm3) (fun s hs => ?_) (by omega)
  rw [hs]
  refine Runs.last (by trivial) ?_ (by omega)
  have e541 : y1.core.regs 541 = y.core.regs 541 := e4 541 (by norm_num)
  have e542 : y1.core.regs 542 = y.core.regs 542 := e4 542 (by norm_num)
  rw [e541, e542] at hW
  refine ⟨hW.congr e2.symm (by simp [i3]), fun q hq => ?_, fun q hq => ?_, fun a ha => ?_,
    fun r hr => ?_, ?_⟩
  · simp only [ains_pinc, Function.update_apply, show q ≠ 433 by omega, if_false]
    rw [i5 q (by omega) (by omega) (by omega), F2.1 q (by omega), e3 q (by omega)]
  · simp only [ains_pinc]; rw [i4, F2.2.1 q hq, e4 q (by omega)]
  · simp only [ains_pinc]
    rw [i2 a (fun r hr e => ha (e ▸ zone2_inZones r hr)),
      F2.2.2 a (fun i hi e => ha (e ▸ zone0_inZones i hi)), e1]
  · simp only [ains_pinc]; exact i1 r hr
  · simp only [ains_pinc, Function.update_apply, if_true]
    rw [i5 433 (by omega) (by omega) (by omega), F2.1 433 (by omega), e3 433 (by omega), h433]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
open Classical in
lemma pushX_eq (D : ℕ → ℕ) : pushX k n D = if anyP k D (D 0) ∧ allP k D (D 0) then
    [(oN k n (xDv k D), star (Complex.I ^ EX k D (D 0)))] else [] := by
  have hb : ((List.range (D 0)).any (fun r => D (1 + 2 * k + r) != 0) &&
      (List.range (D 0)).all (fun r => D (1 + k + r) == 0 || D (1 + k + r) != D (1 + 2 * k + r))) = true ↔
      anyP k D (D 0) ∧ allP k D (D 0) := by
    simp [anyP, allP, List.any_eq_true, List.all_eq_true]
  unfold pushX
  by_cases h : anyP k D (D 0) ∧ allP k D (D 0)
  · rw [if_pos (hb.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hb.1 h')), if_neg h]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.tick_r {y0 s : MState} (h : FrM k y0 s) : FrM k y0 (Mach.tick s) :=
  ⟨fun q hq => h.1 q hq, fun q hq => h.2.1 q hq, fun a ha => h.2.2 a ha⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.tick_r {p : ℤ} {Z : ℂ} {y0 s : MState} {L : List (ℕ × ℂ)} (h : WAcc k n p Z y0 s L) :
    WAcc k n p Z y0 (Mach.tick s) L := h.congr rfl rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
open Classical in
theorem EXTRA_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y0 : MState) (hU : UCtx k n p t y0)
    (b : ℕ) (hb : b < Rec.Kc k n) (hidx : isIdxD k (Rec.Dseq k n b))
    (h410 : y0.core.ptrs 410 = recA k p b) (h431 : y0.core.ptrs 431 = Rec.Dseq k n b 0) :
    Runs (EXTRA k) y0 (fun y => WAcc k n p ⟨y0.core.regs 541, y0.core.regs 542⟩ y0 y
      (pushX k n (Rec.Dseq k n b)) ∧ FrM k y0 y) (200 * k + 200) := by
  set D := Rec.Dseq k n b with hDdef
  have hD : Rec.InRange k n D := Rec.Dseq_inRange k n hn b
  have hs : D 0 ≤ k := Rec.s_le hD
  have hrec : ∀ i ≤ 3 * k, y0.intMem (recA k p b + (i : ℤ)) = D i := fun i hi =>
    B.rec_cells y0.intMem p hU.recs b hb hidx.1 i hi
  rw [EXTRA_eq]
  show Runs (sq ([ps 565 0, ps 566 1, pcp 567 410, pin 567, pad 567 567 46, pad 568 567 46, ps 569 0,
    .loop 431 569 xcBody] ++ [XSEL k])) _ _ _
  refine (Runs.sq_app (c2 := 100 * k + 106) _ _ y0 (by simp) (by simp)
    (XCHK_run y0 D (recA k p b) h410 hU.p46 hU.p10 h431 hs hrec) (fun y1 h1 => ?_)).mono
    (fun _ h => h) (by omega)
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
  simp only [sq_one']
  have F1 : FrM k y0 y1 := ⟨fun q hq => g4 q (by omega), fun q _ => by rw [g3], fun a _ => by rw [g1]⟩
  have U1 := F1.uctx hU
  rw [pushX_eq]
  unfold XSEL
  by_cases hA : anyP k D (D 0)
  · rw [if_pos hA] at g5
    refine Runs.ite_f (c := 100 * k + 104) (by rw [g5, U1.p10]; omega) ?_ |>.mono (fun _ h => h) le_rfl
    by_cases hB : allP k D (D 0)
    · rw [if_pos hB] at g6
      refine Runs.ite_f (c := 100 * k + 100) (by change ¬ y1.core.ptrs 566 ≤ y1.core.ptrs 10; rw [g6, U1.p10]; omega) ?_
        |>.mono (fun _ h => h) (by omega)
      refine (XCOMP_run hk hn (tick (tick y1)) (UCtx.tick' (UCtx.tick' U1)) b hb hidx
        (by change y1.core.ptrs 410 = _; rw [g4 410 (by omega), h410])
        (by change y1.core.ptrs 431 = _; rw [g4 431 (by omega), h431])).mono (fun s hs => ?_) le_rfl
      obtain ⟨hW, hF⟩ := hs
      rw [if_pos ⟨hA, hB⟩]
      have e541 : (tick (tick y1)).core.regs 541 = y0.core.regs 541 := by
        change y1.core.regs 541 = _; rw [g3]
      have e542 : (tick (tick y1)).core.regs 542 = y0.core.regs 542 := by
        change y1.core.regs 542 = _; rw [g3]
      rw [e541, e542] at hW
      exact ⟨(hW.congr (by change y0.core.mem = y1.core.mem; rw [g2]) rfl).tick_r.tick_r,
        (F1.trans (FrM.trans (FrM.refl _) hF : FrM k (tick (tick y1)) s) |> fun h =>
          ⟨fun q hq => h.1 q hq, fun q hq => h.2.1 q hq, fun a ha => h.2.2 a ha⟩)⟩
    · rw [if_neg hB] at g6
      refine (Runs.ite_t (c := 1) (by change y1.core.ptrs 566 ≤ y1.core.ptrs 10; rw [g6, U1.p10])
        (Runs.ins (by trivial) ?_)).mono (fun _ h => h) (by omega)
      rw [if_neg (fun h => hB h.2)]
      refine ⟨WAcc.of_mem (by simp [g2]), fun q hq => ?_, fun q hq => by simp [g3], fun a ha => by simp [g1]⟩
      simp [Function.update_apply]; try (split_ifs with h0; · subst h0; rfl)
      exact g4 q (by omega)
  · rw [if_neg hA] at g5
    refine (Runs.ite_t (c := 1) (by rw [g5, U1.p10]) (Runs.ins (by trivial) ?_)).mono (fun _ h => h)
      (by omega)
    rw [if_neg (fun h => hA h.1)]
    refine ⟨WAcc.of_mem (by simp [g2]), fun q hq => ?_, fun q hq => by simp [g3], fun a ha => by simp [g1]⟩
    simp [Function.update_apply]; try (split_ifs with h0; · subst h0; rfl)
    exact g4 q (by omega)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma PCOMP_eq (k : ℕ) : PCOMP k = sq (pre6L ++ [POW2, CLR k 2, ps 433 0, .loop 432 433 (WBODY k), EXTRA k]) :=
  rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pre6_noloop : (sq pre6L).NoLoop := by
  simp only [pre6L, B.sq, psb, pin, rld, Stmt2.NoLoop]; repeat' constructor
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pre6_steps (y : MState) : (sq pre6L).steps y ≤ 6 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [pre6L, B.sq, psb, pin, rld, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pre6_fin (y : MState) :
    let w := (sq pre6L).fin y
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ (∀ q, q ≠ 540 → w.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, q ≠ 541 → q ≠ 542 → w.core.regs q = y.core.regs q) ∧
    w.core.regs 541 = y.core.mem (y.core.ptrs 410 - y.core.ptrs 402 + 2) ∧
    w.core.regs 542 = y.core.mem (y.core.ptrs 410 - y.core.ptrs 402 + 3) := by
  intro w
  simp only [w, pre6L, B.sq, psb, pin, rld, Stmt2.fin]
  refine ⟨by simp, by simp, fun q hq => by simp [Function.update_apply, hq],
    fun q h1 h2 => by simp [Function.update_apply, h1, h2], ?_, ?_⟩
  · simp [Function.update_apply]; congr 1; ring
  · simp [Function.update_apply]; congr 1; ring
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma flatMap_succ (f : ℕ → List (ℕ × ℂ)) (w : ℕ) :
    (List.range (w + 1)).flatMap f = (List.range w).flatMap f ++ f w := by
  simp [List.range_succ, List.flatMap_append]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem PCOMP_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y0 : MState) (hU : UCtx k n p t y0)
    (b : ℕ) (hb : b < Rec.Kc k n) (hidx : isIdxD k (Rec.Dseq k n b))
    (h410 : y0.core.ptrs 410 = recA k p b) (h431 : y0.core.ptrs 431 = Rec.Dseq k n b 0) :
    Runs (PCOMP k) y0 (fun y => WAcc k n p (rdC y0 (scC k n p b + 2)) y0 y (pushAll k n (Rec.Dseq k n b)) ∧
      (∀ q, (q < 432 ∨ q = 447) → y.core.ptrs q = y0.core.ptrs q) ∧
      (∀ q, (q < 541 ∨ q = 550) → y.core.regs q = y0.core.regs q) ∧
      (∀ a, ¬ InZones k a → y.intMem a = y0.intMem a)) (cPC k) := by
  set D := Rec.Dseq k n b with hDdef
  have hD : Rec.InRange k n D := Rec.Dseq_inRange k n hn b
  have hs : D 0 ≤ k := Rec.s_le hD
  have hpow : 2 ^ D 0 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hs
  obtain ⟨L, hL⟩ : ∃ L, L = 2 ^ D 0 * (200 * k + 200 + 2) + 1 := ⟨_, rfl⟩
  have hLb : L ≤ 2 ^ k * (200 * k + 202) + 1 := by
    rw [hL, show 200 * k + 200 + 2 = 200 * k + 202 by ring]; have := Nat.mul_le_mul_right (200 * k + 202) hpow; omega
  rw [PCOMP_eq]
  refine (Runs.sq_app (c2 := (4 * k + 4) + (5 * k + 10) + 1 + L + (200 * k + 200)) _ _ y0 (by simp [pre6L])
    (by simp) (Runs.fin pre6_noloop y0 |>.mono
    (fun _ h => h) (pre6_steps y0)) (fun v6 hv6 => ?_)).mono (fun _ h => h) (by unfold cPC; omega)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pre6_fin y0
  rw [← hv6] at p1 p2 p3 p4 p5 p6
  have hZ : rdC y0 (scC k n p b + 2) = ⟨v6.core.regs 541, v6.core.regs 542⟩ := by
    have a1 : y0.core.ptrs 410 - y0.core.ptrs 402 + 2 = scC k n p b + 2 := by rw [h410, hU.p402]; rfl
    have a2 : y0.core.ptrs 410 - y0.core.ptrs 402 + 3 = scC k n p b + 2 + 1 := by
      rw [h410, hU.p402]; unfold scC; ring
    rw [p5, p6, a1, a2]; rfl
  simp only [B.sq]
  obtain ⟨v7, m7, he7, hm7, o1, o2, o3, o4, o5⟩ := POW2_run v6 (D 0) (by rw [p3 431 (by norm_num), h431])
  refine Runs.seq_le (Runs.pt he7 hm7) (fun s hs => ?_) (c2 := (5 * k + 10) + 1 + L + (200 * k + 200)) (by omega)
  rw [hs]
  have e10 : v7.core.ptrs 10 = 0 := by rw [o5 10 (by norm_num) (by norm_num), p3 10 (by norm_num), hU.p10]
  have e46 : v7.core.ptrs 46 = k := by rw [o5 46 (by norm_num) (by norm_num), p3 46 (by norm_num), hU.p46]
  obtain ⟨v8, m8, he8, hm8, k1, k2, k3, k4, k5⟩ := CLR_run k 2 v7 e10 e46
  refine Runs.seq_le (Runs.pt he8 hm8) (fun s hs => ?_) (c2 := 1 + L + (200 * k + 200)) (by omega)
  rw [hs]
  refine Runs.ins_le (c := L + (200 * k + 200)) (by trivial) ?_ (by omega)
  set y1 := ains (.core (.pset 433 0)) v8 with hy1
  
  have y1p : ∀ q, q ≠ 433 → q ≠ 450 → q ≠ 451 → q ≠ 432 → q ≠ 536 → q ≠ 540 →
      y1.core.ptrs q = y0.core.ptrs q := fun q h1 h2 h3 h4 h5 h6 => by
    simp only [hy1, ains_pset, Function.update_apply, h1, if_false]
    rw [k5 q h2 h3, o5 q h4 h5, p3 q h6]
  have y1r : ∀ q, q ≠ 541 → q ≠ 542 → y1.core.regs q = y0.core.regs q := fun q h1 h2 => by
    simp only [hy1, ains_pset]; rw [k4, o4, p4 q h1 h2]
  have y1r' : y1.core.regs = v6.core.regs := by simp only [hy1, ains_pset]; rw [k4, o4]
  have y1m : y1.core.mem = y0.core.mem := by simp only [hy1, ains_pset]; rw [k3, o3, p2]
  have y1i : ∀ a, ¬ InZones k a → y1.intMem a = y0.intMem a := fun a ha => by
    simp only [hy1, ains_pset]
    rw [k2 a (fun r hr e => ha (e ▸ zone2_inZones r hr)), o2, p1]
  have U1 : UCtx k n p t y1 := UCtx.of_fr hU (fun q hq => y1p q (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) (fun q hq => y1r q (by omega) (by omega)) y1i
  have y1_432 : y1.core.ptrs 432 = ((2 ^ D 0 : ℕ) : ℤ) := by
    simp only [hy1, ains_pset, Function.update_apply, show (432 : ℕ) ≠ 433 by decide, if_false]
    rw [k5 432 (by norm_num) (by norm_num), o1]; push_cast; ring
  have y1_bits : ∀ r ≤ k, y1.intMem (zb k 2 - r) = bit 0 r := fun r hr => by
    simp only [hy1, ains_pset]; rw [k1 r hr]; simp [bit]
  have y1_410 : y1.core.ptrs 410 = recA k p b := by
    rw [y1p 410 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h410]
  have y1_431 : y1.core.ptrs 431 = D 0 := by
    rw [y1p 431 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h431]
  let Z : ℂ := ⟨y1.core.regs 541, y1.core.regs 542⟩
  have hZ' : rdC y0 (scC k n p b + 2) = Z := by rw [hZ]; simp only [Z, y1r']
  let Inv : ℕ → MState → Prop := fun w y =>
    WAcc k n p Z y1 y ((List.range w).flatMap (pushW k n D)) ∧
    (∀ q, (q < 433 ∨ q = 447) → y.core.ptrs q = y1.core.ptrs q) ∧
    (∀ q, (q < 543 ∨ q = 550) → y.core.regs q = y1.core.regs q) ∧
    (∀ a, ¬ InZones k a → y.intMem a = y1.intMem a) ∧
    (∀ r ≤ k, y.intMem (zb k 2 - r) = bit w r) ∧ y.core.ptrs 433 = w
  refine Runs.seq_le (c2 := 200 * k + 200) (Runs.forLoop (x := 432) (y := 433) Inv (2 ^ D 0) (200 * k + 200)
    (fun w y hy => ⟨by rw [hy.2.1 432 (by omega), y1_432], hy.2.2.2.2.2⟩) (fun w hw y hy => ?_) y1 ?_)
    (fun s hs => ?_) (by omega)
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hy
    have Uy : UCtx k n p t y := UCtx.of_fr U1 (fun q hq => i2 q (by omega)) (fun q hq => i3 q (by omega)) i4
    refine (WBODY_run hk hn (tick y) (UCtx.tick' Uy) b hb hidx w hw
      (by change y.core.ptrs 410 = _; rw [i2 410 (by omega), y1_410])
      (by change y.core.ptrs 431 = _; rw [i2 431 (by omega), y1_431]) i5 i6).mono (fun y' hy' => ?_) le_rfl
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hy'
    have eZ : (⟨(tick y).core.regs 541, (tick y).core.regs 542⟩ : ℂ) = Z := by
      change (⟨y.core.regs 541, y.core.regs 542⟩ : ℂ) = Z
      rw [i3 541 (by omega), i3 542 (by omega)]
    rw [eZ] at j1
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun a ha => ?_, fun r hr => j5 r hr, ?_⟩
    · rw [flatMap_succ]; exact (i1.trans (j1.congr rfl rfl)).tick_r
    · exact (j2 q hq).trans (i2 q hq)
    · exact (j3 q hq).trans (i3 q hq)
    · exact (j4 a ha).trans (i4 a ha)
    · change y'.core.ptrs 433 = _; rw [j6]; push_cast; ring
  · refine ⟨WAcc.of_mem rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, y1_bits, ?_⟩
    simp [hy1]
  · obtain ⟨sT, ⟨i1, i2, i3, i4, -, -⟩, rfl⟩ := hs
    have UT : UCtx k n p t sT := UCtx.of_fr U1 (fun q hq => i2 q (by omega)) (fun q hq => i3 q (by omega)) i4
    refine (EXTRA_run hk hn (tick sT) (UCtx.tick' UT) b hb hidx
      (by change sT.core.ptrs 410 = _; rw [i2 410 (by omega), y1_410])
      (by change sT.core.ptrs 431 = _; rw [i2 431 (by omega), y1_431])).mono (fun y' hy' => ?_) le_rfl
    obtain ⟨hW, hF⟩ := hy'
    have eZ : (⟨(tick sT).core.regs 541, (tick sT).core.regs 542⟩ : ℂ) = Z := by
      change (⟨sT.core.regs 541, sT.core.regs 542⟩ : ℂ) = Z
      rw [i3 541 (by omega), i3 542 (by omega)]
    rw [eZ] at hW
    rw [hZ']
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun a ha => ?_⟩
    · have h0 : WAcc k n p Z y0 y1 [] := WAcc.of_mem y1m
      have := (h0.trans i1).trans (hW.congr rfl rfl)
      simpa [pushAll] using this
    · rw [hF.1 q (by omega)]; change sT.core.ptrs q = _; rw [i2 q (by omega)]
      exact y1p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hF.2.1 q (by omega)]; change sT.core.regs q = _; rw [i3 q (by omega)]
      exact y1r q (by omega) (by omega)
    · rw [hF.2.2 a (fun i hi e => ha (e ▸ zone0_inZones i hi))]; change sT.intMem a = _
      rw [i4 a ha, y1i a ha]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma recA_succ (p : ℤ) (b : ℕ) : recA k p (b + 1) = recA k p b + (3 * k + 3) := by
  rw [recA_eq, recA_eq]; push_cast; ring
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma notW_Z (hk : 1 ≤ k) (p : ℤ) (b : ℕ) (a : ℤ) (ha0 : 2 ≤ a) (ha1 : a ≤ 3) : ¬ IsW k n p (scC k n p b + a) := by
  rintro ⟨j, -, h | h⟩
  · by_cases hjb : b = j
    · subst hjb; omega
    · exact scC_ne (n := n) hk p hjb a 4 (by omega) (by omega) (by norm_num) (by norm_num) h
  · by_cases hjb : b = j
    · subst hjb; omega
    · exact scC_ne (n := n) hk p hjb a 5 (by omega) (by omega) (by norm_num) (by norm_num) h
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
open Classical in
theorem P3BODY_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y : MState) (hU : UCtx k n p t y)
    (b : ℕ) (hb : b < Rec.Kc k n) (h410 : y.core.ptrs 410 = recA k p b) (h411 : y.core.ptrs 411 = b) :
    Runs (P3BODY k) y (fun y' => WAcc k n p (rdC y (scC k n p b + 2)) y y'
      (if isIdxD k (Rec.Dseq k n b) then pushAll k n (Rec.Dseq k n b) else []) ∧
      (∀ q, (q < 410 ∨ q = 447) → y'.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, (q < 541 ∨ q = 550) → y'.core.regs q = y.core.regs q) ∧
      (∀ a, ¬ InZones k a → y'.intMem a = y.intMem a) ∧
      y'.core.ptrs 410 = recA k p (b + 1) ∧ y'.core.ptrs 411 = b + 1) (cPC k + 8 * k + 20) := by
  obtain ⟨y1, m1, he1, hm1, c1, c2, c3, c4, c5, c6⟩ :=
    IDXT_run k n hn y p b hb hU.recs h410 hU.p46 hU.p10
  unfold P3BODY; simp only [B.sq]
  let Qm : MState → Prop := fun s => WAcc k n p (rdC y (scC k n p b + 2)) y s
      (if isIdxD k (Rec.Dseq k n b) then pushAll k n (Rec.Dseq k n b) else []) ∧
      (∀ q, (q < 410 ∨ q = 447) → s.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, (q < 541 ∨ q = 550) → s.core.regs q = y.core.regs q) ∧
      (∀ a, ¬ InZones k a → s.intMem a = y.intMem a) ∧
      s.core.ptrs 410 = recA k p b ∧ s.core.ptrs 411 = b
  have F1 : ∀ q, (q < 430 ∨ (431 < q ∧ q < 465) ∨ 467 < q) → y1.core.ptrs q = y.core.ptrs q := fun q hq =>
    c6 q (by omega) (by omega) (by omega) (by omega) (by omega)
  have U1 : UCtx k n p t y1 := UCtx.of_fr hU (fun q hq => F1 q (by omega)) (fun q _ => by rw [c5])
    (fun a _ => by rw [c3])
  refine Runs.seq_le (Runs.pt he1 hm1) (fun s hs => ?_) (c1 := 8 * k + 12) (c2 := cPC k + 2 + 2) (by omega)
  rw [hs]
  refine Runs.seq_le (Q := Qm) ?_ (fun s hs => ?_) (c1 := cPC k + 2) (c2 := 2) le_rfl
  · by_cases hI : isIdxD k (Rec.Dseq k n b)
    · rw [if_pos hI] at c1
      refine Runs.ite_f (c := cPC k) (by rw [c1, U1.p10]; omega) ?_
      refine (PCOMP_run hk hn (tick y1) (UCtx.tick' U1) b hb hI
        (by change y1.core.ptrs 410 = _; rw [F1 410 (by omega), h410])
        (by change y1.core.ptrs 431 = _; rw [c2, B.recCell_D b hI.1 0])).mono (fun s hs => ?_) le_rfl
      obtain ⟨g1, g2, g3, g4⟩ := hs
      have eZ : rdC (tick y1) (scC k n p b + 2) = rdC y (scC k n p b + 2) := by
        change rdC y1 _ = _; unfold rdC; rw [c4]
      rw [eZ] at g1
      simp only [Qm]
      refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun a ha => ?_, ?_, ?_⟩
      · rw [if_pos hI]
        have h0 : WAcc k n p (rdC y (scC k n p b + 2)) y (tick y1) [] := WAcc.of_mem (by
          change y1.core.mem = _; rw [c4])
        exact (h0.trans g1).tick_r
      · change s.core.ptrs q = _; rw [g2 q (by omega)]; change y1.core.ptrs q = _; exact F1 q (by omega)
      · change s.core.regs q = _; rw [g3 q hq]; change y1.core.regs q = _; rw [c5]
      · change s.intMem a = _; rw [g4 a ha]; change y1.intMem a = _; rw [c3]
      · change s.core.ptrs 410 = _; rw [g2 410 (by omega)]; change y1.core.ptrs 410 = _
        rw [F1 410 (by omega), h410]
      · change s.core.ptrs 411 = _; rw [g2 411 (by omega)]; change y1.core.ptrs 411 = _
        rw [F1 411 (by omega), h411]
    · rw [if_neg hI] at c1
      refine (Runs.ite_t (c := 1) (by rw [c1, U1.p10]) (Runs.ins (by trivial) ?_)).mono (fun _ h => h)
        (by unfold cPC; omega)
      simp only [Qm]
      rw [if_neg hI]
      refine ⟨WAcc.of_mem (by simp [c4]), fun q hq => ?_, fun q hq => by simp [c5], fun a _ => by simp [c3],
        ?_, ?_⟩
      · simp [Function.update_apply]; try (split_ifs with h0; · subst h0; rfl)
        exact F1 q (by omega)
      · simp [Function.update_apply]; rw [F1 410 (by omega), h410]
      · simp [Function.update_apply]; rw [F1 411 (by omega), h411]
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.last (by trivial) ?_ (by omega)
    refine ⟨g1.congr rfl (by simp), fun q hq => ?_, fun q hq => by simp [g3 q hq], fun a ha => by simp [g4 a ha],
      ?_, ?_⟩
    · simp [Function.update_apply, show q ≠ 411 by omega, show q ≠ 410 by omega, g2 q hq]
    · simp [Function.update_apply, g5, g2 18 (by omega), hU.p18, recA_succ]
    · simp [Function.update_apply, g6]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
lemma cost_P3 (k : ℕ) : cPC k + 8 * k + 20 + 2 ≤ cP3 k := by
  have hA : 2 ^ k ≤ 8 ^ (k + 1) := calc
    2 ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by norm_num) k
    _ ≤ 8 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : 1 ≤ 8 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h1 : cPC k + 8 * k + 20 + 2 ≤ 8 ^ (k + 1) * (508 * k + 524) := by
    unfold cPC
    have e1 := Nat.mul_le_mul_right (200 * k + 202) hA
    have e2 := Nat.mul_le_mul_right (308 * k + 322) hX
    have e3 : 8 ^ (k + 1) * (508 * k + 524) = 8 ^ (k + 1) * (200 * k + 202) + 8 ^ (k + 1) * (308 * k + 322) := by
      ring
    rw [e3]
    have e4 : 2 ^ k * (200 * k + 202) ≤ 8 ^ (k + 1) * (200 * k + 202) := e1
    have e5 : 1 * (308 * k + 322) ≤ 8 ^ (k + 1) * (308 * k + 322) := e2
    omega
  have h2 : 8 ^ (k + 1) * (508 * k + 524) ≤ cP3 k := by
    unfold cP3
    rw [show 10000 * (k + 1) ^ 2 * 8 ^ (k + 1) = 8 ^ (k + 1) * (10000 * (k + 1) ^ 2) by ring]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
open LindbladStructLearn.Mach.M11.PD
open Classical in
theorem PASS3_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s)
    (hW0 : ∀ j < Kc k n, rdC s (scC k n p j + 4) = 0) :
    ∃ s' m, Exec2 (PASS3 k) s s' m ∧ m ≤ cP3 k * (Kc k n + 1) ∧ UCtx k n p t s' ∧
      (∀ j < Kc k n, rdC s' (scC k n p j + 4) = Wspec k n (fun b => rdC s (scC k n p b + 2)) j) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j + 4 ∧ w ≠ scC k n p j + 5) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) := by
  let Z : ℕ → ℂ := fun b => rdC s (scC k n p b + 2)
  let f : ℕ → ℕ → ℂ := fun b j => if isIdxD k (Dseq k n b) then
    ((pushAll k n (Dseq k n b)).map fun pc => if pc.1 = j then pc.2 * Z b else 0).sum else 0
  let Inv : ℕ → MState → Prop := fun b y =>
    (∀ j < Kc k n, rdC y (scC k n p j + 4) = rdC s (scC k n p j + 4) + ∑ b' ∈ Finset.range b, f b' j) ∧
    (∀ a, ¬ IsW k n p a → y.core.mem a = s.core.mem a) ∧
    (∀ q, (q < 410 ∨ q = 447) → y.core.ptrs q = s.core.ptrs q) ∧
    (∀ q, (q < 541 ∨ q = 550) → y.core.regs q = s.core.regs q) ∧
    (∀ a, ¬ InZones k a → y.intMem a = s.intMem a) ∧
    y.core.ptrs 410 = recA k p b ∧ y.core.ptrs 411 = b
  have h3 : Runs (PASS3 k) s (fun y => ∃ sT, Inv (Kc k n) sT ∧ y = tick sT)
      (Kc k n * (cPC k + 8 * k + 20 + 2) + 1 + 3) := by
    unfold PASS3; simp only [B.sq]
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine (Runs.forLoop (x := 14) (y := 411) Inv (Kc k n) (cPC k + 8 * k + 20)
      (fun b y hy => ⟨by rw [hy.2.2.1 14 (by omega), hU.p14], hy.2.2.2.2.2.2⟩) (fun b hb y hy => ?_) _ ?_).mono
      (fun _ h => h) (by omega)
    · obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hy
      have Uy : UCtx k n p t y := UCtx.of_fr hU i3 i4 i5
      refine (P3BODY_run hk hn (tick y) (UCtx.tick' Uy) b hb i6 i7).mono (fun y' hy' => ?_) le_rfl
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hy'
      have eZ : rdC (tick y) (scC k n p b + 2) = Z b := by
        change rdC y _ = _; unfold rdC
        rw [i2 _ (notW_Z hk p b 2 (by norm_num) (by norm_num)),
          show scC k n p b + 2 + 1 = scC k n p b + 3 by ring, i2 _ (notW_Z hk p b 3 (by norm_num) (by norm_num))]
        simp only [Z, rdC, show scC k n p b + 2 + 1 = scC k n p b + 3 by ring]
      rw [eZ] at g1
      refine ⟨fun j hj => ?_, fun a ha => ?_, fun q hq => ?_, fun q hq => ?_, fun a ha => ?_, ?_, ?_⟩
      · change rdC y' _ = _
        rw [g1.1 j hj, Finset.sum_range_succ]
        change rdC y _ + _ = _
        rw [i1 j hj, add_assoc]
        congr 2
        simp only [f]
        split_ifs <;> simp
      · change y'.core.mem a = _; rw [g1.2 a ha]; exact i2 a ha
      · change y'.core.ptrs q = _; rw [g2 q hq]; exact i3 q hq
      · change y'.core.regs q = _; rw [g3 q hq]; exact i4 q hq
      · change y'.intMem a = _; rw [g4 a ha]; exact i5 a ha
      · change y'.core.ptrs 410 = _; rw [g5]
      · change y'.core.ptrs 411 = _; rw [g6]; push_cast; ring
    · refine ⟨fun j _ => by simp [rdC], fun a _ => by simp, fun q hq => ?_, fun q _ => by simp, fun a _ => by simp,
        ?_, ?_⟩
      · simp [Function.update_apply, show q ≠ 411 by omega, show q ≠ 410 by omega]
      · simp [Function.update_apply, hU.p12, recA_eq]
      · simp [Function.update_apply]
  obtain ⟨s', m, he, hm, sT, ⟨i1, i2, i3, i4, i5, -, -⟩, rfl⟩ := h3
  have hc := cost_P3 k
  refine ⟨tick sT, m, he, ?_, UCtx.tick' (UCtx.of_fr hU i3 i4 i5), fun j hj => ?_, fun w hw => ?_,
    fun w hw => i5 w hw, fun q hq => i3 q (by omega), fun q hq => i4 q (by omega)⟩
  · have : Kc k n * (cPC k + 8 * k + 20 + 2) ≤ Kc k n * cP3 k := Nat.mul_le_mul_left _ hc
    have h4 : 4 ≤ cP3 k := by unfold cP3; have := Nat.one_le_pow (k + 1) 8 (by norm_num); nlinarith
    calc m ≤ Kc k n * (cPC k + 8 * k + 20 + 2) + 1 + 3 := hm
      _ ≤ cP3 k * (Kc k n + 1) := by nlinarith
  · change rdC sT _ = _
    rw [i1 j hj, hW0 j hj, zero_add]
    rfl
  · exact i2 w (fun ⟨j, hj, h⟩ => h.elim (fun e => (hw j hj).1 e) (fun e => (hw j hj).2 e))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma oN_lt (k n : ℕ) (D : ℕ → ℕ) (h : ∀ i ≤ 3 * k, D i < Rec.rad k n i) : oN k n D < Kc k n := by
  unfold oN; rw [Kc_eq_oW]; exact oval_lt k n (3 * k) D h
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
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m8 (k : ℕ) : (t8 k).length = (UPD11 k).len := Stmt2.comp_length _ _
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
lemma recA_succ (k : ℕ) (p : ℤ) (j : ℕ) : recA k p (j + 1) = recA k p j + (3 * k + 3) := by
  unfold recA; push_cast; ring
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
open LindbladStructLearn.Mach.M11.PD
open Classical in
theorem _root_.solution :
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s)
    (hW0 : ∀ j < Kc k n, rdC s (scC k n p j + 4) = 0),
    ∃ s' m, Exec2 (PASS3 k) s s' m ∧ m ≤ cP3 k * (Kc k n + 1) ∧ UCtx k n p t s' ∧
      (∀ j < Kc k n, rdC s' (scC k n p j + 4) = Wspec k n (fun b => rdC s (scC k n p b + 2)) j) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j + 4 ∧ w ≠ scC k n p j + 5) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) :=
  @LindbladStructLearn.Mach.M11.PASS3_run
end LindbladStructLearn.Mach.M11
