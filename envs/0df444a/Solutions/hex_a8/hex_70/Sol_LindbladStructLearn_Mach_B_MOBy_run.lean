-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.MOBy_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:56:01.10018+00:00
-- url     : https://prove2.me/submissions/4013a0ed-6659-4856-971c-401ea65d26cd

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_84.hex_03.Thm_LindbladStructLearn_Mach_B_TM_run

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
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma cAt_congr {m1 m2 : ℤ → ℝ} {a : ℤ} (h0 : m1 a = m2 a) (h1 : m1 (a + 1) = m2 (a + 1)) :
    cAt m1 a = cAt m2 a := by simp [cAt, h0, h1]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CCa_noLoop : CCa.NoLoop := by simp [CCa, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CCa_steps (y : MState) : CCa.steps y ≤ 13 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [CCa, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CCa_fin (t : MState) (h10 : t.core.ptrs 10 = 0) (h601 : t.core.regs 601 = 0)
    (hd : t.core.ptrs 661 + 1 < t.core.ptrs 662) :
    let u := CCa.fin t
    let b := t.intMem (t.core.ptrs 660)
    u.intMem = t.intMem ∧ u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ≠ 606 → q ≠ 620 → q ≠ 660 → q ≠ 661 → q ≠ 662 → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 620 = t.core.ptrs 620 + 1 ∧ u.core.ptrs 660 = t.core.ptrs 660 + 1 ∧
    u.core.ptrs 661 = t.core.ptrs 661 + 2 ∧ u.core.ptrs 662 = t.core.ptrs 662 + 2 ∧
    (∀ q, q ≠ 611 → q ≠ 615 → u.core.regs q = t.core.regs q) ∧
    u.core.regs 615 = (if b ≤ 0 then -t.core.regs 615 else t.core.regs 615) ∧
    (∀ a, a ≠ t.core.ptrs 661 → a ≠ t.core.ptrs 661 + 1 → u.core.mem a = t.core.mem a) ∧
    u.core.mem (t.core.ptrs 661) = (if b ≤ 0 then 0 else t.core.mem (t.core.ptrs 662)) ∧
    u.core.mem (t.core.ptrs 661 + 1) = (if b ≤ 0 then 0 else t.core.mem (t.core.ptrs 662 + 1)) := by
  intro u b
  have E : u = CCa.fin t := rfl
  have n1 : t.core.ptrs 661 + 1 ≠ t.core.ptrs 661 := by omega
  have n2 : t.core.ptrs 662 + 1 ≠ t.core.ptrs 661 := by omega
  have n3 : t.core.ptrs 662 ≠ t.core.ptrs 661 := by omega
  by_cases hb : b ≤ 0
  · have hc : t.intMem (t.core.ptrs 660) ≤ t.core.ptrs 10 := by rw [h10]; exact hb
    simp only [CCa, sq, Stmt2.fin, ild, rst, pin, rsu, rld, ains_iload, ains_store, ains_pinc, ains_sub,
      ains_load, tick_eq, Function.update_apply] at E
    simp [hc] at E
    refine ⟨by rw [E], by rw [E], by rw [E], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q a1 a2 a3 a4 a5; rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5]
    · rw [E]; simp [Function.update_apply]
    · rw [E]; simp [Function.update_apply]
    · rw [E]; simp [Function.update_apply]; ring
    · rw [E]; simp [Function.update_apply]; ring
    · intro q a1 a2; rw [E]; simp [Function.update_apply, a1, a2]
    · rw [E]; simp [Function.update_apply, hb, h601]
    · intro a a1 a2; rw [E]; simp [Function.update_apply, a1, a2]
    · rw [E]; simp [Function.update_apply, hb, h601, n1]
    · rw [E]; simp [Function.update_apply, hb, h601]
  · have hc : ¬ t.intMem (t.core.ptrs 660) ≤ t.core.ptrs 10 := by rw [h10]; exact hb
    simp only [CCa, sq, Stmt2.fin, ild, rst, pin, rsu, rld, ains_iload, ains_store, ains_pinc, ains_sub,
      ains_load, tick_eq, Function.update_apply] at E
    simp [hc] at E
    refine ⟨by rw [E], by rw [E], by rw [E], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q a1 a2 a3 a4 a5; rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5]
    · rw [E]; simp [Function.update_apply]
    · rw [E]; simp [Function.update_apply]
    · rw [E]; simp [Function.update_apply]; ring
    · rw [E]; simp [Function.update_apply]; ring
    · intro q a1 a2; rw [E]; simp [Function.update_apply, a1, a2]
    · rw [E]; simp [Function.update_apply, hb]
    · intro a a1 a2; rw [E]; simp [Function.update_apply, a1, a2]
    · rw [E]; simp [Function.update_apply, hb, n1, n2, n3]
    · rw [E]; simp [Function.update_apply, hb, n1, n2, n3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TMctx_noLoop : TMctx.NoLoop := by simp [TMctx, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TMctx_steps (y : MState) : TMctx.steps y ≤ 11 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [TMctx, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TMctx_fin (y : MState) :
    let u := TMctx.fin y
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧ u.core.mem = y.core.mem ∧
    u.core.regs = y.core.regs ∧
    (∀ q, q ≠ 500 → q ≠ 501 → q ≠ 503 → q ≠ 504 → q ≠ 505 → q ≠ 506 → q ≠ 507 → q ≠ 508 → q ≠ 509 →
      q ≠ 510 → q ≠ 511 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 500 = y.core.ptrs 601 ∧ u.core.ptrs 501 = y.core.ptrs 650 ∧ u.core.ptrs 503 = y.core.ptrs 670 ∧
    u.core.ptrs 504 = y.core.ptrs 671 ∧ u.core.ptrs 505 = y.core.ptrs 672 ∧ u.core.ptrs 506 = y.core.ptrs 634 ∧
    u.core.ptrs 507 = y.core.ptrs 673 ∧ u.core.ptrs 508 = y.core.ptrs 674 ∧ u.core.ptrs 509 = y.core.ptrs 675 ∧
    u.core.ptrs 510 = y.core.ptrs 676 ∧ u.core.ptrs 511 = y.core.ptrs 677 := by
  intro u
  have E : u = TMctx.fin y := rfl
  simp only [TMctx, sq, Stmt2.fin, pcp, ains_pcopy] at E
  refine ⟨by rw [E], by rw [E], by rw [E], by rw [E], by rw [E], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  all_goals (rw [E]; simp [Function.update_apply])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma kM_congr (l N : ℕ) (c c' : ℕ → ℂ) (sg sg' : ℕ → ℕ → ℝ) (τ : ℕ → ℕ → ℕ)
    (hτ : ∀ w < N, ∀ i < l, τ w i < N) (hc : ∀ i < l, c i = c' i)
    (hs : ∀ w < N, ∀ i < l, sg w i = sg' w i) :
    ∀ j, ∀ w < N, kM l c sg τ j w = kM l c' sg' τ j w := by
  intro j
  induction j with
  | zero => intro w _; rfl
  | succ j ih =>
    intro w hw
    show ∑ i ∈ Finset.range l, c i * (sg w i : ℂ) * kM l c sg τ j (τ w i) =
      ∑ i ∈ Finset.range l, c' i * (sg' w i : ℂ) * kM l c' sg' τ j (τ w i)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hc i hi', hs w hw i hi', ih _ (hτ w hw i hi')]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mobp_of {q : ℕ} (hq : q ∉ MOBp) : q ∉ TMPtrs ∧ q ≠ 500 ∧ q ≠ 501 ∧ q ≠ 502 ∧ q ≠ 503 ∧ q ≠ 504 ∧
    q ≠ 505 ∧ q ≠ 506 ∧ q ≠ 507 ∧ q ≠ 508 ∧ q ≠ 509 ∧ q ≠ 510 ∧ q ≠ 511 ∧ q ≠ 606 ∧ q ≠ 620 ∧ q ≠ 660 ∧
    q ≠ 661 ∧ q ≠ 662 ∧ q ≠ 663 := by
  simp only [MOBp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  tauto
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mobr_of {q : ℕ} (hq : q ∉ MOBr) : q ∉ TMRegs ∧ q ≠ 602 ∧ q ≠ 603 ∧ q ≠ 611 ∧ q ≠ 615 ∧ q ≠ 616 := by
  simp only [MOBr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  tauto
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma tmp_nmem : 502 ∉ TMPtrs ∧ 601 ∉ TMPtrs ∧ 650 ∉ TMPtrs ∧ 660 ∉ TMPtrs ∧ 663 ∉ TMPtrs := by
  simp [TMPtrs, mainPtrs, qPtrs]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma tmr_nmem : 601 ∉ TMRegs ∧ 602 ∉ TMRegs ∧ 603 ∉ TMRegs ∧ 615 ∉ TMRegs := by
  simp [TMRegs, mainRegs, qRegs]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mob_nc (x2 sT t s : MState) (l m : ℕ) (W CF : ℤ) (τ : ℕ → ℕ → ℕ) (y : ℕ)
    (hτ' : ∀ w < 2 ^ l, ∀ i < l, τ w i < 2 ^ l) (d4 : x2.core.mem = sT.core.mem)
    (d11 : x2.core.ptrs 505 = W + 4 * 2 ^ l) (d13 : x2.core.ptrs 507 = W + 8 * 2 ^ l)
    (d14 : x2.core.ptrs 508 = W + 8 * 2 ^ l + 2 ^ l * l)
    (zm : ∀ b, (b < W + 8 * 2 ^ l + 2 ^ l * l ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * l ≤ b) →
      sT.core.mem b = t.core.mem b)
    (tm : ∀ a, (a < W ∨ W + 4 * 2 ^ l ≤ a) → (a < W + 8 * 2 ^ l + 2 ^ l * l ∨
      W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ a) → t.core.mem a = s.core.mem a)
    (zc : ∀ i : ℕ, i < l → cAt sT.core.mem (W + 8 * 2 ^ l + 2 ^ l * l + 2 * i) = cyv s.core.mem CF y i) :
    ncM x2 l (2 ^ l) τ = ncG l (2 ^ l) (cyv s.core.mem CF y)
        (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v + 2)) ∧
      zcM x2 l (2 ^ l) τ = ncG l (2 ^ l) (cyv s.core.mem CF y)
        (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v)) := by
  have hNpos : (1 : ℤ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hNl : (0 : ℤ) ≤ 2 ^ l * l := by positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hlNl : (l : ℤ) ≤ 2 ^ l * l := le_mul_of_one_le_left (by positivity) hNpos
  have hc : ∀ i < l, cC x2 i = cyv s.core.mem CF y i := by
    intro i hi; unfold cC; rw [d4, d14]; exact zc i hi
  have hs : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l →
      sG x2 l w i = s.core.mem (W + 8 * 2 ^ l + (w : ℤ) * l + i) := by
    intro w hw i hi
    have hi' : (i : ℤ) < l := by exact_mod_cast hi
    have hw' : (w : ℤ) < 2 ^ l := by have h := (Nat.cast_lt (α := ℤ)).2 hw; push_cast at h; exact h
    have h0 : (0 : ℤ) ≤ w * l := by positivity
    have h1 : (w : ℤ) * l + i < 2 ^ l * l := by
      have h := mul_le_mul_of_nonneg_right (show (w : ℤ) + 1 ≤ 2 ^ l by omega) (show (0 : ℤ) ≤ l by positivity)
      linarith
    unfold sG; rw [d4, d13, zm _ (by omega), tm _ (by omega) (by omega)]
  have hk := kM_congr l (2 ^ l) _ _ _ _ τ hτ' hc hs
  have hTT : ∀ v : ℕ, v < 2 ^ l → ∀ r : ℤ, 0 ≤ r → r < 3 →
      cAt x2.core.mem (x2.core.ptrs 505 + 4 * v + r) = cAt s.core.mem (W + 4 * 2 ^ l + 4 * v + r) := by
    intro v hv r hr0 hr4
    have hv' : (v : ℤ) < 2 ^ l := by have h := (Nat.cast_lt (α := ℤ)).2 hv; push_cast at h; exact h
    rw [d4, d11]
    refine cAt_congr ?_ ?_
    · rw [zm _ (by omega), tm _ (by omega) (by omega)]
    · rw [zm _ (by omega), tm _ (by omega) (by omega)]
  constructor
  · funext j; simp only [ncM, ncG, kMy]
    refine congrArg (· * _) (Finset.sum_congr rfl fun v hv => ?_)
    have hv := Finset.mem_range.1 hv
    rw [hk j v hv, hTT v hv 2 (by norm_num) (by norm_num)]
  · funext j; simp only [zcM, ncG, kMy]
    refine congrArg (· * _) (Finset.sum_congr rfl fun v hv => ?_)
    have hv := Finset.mem_range.1 hv
    have := hTT v hv 0 (by norm_num) (by norm_num)
    simp only [add_zero] at this
    rw [hk j v hv, this]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mob_side (W a : ℤ) (l m : ℕ) (ha1 : a < W ∨ W + 4 * 2 ^ l ≤ a)
    (ha2 : a < W + 8 * 2 ^ l + 2 ^ l * l ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ a) :
    (a < W ∨ W + 2 * 2 ^ l + 2 * 2 ^ l ≤ a) ∧
    (a < W + 8 * 2 ^ l + 2 ^ l * l + 2 * l ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m + 2 * (m : ℤ) ≤ a) ∧
    (a < W + 8 * 2 ^ l + 2 ^ l * l ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * (l : ℤ) ≤ a) := by
  have : (0 : ℤ) ≤ m := by positivity
  refine ⟨by omega, by omega, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MOBy_tail (s x3 : MState) (l m : ℕ) (BT W CF : ℤ) (τ : ℕ → ℕ → ℕ) (y : ℕ)
    (e1 : x3.intMem = s.intMem) (e2 : x3.output = s.output) (e3 : x3.durations = s.durations)
    (ep : ∀ q, q ∉ MOBp → x3.core.ptrs q = s.core.ptrs q) (e502 : x3.core.ptrs 502 = m)
    (e660 : x3.core.ptrs 660 = BT + y * l + l) (e663 : x3.core.ptrs 663 = y)
    (er : ∀ q, q ∉ MOBr → x3.core.regs q = s.core.regs q)
    (em : ∀ a, (a < W ∨ W + 4 * 2 ^ l ≤ a) → (a < W + 8 * 2 ^ l + 2 ^ l * l ∨
      W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ a) → x3.core.mem a = s.core.mem a)
    (hsum : cpx (x3.core.regs 602) (x3.core.regs 603) =
      ∑ y' ∈ Finset.range y, (sgnY l y' : ℂ) * mobVal s.core.mem l m W CF τ y')
    (h615 : x3.core.regs 615 = sgnY l y)
    (e7 : cpx (x3.core.regs 545) (x3.core.regs 546) = mobVal s.core.mem l m W CF τ y) :
    MOBInv s l m BT W CF τ (y + 1) (ains (.core (.pinc 663)) (ains (.core (.add 603 603 616))
      (ains (.core (.mul 616 615 546)) (ains (.core (.add 602 602 616)) (ains (.core (.mul 616 615 545)) x3))))) := by
  simp only [MOBInv, ains_mul, ains_add, ains_pinc]
  refine ⟨e1, e2, e3, fun q hq => ?_, ?_, ?_, ?_, fun q hq => ?_, fun a h1 h2 => em a h1 h2, ?_⟩
  · rw [Function.update_of_ne (mobp_of hq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact ep q hq
  · rw [Function.update_of_ne (by decide)]; exact e502
  · rw [Function.update_of_ne (by decide), e660]; push_cast; ring
  · rw [Function.update_self, e663]; push_cast; ring
  · obtain ⟨-, b602, b603, -, -, b616⟩ := mobr_of hq
    simp only [Function.update_apply, b602, b603, b616, if_false]
    exact er q hq
  · have a1 : (603 : ℕ) ≠ 616 := by decide
    have a2 : (602 : ℕ) ≠ 616 := by decide
    have a3 : (602 : ℕ) ≠ 603 := by decide
    have a4 : (615 : ℕ) ≠ 616 := by decide
    have a5 : (615 : ℕ) ≠ 602 := by decide
    have a6 : (546 : ℕ) ≠ 616 := by decide
    have a7 : (546 : ℕ) ≠ 602 := by decide
    have a8 : (545 : ℕ) ≠ 616 := by decide
    simp only [Function.update_self, Function.update_of_ne a1, Function.update_of_ne a2,
      Function.update_of_ne a3, Function.update_of_ne a4, Function.update_of_ne a5,
      Function.update_of_ne a6, Function.update_of_ne a7, Function.update_of_ne a8]
    rw [Finset.sum_range_succ, ← hsum, ← e7, h615]
    apply Complex.ext <;> simp [cpx]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
set_option maxHeartbeats 2000000 in
theorem MOBy_run (s : MState) (l m : ℕ) (BT TG W CF : ℤ) (τ : ℕ → ℕ → ℕ)
    (h601 : s.core.ptrs 601 = l) (h650 : s.core.ptrs 650 = 2 ^ l)
    (h633 : s.core.ptrs 633 = BT) (h634 : s.core.ptrs 634 = TG) (h10 : s.core.ptrs 10 = 0)
    (h670 : s.core.ptrs 670 = W) (h671 : s.core.ptrs 671 = W + 2 * 2 ^ l) (h672 : s.core.ptrs 672 = W + 4 * 2 ^ l)
    (h673 : s.core.ptrs 673 = W + 8 * 2 ^ l) (h674 : s.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (h675 : s.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (h676 : s.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (h677 : s.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (h679 : s.core.ptrs 679 = CF) (hCF : W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ CF)
    (h601r : s.core.regs 601 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hτ : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (TG + w * l + i) = 2 * τ w i ∧ τ w i < 2 ^ l)
    (y : ℕ) (hy : y < 2 ^ l) (t : MState) (ht : MOBInv s l m BT W CF τ y t) :
    Runs MOBy t (MOBInv s l m BT W CF τ (y + 1)) (l * 15 + 21 + TMcost l (2 ^ l) m) := by
  obtain ⟨ti, tO, td, tp, t502, t660, t663, tr, tm, tsum⟩ := ht
  have hNpos : (1 : ℤ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hNl : (0 : ℤ) ≤ 2 ^ l * l := by positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hyz : (y : ℤ) < 2 ^ l := by exact_mod_cast hy
  have tq : ∀ q, q ∉ MOBp → t.core.ptrs q = s.core.ptrs q := tp
  unfold MOBy; simp only [sq]
  refine Runs.ins_le (i := .core (.const 615 1)) trivial ?_ (c := 3 + (l * (13 + 2) + 1) + (11 + TMcost l (2 ^ l) m + 5)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 661 674)) trivial ?_ (c := 2 + (l * (13 + 2) + 1) + (11 + TMcost l (2 ^ l) m + 5)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 662 679)) trivial ?_ (c := 1 + (l * (13 + 2) + 1) + (11 + TMcost l (2 ^ l) m + 5)) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := (l * (13 + 2) + 1) + (11 + TMcost l (2 ^ l) m + 5)) (by omega)
  have t601 : t.core.ptrs 601 = l := by rw [tq 601 (by simp [MOBp, TMPtrs, mainPtrs, qPtrs]), h601]
  have t674 : t.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l := by
    rw [tq 674 (by simp [MOBp, TMPtrs, mainPtrs, qPtrs]), h674]
  have t679 : t.core.ptrs 679 = CF := by rw [tq 679 (by simp [MOBp, TMPtrs, mainPtrs, qPtrs]), h679]
  have t10 : t.core.ptrs 10 = 0 := by rw [tq 10 (by simp [MOBp, TMPtrs, mainPtrs, qPtrs]), h10]
  have t601r : t.core.regs 601 = 0 := by rw [tr 601 (by simp [MOBr, TMRegs, mainRegs, qRegs]), h601r]
  let CInv : ℕ → MState → Prop := fun a z =>
    z.intMem = s.intMem ∧ z.output = s.output ∧ z.durations = s.durations ∧
    (∀ q, q ≠ 606 → q ≠ 620 → q ≠ 660 → q ≠ 661 → q ≠ 662 → z.core.ptrs q = t.core.ptrs q) ∧
    z.core.ptrs 620 = a ∧ z.core.ptrs 660 = BT + y * l + a ∧
    z.core.ptrs 661 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * a ∧ z.core.ptrs 662 = CF + 2 * a ∧
    (∀ q, q ≠ 611 → q ≠ 615 → z.core.regs q = t.core.regs q) ∧
    z.core.regs 615 = (-1) ^ ((Finset.range a).filter (fun i => y / 2 ^ i % 2 = 0)).card ∧
    (∀ b, (b < W + 8 * 2 ^ l + 2 ^ l * l ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * a ≤ b) → z.core.mem b = t.core.mem b) ∧
    (∀ i : ℕ, i < a → cAt z.core.mem (W + 8 * 2 ^ l + 2 ^ l * l + 2 * i) = cyv s.core.mem CF y i)
  have h0 : CInv 0 (ains (.core (.pset 620 0)) (ains (.core (.pcopy 662 679)) (ains (.core (.pcopy 661 674))
      (ains (.core (.const 615 1)) t)))) := by
    refine ⟨by simp [ti], by simp [tO], by simp [td], fun q a1 a2 a3 a4 a5 => ?_, by simp, ?_, ?_, ?_,
      fun q a1 a2 => ?_, by simp, fun b _ => by simp, fun i hi => absurd hi (by omega)⟩
    · simp [Function.update_apply, a2, a4, a5]
    · simp [Function.update_apply, t660]
    · simp [Function.update_apply, t674]
    · simp [Function.update_apply, t679]
    · simp [Function.update_apply, a2]
  refine Runs.seq_le (Runs.forLoop (x := 601) (y := 620) (b := CCa) CInv l 13
    (fun a z hz => ⟨by rw [hz.2.2.2.1 601 (by decide) (by decide) (by decide) (by decide) (by decide), t601],
      hz.2.2.2.2.1⟩) (fun a ha z hz => ?_) _ h0) (fun x1 hx1 => ?_) (c2 := 11 + TMcost l (2 ^ l) m + 5) le_rfl
  · obtain ⟨zi, zo, zd, zp, z620, z660, z661, z662, zr, z615, zm, zc⟩ := hz
    have haz : (a : ℤ) < l := by exact_mod_cast ha
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := CCa_fin (tick z)
      (by rw [tick_ptrs, zp 10 (by decide) (by decide) (by decide) (by decide) (by decide), t10])
      (by rw [tick_regs, zr 601 (by decide) (by decide), t601r])
      (by show z.core.ptrs 661 + 1 < z.core.ptrs 662; rw [z661, z662]; omega)
    have hbit : (tick z).intMem ((tick z).core.ptrs 660) = ((y / 2 ^ a % 2 : ℕ) : ℤ) := by
      rw [tick_intMem, tick_ptrs, z660, zi]; exact hBT y hy a ha
    rw [hbit] at c10 c12 c13
    have hb2 : y / 2 ^ a % 2 < 2 := Nat.mod_lt _ (by norm_num)
    refine Runs.of_fin CCa_noLoop ?_ (CCa_steps _)
    refine ⟨by rw [tick_intMem, c1, tick_intMem, zi], by simp only [tick] at c2 ⊢; rw [c2, zo],
      by simp only [tick] at c3 ⊢; rw [c3, zd], fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_, ?_, ?_,
      fun q a1 a2 => ?_, ?_, fun b hb => ?_, fun i hi => ?_⟩
    · rw [tick_ptrs, c4 q a1 a2 a3 a4 a5, tick_ptrs, zp q a1 a2 a3 a4 a5]
    · rw [tick_ptrs, c5, tick_ptrs, z620]; push_cast; ring
    · rw [tick_ptrs, c6, tick_ptrs, z660]; push_cast; ring
    · rw [tick_ptrs, c7, tick_ptrs, z661]; push_cast; ring
    · rw [tick_ptrs, c8, tick_ptrs, z662]; push_cast; ring
    · rw [tick_regs, c9 q a1 a2, tick_regs, zr q a1 a2]
    · rw [tick_regs, c10, tick_regs, z615, Finset.range_add_one, Finset.filter_insert]
      by_cases h0 : y / 2 ^ a % 2 = 0
      · rw [if_pos (by rw [h0]; simp), if_pos h0, Finset.card_insert_of_notMem (by simp), pow_succ]; ring
      · rw [if_neg (by intro h; apply h0; omega), if_neg h0]
    · rw [tick_mem, c11 b (by rw [tick_ptrs, z661]; push_cast at hb ⊢; omega)
        (by rw [tick_ptrs, z661]; push_cast at hb ⊢; omega), tick_mem, zm b (by push_cast at hb; omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have hi' : (i : ℤ) < a := by exact_mod_cast hi
        rw [← zc i hi, tick_mem]
        refine cAt_congr ?_ ?_
        · rw [c11 _ (by rw [tick_ptrs, z661]; omega) (by rw [tick_ptrs, z661]; omega), tick_mem]
        · rw [c11 _ (by rw [tick_ptrs, z661]; omega) (by rw [tick_ptrs, z661]; omega), tick_mem]
      · have e1 : (tick z).core.ptrs 661 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * i := by rw [tick_ptrs, z661]
        have e2 : (tick z).core.ptrs 662 = CF + 2 * i := by rw [tick_ptrs, z662]
        rw [tick_mem]
        unfold cAt
        rw [← e1, c12, c13, e2]
        unfold cyv
        by_cases h0 : y / 2 ^ i % 2 = 0
        · rw [if_pos (by rw [h0]; simp), if_pos (by rw [h0]; simp), if_neg (by rw [h0]; simp)]
          apply Complex.ext <;> simp [cpx]
        · rw [if_neg (by intro h; apply h0; omega), if_neg (by intro h; apply h0; omega),
            if_pos (by omega)]
          unfold cAt
          have hi' : (i : ℤ) < l := by exact_mod_cast ha
          rw [tick_mem, zm _ (by omega), zm _ (by omega), tm _ (by omega) (by omega),
            tm _ (by omega) (by omega)]
  · obtain ⟨sT, ⟨zi, zo, zd, zp, z620, z660, z661, z662, zr, z615, zm, zc⟩, rfl⟩ := hx1
    have spv : ∀ q, q ∉ MOBp → sT.core.ptrs q = s.core.ptrs q := by
      intro q hq
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, b606, b620, b660, b661, b662, -⟩ := mobp_of hq
      rw [zp q b606 b620 b660 b661 b662, tq q hq]
    have srv : ∀ q, q ∉ MOBr → sT.core.regs q = s.core.regs q := by
      intro q hq
      obtain ⟨-, -, -, b611, b615, -⟩ := mobr_of hq
      rw [zr q b611 b615, tr q hq]
    have nm : ∀ q, q ∈ ({601, 650, 670, 671, 672, 673, 674, 675, 676, 677, 634} : Finset ℕ) → q ∉ MOBp := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [MOBp, TMPtrs, mainPtrs, qPtrs]
    refine Runs.seq_le ((Runs.fin TMctx_noLoop (tick sT)).mono (fun _ h => h) (TMctx_steps _))
      (fun x2 hx2 => ?_) (c2 := TMcost l (2 ^ l) m + 5) le_rfl
    subst hx2
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := TMctx_fin (tick sT)
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at d1 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17
    rw [spv 601 (nm _ (by simp)), h601] at d7
    rw [spv 650 (nm _ (by simp)), h650] at d8
    rw [spv 670 (nm _ (by simp)), h670] at d9
    rw [spv 671 (nm _ (by simp)), h671] at d10
    rw [spv 672 (nm _ (by simp)), h672] at d11
    rw [spv 634 (nm _ (by simp)), h634] at d12
    rw [spv 673 (nm _ (by simp)), h673] at d13
    rw [spv 674 (nm _ (by simp)), h674] at d14
    rw [spv 675 (nm _ (by simp)), h675] at d15
    rw [spv 676 (nm _ (by simp)), h676] at d16
    rw [spv 677 (nm _ (by simp)), h677] at d17
    have d502 : (TMctx.fin (tick sT)).core.ptrs 502 = m := by
      rw [d6 502 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), zp 502 (by decide) (by decide) (by decide) (by decide) (by decide), t502]
    have hcast : ((2 ^ l : ℕ) : ℤ) = 2 ^ l := by push_cast; rfl
    have hlay : TMLay (TMctx.fin (tick sT)) l (2 ^ l) m := by
      unfold TMLay; rw [d9, d10, d11, d13, d14, d15, d16, d17, hcast]; omega
    have hτ2 : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → (TMctx.fin (tick sT)).intMem ((TMctx.fin (tick sT)).core.ptrs 506 + w * l + i) =
        2 * τ w i ∧ τ w i < 2 ^ l := by
      rw [d1, zi, d12]; exact hτ
    refine Runs.seq_le (TM_run (TMctx.fin (tick sT)) l (2 ^ l) m τ hlay Nat.one_le_two_pow d7
      (by rw [d8, hcast]) d502 hτ2) (fun x3 hx3 => ?_) (c2 := 5) le_rfl
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hx3
    have hτ' : ∀ w < 2 ^ l, ∀ i < l, τ w i < 2 ^ l := fun w hw i hi => (hτ w hw i hi).2
    have hnc := mob_nc (TMctx.fin (tick sT)) sT t s l m W CF τ y hτ' d4 d11 d13 d14 zm tm zc
    rw [hnc.1, hnc.2] at e7
    refine Runs.ins_le (i := .core (.mul 616 615 545)) trivial ?_ (c := 4) (by omega)
    refine Runs.ins_le (i := .core (.add 602 602 616)) trivial ?_ (c := 3) (by omega)
    refine Runs.ins_le (i := .core (.mul 616 615 546)) trivial ?_ (c := 2) (by omega)
    refine Runs.ins_le (i := .core (.add 603 603 616)) trivial ?_ (c := 1) (by omega)
    refine Runs.ins (i := .core (.pinc 663)) trivial ?_
    have x602 : x3.core.regs 602 = t.core.regs 602 := by
      rw [e5 602 tmr_nmem.2.1, d5, zr 602 (by decide) (by decide)]
    have x603 : x3.core.regs 603 = t.core.regs 603 := by
      rw [e5 603 tmr_nmem.2.2.1, d5, zr 603 (by decide) (by decide)]
    have x615 : x3.core.regs 615 = sgnY l y := by
      rw [e5 615 tmr_nmem.2.2.2, d5, z615]; rfl
    refine MOBy_tail s x3 l m BT W CF τ y (by rw [e1, d1, zi]) (by rw [e2, d2]; exact zo)
      (by rw [e3, d3]; exact zd) (fun q hq => ?_) ?_ ?_ ?_ (fun q hq => ?_) (fun a ha1 ha2 => ?_)
      (by rw [x602, x603]; exact tsum) x615 e7
    · obtain ⟨b0, b500, b501, -, b503, b504, b505, b506, b507, b508, b509, b510, b511, -⟩ := mobp_of hq
      rw [e4 q b0, d6 q b500 b501 b503 b504 b505 b506 b507 b508 b509 b510 b511, spv q hq]
    · rw [e4 502 tmp_nmem.1, d502]
    · rw [e4 660 tmp_nmem.2.2.2.1, d6 660 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), z660]
    · rw [e4 663 tmp_nmem.2.2.2.2, d6 663 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide),
        zp 663 (by decide) (by decide) (by decide) (by decide) (by decide), t663]
    · obtain ⟨b0, -⟩ := mobr_of hq
      rw [e5 q b0, d5, srv q hq]
    · obtain ⟨g1, g2, g3⟩ := mob_side W a l m ha1 ha2
      have c1 : a < (TMctx.fin (tick sT)).core.ptrs 503 ∨
          (TMctx.fin (tick sT)).core.ptrs 504 + 2 * ((2 ^ l : ℕ) : ℤ) ≤ a := by rw [d9, d10, hcast]; exact g1
      have c2 : a < (TMctx.fin (tick sT)).core.ptrs 509 ∨ (TMctx.fin (tick sT)).core.ptrs 511 + 2 * (m : ℤ) ≤ a := by
        rw [d15, d17]; exact g2
      rw [e6 a c1 c2, d4, zm a g3, tm a ha1 ha2]
end LindbladStructLearn.Mach.B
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

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (s : MState) (l m : ℕ) (BT TG W CF : ℤ) (τ : ℕ → ℕ → ℕ)
    (h601 : s.core.ptrs 601 = l) (h650 : s.core.ptrs 650 = 2 ^ l)
    (h633 : s.core.ptrs 633 = BT) (h634 : s.core.ptrs 634 = TG) (h10 : s.core.ptrs 10 = 0)
    (h670 : s.core.ptrs 670 = W) (h671 : s.core.ptrs 671 = W + 2 * 2 ^ l) (h672 : s.core.ptrs 672 = W + 4 * 2 ^ l)
    (h673 : s.core.ptrs 673 = W + 8 * 2 ^ l) (h674 : s.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (h675 : s.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (h676 : s.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (h677 : s.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (h679 : s.core.ptrs 679 = CF) (hCF : W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ CF)
    (h601r : s.core.regs 601 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hτ : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (TG + w * l + i) = 2 * τ w i ∧ τ w i < 2 ^ l)
    (y : ℕ) (hy : y < 2 ^ l) (t : MState) (ht : MOBInv s l m BT W CF τ y t),
    Runs MOBy t (MOBInv s l m BT W CF τ (y + 1)) (l * 15 + 21 + TMcost l (2 ^ l) m) :=
  @LindbladStructLearn.Mach.B.MOBy_run
end LindbladStructLearn.Mach.B
