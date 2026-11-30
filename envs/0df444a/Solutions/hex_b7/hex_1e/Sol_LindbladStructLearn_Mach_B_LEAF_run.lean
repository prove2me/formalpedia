-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.LEAF_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:46:12.893707+00:00
-- url     : https://prove2.me/submissions/d535506e-b8a1-46f3-857e-ecb6e28d09cb

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_2b.hex_09.Thm_LindbladStructLearn_Mach_B_LEAF_tail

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
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SRCH_noLoop : SRCH.NoLoop := by simp [SRCH, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SRCH_steps (y : MState) : SRCH.steps y ≤ 7 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [SRCH, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SRCH_fin (y : MState) :
    let u := SRCH.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧
    (∀ q, q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 612 = y.core.ptrs 612 + 1 ∧ u.core.ptrs 613 = y.core.ptrs 613 + 1 ∧
    u.core.ptrs 611 = if y.intMem (y.core.ptrs 613) = y.core.ptrs 610 then 1 else y.core.ptrs 611 := by
  intro u
  have E : u = SRCH.fin y := rfl
  simp only [SRCH, sq, Stmt2.fin, ild, pin, ps, skp, pcp] at E
  by_cases h1 : y.intMem (y.core.ptrs 613) ≤ y.core.ptrs 610
  · by_cases h2 : y.core.ptrs 610 ≤ y.intMem (y.core.ptrs 613)
    · have he : y.intMem (y.core.ptrs 613) = y.core.ptrs 610 := le_antisymm h1 h2
      simp [Function.update_apply, h1, h2] at E
      rw [E]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all <;> omega
    · simp [Function.update_apply, h1, h2] at E
      rw [E]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all <;> omega
  · simp [Function.update_apply, h1] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma gb_eq (L : List ℤ) (i : ℕ) (hi : i < L.length) : L[i]! = L[i] := by
  simp [hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mem_take_succ' (L : List ℤ) (x : ℤ) (i : ℕ) (hi : i < L.length) :
    x ∈ L.take (i + 1) ↔ x ∈ L.take i ∨ L[i]! = x := by
  rw [List.take_succ_eq_append_getElem hi, gb_eq L i hi]
  simp only [List.mem_append, List.mem_singleton, eq_comm]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SRCHloop_run (t : MState) (L : List ℤ) (W x : ℤ)
    (h605 : t.core.ptrs 605 = L.length) (h612 : t.core.ptrs 612 = 0) (h613 : t.core.ptrs 613 = W)
    (h611 : t.core.ptrs 611 = 0) (h610 : t.core.ptrs 610 = x)
    (hL : ∀ i < L.length, t.intMem (W + i) = L[i]!) :
    Runs (.loop 605 612 SRCH) t (fun u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 611 = if x ∈ L then 1 else 0) (L.length * (7 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun i u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 612 = i ∧ u.core.ptrs 613 = W + i ∧ u.core.ptrs 611 = if x ∈ L.take i then 1 else 0
  have h0 : Inv 0 t := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, h612, by rw [h613]; simp,
    by rw [h611]; simp⟩
  refine (Runs.forLoop (x := 605) (y := 612) (b := SRCH) Inv L.length 7
    (fun i u hu => ⟨by rw [hu.2.2.2.2.2.1 605 (by decide) (by decide) (by decide) (by decide), h605],
      hu.2.2.2.2.2.2.1⟩)
    (fun i hi u hu => ?_) t h0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨ui, um, ur, uo, ud, up, u612, u613, u611⟩ := hu
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := SRCH_fin (tick u)
    refine Runs.of_fin SRCH_noLoop ?_ (SRCH_steps _)
    refine ⟨by rw [tick_intMem, c1, tick_intMem, ui], by rw [tick_mem, c2, tick_mem, um],
      by rw [tick_regs, c3, tick_regs, ur], by rw [tick_output, c4, tick_output, uo],
      by rw [tick_durations, c5, tick_durations, ud], fun q a b c d => ?_, ?_, ?_, ?_⟩
    · rw [tick_ptrs, c6 q a b c d, tick_ptrs, up q a b c d]
    · rw [tick_ptrs, c7, tick_ptrs, u612]; push_cast; ring
    · rw [tick_ptrs, c8, tick_ptrs, u613]; push_cast; ring
    · rw [tick_ptrs, c9]
      have e610 := up 610 (by decide) (by decide) (by decide) (by decide)
      simp only [tick_ptrs, tick_intMem, u613, ui, hL i hi, e610, h610, u611, mem_take_succ' L x i hi]
      by_cases ha : x ∈ L.take i <;> by_cases hb : L[i]! = x <;> simp [ha, hb]
  · obtain ⟨sT, ⟨ui, um, ur, uo, ud, up, -, -, u611⟩, rfl⟩ := hu
    refine ⟨ui, um, ur, uo, ud, fun q a b c d => by rw [tick_ptrs, up q a b c d], ?_⟩
    rw [tick_ptrs, u611, List.take_of_length_le le_rfl]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma app_get (L : List ℤ) (x : ℤ) (i : ℕ) (hi : i < L.length) : (L ++ [x])[i]! = L[i]! := by
  rw [gb_eq _ _ (by simp; omega), gb_eq _ _ hi, List.getElem_append_left]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma app_get_last (L : List ℤ) (x : ℤ) : (L ++ [x])[L.length]! = x := by
  rw [gb_eq _ _ (by simp)]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma insIf_len (L : List ℤ) (x : ℤ) : (insIf L x).length = if x ∈ L then L.length else L.length + 1 := by
  unfold insIf; split_ifs <;> simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma foldl_insIf_len (ys L : List ℤ) :
    L.length ≤ (ys.foldl insIf L).length ∧ (ys.foldl insIf L).length ≤ L.length + ys.length := by
  induction ys generalizing L with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (insIf L y)
    have h2 := insIf_len L y
    split_ifs at h2 <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ASrT_noLoop : ASrT.NoLoop := by simp [ASrT, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ASrT_steps (y : MState) : ASrT.steps y ≤ 6 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [ASrT, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ASrT_fin (y : MState) (h10 : y.core.ptrs 10 = 0) :
    let u := ASrT.fin y
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 605 → q ≠ 608 → q ≠ 609 → q ≠ 615 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 609 = y.core.ptrs 609 + 1 ∧ u.core.ptrs 608 = y.core.ptrs 608 + 1 ∧
    u.core.ptrs 605 = (if y.core.ptrs 611 ≤ 0 then y.core.ptrs 605 + 1 else y.core.ptrs 605) ∧
    u.intMem = (if y.core.ptrs 611 ≤ 0 then
      Function.update y.intMem (y.core.ptrs 603 + y.core.ptrs 605) (y.core.ptrs 610) else y.intMem) := by
  intro u
  have E : u = ASrT.fin y := rfl
  simp only [ASrT, sq, Stmt2.fin, pad, ist, pin, skp, pcp] at E
  by_cases h1 : y.core.ptrs 611 ≤ 0
  · rw [h10] at E; simp [h1] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Function.update_apply, if_pos h1] <;> split_ifs <;> simp_all <;> omega
  · rw [h10] at E; simp [h1] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Function.update_apply, if_neg h1] <;> split_ifs <;> simp_all <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ASr_run (t : MState) (L : List ℤ) (W : ℤ) (h603 : t.core.ptrs 603 = W)
    (h605 : t.core.ptrs 605 = L.length) (h10 : t.core.ptrs 10 = 0)
    (hL : ∀ i < L.length, t.intMem (W + i) = L[i]!) :
    Runs ASr t (fun u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧
      u.durations = t.durations ∧ (∀ q, q ∉ ASrP → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 605 = (insIf L (t.intMem (t.core.ptrs 609))).length ∧
      u.core.ptrs 609 = t.core.ptrs 609 + 1 ∧ u.core.ptrs 608 = t.core.ptrs 608 + 1 ∧
      (∀ a, (a < W + L.length ∨ W + (insIf L (t.intMem (t.core.ptrs 609))).length ≤ a) →
        u.intMem a = t.intMem a) ∧
      (∀ i < (insIf L (t.intMem (t.core.ptrs 609))).length,
        u.intMem (W + i) = (insIf L (t.intMem (t.core.ptrs 609)))[i]!))
      (L.length * 9 + 11) := by
  show Runs (.seq (ild 610 609) (.seq (ps 611 0) (.seq (ps 612 0) (.seq (pcp 613 603)
    (.seq (.loop 605 612 SRCH) ASrT))))) _ _ _
  refine Runs.ins_le (i := .integerLoad 610 609) trivial ?_ (c := 3 + (L.length * 9 + 1) + 6) (by omega)
  refine Runs.ins_le (i := .core (.pset 611 0)) trivial ?_ (c := 2 + (L.length * 9 + 1) + 6) (by omega)
  refine Runs.ins_le (i := .core (.pset 612 0)) trivial ?_ (c := 1 + (L.length * 9 + 1) + 6) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 613 603)) trivial ?_ (c := (L.length * 9 + 1) + 6) (by omega)
  set x := t.intMem (t.core.ptrs 609) with hx
  set t4 := ains (.core (.pcopy 613 603)) (ains (.core (.pset 612 0)) (ains (.core (.pset 611 0))
    (ains (.integerLoad 610 609) t))) with ht4
  have t4i : t4.intMem = t.intMem := by simp [ht4]
  have t4p : ∀ q, q ≠ 610 → q ≠ 611 → q ≠ 612 → q ≠ 613 → t4.core.ptrs q = t.core.ptrs q := by
    intro q a b c d; simp [ht4, Function.update_apply, a, b, c, d]
  have t4_610 : t4.core.ptrs 610 = x := by simp [ht4, hx]
  have hS := SRCHloop_run t4 L W x (by rw [t4p 605 (by decide) (by decide) (by decide) (by decide), h605])
    (by simp [ht4]) (by simp [ht4, h603]) (by simp [ht4]) t4_610 (by rw [t4i]; exact hL)
  refine Runs.seq_le (by rw [show (9 : ℕ) = 7 + 2 from rfl]; exact hS) (fun u hu => ?_) le_rfl
  obtain ⟨ui, um, ur, uo, ud, up, u611⟩ := hu
  have u10 : u.core.ptrs 10 = 0 := by
    rw [up 10 (by decide) (by decide) (by decide) (by decide), t4p 10 (by decide) (by decide) (by decide)
      (by decide), h10]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := ASrT_fin u u10
  refine Runs.of_fin ASrT_noLoop ?_ (ASrT_steps _)
  have e603 : u.core.ptrs 603 = W := by
    rw [up 603 (by decide) (by decide) (by decide) (by decide), t4p 603 (by decide) (by decide) (by decide)
      (by decide), h603]
  have e605 : u.core.ptrs 605 = L.length := by
    rw [up 605 (by decide) (by decide) (by decide) (by decide), t4p 605 (by decide) (by decide) (by decide)
      (by decide), h605]
  have e610 : u.core.ptrs 610 = x := by
    rw [up 610 (by decide) (by decide) (by decide) (by decide), t4_610]
  have e609 : u.core.ptrs 609 = t.core.ptrs 609 := by
    rw [up 609 (by decide) (by decide) (by decide) (by decide), t4p 609 (by decide) (by decide) (by decide)
      (by decide)]
  have e608 : u.core.ptrs 608 = t.core.ptrs 608 := by
    rw [up 608 (by decide) (by decide) (by decide) (by decide), t4p 608 (by decide) (by decide) (by decide)
      (by decide)]
  refine ⟨by rw [c1, um]; simp [ht4], by rw [c2, ur]; simp [ht4], by rw [c3, uo]; simp [ht4],
    by rw [c4, ud]; simp [ht4], fun q hq => ?_, ?_, by rw [c6, e609], by rw [c7, e608], ?_⟩
  · simp only [ASrP, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hq
    rw [c5 q a1 a2 a3 a9, up q a5 a6 a7 a8, t4p q a4 a5 a6 a7]
  · by_cases hm : x ∈ L
    · rw [c8, u611, if_pos hm, if_neg (by norm_num), e605, insIf_len, if_pos hm]
    · rw [c8, u611, if_neg hm, if_pos le_rfl, e605, insIf_len, if_neg hm]; push_cast; ring
  · by_cases hm : x ∈ L
    · have hI : insIf L x = L := by simp [insIf, hm]
      rw [c9, u611, if_pos hm, if_neg (by norm_num), ui, t4i, hI]
      exact ⟨fun a _ => rfl, hL⟩
    · have hI : insIf L x = L ++ [x] := by simp [insIf, hm]
      rw [c9, u611, if_neg hm, if_pos le_rfl, ui, t4i, hI, e603, e605, e610]
      refine ⟨fun a ha => ?_, fun i hi => ?_⟩
      · rw [Function.update_apply, if_neg]
        simp only [List.length_append, List.length_singleton] at ha
        push_cast at ha; omega
      · simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [Function.update_apply, if_neg (by omega), app_get L x i hi, hL i hi]
        · rw [Function.update_apply, if_pos rfl, app_get_last]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma fm_eq (l : List ℕ) : List.flatMap (fun a : ℕ => ([((a : ℕ) : ℤ)] : List ℤ)) l =
    List.map (fun a : ℕ => ((a : ℕ) : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_eq (im : ℤ → ℤ) (q : ℤ) :
    sitesL im q = (List.range (im q).toNat).map (fun r : ℕ => im (q + 1 + r)) := by
  unfold sitesL
  simp
  rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_len (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  rw [sitesL_eq]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_get (im : ℤ → ℤ) (q : ℤ) (r : ℕ) (hr : r < (im q).toNat) :
    (sitesL im q)[r]! = im (q + 1 + r) := by
  rw [gb_eq _ _ (by rw [sitesL_len]; exact hr)]
  simp only [sitesL_eq, List.getElem_map, List.getElem_range]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma take_foldl_succ (ys L0 : List ℤ) (r : ℕ) (hr : r < ys.length) :
    (ys.take (r + 1)).foldl insIf L0 = insIf ((ys.take r).foldl insIf L0) ys[r]! := by
  rw [List.take_succ_eq_append_getElem hr, List.foldl_append, gb_eq _ _ hr]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ASB_run (t : MState) (L0 : List ℤ) (W : ℤ) (Lmax : ℕ) (h603 : t.core.ptrs 603 = W)
    (h605 : t.core.ptrs 605 = L0.length) (h10 : t.core.ptrs 10 = 0)
    (hL0 : ∀ i < L0.length, t.intMem (W + i) = L0[i]!)
    (hq0 : 0 ≤ t.intMem (t.core.ptrs 606)) (hqW : t.core.ptrs 606 < W)
    (hrd : ∀ r : ℕ, r < (t.intMem (t.core.ptrs 606)).toNat → t.core.ptrs 606 + 1 + r < W)
    (hlen : L0.length + (t.intMem (t.core.ptrs 606)).toNat ≤ Lmax) :
    Runs ASB t (fun u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧
      u.durations = t.durations ∧ (∀ q, q ∉ ASBp → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 605 = ((sitesL t.intMem (t.core.ptrs 606)).foldl insIf L0).length ∧
      (∀ a, (a < W ∨ W + ((sitesL t.intMem (t.core.ptrs 606)).foldl insIf L0).length ≤ a) →
        u.intMem a = t.intMem a) ∧
      (∀ i < ((sitesL t.intMem (t.core.ptrs 606)).foldl insIf L0).length,
        u.intMem (W + i) = ((sitesL t.intMem (t.core.ptrs 606)).foldl insIf L0)[i]!))
      (4 + ((t.intMem (t.core.ptrs 606)).toNat * (Lmax * 9 + 11 + 2) + 1)) := by
  set q := t.core.ptrs 606 with hqd
  set N := (t.intMem q).toNat with hN
  set ys := sitesL t.intMem q with hys
  have hysl : ys.length = N := sitesL_len _ _
  show Runs (.seq (ild 607 606) (.seq (ps 608 0) (.seq (pcp 609 606) (.seq (pin 609)
    (.loop 607 608 ASr))))) _ _ _
  refine Runs.ins_le (i := .integerLoad 607 606) trivial ?_ (c := 3 + (N * (Lmax * 9 + 11 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 608 0)) trivial ?_ (c := 2 + (N * (Lmax * 9 + 11 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 609 606)) trivial ?_ (c := 1 + (N * (Lmax * 9 + 11 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pinc 609)) trivial ?_ (c := (N * (Lmax * 9 + 11 + 2) + 1)) (by omega)
  let Inv : ℕ → MState → Prop := fun r u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
    u.output = t.output ∧ u.durations = t.durations ∧ (∀ q', q' ∉ ASBp → u.core.ptrs q' = t.core.ptrs q') ∧
    u.core.ptrs 607 = t.intMem q ∧ u.core.ptrs 608 = r ∧ u.core.ptrs 609 = q + 1 + r ∧
    u.core.ptrs 605 = ((ys.take r).foldl insIf L0).length ∧
    (∀ a, (a < W ∨ W + ((ys.take r).foldl insIf L0).length ≤ a) → u.intMem a = t.intMem a) ∧
    (∀ i < ((ys.take r).foldl insIf L0).length, u.intMem (W + i) = ((ys.take r).foldl insIf L0)[i]!)
  have hN' : t.intMem q = (N : ℤ) := by rw [hN, Int.toNat_of_nonneg hq0]
  have h0 : Inv 0 (ains (.core (.pinc 609)) (ains (.core (.pcopy 609 606)) (ains (.core (.pset 608 0))
      (ains (.integerLoad 607 606) t)))) := by
    refine ⟨by simp, by simp, by simp, by simp, fun q' hq' => ?_, by simp [hqd], by simp, by simp [hqd],
      ?_, fun a _ => by simp, ?_⟩
    · have : q' ≠ 607 ∧ q' ≠ 608 ∧ q' ≠ 609 := by
        simp only [ASBp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'; omega
      simp [Function.update_apply, this.1, this.2.1, this.2.2]
    · simp [h605]
    · simpa using hL0
  refine (Runs.forLoop (x := 607) (y := 608) (b := ASr) Inv N (Lmax * 9 + 11)
    (fun r u hu => ⟨by rw [hu.2.2.2.2.2.1, hN'], hu.2.2.2.2.2.2.1⟩)
    (fun r hr u hu => ?_) _ h0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨um, ur, uo, ud, up, u607, u608, u609, u605, ui, uL⟩ := hu
    have hlr := (foldl_insIf_len (ys.take r) L0).2
    have htk : (ys.take r).length = r := by rw [List.length_take]; omega
    have hc := ASr_run (tick u) ((ys.take r).foldl insIf L0) W
      (by rw [tick_ptrs, up 603 (by decide), h603]) (by rw [tick_ptrs, u605]) (by rw [tick_ptrs,
        up 10 (by decide), h10]) (by rw [tick_intMem]; exact uL)
    have hx : (tick u).intMem ((tick u).core.ptrs 609) = ys[r]! := by
      rw [tick_intMem, tick_ptrs, u609, ui _ (Or.inl (hrd r hr)), hys, sitesL_get _ _ r hr]
    rw [hx, ← take_foldl_succ ys L0 r (by omega)] at hc
    refine hc.mono (fun v hv => ?_) (by nlinarith)
    obtain ⟨vm, vr, vo, vd, vp, v605, v609, v608, vi, vL⟩ := hv
    have hmono := (foldl_insIf_len [ys[r]!] ((ys.take r).foldl insIf L0)).1
    simp only [List.foldl_cons, List.foldl_nil] at hmono
    rw [← take_foldl_succ ys L0 r (by omega)] at hmono
    · refine ⟨by rw [tick_mem, vm, tick_mem, um], by rw [tick_regs, vr, tick_regs, ur],
        by rw [tick_output, vo, tick_output, uo], by rw [tick_durations, vd, tick_durations, ud],
        fun q' hq' => ?_, ?_, ?_, ?_, by rw [tick_ptrs, v605], fun a ha => ?_, fun i hi => ?_⟩
      · have : q' ∉ ASrP := by
          intro h; apply hq'; simp only [ASrP, ASBp, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
        rw [tick_ptrs, vp q' this, tick_ptrs, up q' hq']
      · have : (607 : ℕ) ∉ ASrP := by decide
        rw [tick_ptrs, vp 607 this, tick_ptrs, u607]
      · rw [tick_ptrs, v608, tick_ptrs, u608]; push_cast; ring
      · rw [tick_ptrs, v609, tick_ptrs, u609]; push_cast; ring
      · rw [tick_intMem, vi a (by
          rcases ha with ha | ha
          · left; omega
          · right; exact ha), tick_intMem, ui a (by
          rcases ha with ha | ha
          · left; exact ha
          · right; omega)]
      · rw [tick_intMem, vL i hi]
  · obtain ⟨sT, ⟨um, ur, uo, ud, up, -, -, -, u605, ui, uL⟩, rfl⟩ := hu
    have htk : ys.take N = ys := List.take_of_length_le (by omega)
    rw [htk] at u605 ui uL
    exact ⟨um, ur, uo, ud, fun q' hq' => by rw [tick_ptrs, up q' hq'], by rw [tick_ptrs, u605], ui, uL⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_congr (im im' : ℤ → ℤ) (q W : ℤ) (h : ∀ a, a < W → im a = im' a) (hq : q < W)
    (hr : ∀ r : ℕ, r < (im q).toNat → q + 1 + r < W) : sitesL im q = sitesL im' q := by
  rw [sitesL_eq, sitesL_eq, ← h q hq]
  refine List.map_congr_left fun r hr' => ?_
  exact h _ (hr r (List.mem_range.1 hr'))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma take_foldl_succ' {α : Type} (f : List ℤ → α → List ℤ) (ys : List α) [Inhabited α] (L0 : List ℤ) (r : ℕ)
    (hr : r < ys.length) : (ys.take (r + 1)).foldl f L0 = f ((ys.take r).foldl f L0) ys[r]! := by
  rw [List.take_succ_eq_append_getElem hr, List.foldl_append]
  simp [hr]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qsL_eq (im : ℤ → ℤ) (LC : ℤ) (l : ℕ) :
    qsL im LC l = (List.range l).map (fun a : ℕ => im (LC + a)) := by
  unfold qsL
  simp
  rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qsL_len (im : ℤ → ℤ) (LC : ℤ) (l : ℕ) : (qsL im LC l).length = l := by
  rw [qsL_eq]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qsL_get (im : ℤ → ℤ) (LC : ℤ) (l a : ℕ) (ha : a < l) : (qsL im LC l)[a]! = im (LC + a) := by
  rw [gb_eq _ _ (by rw [qsL_len]; exact ha)]
  simp only [qsL_eq, List.getElem_map, List.getElem_range]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma pinc2_ptrs (w : MState) (q : ℕ) :
    (tick (ains (.core (.pinc 620)) (ains (.core (.pinc 621)) w))).core.ptrs q =
      if q = 620 then w.core.ptrs 620 + 1 else if q = 621 then w.core.ptrs 621 + 1 else w.core.ptrs q := by
  simp only [ains_pinc, tick_eq, Function.update_apply]
  split_ifs <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem UNI_run (s : MState) (k l : ℕ) (LC rA W : ℤ)
    (h600 : s.core.ptrs 600 = LC) (h601 : s.core.ptrs 601 = l) (h602 : s.core.ptrs 602 = rA)
    (h603 : s.core.ptrs 603 = W) (h10 : s.core.ptrs 10 = 0)
    (hLC : 0 ≤ LC ∧ LC + l ≤ W) (hrA : RecBelow s.intMem k rA W)
    (hqs : ∀ q ∈ qsL s.intMem LC l, RecBelow s.intMem k q W) :
    Runs UNI s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q, q ∉ UNIp → u.core.ptrs q = s.core.ptrs q) ∧
      u.core.ptrs 605 = (uniL s.intMem rA LC l).length ∧
      (∀ a, (a < W ∨ W + (uniL s.intMem rA LC l).length ≤ a) → u.intMem a = s.intMem a) ∧
      (∀ i < (uniL s.intMem rA LC l).length, u.intMem (W + i) = (uniL s.intMem rA LC l)[i]!) ∧
      (uniL s.intMem rA LC l).length ≤ k * (l + 1))
      ((l + 1) * (k * (k * (l + 1) * 9 + 14) + 10) + 10) := by
  obtain ⟨hLC0, hLCW⟩ := hLC
  set im := s.intMem with him
  set qs := qsL im LC l with hqsd
  let F : List ℤ → ℤ → List ℤ := fun L q => (sitesL im q).foldl insIf L
  have hqsl : qs.length = l := qsL_len _ _ _
  have huni : uniL im rA LC l = qs.foldl F (F [] rA) := rfl
  rw [huni]
  have hFlen : ∀ L q, RecBelow im k q W → (F L q).length ≤ L.length + k ∧ L.length ≤ (F L q).length := by
    intro L q hq
    have h := foldl_insIf_len (sitesL im q) L
    rw [sitesL_len] at h
    have : (im q).toNat ≤ k := by have := hq.2.1; omega
    exact ⟨by simp only [F]; omega, h.1⟩
  set Lmax := k * (l + 1) with hLmax
  set A := 4 + (k * (Lmax * 9 + 11 + 2) + 1) with hA
  show Runs (.seq (ps 605 0) (.seq (pcp 606 602) (.seq ASB (.seq (ps 620 0) (.seq (pcp 621 600)
    (.loop 601 620 UNIb)))))) _ _ _
  refine Runs.ins_le (i := .core (.pset 605 0)) trivial ?_ (c := 1 + (A + (2 + (l * (A + 3 + 2) + 1)))) (by
    have : A + 5 ≤ k * (k * (l + 1) * 9 + 14) + 10 := by
      rw [hA, hLmax]; nlinarith
    nlinarith)
  refine Runs.ins_le (i := .core (.pcopy 606 602)) trivial ?_ (c := A + (2 + (l * (A + 3 + 2) + 1))) (by omega)
  set s2 := ains (.core (.pcopy 606 602)) (ains (.core (.pset 605 0)) s) with hs2
  have s2i : s2.intMem = im := by simp [hs2, him]
  have s2p : ∀ q, q ≠ 605 → q ≠ 606 → s2.core.ptrs q = s.core.ptrs q := by
    intro q a b; simp [hs2, Function.update_apply, a, b]
  have s2_606 : s2.core.ptrs 606 = rA := by simp [hs2, h602]
  obtain ⟨hr0, hrk, hr0', hrW⟩ := hrA
  have hrd0 : ∀ r : ℕ, r < (s2.intMem (s2.core.ptrs 606)).toNat → s2.core.ptrs 606 + 1 + r < W := by
    intro r hr; rw [s2i, s2_606] at *; omega
  have hA1 := ASB_run s2 [] W Lmax (by rw [s2p 603 (by decide) (by decide), h603]) (by simp [hs2])
    (by rw [s2p 10 (by decide) (by decide), h10]) (by simp) (by rw [s2i, s2_606]; exact hr0)
    (by rw [s2_606]; omega) hrd0 (by rw [s2i, s2_606]; simp; nlinarith)
  rw [s2i, s2_606] at hA1
  refine Runs.seq_le (hA1.mono (fun u h => h) (c' := A) (by
    have : (im rA).toNat ≤ k := by omega
    rw [hA]; nlinarith)) (fun u1 h1 => ?_) le_rfl
  obtain ⟨am, ar, ao, ad, ap, a605, ai, aL⟩ := h1
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := 1 + (l * (A + 3 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 621 600)) trivial ?_ (c := (l * (A + 3 + 2) + 1)) (by omega)
  let Inv : ℕ → MState → Prop := fun a u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧
    u.output = s.output ∧ u.durations = s.durations ∧ (∀ q, q ∉ UNIp → u.core.ptrs q = s.core.ptrs q) ∧
    u.core.ptrs 620 = a ∧ u.core.ptrs 621 = LC + a ∧
    u.core.ptrs 605 = ((qs.take a).foldl F (F [] rA)).length ∧
    ((qs.take a).foldl F (F [] rA)).length ≤ k * (a + 1) ∧
    (∀ b, (b < W ∨ W + ((qs.take a).foldl F (F [] rA)).length ≤ b) → u.intMem b = im b) ∧
    (∀ i < ((qs.take a).foldl F (F [] rA)).length,
      u.intMem (W + i) = ((qs.take a).foldl F (F [] rA))[i]!)
  have hq2 : ∀ q, q ∉ UNIp → s2.core.ptrs q = s.core.ptrs q := fun q hq =>
    s2p q (by rintro rfl; exact hq (by decide)) (by rintro rfl; exact hq (by decide))
  have h0 : Inv 0 (ains (.core (.pcopy 621 600)) (ains (.core (.pset 620 0)) u1)) := by
    refine ⟨by simp [am, hs2], by simp [ar, hs2], by simp [ao, hs2], by simp [ad, hs2], fun q hq => ?_,
      by simp, by simp [Function.update_apply, ap 600 (by decide), s2p 600 (by decide) (by decide), h600],
      by simp [Function.update_apply]; exact a605, ?_, fun b hb => ai b hb, fun i hi => aL i hi⟩
    · have h1 : q ≠ 620 := by rintro rfl; exact hq (by decide)
      have h2 : q ≠ 621 := by rintro rfl; exact hq (by decide)
      have h3 : q ∉ ASBp := by
        intro h; apply hq; simp only [ASBp, UNIp, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
      simp [Function.update_apply, h1, h2, ap q h3, hq2 q hq]
    · simp only [List.take_zero, List.foldl_nil]
      have := (hFlen [] rA ⟨hr0, hrk, hr0', hrW⟩).1; simpa using this
  refine (Runs.forLoop (x := 601) (y := 620) (b := UNIb) Inv l (A + 3)
    (fun a u hu => ⟨by rw [hu.2.2.2.2.1 601 (by decide), h601], hu.2.2.2.2.2.1⟩)
    (fun a ha u hu => ?_) _ h0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨um, ur, uo, ud, up, u620, u621, u605, ulen, ui, uL⟩ := hu
    set La := (qs.take a).foldl F (F [] rA) with hLa
    have hqa : qs[a]! = im (LC + a) := qsL_get _ _ _ _ ha
    have hqa_mem : qs[a]! ∈ qs := by rw [gb_eq _ _ (by omega)]; exact List.getElem_mem _
    obtain ⟨hq0, hqk, hq0', hqW⟩ := hqs _ hqa_mem
    show Runs (.seq (ild 606 621) (.seq ASB (.seq (pin 621) (pin 620)))) _ _ _
    refine Runs.ins_le (i := .integerLoad 606 621) trivial ?_ (c := A + 2) (by omega)
    set v := ains (.integerLoad 606 621) (tick u) with hv
    have vi : v.intMem = u.intMem := by simp [hv]
    have v606 : v.core.ptrs 606 = qs[a]! := by
      simp only [hv, ains_iload, tick_eq, Function.update_self]
      rw [u621, ui _ (Or.inl (by omega)), hqa]
    have vp : ∀ q, q ≠ 606 → v.core.ptrs q = u.core.ptrs q := by
      intro q h; simp [hv, Function.update_apply, h]
    have hagree : ∀ b, b < W → v.intMem b = im b := fun b hb => by rw [vi, ui b (Or.inl hb)]
    have hrdv : ∀ r : ℕ, r < (v.intMem (v.core.ptrs 606)).toNat → v.core.ptrs 606 + 1 + r < W := by
      intro r hr; rw [v606, hagree _ (by omega)] at hr; rw [v606]; omega
    have hsz : v.intMem (v.core.ptrs 606) = im qs[a]! := by rw [v606, hagree _ (by omega)]
    have hB := ASB_run v La W Lmax
      (by rw [vp 603 (by decide), up 603 (by decide), h603])
      (by rw [vp 605 (by decide), u605]) (by rw [vp 10 (by decide), up 10 (by decide), h10])
      (by rw [vi]; exact uL) (by rw [hsz]; exact hq0) (by rw [v606]; omega) hrdv
      (by rw [hsz]; have : (im qs[a]!).toNat ≤ k := by omega
          have : k * (a + 1) + k ≤ Lmax := by rw [hLmax]; nlinarith
          omega)
    have hsit : sitesL v.intMem (v.core.ptrs 606) = sitesL im qs[a]! := by
      rw [v606]; exact sitesL_congr _ _ _ W hagree (by omega) (by intro r hr; rw [hagree _ (by omega)] at hr; omega)
    rw [hsit] at hB
    have hnext : (qs.take (a + 1)).foldl F (F [] rA) = (sitesL im qs[a]!).foldl insIf La :=
      take_foldl_succ' F qs (F [] rA) a (by omega)
    refine Runs.seq_le (hB.mono (fun w h => h) (c' := A) (by
      rw [hsz, hA]; have : (im qs[a]!).toNat ≤ k := by omega
      have := Nat.mul_le_mul_right (Lmax * 9 + 11 + 2) this
      omega)) (fun w hw => ?_) (c2 := 2) le_rfl
    obtain ⟨wm, wr, wo, wd, wp, w605, wi, wL⟩ := hw
    refine Runs.ins_le (i := .core (.pinc 621)) trivial ?_ (c := 1) le_rfl
    refine Runs.ins (i := .core (.pinc 620)) trivial ?_
    have hlen2 := hFlen La qs[a]! ⟨hq0, hqk, hq0', hqW⟩
    have vm : v.core.mem = u.core.mem := by simp [hv]
    have vr : v.core.regs = u.core.regs := by simp [hv]
    have vo : v.output = u.output := by simp [hv]
    have vd : v.durations = u.durations := by simp [hv]
    rw [← hnext] at w605 wi wL
    have hX := pinc2_ptrs w
    refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, fun b hb => ?_, fun i hi => ?_⟩
    · show w.core.mem = _; rw [wm, vm, um]
    · show w.core.regs = _; rw [wr, vr, ur]
    · show w.output = _; rw [wo, vo, uo]
    · show w.durations = _; rw [wd, vd, ud]
    · have h1 : q ≠ 620 := by rintro rfl; exact hq (by decide)
      have h2 : q ≠ 621 := by rintro rfl; exact hq (by decide)
      have h3 : q ∉ ASBp := by
        intro h; apply hq; simp only [ASBp, UNIp, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
      have h4 : q ≠ 606 := by rintro rfl; exact hq (by decide)
      rw [hX, if_neg h1, if_neg h2, wp q h3, vp q h4, up q hq]
    · rw [hX, if_pos rfl, wp 620 (by decide), vp 620 (by decide), u620]
      push_cast; ring
    · rw [hX, if_neg (by decide), if_pos rfl, wp 621 (by decide), vp 621 (by decide), u621]
      push_cast; ring
    · rw [hX, if_neg (by decide), if_neg (by decide), w605]
    · rw [hnext]
      have h5 := hlen2.1
      simp only [F] at h5
      have h6 : k * (a + 1 + 1) = k * (a + 1) + k := by ring
      omega
    · show w.intMem b = _
      have hl := hlen2.2
      simp only [F] at hl
      rw [← hnext] at hl
      rw [wi b (by rcases hb with hb | hb; exact Or.inl hb; right; exact hb), vi,
        ui b (by rcases hb with hb | hb; exact Or.inl hb; right; omega)]
    · show w.intMem (W + i) = _
      exact wL i hi
  · obtain ⟨sT, ⟨um, ur, uo, ud, up, -, -, u605, ulen, ui, uL⟩, rfl⟩ := hu
    have htk : qs.take l = qs := List.take_of_length_le (by omega)
    rw [htk] at u605 ulen ui uL
    exact ⟨um, ur, uo, ud, fun q hq => by rw [tick_ptrs, up q hq], by rw [tick_ptrs, u605], ui, uL, ulen⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FIND_noLoop : FIND.NoLoop := by simp [FIND, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FIND_steps (y : MState) : FIND.steps y ≤ 8 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [FIND, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FIND_fin (y : MState) :
    let u := FIND.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧
    (∀ q, q ≠ 644 → q ≠ 646 → q ≠ 647 → q ≠ 648 → q ≠ 649 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 646 = y.core.ptrs 646 + 1 ∧ u.core.ptrs 647 = y.core.ptrs 647 + 1 ∧
    u.core.ptrs 644 = (if y.intMem (y.core.ptrs 647) = y.core.ptrs 643 then
      y.intMem (y.core.ptrs 647 + y.core.ptrs 46) else y.core.ptrs 644) := by
  intro u
  have E : u = FIND.fin y := rfl
  simp only [FIND, sq, Stmt2.fin, pin, pad, ild, skp, pcp] at E
  by_cases h1 : y.intMem (y.core.ptrs 647) ≤ y.core.ptrs 643 <;>
  by_cases h2 : y.core.ptrs 643 ≤ y.intMem (y.core.ptrs 647) <;>
  simp [h1, h2, Function.update_eq_self] at E <;> rw [E] <;>
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_, ?_⟩ <;>
  simp [Function.update_apply, *]
  all_goals first | omega | (rintro rfl; rfl)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma letAt_eq (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) :
    letAt im k q s = (List.range (im q).toNat).foldl (fstep im k q s) 0 := by
  unfold letAt
  rw [show (List.range (im q).toNat >>= fun a => (pure (a : ℤ) : List ℤ)) =
    (List.range (im q).toNat).map (fun a : ℕ => (a : ℤ)) from by
      simp only [List.bind_eq_flatMap]
      induction (List.range (im q).toNat) with
      | nil => rfl
      | cons a t ih => simp only [List.flatMap_cons, List.map_cons, ← ih]; rfl]
  rw [List.foldl_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CELL_run (y : MState) (k : ℕ) (h46 : y.core.ptrs 46 = k) (hq0 : 0 ≤ y.intMem (y.core.ptrs 606))
    (hqk : y.intMem (y.core.ptrs 606) ≤ k) :
    Runs CELL y (fun u => u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
      u.durations = y.durations ∧ (∀ q, q ∉ CELLp → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 640 = y.core.ptrs 640 + 1 ∧ u.core.ptrs 641 = y.core.ptrs 641 + 1 ∧
      u.core.ptrs 642 = y.core.ptrs 642 + 1 ∧
      u.intMem = Function.update y.intMem (y.core.ptrs 642)
        (letAt y.intMem k (y.core.ptrs 606) (y.intMem (y.core.ptrs 641)))) (k * 10 + 11) := by
  set q := y.core.ptrs 606 with hq
  set N := (y.intMem q).toNat with hN
  have hNq : (N : ℤ) = y.intMem q := by rw [hN]; exact Int.toNat_of_nonneg hq0
  have hNk : N ≤ k := by omega
  let sv := y.intMem (y.core.ptrs 641)
  unfold CELL; simp only [sq]
  refine Runs.ins_le (i := .integerLoad 643 641) trivial ?_ (c := 5 + (N * (8 + 2) + 1) + 4) (by nlinarith)
  refine Runs.ins_le (i := .core (.pset 644 0)) trivial ?_ (c := 4 + (N * (8 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .integerLoad 645 606) trivial ?_ (c := 3 + (N * (8 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .core (.pset 646 0)) trivial ?_ (c := 2 + (N * (8 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 647 606)) trivial ?_ (c := 1 + (N * (8 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .core (.pinc 647)) trivial ?_ (c := (N * (8 + 2) + 1) + 4) (by omega)
  let Inv : ℕ → MState → Prop := fun r t => t.intMem = y.intMem ∧ t.core.mem = y.core.mem ∧
    t.core.regs = y.core.regs ∧ t.output = y.output ∧ t.durations = y.durations ∧
    (∀ q', q' ∉ CELLp → t.core.ptrs q' = y.core.ptrs q') ∧
    t.core.ptrs 640 = y.core.ptrs 640 ∧ t.core.ptrs 641 = y.core.ptrs 641 ∧ t.core.ptrs 642 = y.core.ptrs 642 ∧
    t.core.ptrs 643 = sv ∧ t.core.ptrs 645 = N ∧ t.core.ptrs 646 = r ∧ t.core.ptrs 647 = q + 1 + r ∧
    t.core.ptrs 644 = (List.range r).foldl (fstep y.intMem k q sv) 0
  have h0 : Inv 0 (ains (.core (.pinc 647)) (ains (.core (.pcopy 647 606)) (ains (.core (.pset 646 0))
      (ains (.integerLoad 645 606) (ains (.core (.pset 644 0)) (ains (.integerLoad 643 641) y)))))) := by
    refine ⟨by simp, by simp, by simp, by simp, by simp, fun q' hq' => ?_, by simp [Function.update_apply],
      by simp [Function.update_apply], by simp [Function.update_apply], by simp [Function.update_apply, sv],
      by simp [Function.update_apply, hNq, q], by simp [Function.update_apply],
      by simp [Function.update_apply, q], by simp [Function.update_apply]⟩
    simp only [CELLp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hq'
    simp [Function.update_apply, a3, a4, a5, a6, a7]
  refine Runs.seq_le (Runs.forLoop (x := 645) (y := 646) (b := FIND) Inv N 8
    (fun r t ht => ⟨ht.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun r hr t ht => ?_) _ h0) (fun u hu => ?_) le_rfl
  · obtain ⟨ti, tm, tr, tO, td, tp, t640, t641, t642, t643, t645, t646, t647, t644⟩ := ht
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := FIND_fin (tick t)
    refine Runs.of_fin FIND_noLoop ?_ (FIND_steps _)
    have n640 : ∀ x : ℕ, x = 640 ∨ x = 641 ∨ x = 642 ∨ x = 643 ∨ x = 645 →
        (FIND.fin (tick t)).core.ptrs x = t.core.ptrs x := by
      intro x hx; rw [c6 x (by omega) (by omega) (by omega) (by omega) (by omega), tick_ptrs]
    refine ⟨by rw [tick_intMem, c1, tick_intMem, ti], by rw [tick_mem, c2, tick_mem, tm],
      by rw [tick_regs, c3, tick_regs, tr], by rw [tick_output, c4, tick_output, tO],
      by rw [tick_durations, c5, tick_durations, td], fun q' hq' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [CELLp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hq'
      rw [tick_ptrs, c6 q' a4 a6 a7 a8 a9, tick_ptrs, tp q' (by simp [CELLp, *])]
    · rw [tick_ptrs, n640 640 (by omega), t640]
    · rw [tick_ptrs, n640 641 (by omega), t641]
    · rw [tick_ptrs, n640 642 (by omega), t642]
    · rw [tick_ptrs, n640 643 (by omega), t643]
    · rw [tick_ptrs, n640 645 (by omega), t645]
    · rw [tick_ptrs, c7, tick_ptrs, t646]; push_cast; ring
    · rw [tick_ptrs, c8, tick_ptrs, t647]; push_cast; ring
    · rw [tick_ptrs, c9]
      simp only [tick_ptrs, tick_intMem, t647, t643, t644, ti, tp 46 (by decide), h46]
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, fstep]
      congr 2 <;> ring
  · obtain ⟨tT, ⟨ti, tm, tr, tO, td, tp, t640, t641, t642, t643, t645, t646, t647, t644⟩, rfl⟩ := hu
    refine Runs.ins_le (i := .integerStore 642 644) trivial ?_ (c := 3) (by omega)
    refine Runs.ins_le (i := .core (.pinc 641)) trivial ?_ (c := 2) (by omega)
    refine Runs.ins_le (i := .core (.pinc 642)) trivial ?_ (c := 1) (by omega)
    refine Runs.ins (i := .core (.pinc 640)) trivial ?_
    simp only [ains_istore, ains_pinc, tick_eq]
    refine ⟨tm, tr, tO, td, fun q' hq' => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [CELLp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hq'
      simp [Function.update_apply, a0, a1, a2, tp q' (by simp [CELLp, *])]
    · simp [Function.update_apply, t640]
    · simp [Function.update_apply, t641]
    · simp [Function.update_apply, t642]
    · rw [ti, t642, t644, letAt_eq]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma letAt_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (s : ℤ) (h : ∀ a < W, im a = im' a)
    (hq : RecBelow im k q W) : letAt im k q s = letAt im' k q s := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [letAt_eq, letAt_eq, ← h q (by omega)]
  refine List.foldl_ext _ _ _ fun acc r hr => ?_
  have hr' : (r : ℤ) < im q := by
    have := List.mem_range.1 hr; omega
  simp only [fstep]
  rw [h (q + 1 + r) (by omega), h (q + 1 + k + r) (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RecBelow_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : RecBelow im k q W) : RecBelow im' k q W := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have e := h q (by omega)
  exact ⟨by omega, by omega, h3, h4⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ROW_run (y : MState) (k nU : ℕ) (W B : ℤ) (h603 : y.core.ptrs 603 = W) (h605 : y.core.ptrs 605 = nU)
    (h632 : y.core.ptrs 632 = B) (h46 : y.core.ptrs 46 = k) (hrec : RecBelow y.intMem k (y.core.ptrs 606) W)
    (hWB : W + nU ≤ B) :
    Runs ROW y (fun u => u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
      u.durations = y.durations ∧ (∀ q, q ∉ CELLp → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ a, (a < B ∨ B + nU ≤ a) → u.intMem a = y.intMem a) ∧
      ∀ i < nU, u.intMem (B + i) = letAt y.intMem k (y.core.ptrs 606) (y.intMem (W + i)))
      (nU * (k * 10 + 13) + 4) := by
  have hWB' : W < B ∨ nU = 0 := by omega
  obtain ⟨r1, r2, r3, r4⟩ := hrec
  let q := y.core.ptrs 606
  unfold ROW; simp only [sq]
  refine Runs.ins_le (i := .core (.pset 640 0)) trivial ?_ (c := 2 + (nU * (k * 10 + 11 + 2) + 1)) (le_of_eq (by ring))
  refine Runs.ins_le (i := .core (.pcopy 641 603)) trivial ?_ (c := 1 + (nU * (k * 10 + 11 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 642 632)) trivial ?_ (c := (nU * (k * 10 + 11 + 2) + 1)) (by omega)
  let Inv : ℕ → MState → Prop := fun u t => t.core.mem = y.core.mem ∧ t.core.regs = y.core.regs ∧
    t.output = y.output ∧ t.durations = y.durations ∧ (∀ q', q' ∉ CELLp → t.core.ptrs q' = y.core.ptrs q') ∧
    t.core.ptrs 640 = u ∧ t.core.ptrs 641 = W + u ∧ t.core.ptrs 642 = B + u ∧
    (∀ a, (a < B ∨ B + u ≤ a) → t.intMem a = y.intMem a) ∧
    (∀ i < u, t.intMem (B + i) = letAt y.intMem k q (y.intMem (W + i)))
  have h0 : Inv 0 (ains (.core (.pcopy 642 632)) (ains (.core (.pcopy 641 603)) (ains (.core (.pset 640 0)) y))) := by
    refine ⟨by simp, by simp, by simp, by simp, fun q' hq' => ?_, by simp [Function.update_apply],
      by simp [Function.update_apply, h603], by simp [Function.update_apply, h632], fun a _ => by simp,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [CELLp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
    obtain ⟨a0, a1, a2, -⟩ := hq'
    simp [Function.update_apply, a0, a1, a2]
  refine Runs.mono (Runs.forLoop (x := 605) (y := 640) (b := CELL) Inv nU (k * 10 + 11)
    (fun u t ht => ⟨by rw [ht.2.2.2.2.1 605 (by decide), h605], ht.2.2.2.2.2.1⟩)
    (fun u hu t ht => ?_) _ h0) (fun v hv => ?_) le_rfl
  · obtain ⟨tm, tr, tO, td, tp, t640, t641, t642, tout, tin⟩ := ht
    have hu' : (u : ℤ) < nU := by exact_mod_cast hu
    have tq : t.core.ptrs 606 = q := tp 606 (by decide)
    have agree : ∀ a < W, t.intMem a = y.intMem a := fun a ha => tout a (Or.inl (by omega))
    have hqt : 0 ≤ t.intMem q ∧ t.intMem q ≤ k := by rw [agree q (by omega)]; exact ⟨r1, r2⟩
    refine (CELL_run (tick t) k (by rw [tick_ptrs, tp 46 (by decide), h46])
      (by rw [tick_intMem, tick_ptrs, tq]; exact hqt.1) (by rw [tick_intMem, tick_ptrs, tq]; exact hqt.2)).mono
      (fun v hv => ?_) le_rfl
    obtain ⟨vm, vr, vo, vd, vp, v640, v641, v642, vi⟩ := hv
    simp only [tick_intMem, tick_ptrs, t642, t641, tq] at vi
    have eL : letAt t.intMem k q (t.intMem (W + u)) = letAt y.intMem k q (y.intMem (W + u)) := by
      rw [tout (W + u) (Or.inl (by omega))]
      exact letAt_congr _ agree (RecBelow_congr (fun a ha => (agree a ha).symm) ⟨r1, r2, r3, r4⟩)
    rw [eL] at vi
    refine ⟨by rw [tick_mem, vm, tick_mem, tm], by rw [tick_regs, vr, tick_regs, tr],
      by rw [tick_output, vo, tick_output, tO], by rw [tick_durations, vd, tick_durations, td],
      fun q' hq' => by rw [tick_ptrs, vp q' hq', tick_ptrs, tp q' hq'],
      by rw [tick_ptrs, v640, tick_ptrs, t640]; push_cast; ring,
      by rw [tick_ptrs, v641, tick_ptrs, t641]; push_cast; ring,
      by rw [tick_ptrs, v642, tick_ptrs, t642]; push_cast; ring, fun a ha => ?_, fun i hi => ?_⟩
    · rw [tick_intMem, vi, Function.update_of_ne (by push_cast at ha; omega)]
      exact tout a (by push_cast at ha; omega)
    · rw [tick_intMem, vi]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [Function.update_of_ne (by push_cast; omega)]; exact tin i h
      · subst h; rw [Function.update_self]
  · obtain ⟨sT, ⟨tm, tr, tO, td, tp, -, -, -, tout, tin⟩, rfl⟩ := hv
    exact ⟨tm, tr, tO, td, fun q' hq' => by rw [tick_ptrs, tp q' hq'], fun a ha => by rw [tick_intMem, tout a ha],
      fun i hi => by rw [tick_intMem, tin i hi]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma range_bind_cast (l : ℕ) : (List.range l >>= fun a => (pure (a : ℤ) : List ℤ)) =
    (List.range l).map (fun a : ℕ => (a : ℤ)) := by
  simp only [List.bind_eq_flatMap]
  induction (List.range l) with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.map_cons, ← ih]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qsL_mem (im : ℤ → ℤ) (LC : ℤ) (l a : ℕ) (ha : a < l) : im (LC + a) ∈ qsL im LC l := by
  rw [qsL_eq]; exact List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LTBb_step (s : MState) (k l nU : ℕ) (LC W : ℤ) (U : List ℤ)
    (h603 : s.core.ptrs 603 = W) (h605 : s.core.ptrs 605 = nU) (h46 : s.core.ptrs 46 = k)
    (hLC : 0 ≤ LC ∧ LC + l ≤ W)
    (hqs : ∀ q ∈ qsL s.intMem LC l, RecBelow s.intMem k q W)
    (hUm : ∀ i < nU, s.intMem (W + i) = U[i]!) (a : ℕ) (ha : a < l) (t : MState)
    (ht : LInv s k l nU LC W U a t) :
    Runs LTBb t (LInv s k l nU LC W U (a + 1)) (nU * (k * 10 + 13) + 4 + 4) := by
  obtain ⟨tm, tr, tO, td, tp, t631, t632, t620, t621, tout, tin⟩ := ht
  have ha' : (a : ℤ) < l := by exact_mod_cast ha
  have hB : (0 : ℤ) ≤ a * nU := by positivity
  have hnU0 : (0 : ℤ) ≤ nU := by positivity
  have agree : ∀ x < W, t.intMem x = s.intMem x := fun x hx => tout x (Or.inl (by omega))
  have eq : t.intMem (LC + a) = s.intMem (LC + a) := agree _ (by omega)
  have hrec := hqs _ (qsL_mem s.intMem LC l a ha)
  unfold LTBb; simp only [sq]
  refine Runs.ins_le (i := .integerLoad 606 621) trivial ?_ (c := (nU * (k * 10 + 13) + 4) + 3) (by omega)
  have t1q : (ains (.integerLoad 606 621) t).core.ptrs 606 = s.intMem (LC + a) := by
    rw [ains_iload]; dsimp only; rw [Function.update_self, t621, eq]
  have t1i : (ains (.integerLoad 606 621) t).intMem = t.intMem := rfl
  have t1m : (ains (.integerLoad 606 621) t).core.mem = t.core.mem := rfl
  have t1r : (ains (.integerLoad 606 621) t).core.regs = t.core.regs := rfl
  have t1o : (ains (.integerLoad 606 621) t).output = t.output := rfl
  have t1d : (ains (.integerLoad 606 621) t).durations = t.durations := rfl
  have t1p : ∀ q, q ≠ 606 → (ains (.integerLoad 606 621) t).core.ptrs q = t.core.ptrs q := fun q hq => by
    rw [ains_iload]; dsimp only; rw [Function.update_of_ne hq]
  refine Runs.seq_le (ROW_run (ains (.integerLoad 606 621) t) k nU W (W + nU + a * nU)
      (by rw [t1p 603 (by decide), tp 603 (by decide), h603])
      (by rw [t1p 605 (by decide), tp 605 (by decide), h605]) (by rw [t1p 632 (by decide), t632])
      (by rw [t1p 46 (by decide), tp 46 (by decide), h46])
      (by rw [t1q]; exact RecBelow_congr (fun x hx => by rw [t1i, agree x hx]) hrec) (by omega))
      (fun v hv => ?_) (c2 := 3) le_rfl
  obtain ⟨vm, vr, vo, vd, vp, vout, vin⟩ := hv
  refine Runs.ins_le (i := .pointerAdd 632 632 605) trivial ?_ (c := 2) (by omega)
  refine Runs.ins_le (i := .core (.pinc 621)) trivial ?_ (c := 1) (by omega)
  refine Runs.ins (i := .core (.pinc 620)) trivial ?_
  have vp' : ∀ q, q ∉ LTBp → v.core.ptrs q = s.core.ptrs q := fun q hq => by
    have h1 : q ∉ CELLp := by
      intro h; apply hq; simp only [CELLp, LTBp, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
    have h2 : q ≠ 606 := by rintro rfl; exact hq (by decide)
    rw [vp q h1, t1p q h2, tp q hq]
  have v632 : v.core.ptrs 632 = W + nU + a * nU := by
    rw [vp 632 (by decide), t1p 632 (by decide), t632]
  have v621 : v.core.ptrs 621 = LC + a := by rw [vp 621 (by decide), t1p 621 (by decide), t621]
  have v620 : v.core.ptrs 620 = a := by rw [vp 620 (by decide), t1p 620 (by decide), t620]
  have v605 : v.core.ptrs 605 = nU := vp' 605 (by decide) ▸ h605
  have e1 : ((a + 1 : ℕ) : ℤ) * nU = a * nU + nU := by push_cast; ring
  simp only [ains_padd, ains_pinc]
  refine ⟨by rw [vm, t1m]; exact tm, by rw [vr, t1r]; exact tr, by rw [vo, t1o]; exact tO,
    by rw [vd, t1d]; exact td, fun q hq => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, fun a' ha'' i hi => ?_⟩
  · dsimp only
    have h3 : q ≠ 632 := by rintro rfl; exact hq (by decide)
    have h4 : q ≠ 621 := by rintro rfl; exact hq (by decide)
    have h5 : q ≠ 620 := by rintro rfl; exact hq (by decide)
    rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3, vp' q hq]
  · dsimp only
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      vp 631 (by decide), t1p 631 (by decide), t631]
  · dsimp only
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self, v632, v605,
      e1]; ring
  · dsimp only
    rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide), v620]
    push_cast; ring
  · dsimp only
    rw [Function.update_of_ne (by decide), Function.update_self, Function.update_of_ne (by decide), v621]
    push_cast; ring
  · dsimp only
    rw [e1] at hx
    rw [vout x (by omega), t1i, tout x (by omega)]
  · dsimp only
    have hi' : (i : ℤ) < nU := by exact_mod_cast hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha'' with h | h
    · have hm : ((a' + 1 : ℕ) : ℤ) * nU ≤ a * nU := by exact_mod_cast Nat.mul_le_mul_right nU h
      push_cast at hm
      rw [vout _ (Or.inl (by linarith)), t1i, tin a' h i hi]
    · subst h
      rw [vin i hi, t1i, t1q, qsL_get s.intMem LC l a' ha, tout (W + i) (Or.inl (by omega)), hUm i hi]
      exact letAt_congr _ agree (RecBelow_congr (fun x hx => (agree x hx).symm) hrec)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
set_option maxHeartbeats 1000000 in
theorem LTB_run (s : MState) (k l nU : ℕ) (LC rA W : ℤ) (U : List ℤ) (hU : U.length = nU)
    (h600 : s.core.ptrs 600 = LC) (h601 : s.core.ptrs 601 = l) (h602 : s.core.ptrs 602 = rA)
    (h603 : s.core.ptrs 603 = W) (h605 : s.core.ptrs 605 = nU) (h46 : s.core.ptrs 46 = k)
    (hLC : 0 ≤ LC ∧ LC + l ≤ W) (hrA : RecBelow s.intMem k rA W)
    (hqs : ∀ q ∈ qsL s.intMem LC l, RecBelow s.intMem k q W)
    (hUm : ∀ i < nU, s.intMem (W + i) = U[i]!) (hnU : nU ≤ k * (l + 1)) :
    Runs LTB s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q, q ∉ LTBp → u.core.ptrs q = s.core.ptrs q) ∧
      u.core.ptrs 631 = W + nU ∧ u.core.ptrs 632 = W + nU + l * nU ∧ u.core.ptrs 633 = W + nU + (l + 1) * nU ∧
      (∀ a, (a < W + nU ∨ W + nU + (l + 1) * nU ≤ a) → u.intMem a = s.intMem a) ∧
      (∀ a < l, ∀ i < nU, u.intMem (W + nU + a * nU + i) = letAt s.intMem k ((qsL s.intMem LC l)[a]!) (U[i]!)) ∧
      (∀ i < nU, u.intMem (W + nU + l * nU + i) = letAt s.intMem k rA (U[i]!)))
      ((l + 1) * (nU * (k * 10 + 14) + 10) + 12) := by
  have hcost : 3 + (l * (nU * (k * 10 + 13) + 4 + 4 + 2) + 1) + 1 + (nU * (k * 10 + 13) + 4) + 1 + 1 ≤
      (l + 1) * (nU * (k * 10 + 14) + 10) + 12 := by nlinarith
  have hnU0 : (0 : ℤ) ≤ nU := by positivity
  have hlnU : (0 : ℤ) ≤ l * nU := by positivity
  unfold LTB; simp only [sq]
  refine Runs.ins_le (i := .pointerAdd 631 603 605) trivial ?_
    (c := 3 + (l * (nU * (k * 10 + 13) + 4 + 4 + 2) + 1) + 1 + (nU * (k * 10 + 13) + 4) + 1) hcost
  refine Runs.ins_le (i := .core (.pcopy 632 631)) trivial ?_
    (c := 2 + (l * (nU * (k * 10 + 13) + 4 + 4 + 2) + 1) + 1 + (nU * (k * 10 + 13) + 4) + 1) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_
    (c := 1 + (l * (nU * (k * 10 + 13) + 4 + 4 + 2) + 1) + 1 + (nU * (k * 10 + 13) + 4) + 1) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 621 600)) trivial ?_
    (c := (l * (nU * (k * 10 + 13) + 4 + 4 + 2) + 1) + 1 + (nU * (k * 10 + 13) + 4) + 1) (by omega)
  have h0 : LInv s k l nU LC W U 0 (ains (.core (.pcopy 621 600)) (ains (.core (.pset 620 0))
      (ains (.core (.pcopy 632 631)) (ains (.pointerAdd 631 603 605) s)))) := by
    refine ⟨by simp, by simp, by simp, by simp, fun q hq => ?_, by simp [Function.update_apply, h603, h605],
      by simp [Function.update_apply, h603, h605], by simp [Function.update_apply],
      by simp [Function.update_apply, h600], fun x _ => by simp, fun a' ha' => absurd ha' (Nat.not_lt_zero _)⟩
    simp only [LTBp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨a0, a1, a2, a3, a4, -⟩ := hq
    simp [Function.update_apply, a1, a2, a3, a4]
  refine Runs.seq_le (Runs.forLoop (x := 601) (y := 620) (b := LTBb) (LInv s k l nU LC W U) l
    (nU * (k * 10 + 13) + 4 + 4)
    (fun a t ht => ⟨by rw [ht.2.2.2.2.1 601 (by decide), h601], ht.2.2.2.2.2.2.2.1⟩)
    (fun a ha t ht => (LTBb_step s k l nU LC W U h603 h605 h46 hLC hqs hUm a ha (tick t) ht).mono
      (fun v hv => hv) le_rfl) _ h0) (fun v hv => ?_) (c2 := 1 + (nU * (k * 10 + 13) + 4) + 1) (by omega)
  obtain ⟨sT, ⟨tm, tr, tO, td, tp, t631, t632, t620, t621, tout, tin⟩, rfl⟩ := hv
  have agree : ∀ x < W, sT.intMem x = s.intMem x := fun x hx => tout x (Or.inl (by omega))
  refine Runs.ins_le (i := .core (.pcopy 606 602)) trivial ?_ (c := (nU * (k * 10 + 13) + 4) + 1) (by omega)
  have t1q : (ains (.core (.pcopy 606 602)) (tick sT)).core.ptrs 606 = rA := by
    rw [ains_pcopy]; dsimp only; rw [Function.update_self, tick_ptrs, tp 602 (by decide), h602]
  have t1p : ∀ q, q ≠ 606 → (ains (.core (.pcopy 606 602)) (tick sT)).core.ptrs q = sT.core.ptrs q :=
    fun q hq => by rw [ains_pcopy]; dsimp only; rw [Function.update_of_ne hq, tick_ptrs]
  have t1i : (ains (.core (.pcopy 606 602)) (tick sT)).intMem = sT.intMem := rfl
  refine Runs.seq_le (ROW_run (ains (.core (.pcopy 606 602)) (tick sT)) k nU W (W + nU + l * nU)
      (by rw [t1p 603 (by decide), tp 603 (by decide), h603])
      (by rw [t1p 605 (by decide), tp 605 (by decide), h605]) (by rw [t1p 632 (by decide), t632])
      (by rw [t1p 46 (by decide), tp 46 (by decide), h46])
      (by rw [t1q]; exact RecBelow_congr (fun x hx => by rw [t1i, agree x hx]) hrA) (by omega))
      (fun v hv => ?_) (c2 := 1) le_rfl
  obtain ⟨vm, vr, vo, vd, vp, vout, vin⟩ := hv
  refine Runs.ins (i := .pointerAdd 633 632 605) trivial ?_
  have vp' : ∀ q, q ∉ LTBp → v.core.ptrs q = s.core.ptrs q := fun q hq => by
    have h1 : q ∉ CELLp := by
      intro h; apply hq; simp only [CELLp, LTBp, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
    have h2 : q ≠ 606 := by rintro rfl; exact hq (by decide)
    rw [vp q h1, t1p q h2, tp q hq]
  have v632 : v.core.ptrs 632 = W + nU + l * nU := by rw [vp 632 (by decide), t1p 632 (by decide), t632]
  have v631 : v.core.ptrs 631 = W + nU := by rw [vp 631 (by decide), t1p 631 (by decide), t631]
  have v605 : v.core.ptrs 605 = nU := vp' 605 (by decide) ▸ h605
  have e1 : ((l + 1 : ℕ) : ℤ) * nU = l * nU + nU := by push_cast; ring
  simp only [ains_padd]
  refine ⟨by (try dsimp only); rw [vm]; exact tm, by (try dsimp only); rw [vr]; exact tr, by (try dsimp only); rw [vo]; exact tO,
    by (try dsimp only); rw [vd]; exact td, fun q hq => ?_, ?_, ?_, ?_, fun x hx => ?_, fun a ha i hi => ?_, fun i hi => ?_⟩
  · try dsimp only
    have h3 : q ≠ 633 := by rintro rfl; exact hq (by decide)
    rw [Function.update_of_ne h3, vp' q hq]
  · (try dsimp only); rw [Function.update_of_ne (by decide), v631]
  · (try dsimp only); rw [Function.update_of_ne (by decide), v632]
  · (try dsimp only); rw [Function.update_self, v632, v605]; ring
  · try dsimp only
    have e2 : ((l : ℤ) + 1) * nU = l * nU + nU := by ring
    rw [e2] at hx
    rw [vout x (by omega), t1i, tout x (by omega)]
  · try dsimp only
    have hi' : (i : ℤ) < nU := by exact_mod_cast hi
    have hm : ((a + 1 : ℕ) : ℤ) * nU ≤ l * nU := by exact_mod_cast Nat.mul_le_mul_right nU ha
    push_cast at hm
    rw [vout _ (Or.inl (by linarith)), t1i, tin a ha i hi]
  · try dsimp only
    have hi' : (i : ℤ) < nU := by exact_mod_cast hi
    rw [vin i hi, t1i, t1q, tout (W + i) (Or.inl (by omega)), hUm i hi]
    exact letAt_congr _ agree (RecBelow_congr (fun x hx => (agree x hx).symm) hrA)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma bit_succ (j i : ℕ) : (j + 1) / 2 ^ i % 2 =
    if 2 ^ i ∣ j + 1 then (if j / 2 ^ i % 2 = 0 then 1 else 0) else j / 2 ^ i % 2 := by
  rw [Nat.succ_div]
  split_ifs <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma carry_succ (j i : ℕ) : 2 ^ (i + 1) ∣ j + 1 ↔ 2 ^ i ∣ j + 1 ∧ j / 2 ^ i % 2 = 1 := by
  constructor
  · intro h
    have h1 : 2 ^ i ∣ j + 1 := (pow_dvd_pow 2 (Nat.le_succ i)).trans h
    refine ⟨h1, ?_⟩
    have h2 : 2 ∣ (j + 1) / 2 ^ i := (Nat.dvd_div_iff_mul_dvd h1).2 (by rw [← pow_succ]; exact h)
    rw [Nat.succ_div, if_pos h1] at h2
    omega
  · rintro ⟨h1, h2⟩
    have h3 : 2 ∣ (j + 1) / 2 ^ i := by rw [Nat.succ_div, if_pos h1]; omega
    rw [pow_succ]; exact (Nat.dvd_div_iff_mul_dvd h1).1 h3
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma POWb_noLoop : POWb.NoLoop := by simp [POWb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma POWb_steps (y : MState) : POWb.steps y ≤ 2 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [POWb, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma POWb_fin (y : MState) : POWb.fin y = ⟨⟨y.core.pc, y.core.regs,
    Function.update (Function.update y.core.ptrs 650 (y.core.ptrs 650 + y.core.ptrs 650)) 620
      (y.core.ptrs 620 + 1), y.core.mem⟩, y.intMem, y.output, y.durations, y.work + 2⟩ := by
  simp [POWb, sq, Stmt2.fin, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ZROb_noLoop : ZROb.NoLoop := by simp [ZROb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ZROb_steps (y : MState) : ZROb.steps y ≤ 3 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [ZROb, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ZROb_fin (y : MState) : ZROb.fin y = ⟨⟨y.core.pc, y.core.regs,
    Function.update (Function.update y.core.ptrs 660 (y.core.ptrs 660 + 1)) 620
      (y.core.ptrs 620 + 1), y.core.mem⟩, Function.update y.intMem (y.core.ptrs 660) (y.core.ptrs 10),
      y.output, y.durations, y.work + 3⟩ := by
  simp [ZROb, sq, Stmt2.fin, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INCc_noLoop : INCc.NoLoop := by simp [INCc, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INCc_steps (y : MState) : INCc.steps y ≤ 9 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [INCc, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INCc_fin (y : MState) (h10 : y.core.ptrs 10 = 0) (h11 : y.core.ptrs 11 = 1) :
    let u := INCc.fin y
    let b := y.intMem (y.core.ptrs 660)
    let c := y.core.ptrs 662
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 620 → q ≠ 660 → q ≠ 661 → q ≠ 662 → q ≠ 664 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 620 = y.core.ptrs 620 + 1 ∧ u.core.ptrs 660 = y.core.ptrs 660 + 1 ∧
    u.core.ptrs 661 = y.core.ptrs 661 + 1 ∧
    u.core.ptrs 662 = (if c ≤ 0 then c else if b ≤ 0 then 0 else c) ∧
    u.intMem = Function.update y.intMem (y.core.ptrs 661) (if c ≤ 0 then b else if b ≤ 0 then 1 else 0) := by
  intro u b c
  have E : u = INCc.fin y := rfl
  simp only [INCc, sq, Stmt2.fin, ild, ist, pin, ps] at E
  by_cases hc : c ≤ 0
  · have hc' : y.core.ptrs 662 ≤ 0 := hc
    simp [Function.update_apply, h10, hc'] at E
    refine ⟨by rw [E], by rw [E], by rw [E], by rw [E], fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [E] <;> simp [Function.update_apply, *, b, c]
  · have hc' : ¬ y.core.ptrs 662 ≤ 0 := hc
    by_cases hb : b ≤ 0
    · have hb' : y.intMem (y.core.ptrs 660) ≤ 0 := hb
      simp [Function.update_apply, h10, hc', hb'] at E
      refine ⟨by rw [E], by rw [E], by rw [E], by rw [E], fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [E] <;> simp [Function.update_apply, *, b, c]
    · have hb' : ¬ y.intMem (y.core.ptrs 660) ≤ 0 := hb
      simp [Function.update_apply, h10, hc', hb'] at E
      refine ⟨by rw [E], by rw [E], by rw [E], by rw [E], fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [E] <;> simp [Function.update_apply, *, b, c]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma inc_step (j i : ℕ) :
    (if ((if 2 ^ i ∣ j + 1 then 1 else 0 : ℤ)) ≤ 0 then (((j / 2 ^ i % 2 : ℕ) : ℤ))
      else if (((j / 2 ^ i % 2 : ℕ) : ℤ)) ≤ 0 then 1 else 0) = ((((j + 1) / 2 ^ i % 2 : ℕ) : ℤ)) ∧
    (if ((if 2 ^ i ∣ j + 1 then 1 else 0 : ℤ)) ≤ 0 then ((if 2 ^ i ∣ j + 1 then 1 else 0 : ℤ))
      else if (((j / 2 ^ i % 2 : ℕ) : ℤ)) ≤ 0 then 0 else ((if 2 ^ i ∣ j + 1 then 1 else 0 : ℤ))) =
      (if 2 ^ (i + 1) ∣ j + 1 then 1 else 0 : ℤ) := by
  have hb := bit_succ j i
  have hc := carry_succ j i
  have : j / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h : 2 ^ i ∣ j + 1 <;> rcases (show j / 2 ^ i % 2 = 0 ∨ j / 2 ^ i % 2 = 1 by omega) with h2 | h2 <;>
    simp only [h, h2, if_true, if_false] at hb hc ⊢ <;> rw [hb] <;>
    simp only [true_and, false_and, and_true, and_false, iff_true, iff_false] at hc <;>
    simp [hc]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma POW_run (s : MState) (l : ℕ) (h601 : s.core.ptrs 601 = l) :
    Runs POW s (fun u => u.intMem = s.intMem ∧ u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧
      u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ≠ 620 → q ≠ 650 → u.core.ptrs q = s.core.ptrs q) ∧ u.core.ptrs 650 = 2 ^ l) (l * 4 + 3) := by
  unfold POW; simp only [sq]
  refine Runs.ins_le (i := .core (.pset 650 1)) trivial ?_ (c := 1 + (l * (2 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := l * (2 + 2) + 1) (by omega)
  let Inv : ℕ → MState → Prop := fun v t => t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧
    t.core.regs = s.core.regs ∧ t.output = s.output ∧ t.durations = s.durations ∧
    (∀ q, q ≠ 620 → q ≠ 650 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.ptrs 620 = v ∧ t.core.ptrs 650 = 2 ^ v
  refine (Runs.forLoop (x := 601) (y := 620) (b := POWb) Inv l 2
    (fun v t ht => ⟨by rw [ht.2.2.2.2.2.1 601 (by decide) (by decide), h601], ht.2.2.2.2.2.2.1⟩)
    (fun v hv t ht => ?_) _ ?_).mono (fun u hu => ?_) le_rfl
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := ht
    refine Runs.of_fin POWb_noLoop ?_ (POWb_steps _)
    rw [POWb_fin]
    simp only [tick_eq]
    refine ⟨t1, t2, t3, t4, t5, fun q a b => ?_, ?_, ?_⟩
    · simp [Function.update_apply, a, b, t6 q a b]
    · simp [t7]
    · simp [Function.update_apply, t8, pow_succ]; ring
  · refine ⟨by simp, by simp, by simp, by simp, by simp, fun q a b => ?_, by simp, by simp⟩
    simp [Function.update_apply, a, b]
  · obtain ⟨sT, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, rfl⟩ := hu
    exact ⟨t1, t2, t3, t4, t5, t6, t8⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INCrow_run (t : MState) (l j : ℕ) (BT : ℤ) (h601 : t.core.ptrs 601 = l) (h10 : t.core.ptrs 10 = 0)
    (h11 : t.core.ptrs 11 = 1) (h660 : t.core.ptrs 660 = BT + j * l) (h661 : t.core.ptrs 661 = BT + j * l + l)
    (hrow : ∀ i : ℕ, i < l → t.intMem (BT + j * l + i) = ((j / 2 ^ i % 2 : ℕ) : ℤ)) :
    Runs INCrow t (fun u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧
      u.durations = t.durations ∧
      (∀ q, q ≠ 620 → q ≠ 660 → q ≠ 661 → q ≠ 662 → q ≠ 663 → q ≠ 664 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 663 = t.core.ptrs 663 + 1 ∧ u.core.ptrs 660 = BT + j * l + l ∧
      u.core.ptrs 661 = BT + j * l + l + l ∧
      (∀ a, (a < BT + j * l + l ∨ BT + j * l + l + l ≤ a) → u.intMem a = t.intMem a) ∧
      (∀ i : ℕ, i < l → u.intMem (BT + j * l + l + i) = ((((j + 1) / 2 ^ i % 2 : ℕ)) : ℤ)))
      (l * (9 + 2) + 1 + 3) := by
  unfold INCrow; simp only [sq]
  refine Runs.ins_le (i := .core (.pset 662 1)) trivial ?_ (c := 1 + (l * (9 + 2) + 1) + 1) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := (l * (9 + 2) + 1) + 1) (by omega)
  let Inv : ℕ → MState → Prop := fun i u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
    u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ≠ 620 → q ≠ 660 → q ≠ 661 → q ≠ 662 → q ≠ 664 → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 620 = i ∧ u.core.ptrs 660 = BT + j * l + i ∧ u.core.ptrs 661 = BT + j * l + l + i ∧
    u.core.ptrs 662 = (if 2 ^ i ∣ j + 1 then 1 else 0 : ℤ) ∧
    (∀ a, (a < BT + j * l + l ∨ BT + j * l + l + i ≤ a) → u.intMem a = t.intMem a) ∧
    (∀ i' : ℕ, i' < i → u.intMem (BT + j * l + l + i') = ((((j + 1) / 2 ^ i' % 2 : ℕ)) : ℤ))
  refine Runs.seq_le (Runs.forLoop (x := 601) (y := 620) (b := INCc) Inv l 9
    (fun v u hu => ⟨by rw [hu.2.2.2.2.1 601 (by decide) (by decide) (by decide) (by decide) (by decide), h601],
      hu.2.2.2.2.2.1⟩)
    (fun i hi u hu => ?_) _ ?_) (fun z hz => ?_) (c2 := 1) le_rfl
  · obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := hu
    have e10 : (tick u).core.ptrs 10 = 0 := by
      rw [tick_ptrs, u5 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
    have e11 : (tick u).core.ptrs 11 = 1 := by
      rw [tick_ptrs, u5 11 (by decide) (by decide) (by decide) (by decide) (by decide), h11]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := INCc_fin (tick u) e10 e11
    refine Runs.of_fin INCc_noLoop ?_ (INCc_steps _)
    have hil : (i : ℤ) < l := by exact_mod_cast hi
    have hb : (tick u).intMem ((tick u).core.ptrs 660) = ((j / 2 ^ i % 2 : ℕ) : ℤ) := by
      rw [tick_ptrs, u7, tick_intMem, u10 _ (Or.inl (by omega)), hrow i hi]
    have hc : (tick u).core.ptrs 662 = (if 2 ^ i ∣ j + 1 then 1 else 0 : ℤ) := by rw [tick_ptrs, u9]
    rw [hb, hc] at c9 c10
    obtain ⟨d1, d2⟩ := inc_step j i
    rw [d1] at c10; rw [d2] at c9
    refine ⟨by rw [tick_mem, c1, tick_mem, u1], by rw [tick_regs, c2, tick_regs, u2],
      by simp only [tick] at c3 ⊢; rw [c3, u3], by simp only [tick] at c4 ⊢; rw [c4, u4],
      fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun i' hi' => ?_⟩
    · rw [tick_ptrs, c5 q a1 a2 a3 a4 a5, tick_ptrs, u5 q a1 a2 a3 a4 a5]
    · rw [tick_ptrs, c6, tick_ptrs, u6]; push_cast; ring
    · rw [tick_ptrs, c7, tick_ptrs, u7]; push_cast; ring
    · rw [tick_ptrs, c8, tick_ptrs, u8]; push_cast; ring
    · rw [tick_ptrs, c9]
    · rw [tick_intMem, c10, Function.update_apply, if_neg (by rw [tick_ptrs, u8]; push_cast at ha; omega),
        tick_intMem, u10 a (by push_cast at ha; omega)]
    · rw [tick_intMem, c10, Function.update_apply, tick_ptrs, u8]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
      · have hh : (i' : ℤ) < i := by exact_mod_cast h
        rw [if_neg (by omega), tick_intMem, u11 i' h]
      · rw [if_pos rfl]
  · refine ⟨by simp, by simp, by simp, by simp, fun q a1 a2 a3 a4 a5 => ?_, by simp, ?_, ?_, by simp,
      fun a _ => by simp, fun i' hi' => absurd hi' (by omega)⟩
    · simp [Function.update_apply, a1, a4]
    · simp [h660]
    · simp [h661]
  · obtain ⟨zT, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11⟩, rfl⟩ := hz
    refine Runs.ins (i := .core (.pinc 663)) trivial ?_
    simp only [ains_pinc, tick_eq]
    refine ⟨z1, z2, z3, z4, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi => ?_⟩
    · rw [Function.update_of_ne a5, z5 q a1 a2 a3 a4 a6]
    · rw [Function.update_self, z5 663 (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [Function.update_of_ne (by decide), z7]
    · rw [Function.update_of_ne (by decide), z8]
    · exact z10 a ha
    · exact z11 i hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem POWBTB_run (s : MState) (l : ℕ) (BT : ℤ) (h601 : s.core.ptrs 601 = l) (h633 : s.core.ptrs 633 = BT)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) :
    Runs POWBTB s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q, q ∉ BTp → u.core.ptrs q = s.core.ptrs q) ∧
      u.core.ptrs 650 = 2 ^ l ∧
      (∀ a, (a < BT ∨ BT + 2 ^ l * l ≤ a) → u.intMem a = s.intMem a) ∧
      (∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → u.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ)))
      (2 ^ l * (l * 11 + 6) + l * 9 + 12) := by
  have hN : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  show Runs (.seq POW BTB) s _ _
  refine Runs.seq_le (POW_run s l h601) (fun y hy => ?_)
    (c2 := 2 + (l * (3 + 2) + 1) + 3 + ((2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + 1)) ?_
  swap
  · have e : (2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + (l * (9 + 2) + 1 + 3 + 2) = 2 ^ l * (l * 11 + 6) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN]
    omega
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hy
  have yp : ∀ q, q ≠ 620 → q ≠ 650 → y.core.ptrs q = s.core.ptrs q := y6
  have y10 : y.core.ptrs 10 = 0 := by rw [yp 10 (by decide) (by decide), h10]
  have y11 : y.core.ptrs 11 = 1 := by rw [yp 11 (by decide) (by decide), h11]
  have y601 : y.core.ptrs 601 = l := by rw [yp 601 (by decide) (by decide), h601]
  have y633 : y.core.ptrs 633 = BT := by rw [yp 633 (by decide) (by decide), h633]
  unfold BTB; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 660 633)) trivial ?_ (c := 1 + (l * (3 + 2) + 1) + 3 +
    ((2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := (l * (3 + 2) + 1) + 3 +
    ((2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + 1)) (by omega)
  
  let ZInv : ℕ → MState → Prop := fun v t => t.intMem = (fun a => if BT ≤ a ∧ a < BT + v then 0 else s.intMem a) ∧
    t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧ t.durations = s.durations ∧
    (∀ q, q ≠ 620 → q ≠ 660 → t.core.ptrs q = y.core.ptrs q) ∧ t.core.ptrs 620 = v ∧ t.core.ptrs 660 = BT + v
  refine Runs.seq_le (Runs.forLoop (x := 601) (y := 620) (b := ZROb) ZInv l 3
    (fun v t ht => ⟨by rw [ht.2.2.2.2.2.1 601 (by decide) (by decide), y601], ht.2.2.2.2.2.2.1⟩)
    (fun v hv t ht => ?_) _ ?_) (fun z hz => ?_) (c2 := 3 + ((2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + 1)) (by omega)
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := ht
    refine Runs.of_fin ZROb_noLoop ?_ (ZROb_steps _)
    rw [ZROb_fin]
    simp only [tick_eq]
    refine ⟨?_, t2, t3, t4, t5, fun q a b => ?_, ?_, ?_⟩
    · funext a
      rw [t1, t6 10 (by decide) (by decide), y10, t8]
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | (push_cast at *; omega)
    · simp [Function.update_apply, a, b, t6 q a b]
    · simp [t7]
    · simp [Function.update_apply, t8]; ring
  · refine ⟨?_, by simp [y2], by simp [y3], by simp [y4], by simp [y5], fun q a b => ?_, by simp, by simp [y633]⟩
    · funext a; simp [y1]
    · simp [Function.update_apply, a, b]
  obtain ⟨zT, ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩, rfl⟩ := hz
  refine Runs.ins_le (i := .core (.pcopy 660 633)) trivial ?_ (c := 2 + ((2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + 1))
    (by omega)
  refine Runs.ins_le (i := .pointerAdd 661 633 601) trivial ?_ (c := 1 + ((2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + 1))
    (by omega)
  refine Runs.ins_le (i := .core (.pset 663 1)) trivial ?_ (c := ((2 ^ l - 1) * (l * (9 + 2) + 1 + 3 + 2) + 1))
    (by omega)
  have zp : ∀ q, q ≠ 620 → q ≠ 650 → q ≠ 660 → zT.core.ptrs q = s.core.ptrs q := fun q a b c =>
    (z6 q a c).trans (yp q a b)
  let OInv : ℕ → MState → Prop := fun j t => t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧
    t.output = s.output ∧ t.durations = s.durations ∧ (∀ q, q ∉ BTp → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs 650 = 2 ^ l ∧ t.core.ptrs 663 = j + 1 ∧ t.core.ptrs 660 = BT + j * l ∧
    t.core.ptrs 661 = BT + j * l + l ∧
    (∀ a, (a < BT ∨ BT + j * l + l ≤ a) → t.intMem a = s.intMem a) ∧
    (∀ w : ℕ, w ≤ j → ∀ i : ℕ, i < l → t.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
  have hBTp : ∀ q, q ∉ BTp → q ≠ 620 ∧ q ≠ 650 ∧ q ≠ 660 ∧ q ≠ 661 ∧ q ≠ 662 ∧ q ≠ 663 ∧ q ≠ 664 := by
    intro q hq; simp only [BTp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; exact hq
  have hl0 : (0 : ℤ) ≤ l := by positivity
  refine (Runs.loop (x := 650) (y := 663) (b := INCrow) OInv (2 ^ l - 1) (l * (9 + 2) + 1 + 3)
    (fun j hj t ht => ?_) (fun t ht => ?_) _ ?_).mono (fun u hu => ?_) le_rfl
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := ht
    have hj' : ((j : ℕ) : ℤ) + 1 < 2 ^ l := by
      have : j + 1 < 2 ^ l := by omega
      exact_mod_cast this
    refine ⟨by rw [t6, t7]; push_cast; omega, ?_⟩
    have hjl0 : (0 : ℤ) ≤ j * l := by positivity
    refine (INCrow_run (tick t) l j BT (by rw [tick_ptrs, t5 601 (by decide), h601])
      (by rw [tick_ptrs, t5 10 (by decide), h10]) (by rw [tick_ptrs, t5 11 (by decide), h11])
      (by rw [tick_ptrs, t8]) (by rw [tick_ptrs, t9])
      (fun i hi => by rw [tick_intMem]; have := t11 j le_rfl i hi; exact this)).mono (fun u hu => ?_) le_rfl
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩ := hu
    refine ⟨by rw [tick_mem, u1, tick_mem, t1], by rw [tick_regs, u2, tick_regs, t2],
      by simp only [tick] at u3 ⊢; rw [u3, t3], by simp only [tick] at u4 ⊢; rw [u4, t4],
      fun q hq => ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun w hw i hi => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hBTp q hq
      rw [tick_ptrs, u5 q a1 a3 a4 a5 a6 a7, tick_ptrs, t5 q hq]
    · rw [tick_ptrs, u5 650 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), tick_ptrs, t6]
    · rw [tick_ptrs, u6, tick_ptrs, t7]; push_cast; ring
    · rw [tick_ptrs, u7]; push_cast; ring
    · rw [tick_ptrs, u8]; push_cast; ring
    · have ha' : a < BT ∨ BT + j * l + l + l ≤ a := by
        push_cast at ha
        rcases ha with h | h
        · exact Or.inl h
        · right; linarith
      rw [tick_intMem, u9 a (by omega), tick_intMem, t10 a (by omega)]
    · have hil : (i : ℤ) < l := by exact_mod_cast hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hw) with h | rfl
      · have hwj : (w : ℤ) * l ≤ j * l :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 h) hl0
        rw [tick_intMem, u9 _ (Or.inl (by omega)), tick_intMem, t11 w (Nat.lt_succ_iff.1 h) i hi]
      · have e : BT + ((j + 1 : ℕ) : ℤ) * l + i = BT + j * l + l + i := by push_cast; ring
        rw [tick_intMem, e, u10 i hi]
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := ht
    rw [t6, t7]; push_cast [Nat.cast_sub hN]; omega
  · refine ⟨by simp [z2], by simp [z3], by simp [z4], by simp [z5], fun q hq => ?_, ?_, by simp, ?_, ?_,
      fun a ha => ?_, fun w hw i hi => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hBTp q hq
      simp [Function.update_apply, a4, a6, a3, zp q a1 a2 a3]
    · simp [Function.update_apply, zp 650]; rw [z6 650 (by decide) (by decide), y7]
    · simp [Function.update_apply, z6 633 (by decide) (by decide), y633]
    · simp [Function.update_apply, z6 633 (by decide) (by decide), y633, z6 601 (by decide) (by decide), y601]
    · simp only [ains_pset, ains_padd, ains_pcopy, tick_eq, z1]
      rw [if_neg (by push_cast at ha; omega)]
    · have hw0 : w = 0 := by omega
      subst hw0
      simp only [ains_pset, ains_padd, ains_pcopy, tick_eq, z1]
      have hil : (i : ℤ) < l := by exact_mod_cast hi
      rw [if_pos (by push_cast; omega)]; simp
  · obtain ⟨sT, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩, rfl⟩ := hu
    have eT : (((2 ^ l - 1 : ℕ) : ℤ)) * l + l = 2 ^ l * l := by push_cast [Nat.cast_sub hN]; ring
    refine ⟨by simp [t1], by simp [t2], by simp [t3], by simp [t4], fun q hq => by simp [t5 q hq], by simp [t6],
      fun a ha => ?_, fun w hw i hi => ?_⟩
    · simp only [tick_eq]; exact t10 a (by rw [add_assoc, eT]; push_cast at ha ⊢; omega)
    · simp only [tick_eq]; exact t11 w (by omega) i hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MULb_noLoop (d a : ℕ) : (MULb d a).NoLoop := by simp [MULb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MUL_seq (s : MState) (d a x : ℕ) (L : ℕ) (rest : Stmt2) (R : MState → Prop) (c2 c : ℕ)
    (hd : d ≠ 620) (ha : a ≠ 620) (had : a ≠ d) (hx : x ≠ 620) (hxd : x ≠ d)
    (hxL : s.core.ptrs x = L)
    (hrest : ∀ u : MState, u.core.mem = s.core.mem → u.core.regs = s.core.regs → u.output = s.output →
      u.durations = s.durations → u.intMem = s.intMem →
      (∀ q, q ≠ d → q ≠ 620 → u.core.ptrs q = s.core.ptrs q) →
      u.core.ptrs d = L * s.core.ptrs a → Runs rest u R c2)
    (hc : 2 + (L * (2 + 2) + 1) + c2 ≤ c) :
    Runs (.seq (ps d 0) (.seq (ps 620 0) (.seq (.loop x 620 (MULb d a)) rest))) s R c := by
  refine Runs.ins_le (i := .core (.pset d 0)) trivial ?_ (c := 1 + (L * (2 + 2) + 1) + c2) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := (L * (2 + 2) + 1) + c2) (by omega)
  set y := ains (.core (.pset 620 0)) (ains (.core (.pset d 0)) s) with hy
  let Inv : ℕ → MState → Prop := fun v t => t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧
    t.output = s.output ∧ t.durations = s.durations ∧ t.intMem = s.intMem ∧
    (∀ q, q ≠ d → q ≠ 620 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.ptrs 620 = v ∧
    t.core.ptrs d = v * s.core.ptrs a
  have h0 : Inv 0 y := by
    refine ⟨by simp [hy], by simp [hy], by simp [hy], by simp [hy], by simp [hy], fun q h1 h2 => ?_,
      by simp [hy], ?_⟩
    · simp [hy, Function.update_apply, h1, h2]
    · simp [hy, Function.update_apply, hd]
  refine Runs.seq_le (Runs.forLoop (x := x) (y := 620) (b := MULb d a) Inv L 2
    (fun v t ht => ⟨by rw [ht.2.2.2.2.2.1 x hxd hx, hxL], ht.2.2.2.2.2.2.1⟩)
    (fun v hv t ht => ?_) y h0) (fun u hu => ?_) le_rfl
  · obtain ⟨tm, tr, tou, td, ti, tp, t620, tdv⟩ := ht
    refine Runs.of_fin (MULb_noLoop d a) ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [MULb, sq, Stmt2.msteps]))
    simp only [MULb, sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq]
    refine ⟨tm, tr, tou, td, ti, fun q h1 h2 => ?_, ?_, ?_⟩
    · simp [Function.update_apply, h1, h2, tp q h1 h2]
    · simp [Function.update_apply, t620, Ne.symm hd]
    · simp [Function.update_apply, hd, tdv, tp a had ha]; ring
  · obtain ⟨t, ⟨tm, tr, tou, td, ti, tp, -, tdv⟩, rfl⟩ := hu
    exact hrest _ tm tr tou td ti tp tdv
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem REG_run (s : MState) (l nU m N : ℕ) (BT W : ℤ) (h601 : s.core.ptrs 601 = l) (h605 : s.core.ptrs 605 = nU)
    (h650 : s.core.ptrs 650 = N) (h502 : s.core.ptrs 502 = m) (h633 : s.core.ptrs 633 = BT)
    (h603 : s.core.ptrs 603 = W) :
    Runs REG s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ u.intMem = s.intMem ∧ (∀ q, q ∉ REGp → u.core.ptrs q = s.core.ptrs q) ∧
      u.core.ptrs 634 = BT + N * l ∧ u.core.ptrs 635 = BT + 2 * (N * l) ∧
      u.core.ptrs 636 = BT + 2 * (N * l) + N * nU ∧
      u.core.ptrs 670 = W ∧ u.core.ptrs 671 = W + 2 * N ∧ u.core.ptrs 672 = W + 4 * N ∧
      u.core.ptrs 673 = W + 8 * N ∧ u.core.ptrs 674 = W + 8 * N + N * l ∧
      u.core.ptrs 675 = W + 8 * N + N * l + 2 * l ∧ u.core.ptrs 676 = W + 8 * N + N * l + 2 * l + 2 * m ∧
      u.core.ptrs 677 = W + 8 * N + N * l + 2 * l + 4 * m ∧ u.core.ptrs 678 = W + 8 * N + N * l + 2 * l + 6 * m ∧
      u.core.ptrs 679 = W + 8 * N + N * l + 2 * l + 6 * m + l * l)
      (l * 8 + nU * 4 + 40) := by
  show Runs (.seq (ps 637 0) (.seq (ps 620 0) (.seq (.loop 601 620 (MULb 637 650)) _))) _ _ _
  refine MUL_seq s 637 650 601 l _ _ (4 * nU + 4 * l + 34) _ (by decide) (by decide) (by decide) (by decide)
    (by decide) h601 (fun u1 m1 r1 o1 d1 i1 p1 v1 => ?_) (by omega)
  refine MUL_seq u1 638 650 605 nU _ _ (4 * l + 31) _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rw [p1 605 (by decide) (by decide), h605]) (fun u2 m2 r2 o2 d2 i2 p2 v2 => ?_) (by omega)
  refine MUL_seq u2 639 601 601 l _ _ 26 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rw [p2 601 (by decide) (by decide), p1 601 (by decide) (by decide), h601])
    (fun u3 m3 r3 o3 d3 i3 p3 v3 => ?_) (by omega)
  have q : ∀ x, x ≠ 637 → x ≠ 638 → x ≠ 639 → x ≠ 620 → u3.core.ptrs x = s.core.ptrs x := by
    intro x a b c e
    rw [p3 x c e, p2 x b e, p1 x a e]
  have e637 : u3.core.ptrs 637 = N * l := by
    rw [p3 637 (by decide) (by decide), p2 637 (by decide) (by decide), v1, h650]; ring
  have e638 : u3.core.ptrs 638 = N * nU := by
    rw [p3 638 (by decide) (by decide), v2, p1 650 (by decide) (by decide), h650]; ring
  have e639 : u3.core.ptrs 639 = l * l := by
    rw [v3, p2 601 (by decide) (by decide), p1 601 (by decide) (by decide), h601]
  have e633 := q 633 (by decide) (by decide) (by decide) (by decide)
  have e603 := q 603 (by decide) (by decide) (by decide) (by decide)
  have e650 := q 650 (by decide) (by decide) (by decide) (by decide)
  have e601 := q 601 (by decide) (by decide) (by decide) (by decide)
  have e502 := q 502 (by decide) (by decide) (by decide) (by decide)
  refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_
    ((Stmt2.steps_le_msteps _ _).trans (by simp [sq, Stmt2.msteps]))
  simp only [sq, Stmt2.fin, pad, pcp, ains_padd, ains_pcopy]
  refine ⟨m3.trans (m2.trans m1), r3.trans (r2.trans r1), o3.trans (o2.trans o1), d3.trans (d2.trans d1),
    i3.trans (i2.trans i1), fun x hx => ?_, ?_⟩
  · simp only [REGp, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := hx
    simp only [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      if_false]
    exact q x a5 a6 a7 a1
  · simp only [Function.update_apply]
    norm_num
    rw [e633, e637, e638, e639, e603, e650, e601, e502, h633, h603, h650, h601, h502]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m5 : t5.length = 2 := rfl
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
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma sitesL_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : Mach.B.RecBelow im k q W) : Mach.B.sitesL im q = Mach.B.sitesL im' q := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [Mach.B.sitesL_eq, Mach.B.sitesL_eq, ← h q (by omega)]
  refine List.map_congr_left fun r hr => ?_
  have := List.mem_range.1 hr
  exact h _ (by omega)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_foldl_congr {α β : Type*} (f g : β → α → β) (L : List α) (h : ∀ x ∈ L, ∀ b, f b x = g b x) (b : β) :
    L.foldl f b = L.foldl g b := by
  induction L generalizing b with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons, List.foldl_cons, h a List.mem_cons_self b]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_mem_range_int {n : ℕ} {r : ℤ} (hr : r ∈ ((List.range n : List ℕ) : List ℤ)) : 0 ≤ r ∧ r < n := by
  simp at hr
  obtain ⟨a, ha, rfl⟩ := hr
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_recBelow {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a, a < W → im' a = im a)
    (hq : RecBelow im k q W) : RecBelow im' k q W := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have : im' q = im q := h q (by omega)
  exact ⟨by rw [this]; exact h1, by rw [this]; exact h2, h3, h4⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_letAt {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a, a < W → im' a = im a)
    (hq : RecBelow im k q W) (x : ℤ) : letAt im' k q x = letAt im k q x := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have e : im' q = im q := h q (by omega)
  unfold letAt
  rw [e]
  apply lf_foldl_congr
  intro r hr b
  have := lf_mem_range_int hr
  rw [h _ (by omega), h _ (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_letAt_range (im : ℤ → ℤ) (k : ℕ) (q s : ℤ)
    (h : ∀ r : ℤ, 0 ≤ r → r < im q → 0 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3) :
    0 ≤ letAt im k q s ∧ letAt im k q s ≤ 3 := by
  unfold letAt
  have : ∀ (L : List ℤ) (acc : ℤ), (∀ r ∈ L, 0 ≤ r ∧ r < im q) → 0 ≤ acc → acc ≤ 3 →
      0 ≤ L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ∧
      L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ≤ 3 := by
    intro L
    induction L with
    | nil => intro acc _ h0 h3; exact ⟨h0, h3⟩
    | cons a L ih =>
      intro acc hL h0 h3
      rw [List.foldl_cons]
      have ha := h a (hL a List.mem_cons_self).1 (hL a List.mem_cons_self).2
      split_ifs
      · exact ih _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)) ha.1 ha.2
      · exact ih _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)) h0 h3
  refine this _ 0 (fun r hr => ?_) le_rfl (by norm_num)
  have := lf_mem_range_int hr
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_qsL {im im' : ℤ → ℤ} {LC W : ℤ} {l : ℕ} (h : ∀ a, a < W → im' a = im a) (hLC : LC + l ≤ W) :
    qsL im' LC l = qsL im LC l := by
  rw [qsL_eq, qsL_eq]
  refine List.map_congr_left fun a ha => ?_
  have := List.mem_range.1 ha
  exact h _ (by omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_get_mem (L : List ℤ) (t : ℕ) (ht : t < L.length) : L[t]! ∈ L := by
  rw [gb_eq _ _ ht]; exact List.getElem_mem _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_idx (a b n m : ℕ) (ha : a < n) (hb : b < m) : (a : ℤ) * m + b < (n : ℤ) * m := by
  have h := Nat.mul_le_mul_right m (show a + 1 ≤ n from ha)
  have h3 : ((a : ℤ) + 1) * m ≤ (n : ℤ) * m := by exact_mod_cast h
  have : (b : ℤ) < m := by exact_mod_cast hb
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_cost (k l m nU : ℕ) (hnU : nU ≤ k * (l + 1)) :
    ((l + 1) * (k * (k * (l + 1) * 9 + 14) + 10) + 10) + (((l + 1) * (nU * (k * 10 + 14) + 10) + 12) +
      ((2 ^ l * (l * 11 + 6) + l * 9 + 12) + ((l * 8 + nU * 4 + 40) + ((l * (l * (nU * 15 + 12) + 8) + 8) +
      ((2 ^ l * (l * (l * 10 + 30) + 10) + 6) + ((2 ^ l * (nU * 22 + 12) + l * 12 + nU * 5 + 20) +
      ((2 ^ l * (nU * 14 + 30) + 6) + ((l * 18 + 6) + (2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) + 6))))))))) + 1
      ≤ LEAFcost k l m := by
  unfold LEAFcost
  simp only []
  have b1 : (l + 1) * (nU * (k * 10 + 14) + 10) ≤ (l + 1) * (k * (l + 1) * (k * 10 + 14) + 10) := by gcongr
  have b2 : l * (l * (nU * 15 + 12) + 8) ≤ l * (l * (k * (l + 1) * 15 + 12) + 8) := by gcongr
  have b3 : 2 ^ l * (nU * 22 + 12) ≤ 2 ^ l * (k * (l + 1) * 22 + 12) := by gcongr
  have b4 : 2 ^ l * (nU * 14 + 30) ≤ 2 ^ l * (k * (l + 1) * 14 + 30) := by gcongr
  have b5 : nU * 4 ≤ k * (l + 1) * 4 := by gcongr
  have b6 : nU * 5 ≤ k * (l + 1) * 5 := by gcongr
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
set_option maxHeartbeats 4000000 in
theorem LEAF_run (s : MState) (k l m : ℕ) (LC rA W : ℤ) (β : ℝ)
    (h600 : s.core.ptrs 600 = LC) (h601 : s.core.ptrs 601 = l) (h602 : s.core.ptrs 602 = rA)
    (h603 : s.core.ptrs 603 = W) (h502 : s.core.ptrs 502 = m)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h18 : s.core.ptrs 18 = 3 * k + 3)
    (h45 : s.core.ptrs 45 = 2) (h46 : s.core.ptrs 46 = k) (h47 : s.core.ptrs 47 = 4)
    (h600r : s.core.regs 600 = β)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W)
    (hLC : 0 ≤ LC ∧ LC + l ≤ W) (hrA : RecBelow s.intMem k rA W)
    (hqs : ∀ q ∈ qsL s.intMem LC l, RecBelow s.intMem k q W)
    (hlet : ∀ q ∈ rA :: qsL s.intMem LC l, ∀ r : ℤ, 0 ≤ r → r < s.intMem q →
      0 ≤ s.intMem (q + 1 + k + r) ∧ s.intMem (q + 1 + k + r) ≤ 3)
    (hmem : ∀ q ∈ qsL s.intMem LC l, q + 3 * k + 2 < W) :
    Runs LEAF2 s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ LEAFp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ LEAFr → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < W ∨ W + LEAFi k l ≤ a) → u.intMem a = s.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm l m ≤ a) → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) = leafVal s.intMem s.core.mem k l m β rA LC)
      (LEAFcost k l m) := by
  have hnU0 : (uniL s.intMem rA LC l).length ≤ k * (l + 1) := by
    obtain ⟨_, _, _, _, hq⟩ := UNI_run s k l LC rA W h600 h601 h602 h603 h10 hLC hrA hqs
    exact hq.2.2.2.2.2.2.2.2
  obtain ⟨U, hU⟩ : ∃ U, uniL s.intMem rA LC l = U := ⟨_, rfl⟩
  obtain ⟨nU, hnUe⟩ : ∃ n, U.length = n := ⟨_, rfl⟩
  have hnU : nU ≤ k * (l + 1) := by rw [← hnUe, ← hU]; exact hnU0
  obtain ⟨qs, hqs'⟩ : ∃ q, qsL s.intMem LC l = q := ⟨_, rfl⟩
  have hql : qs.length = l := by rw [← hqs', qsL_len]
  have hqget : ∀ a < l, qs[a]! = s.intMem (LC + a) := fun a ha => by rw [← hqs', qsL_get _ _ _ _ ha]
  have hqmem : ∀ a < l, qs[a]! ∈ qs := fun a ha => lf_get_mem qs a (by rw [hql]; exact ha)
  rw [hqs'] at hlet hmem
  have hqsR : ∀ q ∈ qs, RecBelow s.intMem k q W := by rw [← hqs']; exact hqs
  have hltR : ∀ t < l, ∀ x, 0 ≤ ltF s.intMem k qs U t x ∧ ltF s.intMem k qs U t x ≤ 3 :=
    fun t ht x => lf_letAt_range _ _ _ _ (hlet _ (List.mem_cons_of_mem _ (hqmem t ht)))
  
  have hN1 : (1 : ℤ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hNl : (0 : ℤ) ≤ 2 ^ l * l := by positivity
  have hNn : (0 : ℤ) ≤ 2 ^ l * nU := by positivity
  have hln : (0 : ℤ) ≤ (l : ℤ) * nU := by positivity
  have hll : (0 : ℤ) ≤ (l : ℤ) * l := by positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have el1 : ((l : ℤ) + 1) * nU = l * nU + nU := by ring
  have hLi : (nU : ℤ) + l * nU + nU + 2 * (2 ^ l * l) + 2 ^ l * nU + 2 ^ l ≤ (LEAFi k l : ℤ) := by
    have e1 : (l + 2) * nU ≤ (l + 2) * (k * (l + 1)) := Nat.mul_le_mul_left _ hnU
    have e2 : 2 ^ l * nU ≤ 2 ^ l * (k * (l + 1)) := Nat.mul_le_mul_left _ hnU
    have e1' : ((l : ℤ) + 2) * nU ≤ ((l : ℤ) + 2) * (k * (l + 1)) := by exact_mod_cast e1
    have e2' : (2 : ℤ) ^ l * nU ≤ 2 ^ l * (k * (l + 1)) := by exact_mod_cast e2
    unfold LEAFi; push_cast
    nlinarith
  have hLm : (8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l + 2 * l : ℤ) = (LEAFm l m : ℤ) := by
    unfold LEAFm; push_cast; ring
  unfold LEAF2; simp only [sq]
  refine Runs.ins_le (i := .core (.const 601 0)) trivial ?_ (lf_cost k l m nU hnU)
  generalize hs0 : ains (.core (.const 601 0)) s = s0
  have p0 : s0.core.ptrs = s.core.ptrs := by rw [← hs0]; rfl
  have i0 : s0.intMem = s.intMem := by rw [← hs0]; rfl
  have m0 : s0.core.mem = s.core.mem := by rw [← hs0]; rfl
  have o0 : s0.output = s.output := by rw [← hs0]; rfl
  have d0 : s0.durations = s.durations := by rw [← hs0]; rfl
  have r601 : s0.core.regs 601 = 0 := by
    rw [← hs0]; show Function.update s.core.regs 601 0 601 = 0; exact Function.update_self ..
  have r0 : ∀ q, q ≠ 601 → s0.core.regs q = s.core.regs q := by
    intro q hq; rw [← hs0]; show Function.update s.core.regs 601 0 q = _; exact Function.update_of_ne hq _ _
  
  refine Runs.seq_le (UNI_run s0 k l LC rA W (by rw [p0]; exact h600) (by rw [p0]; exact h601)
    (by rw [p0]; exact h602) (by rw [p0]; exact h603) (by rw [p0]; exact h10) hLC (by rw [i0]; exact hrA)
    (by rw [i0]; exact hqs)) (fun s1 h1 => ?_) le_rfl
  obtain ⟨m1, r1, o1, d1, p1, h1605, i1a, i1b, -⟩ := h1
  rw [i0, hU, hnUe] at h1605 i1a i1b
  have fI1 : ∀ a, (a < W ∨ W + nU ≤ a) → s1.intMem a = s.intMem a := fun a ha => by rw [i1a a ha]
  have bI1 : ∀ a, a < W → s1.intMem a = s.intMem a := fun a ha => fI1 a (Or.inl ha)
  have pp1 : ∀ q, q ∉ UNIp → s1.core.ptrs q = s.core.ptrs q := fun q hq => by rw [p1 q hq, p0]
  
  refine Runs.seq_le (LTB_run s1 k l nU LC rA W U hnUe (by rw [pp1 600 (by decide)]; exact h600)
    (by rw [pp1 601 (by decide)]; exact h601) (by rw [pp1 602 (by decide)]; exact h602)
    (by rw [pp1 603 (by decide)]; exact h603) h1605 (by rw [pp1 46 (by decide)]; exact h46) hLC
    (lf_recBelow bI1 hrA) (by rw [lf_qsL bI1 hLC.2, hqs']; exact fun q hq => lf_recBelow bI1 (hqsR q hq))
    i1b hnU) (fun s2 h2 => ?_) le_rfl
  obtain ⟨m2, r2, o2, d2, p2, h631, h632, h633, i2a, i2b, i2c⟩ := h2
  rw [lf_qsL bI1 hLC.2, hqs'] at i2b
  obtain ⟨BT, hBT⟩ : ∃ x : ℤ, W + nU + (l + 1) * nU = x := ⟨_, rfl⟩
  rw [hBT] at h633 i2a
  have hln1 : (0 : ℤ) ≤ ((l : ℤ) + 1) * nU := by positivity
  have lt2 : ∀ a < l, ∀ i < nU, s2.intMem (W + nU + a * nU + i) = ltF s.intMem k qs U a i := by
    intro a ha i hi; rw [i2b a ha i hi]; exact lf_letAt bI1 (hqsR _ (hqmem a ha)) _
  have rt2 : ∀ i < nU, s2.intMem (W + nU + l * nU + i) = rtF s.intMem k rA U i := by
    intro i hi; rw [i2c i hi]; exact lf_letAt bI1 hrA _
  have fI2 : ∀ a, (a < W ∨ BT ≤ a) → s2.intMem a = s.intMem a := by
    intro a ha; rcases ha with ha | ha
    · rw [i2a a (Or.inl (by linarith)), fI1 a (Or.inl ha)]
    · rw [i2a a (Or.inr ha), fI1 a (Or.inr (by linarith))]
  have pp2 : ∀ q, q ∉ UNIp → q ∉ LTBp → s2.core.ptrs q = s.core.ptrs q := fun q h1 h2 => by
    rw [p2 q h2, pp1 q h1]
  
  refine Runs.seq_le (POWBTB_run s2 l BT (by rw [pp2 601 (by decide) (by decide)]; exact h601) h633
    (by rw [pp2 10 (by decide) (by decide)]; exact h10) (by rw [pp2 11 (by decide) (by decide)]; exact h11)) (fun s3 h3 => ?_) le_rfl
  obtain ⟨m3, r3, o3, d3, p3, h650, i3a, i3b⟩ := h3
  have pp3 : ∀ q, q ∉ UNIp → q ∉ LTBp → q ∉ BTp → s3.core.ptrs q = s.core.ptrs q := fun q h1 h2 h3 => by
    rw [p3 q h3, pp2 q h1 h2]
  have fI3 : ∀ a, (a < W ∨ BT + 2 ^ l * l ≤ a) → s3.intMem a = s.intMem a := by
    intro a ha; rcases ha with ha | ha
    · rw [i3a a (Or.inl (by linarith)), fI2 a (Or.inl ha)]
    · rw [i3a a (Or.inr ha), fI2 a (Or.inr (by linarith))]
  
  refine Runs.seq_le (REG_run s3 l nU m (2 ^ l) BT W (by rw [pp3 601 (by decide) (by decide) (by decide)]; exact h601)
    (by rw [p3 605 (by decide), p2 605 (by decide)]; exact h1605) (by rw [h650]; norm_num)
    (by rw [pp3 502 (by decide) (by decide) (by decide)]; exact h502) (by rw [p3 633 (by decide)]; exact h633)
    (by rw [pp3 603 (by decide) (by decide) (by decide)]; exact h603)) (fun s4 h4 => ?_) le_rfl
  obtain ⟨m4, r4, o4, d4, i4, p4, h634, h635, h636, h670, h671, h672, h673, h674, h675, h676, h677, h678,
    h679⟩ := h4
  push_cast at h634 h635 h636 h670 h671 h672 h673 h674 h675 h676 h677 h678 h679
  have pp4 : ∀ q, q ∉ UNIp → q ∉ LTBp → q ∉ BTp → q ∉ REGp → s4.core.ptrs q = s.core.ptrs q :=
    fun q h1 h2 h3 h4 => by rw [p4 q h4, pp3 q h1 h2 h3]
  have hnU0 : (0 : ℤ) ≤ nU := by positivity
  have hWBT : W ≤ BT := by linarith
  have e6 : ∀ q, q ∉ UNIp → q ∉ LTBp → q ∉ BTp → q ∉ REGp → s4.core.ptrs q = s.core.ptrs q := pp4
  have bI4 : ∀ a, a < W → s4.intMem a = s.intMem a := fun a ha => by
    rw [i4, i3a a (Or.inl (by linarith)), fI2 a (Or.inl ha)]
  refine (LEAF_tail s s4 k l m nU LC rA W BT β U qs hU hnUe hqs' hqget hqmem hmem hltR hTab hW hLC hBT
    (by rw [e6 600 (by decide) (by decide) (by decide) (by decide)]; exact h600)
    (by rw [e6 601 (by decide) (by decide) (by decide) (by decide)]; exact h601)
    (by rw [p4 605 (by decide), p3 605 (by decide), p2 605 (by decide)]; exact h1605)
    (by rw [p4 631 (by decide), p3 631 (by decide)]; exact h631)
    (by rw [p4 632 (by decide), p3 632 (by decide)]; exact h632)
    (by rw [p4 633 (by decide), p3 633 (by decide)]; exact h633)
    (by rw [p4 650 (by decide)]; exact h650)
    (by rw [e6 502 (by decide) (by decide) (by decide) (by decide)]; exact h502)
    (by rw [e6 10 (by decide) (by decide) (by decide) (by decide)]; exact h10)
    (by rw [e6 11 (by decide) (by decide) (by decide) (by decide)]; exact h11)
    (by rw [e6 18 (by decide) (by decide) (by decide) (by decide)]; exact h18)
    (by rw [e6 45 (by decide) (by decide) (by decide) (by decide)]; exact h45)
    (by rw [e6 47 (by decide) (by decide) (by decide) (by decide)]; exact h47)
    h634 h635 h636 h670 h671 h672 h673 h674 h675 h676 h677 h678 h679
    (by rw [r4, r3, r2, r1]; exact r601)
    (by rw [r4, r3, r2, r1, r0 600 (by decide)]; exact h600r)
    bI4
    (fun a ha i hi => by
      have h1 := lf_idx a i l nU ha hi
      rw [i4, i3a _ (Or.inl (by linarith)), lt2 a ha i hi])
    (fun i hi => by
      have hi' : (i : ℤ) < nU := by exact_mod_cast hi
      rw [i4, i3a _ (Or.inl (by linarith)), rt2 i hi])
    (fun w hw i hi => by rw [i4]; exact i3b w hw i hi)
    (fun a ha => by rw [m4, m3, m2, m1, m0])).mono (fun u hu => ?_) le_rfl
  obtain ⟨o5, d5, p5, r5, i5, m5, hval⟩ := hu
  refine ⟨by rw [o5, o4, o3, o2, o1, o0], by rw [d5, d4, d3, d2, d1, d0], fun q hq => ?_, fun q hq => ?_,
    fun a ha => ?_, fun a ha => ?_, hval⟩
  · simp only [LEAFp, Finset.mem_union, not_or] at hq
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩ := hq
    rw [p5 q a5 a6 a7 a8 a9 a10, pp4 q a1 a2 a3 a4]
  · simp only [LEAFr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨hM, b601, b610, b611, b612, b613, b614, b620, b621⟩ := hq
    rw [r5 q hM b610 b611 b612 b613 b614 b620 b621, r4, r3, r2, r1, r0 q b601]
  · rcases ha with ha | ha
    · rw [i5 a (Or.inl (by linarith)), bI4 a ha]
    · have hLi' := hLi
      rw [i5 a (Or.inr (by linarith)), i4, i3a a (Or.inr (by linarith)), fI2 a (Or.inr (by linarith))]
  · rw [m5 a ha, m4, m3, m2, m1, m0]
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
theorem _root_.solution :
    ∀ (s : MState) (k l m : ℕ) (LC rA W : ℤ) (β : ℝ)
    (h600 : s.core.ptrs 600 = LC) (h601 : s.core.ptrs 601 = l) (h602 : s.core.ptrs 602 = rA)
    (h603 : s.core.ptrs 603 = W) (h502 : s.core.ptrs 502 = m)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h18 : s.core.ptrs 18 = 3 * k + 3)
    (h45 : s.core.ptrs 45 = 2) (h46 : s.core.ptrs 46 = k) (h47 : s.core.ptrs 47 = 4)
    (h600r : s.core.regs 600 = β)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W)
    (hLC : 0 ≤ LC ∧ LC + l ≤ W) (hrA : RecBelow s.intMem k rA W)
    (hqs : ∀ q ∈ qsL s.intMem LC l, RecBelow s.intMem k q W)
    (hlet : ∀ q ∈ rA :: qsL s.intMem LC l, ∀ r : ℤ, 0 ≤ r → r < s.intMem q →
      0 ≤ s.intMem (q + 1 + k + r) ∧ s.intMem (q + 1 + k + r) ≤ 3)
    (hmem : ∀ q ∈ qsL s.intMem LC l, q + 3 * k + 2 < W),
    Runs LEAF2 s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ LEAFp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ LEAFr → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < W ∨ W + LEAFi k l ≤ a) → u.intMem a = s.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm l m ≤ a) → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) = leafVal s.intMem s.core.mem k l m β rA LC)
      (LEAFcost k l m) :=
  @LindbladStructLearn.Mach.B.LEAF_run
end LindbladStructLearn.Mach.B
