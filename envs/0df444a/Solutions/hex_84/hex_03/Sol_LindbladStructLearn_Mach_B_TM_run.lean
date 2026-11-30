-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.TM_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:26.684144+00:00
-- url     : https://prove2.me/submissions/f85746ac-5be7-466e-8971-d16234a27b6a

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18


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
lemma momBody_noLoop : momBody.NoLoop := by simp [momBody, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma momBody_steps (y : MState) : momBody.steps y ≤ 29 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [momBody, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma momBody_fin (y : MState) :
    let u := momBody.fin y
    let κ := cpx (y.core.mem (y.core.ptrs 523)) (y.core.mem (y.core.ptrs 523 + 1))
    let t1 := cpx (y.core.mem (y.core.ptrs 524)) (y.core.mem (y.core.ptrs 524 + 1))
    let tp := cpx (y.core.mem (y.core.ptrs 524 + 2)) (y.core.mem (y.core.ptrs 524 + 3))
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 523 → q ≠ 524 → q ≠ 525 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 523 = y.core.ptrs 523 + 2 ∧ u.core.ptrs 524 = y.core.ptrs 524 + 4 ∧
    u.core.ptrs 525 = y.core.ptrs 525 + 1 ∧
    (∀ q, q ∉ ({526, 527, 528, 529, 530, 531, 532, 533, 550, 551, 552, 553} : Finset ℕ) →
      u.core.regs q = y.core.regs q) ∧
    cpx (u.core.regs 550) (u.core.regs 551) = cpx (y.core.regs 550) (y.core.regs 551) + κ * tp ∧
    cpx (u.core.regs 552) (u.core.regs 553) = cpx (y.core.regs 552) (y.core.regs 553) + κ * t1 := by
  intro u κ t1 tp
  have E : u = momBody.fin y := rfl
  simp only [momBody, sq, Stmt2.fin, pin, rad, rsu, rmu, rld] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h1 h2 h3; rw [E]; simp [Function.update_apply, h1, h2, h3]
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hq
    rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  · apply Complex.ext <;> rw [E] <;> simp [Function.update_apply, cpx, κ, tp, add_assoc] <;> ring
  · apply Complex.ext <;> rw [E] <;> simp [Function.update_apply, cpx, κ, t1, add_assoc] <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem momLoop_run (y : MState) (N : ℕ) (h501 : y.core.ptrs 501 = N) :
    Runs momLoop y (fun u => u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧
      u.durations = y.durations ∧
      (∀ q, q ≠ 523 → q ≠ 524 → q ≠ 525 → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ momTmp → u.core.regs q = y.core.regs q) ∧
      cpx (u.core.regs 550) (u.core.regs 551) = momN y.core.mem (y.core.ptrs 503) (y.core.ptrs 505) N ∧
      cpx (u.core.regs 552) (u.core.regs 553) = momZ y.core.mem (y.core.ptrs 503) (y.core.ptrs 505) N)
      (N * 31 + 8) := by
  set KA := y.core.ptrs 503
  set TT := y.core.ptrs 505
  
  set y1 := (sq [rcn 550 0, rcn 551 0, rcn 552 0, rcn 553 0, pcp 523 503, pcp 524 505, ps 525 0]).fin y with hy1
  have e1 : y1 = (ps 525 0).fin ((pcp 524 505).fin ((pcp 523 503).fin ((rcn 553 0).fin ((rcn 552 0).fin
      ((rcn 551 0).fin ((rcn 550 0).fin y)))))) := rfl
  simp only [Stmt2.fin, ps, pcp, rcn] at e1
  let Inv : ℕ → MState → Prop := fun v s => s.intMem = y.intMem ∧ s.core.mem = y.core.mem ∧
      s.output = y.output ∧ s.durations = y.durations ∧
      (∀ q, q ≠ 523 → q ≠ 524 → q ≠ 525 → s.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ momTmp → s.core.regs q = y.core.regs q) ∧
      s.core.ptrs 523 = KA + 2 * v ∧ s.core.ptrs 524 = TT + 4 * v ∧ s.core.ptrs 525 = v ∧
      cpx (s.core.regs 550) (s.core.regs 551) = momN y.core.mem KA TT v ∧
      cpx (s.core.regs 552) (s.core.regs 553) = momZ y.core.mem KA TT v
  have h0 : Inv 0 y1 := by
    rw [e1]
    refine ⟨rfl, rfl, rfl, rfl, fun q a b c => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, a, b, c]
    · have : q ≠ 550 ∧ q ≠ 551 ∧ q ≠ 552 ∧ q ≠ 553 := by
        simp only [momTmp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; tauto
      simp [Function.update_apply, this.1, this.2.1, this.2.2.1, this.2.2.2]
    · simp [Function.update_apply, KA]
    · simp [Function.update_apply, TT]
    · simp [Function.update_apply]
    · simp [Function.update_apply, momN, cpx]; rfl
    · simp [Function.update_apply, momZ, cpx]; rfl
  have hloop := Runs.forLoop (x := 501) (y := 525) Inv N 29
    (fun v s hs => ⟨by rw [hs.2.2.2.2.1 501 (by decide) (by decide) (by decide), h501], hs.2.2.2.2.2.2.2.2.1⟩)
    (fun v hv s hs => by
      obtain ⟨si, sm, so, sd, sp, sr, s523, s524, s525, sn, sz⟩ := hs
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := momBody_fin (tick s)
      refine Runs.of_fin momBody_noLoop ?_ (momBody_steps _)
      refine ⟨by rw [tick_intMem, c1, tick_intMem, si], by rw [tick_mem, c2, tick_mem, sm],
        by rw [tick_output, c3, tick_output, so], by rw [tick_durations, c4, tick_durations, sd],
        fun q a b c => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tick_ptrs, c5 q a b c, tick_ptrs, sp q a b c]
      · have hq' : q ∉ ({526, 527, 528, 529, 530, 531, 532, 533, 550, 551, 552, 553} : Finset ℕ) := hq
        rw [tick_regs, c9 q hq', tick_regs, sr q hq]
      · rw [tick_ptrs, c6, tick_ptrs, s523]; push_cast; ring
      · rw [tick_ptrs, c7, tick_ptrs, s524]; push_cast; ring
      · rw [tick_ptrs, c8, tick_ptrs, s525]; push_cast; ring
      · show cpx ((momBody.fin (tick s)).core.regs 550) ((momBody.fin (tick s)).core.regs 551) = _
        rw [c10, tick_regs, sn, momN, momN, Finset.sum_range_succ]
        simp only [tick_mem, tick_ptrs, sm, s523, s524, cAt]
        congr 2 <;> ring_nf
      · show cpx ((momBody.fin (tick s)).core.regs 552) ((momBody.fin (tick s)).core.regs 553) = _
        rw [c11, tick_regs, sz, momZ, momZ, Finset.sum_range_succ]
        simp only [tick_mem, tick_ptrs, sm, s523, s524, cAt]
        try (congr 2 <;> ring_nf)) y1 h0
  unfold momLoop; simp only [sq]
  refine Runs.ins_le (i := .core (.const 550 0)) trivial ?_ (c := 6 + (N * (29 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 551 0)) trivial ?_ (c := 5 + (N * (29 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 552 0)) trivial ?_ (c := 4 + (N * (29 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 553 0)) trivial ?_ (c := 3 + (N * (29 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 523 503)) trivial ?_ (c := 2 + (N * (29 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 524 505)) trivial ?_ (c := 1 + (N * (29 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 525 0)) trivial ?_ (c := (N * (29 + 2) + 1)) (by omega)
  rw [← e1]
  refine Runs.mono hloop (fun u hu => ?_) le_rfl
  obtain ⟨sT, ⟨si, sm, so, sd, sp, sr, -, -, -, sn, sz⟩, rfl⟩ := hu
  exact ⟨si, sm, so, sd, fun q a b c => by rw [tick_ptrs, sp q a b c], fun q hq => by rw [tick_regs, sr q hq],
    by rw [tick_regs, sn], by rw [tick_regs, sz]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma updI_noLoop : updI.NoLoop := by simp [updI, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma updI_steps (y : MState) : updI.steps y ≤ 23 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [updI, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma updI_fin (y : MState) :
    let u := updI.fin y
    let A := y.intMem (y.core.ptrs 531) + y.core.ptrs 503
    let sg := y.core.mem (y.core.ptrs 532)
    let c := cpx (y.core.mem (y.core.ptrs 534)) (y.core.mem (y.core.ptrs 534 + 1))
    let κ := cpx (y.core.mem A) (y.core.mem (A + 1))
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 531 → q ≠ 532 → q ≠ 534 → q ≠ 535 → q ≠ 536 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 531 = y.core.ptrs 531 + 1 ∧ u.core.ptrs 532 = y.core.ptrs 532 + 1 ∧
    u.core.ptrs 534 = y.core.ptrs 534 + 2 ∧ u.core.ptrs 535 = y.core.ptrs 535 + 1 ∧
    (∀ q, q ∉ updRegs → u.core.regs q = y.core.regs q) ∧
    cpx (u.core.regs 545) (u.core.regs 546) = cpx (y.core.regs 545) (y.core.regs 546) + c * sg * κ := by
  intro u A sg c κ
  have E : u = updI.fin y := rfl
  simp only [updI, sq, Stmt2.fin, pin, rad, rsu, rmu, rld, ild, pad] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h1 h2 h3 h4 h5; rw [E]; simp [Function.update_apply, h1, h2, h3, h4, h5]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]
  · intro q hq
    simp only [updRegs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hq
    rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9]
  · apply Complex.ext <;> rw [E] <;> simp [Function.update_apply, cpx, κ, c, sg, A, add_assoc] <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma upd2_ne {m : ℤ → ℝ} {p a : ℤ} {x z : ℝ} (h1 : a ≠ p) (h2 : a ≠ p + 1) :
    Function.update (Function.update m p x) (p + 1) z a = m a := by
  rw [Function.update_of_ne h2, Function.update_of_ne h1]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma upd2_cAt (m : ℤ → ℝ) (p : ℤ) (x z : ℝ) :
    cAt (Function.update (Function.update m p x) (p + 1) z) p = cpx x z := by
  unfold cAt; rw [Function.update_of_ne (by omega : p ≠ p + 1), Function.update_self, Function.update_self]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma upd2_cAt_ne {m : ℤ → ℝ} {p q : ℤ} {x z : ℝ} (h1 : q + 1 < p ∨ p + 1 < q) :
    cAt (Function.update (Function.update m p x) (p + 1) z) q = cAt m q := by
  unfold cAt; rw [upd2_ne (by omega) (by omega), upd2_ne (by omega) (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem updLoop_run (y : MState) (l N : ℕ) (τ : ℕ → ℕ → ℕ) (κ : ℕ → ℂ)
    (h500 : y.core.ptrs 500 = l) (h501 : y.core.ptrs 501 = N)
    (hτ : ∀ w < N, ∀ i < l, y.intMem (y.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N)
    (hκ : ∀ v < N, cAt y.core.mem (y.core.ptrs 503 + 2 * v) = κ v)
    (hdisj : ∀ a, y.core.ptrs 504 ≤ a → a < y.core.ptrs 504 + 2 * N →
      (a < y.core.ptrs 503 ∨ y.core.ptrs 503 + 2 * N ≤ a) ∧
      (a < y.core.ptrs 507 ∨ y.core.ptrs 507 + N * l ≤ a) ∧
      (a < y.core.ptrs 508 ∨ y.core.ptrs 508 + 2 * l ≤ a)) :
    Runs updLoop y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ updPtrs → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ updRegs → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < y.core.ptrs 504 ∨ y.core.ptrs 504 + 2 * N ≤ a) → u.core.mem a = y.core.mem a) ∧
      ∀ w < N, cAt u.core.mem (y.core.ptrs 504 + 2 * w) =
        ∑ i ∈ Finset.range l, cAt y.core.mem (y.core.ptrs 508 + 2 * i) *
          (y.core.mem (y.core.ptrs 507 + w * l + i) : ℂ) * κ (τ w i))
      (N * (l * 25 + 12) + 5) := by
  set KA := y.core.ptrs 503 with hKA
  set KB := y.core.ptrs 504 with hKB
  set TG := y.core.ptrs 506 with hTG
  set SG := y.core.ptrs 507 with hSG
  set CC := y.core.ptrs 508 with hCC
  set term : ℕ → ℕ → ℂ := fun w i => cAt y.core.mem (CC + 2 * i) *
    (y.core.mem (SG + w * l + i) : ℂ) * κ (τ w i) with hterm
  let Inv : ℕ → MState → Prop := fun w s => s.intMem = y.intMem ∧ s.output = y.output ∧
    s.durations = y.durations ∧
    (∀ q, q ∉ updPtrs → s.core.ptrs q = y.core.ptrs q) ∧ (∀ q, q ∉ updRegs → s.core.regs q = y.core.regs q) ∧
    s.core.ptrs 530 = KB + 2 * w ∧ s.core.ptrs 531 = TG + w * l ∧ s.core.ptrs 532 = SG + w * l ∧
    s.core.ptrs 533 = w ∧
    (∀ a, (a < KB ∨ KB + 2 * w ≤ a) → s.core.mem a = y.core.mem a) ∧
    (∀ w' < w, cAt s.core.mem (KB + 2 * w') = ∑ i ∈ Finset.range l, term w' i)
  unfold updLoop; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 530 504)) trivial ?_ (c := 3 + (N * ((l * 25 + 10) + 2) + 1)) (by ring_nf; omega)
  refine Runs.ins_le (i := .core (.pcopy 531 506)) trivial ?_ (c := 2 + (N * ((l * 25 + 10) + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 532 507)) trivial ?_ (c := 1 + (N * ((l * 25 + 10) + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 533 0)) trivial ?_ (c := (N * ((l * 25 + 10) + 2) + 1)) (by omega)
  have h0 : Inv 0 (ains (.core (.pset 533 0)) (ains (.core (.pcopy 532 507)) (ains (.core (.pcopy 531 506))
      (ains (.core (.pcopy 530 504)) y)))) := by
    refine ⟨by simp, by simp, by simp, fun q hq => ?_, fun q hq => by simp, ?_, ?_, ?_, ?_,
      fun a _ => by simp, fun w' hw' => absurd hw' (Nat.not_lt_zero _)⟩
    · simp only [updPtrs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      obtain ⟨a1, a2, a3, a4, -⟩ := hq
      simp [Function.update_apply, a1, a2, a3, a4]
    · simp [Function.update_apply, KB]
    · simp [Function.update_apply, TG]
    · simp [Function.update_apply, SG]
    · simp [Function.update_apply]
  refine Runs.mono (Runs.forLoop (x := 501) (y := 533) Inv N (l * 25 + 10)
    (fun w s hs => ⟨by rw [hs.2.2.2.1 501 (by decide), h501], hs.2.2.2.2.2.2.2.2.1⟩)
    (fun w hw s hs => ?_) _ h0) (fun u hu => ?_) le_rfl
  · obtain ⟨si, so, sd, sp, sr, s530, s531, s532, s533, smo, smw⟩ := hs
    have hread : ∀ a, (KB ≤ a → a < KB + 2 * N → False) → s.core.mem a = y.core.mem a := by
      intro a ha
      refine smo a ?_
      by_cases h1 : KB ≤ a
      · right
        by_contra h2
        exact ha h1 (by push_cast at h2 ⊢; omega)
      · left; omega
    let InvI6 : ℕ → MState → Prop := fun i t => t.intMem = y.intMem ∧ t.output = y.output ∧
      t.durations = y.durations ∧ t.core.mem = s.core.mem ∧
      (∀ q, q ∉ updPtrs → t.core.ptrs q = y.core.ptrs q) ∧ (∀ q, q ∉ updRegs → t.core.regs q = y.core.regs q) ∧
      t.core.ptrs 530 = KB + 2 * w ∧ t.core.ptrs 531 = TG + w * l + i ∧ t.core.ptrs 532 = SG + w * l + i ∧
      t.core.ptrs 533 = w ∧ t.core.ptrs 534 = CC + 2 * i ∧ t.core.ptrs 535 = i ∧
      cpx (t.core.regs 545) (t.core.regs 546) = ∑ i' ∈ Finset.range i, term w i'
    unfold updV; simp only [sq]
    refine Runs.ins_le (i := .core (.const 545 0)) trivial ?_ (c := 3 + (l * (23 + 2) + 1) + 5) (by ring_nf; omega)
    refine Runs.ins_le (i := .core (.const 546 0)) trivial ?_ (c := 2 + (l * (23 + 2) + 1) + 5) (by omega)
    refine Runs.ins_le (i := .core (.pcopy 534 508)) trivial ?_ (c := 1 + (l * (23 + 2) + 1) + 5) (by omega)
    refine Runs.ins_le (i := .core (.pset 535 0)) trivial ?_ (c := (l * (23 + 2) + 1) + 5) (by omega)
    have hz0 : InvI6 0 (ains (.core (.pset 535 0)) (ains (.core (.pcopy 534 508)) (ains (.core (.const 546 0))
        (ains (.core (.const 545 0)) (tick s))))) := by
      refine ⟨by simp [si], by simp [so], by simp [sd], by simp, fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · simp only [updPtrs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hq
        simp [Function.update_apply, a5, a6, sp q (by simp [updPtrs, a1, a2, a3, a4, a5, a6, a7])]
      · simp only [updRegs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hq
        simp [Function.update_apply, a6, a7, sr q (by simp [updRegs, a1, a2, a3, a4, a5, a6, a7, a8, a9])]
      · simp [Function.update_apply, s530]
      · simp [Function.update_apply, s531]
      · simp [Function.update_apply, s532]
      · simp [Function.update_apply, s533]
      · simp [Function.update_apply, CC, sp 508 (by decide)]
      · simp [Function.update_apply]
      · simp [Function.update_apply, cpx]; rfl
    refine Runs.seq_le (Runs.forLoop (x := 500) (y := 535) InvI6 l 23
      (fun i t ht => ⟨by rw [ht.2.2.2.2.1 500 (by decide), h500], ht.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      (fun i hi t ht => ?_) _ hz0) (fun u hu => ?_) le_rfl
    · obtain ⟨ti, tO, td, tm, tp, tr, t530, t531, t532, t533, t534, t535, tsum⟩ := ht
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := updI_fin (tick t)
      refine Runs.of_fin updI_noLoop ?_ (updI_steps _)
      have hwl : (w : ℤ) * l + i < N * l := by
        have : w * l + i < N * l := by nlinarith
        exact_mod_cast this
      have hτi := hτ w hw i hi
      have eA : (tick t).intMem ((tick t).core.ptrs 531) + (tick t).core.ptrs 503 = KA + 2 * (τ w i : ℤ) := by
        rw [tick_intMem, tick_ptrs, t531, ti, hτi.1, tp 503 (by decide)]; ring
      have hτN : (τ w i : ℤ) < N := by exact_mod_cast hτi.2
      have rK0 : s.core.mem (KA + 2 * (τ w i : ℤ)) = y.core.mem (KA + 2 * (τ w i : ℤ)) :=
        hread _ fun h3 h4 => by rcases (hdisj _ h3 h4).1 with h5 | h5 <;> omega
      have rK1 : s.core.mem (KA + 2 * (τ w i : ℤ) + 1) = y.core.mem (KA + 2 * (τ w i : ℤ) + 1) :=
        hread _ fun h3 h4 => by rcases (hdisj _ h3 h4).1 with h5 | h5 <;> omega
      have rS : s.core.mem (SG + w * l + i) = y.core.mem (SG + w * l + i) :=
        hread _ fun h3 h4 => by
          have : (0 : ℤ) ≤ w * l := by positivity
          rcases (hdisj _ h3 h4).2.1 with h5 | h5 <;> linarith
      have rC0 : s.core.mem (CC + 2 * i) = y.core.mem (CC + 2 * i) :=
        hread _ fun h3 h4 => by rcases (hdisj _ h3 h4).2.2 with h5 | h5 <;> omega
      have rC1 : s.core.mem (CC + 2 * i + 1) = y.core.mem (CC + 2 * i + 1) :=
        hread _ fun h3 h4 => by rcases (hdisj _ h3 h4).2.2 with h5 | h5 <;> omega
      refine ⟨by rw [tick_intMem, c1, tick_intMem, ti], by rw [tick_output, c3, tick_output, tO],
        by rw [tick_durations, c4, tick_durations, td], by rw [tick_mem, c2, tick_mem, tm],
        fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [updPtrs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hq
        rw [tick_ptrs, c5 q a2 a3 a5 a6 a7, tick_ptrs, tp q (by simp [updPtrs, a1, a2, a3, a4, a5, a6, a7])]
      · rw [tick_regs, c10 q hq, tick_regs, tr q hq]
      · rw [tick_ptrs, c5 530 (by decide) (by decide) (by decide) (by decide) (by decide), tick_ptrs, t530]
      · rw [tick_ptrs, c6, tick_ptrs, t531]; push_cast; ring
      · rw [tick_ptrs, c7, tick_ptrs, t532]; push_cast; ring
      · rw [tick_ptrs, c5 533 (by decide) (by decide) (by decide) (by decide) (by decide), tick_ptrs, t533]
      · rw [tick_ptrs, c8, tick_ptrs, t534]; push_cast; ring
      · rw [tick_ptrs, c9, tick_ptrs, t535]; push_cast; ring
      · show cpx ((updI.fin (tick t)).core.regs 545) ((updI.fin (tick t)).core.regs 546) = _
        rw [c11, tick_regs, tsum, Finset.sum_range_succ, eA]
        congr 1
        simp only [tick_mem, tick_ptrs, tm, t532, t534, rS, rK0, rK1, rC0, rC1, term]
        rw [← hκ (τ w i) hτi.2]
        simp only [cAt]
    · obtain ⟨tT, ⟨ti, tO, td, tm, tp, tr, t530, t531, t532, t533, t534, t535, tsum⟩, rfl⟩ := hu
      refine Runs.ins_le (i := .core (.store 530 545)) trivial ?_ (c := 4) (by omega)
      refine Runs.ins_le (i := .core (.pinc 530)) trivial ?_ (c := 3) (by omega)
      refine Runs.ins_le (i := .core (.store 530 546)) trivial ?_ (c := 2) (by omega)
      refine Runs.ins_le (i := .core (.pinc 530)) trivial ?_ (c := 1) (by omega)
      refine Runs.ins (i := .core (.pinc 533)) trivial ?_
      simp only [ains_store, ains_pinc, tick_eq, Function.update_self]
      rw [t530, tm]
      refine ⟨ti, tO, td, fun q hq => ?_, fun q hq => tr q hq, ?_, ?_, ?_, ?_, fun a ha => ?_, fun w' hw' => ?_⟩
      · simp only [updPtrs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hq
        simp [Function.update_apply, a1, a4, tp q (by simp [updPtrs, a1, a2, a3, a4, a5, a6, a7])]
      · simp [Function.update_apply, t530]; push_cast; ring
      · simp [Function.update_apply, t531]; push_cast; ring
      · simp [Function.update_apply, t532]; push_cast; ring
      · simp [Function.update_apply, t533]
      · dsimp only
        rw [upd2_ne (by push_cast at ha; omega) (by push_cast at ha; omega)]
        exact smo a (by push_cast at ha ⊢; omega)
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.1 hw' with h | h
        · rw [upd2_cAt_ne (by omega)]
          exact smw w' h
        · subst h
          rw [upd2_cAt, ← tsum]
  · obtain ⟨sT, ⟨si, so, sd, sp, sr, -, -, -, -, smo, smw⟩, rfl⟩ := hu
    refine ⟨si, so, sd, fun q hq => by rw [tick_ptrs, sp q hq], fun q hq => by rw [tick_regs, sr q hq],
      fun a ha => by rw [tick_mem, smo a ha], fun w hw => by rw [tick_mem, smw w hw]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_eq (nc zc : ℕ → ℂ) (j : ℕ) :
    qcoef nc zc j = nc j - ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) := by
  rw [qcoef, Finset.sum_range (fun i => qcoef nc zc i * zc (j - i))]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qInner_noLoop : qInner.NoLoop := by simp [qInner, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qInner_steps (y : MState) : qInner.steps y ≤ 19 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [qInner, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qInner_fin (y : MState) :
    let u := qInner.fin y
    let a := cpx (y.core.mem (y.core.ptrs 544)) (y.core.mem (y.core.ptrs 544 + 1))
    let z := cpx (y.core.mem (y.core.ptrs 545)) (y.core.mem (y.core.ptrs 545 + 1))
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 544 → q ≠ 545 → q ≠ 546 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 544 = y.core.ptrs 544 + 2 ∧ u.core.ptrs 545 = y.core.ptrs 545 - 2 ∧
    u.core.ptrs 546 = y.core.ptrs 546 + 1 ∧
    (∀ q, q ∉ ({547, 548, 560, 561, 562, 563, 564, 565} : Finset ℕ) → u.core.regs q = y.core.regs q) ∧
    cpx (u.core.regs 547) (u.core.regs 548) = cpx (y.core.regs 547) (y.core.regs 548) - a * z := by
  intro u a z
  have E : u = qInner.fin y := rfl
  simp only [qInner, sq, Stmt2.fin, pin, pde, rad, rsu, rmu, rld] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h1 h2 h3; rw [E]; simp [Function.update_apply, h1, h2, h3]
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hq
    rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8]
  · apply Complex.ext <;> rw [E] <;> simp [Function.update_apply, cpx, a, z] <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qBody_eq : qBody = .seq (rld 547 540) (.seq (pin 540) (.seq (rld 548 540) (.seq (pin 540)
    (.seq (pcp 544 511) (.seq (pcp 545 542) (.seq (ps 546 0) (.seq (.loop 543 546 qInner) qTail))))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qTail_noLoop : qTail.NoLoop := by simp [qTail, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qTail_steps (y : MState) : qTail.steps y ≤ 9 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [qTail, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qTail_fin (y : MState) :
    let u := qTail.fin y
    let w := y.core.ptrs 541
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    u.core.mem = Function.update (Function.update y.core.mem w (y.core.regs 547)) (w + 1) (y.core.regs 548) ∧
    (∀ q, q ≠ 541 → q ≠ 542 → q ≠ 543 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 541 = w + 2 ∧ u.core.ptrs 542 = y.core.ptrs 542 + 2 ∧ u.core.ptrs 543 = y.core.ptrs 543 + 1 ∧
    (∀ q, q ≠ 545 → q ≠ 546 → u.core.regs q = y.core.regs q) ∧
    cpx (u.core.regs 545) (u.core.regs 546) = cpx (y.core.regs 545) (y.core.regs 546) +
      cpx (y.core.regs 547) (y.core.regs 548) := by
  intro u w
  have E : u = qTail.fin y := rfl
  simp only [qTail, sq, Stmt2.fin, pin, rad, rst] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [E]; simp [Function.update_apply, w]
  · intro q h1 h2 h3; rw [E]; simp [Function.update_apply, h1, h2, h3]
  · rw [E]; simp [Function.update_apply, w]; ring
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]
  · intro q h1 h2; rw [E]; simp [Function.update_apply, h1, h2]
  · apply Complex.ext <;> rw [E] <;> simp [Function.update_apply, cpx]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem TMq_run (y : MState) (m : ℕ) (nc zc : ℕ → ℂ) (h502 : y.core.ptrs 502 = m)
    (hn : ∀ j < m, cAt y.core.mem (y.core.ptrs 509 + 2 * j) = nc j)
    (hz : ∀ j < m, cAt y.core.mem (y.core.ptrs 510 + 2 * j) = zc j)
    (hdisj : ∀ a, y.core.ptrs 511 ≤ a → a < y.core.ptrs 511 + 2 * m →
      (a < y.core.ptrs 509 ∨ y.core.ptrs 509 + 2 * m ≤ a) ∧
      (a < y.core.ptrs 510 ∨ y.core.ptrs 510 + 2 * m ≤ a)) :
    Runs TMq y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ qPtrs → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ qRegs → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < y.core.ptrs 511 ∨ y.core.ptrs 511 + 2 * m ≤ a) → u.core.mem a = y.core.mem a) ∧
      (∀ j < m, cAt u.core.mem (y.core.ptrs 511 + 2 * j) = LindbladStructLearn.Gibbs.qcoef nc zc j) ∧
      cpx (u.core.regs 545) (u.core.regs 546) = ∑ j ∈ Finset.range m, LindbladStructLearn.Gibbs.qcoef nc zc j)
      (m * (m * 21 + 19) + 7) := by
  classical
  set MN := y.core.ptrs 509 with hMN
  set MZ := y.core.ptrs 510 with hMZ
  set AC := y.core.ptrs 511 with hAC
  let qc := LindbladStructLearn.Gibbs.qcoef nc zc
  
  let Inv : ℕ → MState → Prop := fun j s => s.intMem = y.intMem ∧ s.output = y.output ∧
      s.durations = y.durations ∧ (∀ q, q ∉ qPtrs → s.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ qRegs → s.core.regs q = y.core.regs q) ∧
      (∀ a, (a < AC ∨ AC + 2 * (j : ℤ) ≤ a) → s.core.mem a = y.core.mem a) ∧
      (∀ i < j, cAt s.core.mem (AC + 2 * i) = qc i) ∧
      s.core.ptrs 540 = MN + 2 * j ∧ s.core.ptrs 541 = AC + 2 * j ∧ s.core.ptrs 542 = MZ + 2 * j ∧
      s.core.ptrs 543 = j ∧
      cpx (s.core.regs 545) (s.core.regs 546) = ∑ i ∈ Finset.range j, qc i
  have hrd : ∀ (j : ℕ) (mem : ℤ → ℝ), j ≤ m → (∀ a, (a < AC ∨ AC + 2 * (j : ℤ) ≤ a) → mem a = y.core.mem a) →
      (∀ k < m, cAt mem (MN + 2 * k) = nc k) ∧ (∀ k < m, cAt mem (MZ + 2 * k) = zc k) := by
    intro j mem hj hmem
    have hout : ∀ a : ℤ, ∀ k < m, ((MN + 2 * (k : ℤ) ≤ a ∧ a ≤ MN + 2 * k + 1) ∨
        (MZ + 2 * (k : ℤ) ≤ a ∧ a ≤ MZ + 2 * k + 1)) → mem a = y.core.mem a := by
      intro a k hk ha
      refine hmem a ?_
      by_contra hc
      push_neg at hc
      have := hdisj a hc.1 (by omega)
      omega
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [← hn k hk]; unfold cAt
      rw [hout _ k hk (by omega), hout _ k hk (by omega)]
    · rw [← hz k hk]; unfold cAt
      rw [hout _ k hk (by omega), hout _ k hk (by omega)]
  have hloop := Runs.forLoop (x := 502) (y := 543) (b := qBody) Inv m (m * 21 + 17)
    (fun j s hs => ⟨by rw [hs.2.2.2.1 502 (by decide), h502], hs.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun j hj s hs => by
      obtain ⟨si, so, sd, sp, sr, sm, sa, s540, s541, s542, s543, ssum⟩ := hs
      obtain ⟨hN, hZ⟩ := hrd j s.core.mem hj.le sm
      refine Runs.mono ?_ (fun _ h => h) (show j * 21 + 17 ≤ m * 21 + 17 by omega)
      rw [qBody_eq]
      refine Runs.ins_le (i := .core (.load 547 540)) trivial ?_ (c := 6 + ((j * (19 + 2) + 1) + 9)) (by omega)
      refine Runs.ins_le (i := .core (.pinc 540)) trivial ?_ (c := 5 + ((j * (19 + 2) + 1) + 9)) (by omega)
      refine Runs.ins_le (i := .core (.load 548 540)) trivial ?_ (c := 4 + ((j * (19 + 2) + 1) + 9)) (by omega)
      refine Runs.ins_le (i := .core (.pinc 540)) trivial ?_ (c := 3 + ((j * (19 + 2) + 1) + 9)) (by omega)
      refine Runs.ins_le (i := .core (.pcopy 544 511)) trivial ?_ (c := 2 + ((j * (19 + 2) + 1) + 9)) (by omega)
      refine Runs.ins_le (i := .core (.pcopy 545 542)) trivial ?_ (c := 1 + ((j * (19 + 2) + 1) + 9)) (by omega)
      refine Runs.ins_le (i := .core (.pset 546 0)) trivial ?_ (c := ((j * (19 + 2) + 1) + 9)) (by omega)
      set t7 := ains (.core (.pset 546 0)) (ains (.core (.pcopy 545 542)) (ains (.core (.pcopy 544 511))
        (ains (.core (.pinc 540)) (ains (.core (.load 548 540)) (ains (.core (.pinc 540))
          (ains (.core (.load 547 540)) (tick s))))))) with ht7
      have t7i : t7.intMem = y.intMem := by rw [ht7]; simp [si]
      have t7o : t7.output = y.output := by rw [ht7]; simp [so]
      have t7d : t7.durations = y.durations := by rw [ht7]; simp [sd]
      have t7m : t7.core.mem = s.core.mem := by rw [ht7]; simp
      have t7p : ∀ q, q ≠ 540 → q ≠ 544 → q ≠ 545 → q ≠ 546 → t7.core.ptrs q = s.core.ptrs q := by
        intro q a1 a2 a3 a4; rw [ht7]; simp [Function.update_apply, a1, a2, a3, a4]
      have t7_540 : t7.core.ptrs 540 = MN + 2 * j + 2 := by
        rw [ht7]; simp [Function.update_apply, s540]; ring
      have t7_544 : t7.core.ptrs 544 = AC := by
        rw [ht7]; simp [Function.update_apply, sp 511 (by decide), AC]
      have t7_545 : t7.core.ptrs 545 = MZ + 2 * j := by rw [ht7]; simp [Function.update_apply, s542]
      have t7_546 : t7.core.ptrs 546 = 0 := by rw [ht7]; simp
      have t7r : ∀ q, q ≠ 547 → q ≠ 548 → t7.core.regs q = s.core.regs q := by
        intro q a1 a2; rw [ht7]; simp [Function.update_apply, a1, a2]
      have t7n : cpx (t7.core.regs 547) (t7.core.regs 548) = nc j := by
        rw [← hN j hj]; rw [ht7]; simp [Function.update_apply, cAt, s540]
      let Inv' : ℕ → MState → Prop := fun i t => t.intMem = y.intMem ∧ t.output = y.output ∧
          t.durations = y.durations ∧ t.core.mem = s.core.mem ∧
          (∀ q, q ≠ 544 → q ≠ 545 → q ≠ 546 → t.core.ptrs q = t7.core.ptrs q) ∧
          (∀ q, q ∉ ({547, 548, 560, 561, 562, 563, 564, 565} : Finset ℕ) → t.core.regs q = t7.core.regs q) ∧
          t.core.ptrs 544 = AC + 2 * i ∧ t.core.ptrs 545 = MZ + 2 * j - 2 * i ∧ t.core.ptrs 546 = i ∧
          cpx (t.core.regs 547) (t.core.regs 548) = nc j - ∑ i' ∈ Finset.range i, qc i' * zc (j - i')
      have hin := Runs.forLoop (x := 543) (y := 546) (b := qInner) Inv' j 19
        (fun i t ht => ⟨by rw [ht.2.2.2.2.1 543 (by decide) (by decide) (by decide),
          t7p 543 (by decide) (by decide) (by decide) (by decide), s543], ht.2.2.2.2.2.2.2.2.1⟩)
        (fun i hi t ht => by
          obtain ⟨ti, tou, td, tm, tp, tr, t544, t545, t546, tsum⟩ := ht
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := qInner_fin (tick t)
          refine Runs.of_fin qInner_noLoop ?_ (qInner_steps _)
          refine ⟨by rw [tick_intMem, c1, tick_intMem, ti], by simp only [tick] at c3 ⊢; rw [c3, tou],
            by simp only [tick] at c4 ⊢; rw [c4, td], by rw [tick_mem, c2, tick_mem, tm],
            fun q a b c => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩
          · rw [tick_ptrs, c5 q a b c, tick_ptrs, tp q a b c]
          · rw [tick_regs, c9 q hq, tick_regs, tr q hq]
          · rw [tick_ptrs, c6, tick_ptrs, t544]; push_cast; ring
          · rw [tick_ptrs, c7, tick_ptrs, t545]; push_cast; ring
          · rw [tick_ptrs, c8, tick_ptrs, t546]; push_cast; ring
          · show cpx ((qInner.fin (tick t)).core.regs 547) ((qInner.fin (tick t)).core.regs 548) = _
            rw [c10, tick_regs, tsum, Finset.sum_range_succ]
            have ha : cpx ((tick t).core.mem ((tick t).core.ptrs 544)) ((tick t).core.mem ((tick t).core.ptrs 544 + 1))
                = qc i := by
              rw [← sa i hi]; simp only [tick_mem, tick_ptrs, tm, t544, cAt]
            have hzz : cpx ((tick t).core.mem ((tick t).core.ptrs 545)) ((tick t).core.mem ((tick t).core.ptrs 545 + 1))
                = zc (j - i) := by
              rw [← hZ (j - i) (by omega)]; simp only [tick_mem, tick_ptrs, tm, t545, cAt]
              have : MZ + 2 * (j : ℤ) - 2 * i = MZ + 2 * ((j - i : ℕ) : ℤ) := by push_cast [hi.le]; ring
              rw [this]
            rw [ha, hzz]; ring) t7 ⟨t7i, t7o, t7d, t7m, fun q _ _ _ => rfl, fun q _ => rfl, by rw [t7_544]; ring,
              by rw [t7_545]; ring, by rw [t7_546]; simp, by rw [t7n]; simp⟩
      refine Runs.seq_le hin (fun s' hs' => ?_) (c2 := 9) le_rfl
      obtain ⟨tT, ⟨ti, tou, td, tm, tp, tr, t544, t545, t546, tsum⟩, rfl⟩ := hs'
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := qTail_fin (tick tT)
      refine Runs.of_fin qTail_noLoop ?_ (qTail_steps _)
      have w541 : (tick tT).core.ptrs 541 = AC + 2 * j := by
        rw [tick_ptrs, tp 541 (by decide) (by decide) (by decide), t7p 541 (by decide) (by decide) (by decide)
          (by decide), s541]
      rw [w541] at c4 c6
      refine ⟨by rw [tick_intMem, c1, tick_intMem, ti], by simp only [tick] at c2 ⊢; rw [c2, tou],
        by simp only [tick] at c3 ⊢; rw [c3, td], fun q hq => ?_, fun q hq => ?_, fun a ha => ?_,
        fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : q ≠ 540 ∧ q ≠ 541 ∧ q ≠ 542 ∧ q ≠ 543 ∧ q ≠ 544 ∧ q ≠ 545 ∧ q ≠ 546 := by
          simp only [qPtrs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; tauto
        obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := this
        rw [tick_ptrs, c5 q a1 a2 a3, tick_ptrs, tp q a4 a5 a6, t7p q a0 a4 a5 a6, sp q hq]
      · have : q ≠ 545 ∧ q ≠ 546 ∧ q ≠ 547 ∧ q ≠ 548 ∧ q ∉ ({547, 548, 560, 561, 562, 563, 564, 565} : Finset ℕ) := by
          simp only [qRegs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢; tauto
        obtain ⟨a0, a1, a2, a3, a4⟩ := this
        rw [tick_regs, c9 q a0 a1, tick_regs, tr q a4, t7r q a2 a3, sr q hq]
      · rw [tick_mem, c4, Function.update_of_ne (by push_cast at ha; omega),
          Function.update_of_ne (by push_cast at ha; omega), tick_mem, tm, sm a (by push_cast at ha; omega)]
      · rw [tick_mem, c4]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [← sa i hi]; unfold cAt
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), tick_mem, tm]
        · unfold cAt
          rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
          show cpx ((tick tT).core.regs 547) ((tick tT).core.regs 548) = _
          rw [tick_regs, tsum]; exact (LindbladStructLearn.Gibbs.qcoef_eq nc zc _).symm
      · rw [tick_ptrs, c5 540 (by decide) (by decide) (by decide), tick_ptrs,
          tp 540 (by decide) (by decide) (by decide), t7_540]; push_cast; ring
      · rw [tick_ptrs, c6]; push_cast; ring
      · rw [tick_ptrs, c7, tick_ptrs, tp 542 (by decide) (by decide) (by decide),
          t7p 542 (by decide) (by decide) (by decide) (by decide), s542]; push_cast; ring
      · rw [tick_ptrs, c8, tick_ptrs, tp 543 (by decide) (by decide) (by decide),
          t7p 543 (by decide) (by decide) (by decide) (by decide), s543]; push_cast; ring
      · show cpx ((qTail.fin (tick tT)).core.regs 545) ((qTail.fin (tick tT)).core.regs 546) = _
        rw [c10, tick_regs, tr 545 (by decide), tr 546 (by decide), t7r 545 (by decide) (by decide),
          t7r 546 (by decide) (by decide), ssum, tsum, Finset.sum_range_succ]
        show _ = _ + LindbladStructLearn.Gibbs.qcoef nc zc j
        rw [LindbladStructLearn.Gibbs.qcoef_eq nc zc j])
  unfold TMq; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 540 509)) trivial ?_ (c := 5 + (m * (m * 21 + 17 + 2) + 1)) (by nlinarith)
  refine Runs.ins_le (i := .core (.pcopy 541 511)) trivial ?_ (c := 4 + (m * (m * 21 + 17 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 542 510)) trivial ?_ (c := 3 + (m * (m * 21 + 17 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 543 0)) trivial ?_ (c := 2 + (m * (m * 21 + 17 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 545 0)) trivial ?_ (c := 1 + (m * (m * 21 + 17 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 546 0)) trivial ?_ (c := (m * (m * 21 + 17 + 2) + 1)) (by omega)
  refine Runs.mono (hloop _ ⟨?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_, fun a _ => ?_, fun i hi => absurd hi (by omega),
    ?_, ?_, ?_, ?_, ?_⟩) (fun u hu => ?_) le_rfl
  · simp
  · simp
  · simp
  · have : q ≠ 540 ∧ q ≠ 541 ∧ q ≠ 542 ∧ q ≠ 543 := by
      simp only [qPtrs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; tauto
    simp [Function.update_apply, this.1, this.2.1, this.2.2.1, this.2.2.2]
  · have : q ≠ 545 ∧ q ≠ 546 := by
      simp only [qRegs, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; tauto
    simp [Function.update_apply, this.1, this.2]
  · simp
  · simp [Function.update_apply, MN]
  · simp [Function.update_apply, AC]
  · simp [Function.update_apply, MZ]
  · simp [Function.update_apply]
  · simp [Function.update_apply, cpx]; rfl
  · obtain ⟨sT, ⟨si, so, sd, sp, sr, sm, sa, -, -, -, -, ssum⟩, rfl⟩ := hu
    exact ⟨si, so, sd, fun q hq => by rw [tick_ptrs, sp q hq], fun q hq => by rw [tick_regs, sr q hq],
      fun a ha => by rw [tick_mem, sm a ha], fun j hj => by rw [tick_mem, sa j hj],
      by rw [tick_regs, ssum]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma storeMom_noLoop : storeMom.NoLoop := by simp [storeMom, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma storeMom_steps (y : MState) : storeMom.steps y ≤ 12 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [storeMom, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma storeMom_fin (y : MState) (hd : y.core.ptrs 527 + 1 < y.core.ptrs 526 ∨ y.core.ptrs 526 + 1 < y.core.ptrs 527) :
    let u := storeMom.fin y
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 526 → q ≠ 527 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 526 = y.core.ptrs 526 + 2 ∧ u.core.ptrs 527 = y.core.ptrs 527 + 2 ∧
    (∀ q, q ≠ 532 → u.core.regs q = y.core.regs q) ∧
    (∀ a, a ≠ y.core.ptrs 526 → a ≠ y.core.ptrs 526 + 1 → a ≠ y.core.ptrs 527 → a ≠ y.core.ptrs 527 + 1 →
      u.core.mem a = y.core.mem a) ∧
    cAt u.core.mem (y.core.ptrs 526) = cpx (y.core.regs 550) (y.core.regs 551) * (y.core.regs 540 : ℂ) ∧
    cAt u.core.mem (y.core.ptrs 527) = cpx (y.core.regs 552) (y.core.regs 553) * (y.core.regs 540 : ℂ) := by
  intro u
  have E : u = storeMom.fin y := rfl
  simp only [storeMom, sq, Stmt2.fin, pin, rst, rmu] at E
  have n1 : y.core.ptrs 527 ≠ y.core.ptrs 526 := by omega
  have n2 : y.core.ptrs 527 ≠ y.core.ptrs 526 + 1 := by omega
  have n3 : y.core.ptrs 527 + 1 ≠ y.core.ptrs 526 := by omega
  have n4 : y.core.ptrs 527 + 1 ≠ y.core.ptrs 526 + 1 := by omega
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h1 h2; rw [E]; simp [Function.update_apply, h1, h2]
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]; ring
  · intro q hq; rw [E]; simp [Function.update_apply, hq]
  · intro a h1 h2 h3 h4; rw [E]; simp [Function.update_apply, h1, h2, h3, h4]
  · apply Complex.ext <;> rw [E] <;> simp [cAt, cpx, Function.update_apply, n1, n2, n3, n4, Ne.symm n1,
      Ne.symm n2, Ne.symm n3, Ne.symm n4]
  · apply Complex.ext <;> rw [E] <;> simp [cAt, cpx, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma jTail_noLoop : jTail.NoLoop := by simp [jTail, swapK, fUpd, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma jTail_steps (y : MState) : jTail.steps y ≤ 6 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [jTail, swapK, fUpd, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma jTail_fin (y : MState) :
    let u := jTail.fin y
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧ u.core.mem = y.core.mem ∧
    (∀ q, q ≠ 503 → q ≠ 504 → q ≠ 522 → q ≠ 537 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 503 = y.core.ptrs 504 ∧ u.core.ptrs 504 = y.core.ptrs 503 ∧
    u.core.ptrs 522 = y.core.ptrs 522 + 1 ∧
    (∀ q, q ≠ 540 → q ≠ 541 → u.core.regs q = y.core.regs q) ∧
    u.core.regs 541 = y.core.regs 541 + y.core.regs 542 ∧
    u.core.regs 540 = y.core.regs 540 / (y.core.regs 541 + y.core.regs 542) := by
  intro u
  have E : u = jTail.fin y := rfl
  simp only [jTail, swapK, fUpd, sq, Stmt2.fin, pin, pcp, rad, rdi] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h1 h2 h3 h4; rw [E]; simp [Function.update_apply, h1, h2, h3, h4]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply]
  · intro q h1 h2; rw [E]; simp [Function.update_apply, h1, h2]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply]
end LindbladStructLearn.Mach.B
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
set_option maxHeartbeats 1000000 in
theorem jBody_run (y0 : MState) (l N m : ℕ) (τ : ℕ → ℕ → ℕ) (hlay : TMLay y0 l N m)
    (h500 : y0.core.ptrs 500 = l) (h501 : y0.core.ptrs 501 = N)
    (hτ : ∀ w < N, ∀ i < l, y0.intMem (y0.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N)
    (j : ℕ) (hj : j < m) (s : MState) (hs : TMInv y0 l N m τ j s) :
    Runs jBodyT s (TMInv y0 l N m τ (j + 1)) (N * (l * 25 + 43) + 31) := by
  obtain ⟨si, so, sd, sp, s503, s504, s522, s526, s527, sr, s540, s541, s542, smem, sk, smn⟩ := hs
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := hlay
  have spv : ∀ q, q ∉ mainPtrs → s.core.ptrs q = y0.core.ptrs q := sp
  have hN : s.core.ptrs 501 = N := by rw [spv 501 (by decide), h501]
  show Runs (.seq momLoop (.seq storeMom (.seq updLoop jTail))) _ _ _
  refine Runs.seq_le (momLoop_run s N hN) (fun s1 h1 => ?_) (c2 := 12 + (N * (l * 25 + 12) + 5) + 6)
    (by nlinarith)
  obtain ⟨t1i, t1m, t1o, t1d, t1p, t1r, t1n, t1z⟩ := h1
  refine Runs.seq_le ((Runs.fin storeMom_noLoop s1).mono (fun _ h => h) (storeMom_steps s1))
    (fun s2 h2 => ?_) (c2 := (N * (l * 25 + 12) + 5) + 6) le_rfl
  subst h2
  have p526 : s1.core.ptrs 526 = y0.core.ptrs 509 + 2 * j := by rw [t1p 526 (by decide) (by decide) (by decide), s526]
  have p527 : s1.core.ptrs 527 = y0.core.ptrs 510 + 2 * j := by rw [t1p 527 (by decide) (by decide) (by decide), s527]
  obtain ⟨u2i, u2o, u2d, u2p, u2526, u2527, u2r, u2m, u2n, u2z⟩ := storeMom_fin s1 (by
    rw [p526, p527]; right; push_cast at *; omega)
  set s2 := storeMom.fin s1 with hs2
  have q2 : ∀ q, q ∉ mainPtrs → s2.core.ptrs q = y0.core.ptrs q := by
    intro q hq
    have h526 : q ≠ 526 := by rintro rfl; exact hq (by decide)
    have h527 : q ≠ 527 := by rintro rfl; exact hq (by decide)
    have h523 : q ≠ 523 := by rintro rfl; exact hq (by decide)
    have h524 : q ≠ 524 := by rintro rfl; exact hq (by decide)
    have h525 : q ≠ 525 := by rintro rfl; exact hq (by decide)
    rw [u2p q h526 h527, t1p q h523 h524 h525, spv q hq]
  have q503 : s2.core.ptrs 503 = s.core.ptrs 503 := by
    rw [u2p 503 (by decide) (by decide), t1p 503 (by decide) (by decide) (by decide)]
  have q504 : s2.core.ptrs 504 = s.core.ptrs 504 := by
    rw [u2p 504 (by decide) (by decide), t1p 504 (by decide) (by decide) (by decide)]
  have hNl : (0 : ℤ) ≤ N * l := by positivity
  have hAB : (s.core.ptrs 503 = y0.core.ptrs 503 ∧ s.core.ptrs 504 = y0.core.ptrs 504) ∨
      (s.core.ptrs 503 = y0.core.ptrs 504 ∧ s.core.ptrs 504 = y0.core.ptrs 503) := by
    by_cases hev : Even j
    · left; simp only [hev, if_true] at s503 s504; exact ⟨s503, s504⟩
    · right; simp only [hev, if_false] at s503 s504; exact ⟨s503, s504⟩
  
  have m2 : ∀ a, a ≠ y0.core.ptrs 509 + 2 * j → a ≠ y0.core.ptrs 509 + 2 * j + 1 →
      a ≠ y0.core.ptrs 510 + 2 * j → a ≠ y0.core.ptrs 510 + 2 * j + 1 → s2.core.mem a = s.core.mem a := by
    intro a h1 h2 h3 h4
    rw [u2m a (by rw [p526]; exact h1) (by rw [p526]; exact h2) (by rw [p527]; exact h3) (by rw [p527]; exact h4), t1m]
  have hτ2 : ∀ w < N, ∀ i < l, s2.intMem (s2.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N := by
    rw [u2i, t1i, si, q2 506 (by decide)]; exact hτ
  have hκ2 : ∀ v < N, cAt s2.core.mem (s2.core.ptrs 503 + 2 * v) = kMy y0 l τ j v := by
    intro v hv
    rw [q503, ← sk v hv]
    have hv' : (v : ℤ) < N := by exact_mod_cast hv
    refine cAt_congr (m2 _ ?_ ?_ ?_ ?_) (m2 _ ?_ ?_ ?_ ?_) <;> rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;> omega
  have hdisj2 : ∀ a, s2.core.ptrs 504 ≤ a → a < s2.core.ptrs 504 + 2 * N →
      (a < s2.core.ptrs 503 ∨ s2.core.ptrs 503 + 2 * N ≤ a) ∧
      (a < s2.core.ptrs 507 ∨ s2.core.ptrs 507 + N * l ≤ a) ∧
      (a < s2.core.ptrs 508 ∨ s2.core.ptrs 508 + 2 * l ≤ a) := by
    intro a h1 h2
    rw [q2 507 (by decide), q2 508 (by decide), q503]
    rw [q504] at h1 h2
    rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;> rw [e2] at h1 h2 <;> omega
  have h500' : s2.core.ptrs 500 = l := by rw [q2 500 (by decide), h500]
  have h501' : s2.core.ptrs 501 = N := by rw [q2 501 (by decide), h501]
  refine Runs.seq_le (updLoop_run s2 l N τ (kMy y0 l τ j) h500' h501' hτ2 hκ2 hdisj2) (fun s3 h3 => ?_)
    (c2 := 6) le_rfl
  obtain ⟨u3i, u3o, u3d, u3p, u3r, u3m, u3k⟩ := h3
  refine Runs.of_fin jTail_noLoop ?_ (jTail_steps _)
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := jTail_fin s3
  have q3 : ∀ q, q ∉ mainPtrs → s3.core.ptrs q = y0.core.ptrs q := by
    intro q hq
    have : q ∉ updPtrs := by
      intro h; apply hq; simp only [updPtrs, mainPtrs, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
    rw [u3p q this, q2 q hq]
  have r3 : ∀ q, q ∉ mainRegs → s3.core.regs q = y0.core.regs q := by
    intro q hq
    have h1 : q ∉ updRegs := by
      intro h; apply hq; simp only [updRegs, mainRegs, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
    have h2 : q ≠ 532 := by rintro rfl; exact hq (by decide)
    have h3 : q ∉ momTmp := by
      intro h; apply hq; simp only [momTmp, mainRegs, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
    rw [u3r q h1, u2r q h2, t1r q h3, sr q hq]
  have r3' : ∀ q, q ∈ ({540, 541, 542} : Finset ℕ) → s3.core.regs q = s.core.regs q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    have h1 : q ∉ updRegs := by simp only [updRegs, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : q ≠ 532 := by omega
    have h3 : q ∉ momTmp := by simp only [momTmp, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [u3r q h1, u2r q h2, t1r q h3]
  have p3 : ∀ q, q ∈ ({503, 504, 522} : Finset ℕ) → s3.core.ptrs q = s.core.ptrs q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    have h1 : q ∉ updPtrs := by simp only [updPtrs, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [u3p q h1, u2p q (by omega) (by omega), t1p q (by omega) (by omega) (by omega)]
  have m3 : ∀ a, (a < s.core.ptrs 504 ∨ s.core.ptrs 504 + 2 * N ≤ a) → s3.core.mem a = s2.core.mem a := by
    intro a ha; exact u3m a (by rw [q504]; exact ha)
  have hNm : (0 : ℤ) ≤ N := by positivity
  have hjm : (j : ℤ) < m := by exact_mod_cast hj
  refine ⟨by rw [v1, u3i, u2i, t1i, si], by rw [v2, u3o, u2o, t1o, so], by rw [v3, u3d, u2d, t1d, sd],
    fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, fun a ha1 ha2 => ?_, fun v hv => ?_,
    fun i hi => ?_⟩
  · have h1 : q ≠ 503 := by rintro rfl; exact hq (by decide)
    have h2 : q ≠ 504 := by rintro rfl; exact hq (by decide)
    have h3 : q ≠ 522 := by rintro rfl; exact hq (by decide)
    have h4 : q ≠ 537 := by rintro rfl; exact hq (by decide)
    rw [v5 q h1 h2 h3 h4, q3 q hq]
  · rw [v6, p3 504 (by simp), s504]; by_cases hev : Even j <;> simp [hev, Nat.even_add_one]
  · rw [v7, p3 503 (by simp), s503]; by_cases hev : Even j <;> simp [hev, Nat.even_add_one]
  · rw [v8, p3 522 (by simp), s522]; push_cast; ring
  · rw [v5 526 (by decide) (by decide) (by decide) (by decide), u3p 526 (by decide), u2526, p526]; push_cast; ring
  · rw [v5 527 (by decide) (by decide) (by decide) (by decide), u3p 527 (by decide), u2527, p527]; push_cast; ring
  · have h1 : q ≠ 540 := by rintro rfl; exact hq (by decide)
    have h2 : q ≠ 541 := by rintro rfl; exact hq (by decide)
    rw [v9 q h1 h2, r3 q hq]
  · rw [v11, r3' 540 (by simp), r3' 541 (by simp), r3' 542 (by simp), s540, s541, s542, Nat.factorial_succ]
    push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [v10, r3' 541 (by simp), r3' 542 (by simp), s541, s542]; push_cast; ring
  · rw [v9 542 (by decide) (by decide), r3' 542 (by simp), s542]
  · rw [v4, m3 a (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega),
      m2 a (by omega) (by omega) (by omega) (by omega), smem a ha1 ha2]
  · rw [v4, v6, p3 504 (by simp), ← q504, u3k v hv]
    show _ = ∑ i ∈ Finset.range l, cC y0 i * (sG y0 l v i : ℂ) * kMy y0 l τ j (τ v i)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℤ) < l := by exact_mod_cast Finset.mem_range.1 hi
    have hv' : (v : ℤ) < N := by exact_mod_cast hv
    have hvl0 : (0 : ℤ) ≤ v * l := by positivity
    have hvl : (v : ℤ) * l + i < N * l := by
      have h := mul_le_mul_of_nonneg_right (show (v : ℤ) + 1 ≤ N by omega) (show (0 : ℤ) ≤ l by positivity)
      linarith
    have e1 : cAt s2.core.mem (s2.core.ptrs 508 + 2 * i) = cC y0 i := by
      rw [q2 508 (by decide), cC]
      refine cAt_congr ?_ ?_
      · rw [m2 _ (by omega) (by omega) (by omega) (by omega), smem _ (by omega) (by omega)]
      · rw [m2 _ (by omega) (by omega) (by omega) (by omega), smem _ (by omega) (by omega)]
    have e2 : s2.core.mem (s2.core.ptrs 507 + v * l + i) = sG y0 l v i := by
      rw [q2 507 (by decide), sG, m2 _ (by omega) (by omega) (by omega) (by omega), smem _ (by omega) (by omega)]
    rw [e1, e2]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hi' : (i : ℤ) < j := by exact_mod_cast hi
      obtain ⟨a1, a2⟩ := smn i hi
      refine ⟨?_, ?_⟩
      · rw [← a1, v4]; refine cAt_congr ?_ ?_
        · rw [m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega), m2 _ (by omega) (by omega) (by omega) (by omega)]
        · rw [m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega), m2 _ (by omega) (by omega) (by omega) (by omega)]
      · rw [← a2, v4]; refine cAt_congr ?_ ?_
        · rw [m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega),
            m2 (y0.core.ptrs 510 + 2 * i) (by omega) (by omega) (by omega) (by omega)]
        · rw [m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega),
            m2 (y0.core.ptrs 510 + 2 * i + 1) (by omega) (by omega) (by omega) (by omega)]
    · have e540 : s1.core.regs 540 = ((i.factorial : ℝ))⁻¹ := by
        rw [t1r 540 (by decide), s540]
      have e505 : s.core.ptrs 505 = y0.core.ptrs 505 := spv 505 (by decide)
      have hTT : ∀ v < N, cAt s.core.mem (s.core.ptrs 505 + 4 * v + 2) = cAt y0.core.mem (y0.core.ptrs 505 + 4 * v + 2) ∧
          cAt s.core.mem (s.core.ptrs 505 + 4 * v) = cAt y0.core.mem (y0.core.ptrs 505 + 4 * v) := by
        intro v hv
        have hv' : (v : ℤ) < N := by exact_mod_cast hv
        rw [e505]
        exact ⟨cAt_congr (smem _ (by omega) (by omega)) (smem _ (by omega) (by omega)),
          cAt_congr (smem _ (by omega) (by omega)) (smem _ (by omega) (by omega))⟩
      have hm1 : (i : ℤ) < m := hjm
      refine ⟨?_, ?_⟩
      · rw [v4, cAt_congr (m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega))
          (m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega)), ← p526, u2n, t1n, e540, momN, ncM]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [sk v (Finset.mem_range.1 hv), (hTT v (Finset.mem_range.1 hv)).1]
      · rw [v4, cAt_congr (m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega))
          (m3 _ (by rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega)), ← p527, u2z, t1z, e540, momZ, zcM]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [sk v (Finset.mem_range.1 hv), (hTT v (Finset.mem_range.1 hv)).2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma clrA18_noLoop : clrA18.NoLoop := by simp [clrA18, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma clrA18_steps (y : MState) : clrA18.steps y ≤ 5 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [clrA18, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma clrA18_fin (y : MState) :
    let u := clrA18.fin y
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧ u.core.regs = y.core.regs ∧
    (∀ q, q ≠ 520 → q ≠ 521 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 520 = y.core.ptrs 520 + 1 ∧ u.core.ptrs 521 = y.core.ptrs 521 + 2 ∧
    u.core.mem = Function.update (Function.update y.core.mem (y.core.ptrs 521) (y.core.regs 520))
      (y.core.ptrs 521 + 1) (y.core.regs 520) := by
  intro u
  have E : u = clrA18.fin y := rfl
  simp only [clrA18, sq, Stmt2.fin, pin, rst] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_⟩
  · intro q h1 h2; rw [E]; simp [Function.update_apply, h1, h2]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply]; ring
  · rw [E]; simp [Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem TMinit_run (y : MState) (N : ℕ) (h501 : y.core.ptrs 501 = N) (hN : 1 ≤ N) :
    Runs TMinit y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ≠ 520 → q ≠ 521 → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ≠ 520 → q ≠ 521 → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < y.core.ptrs 503 ∨ y.core.ptrs 503 + 2 * N ≤ a) → u.core.mem a = y.core.mem a) ∧
      (∀ v < N, cAt u.core.mem (y.core.ptrs 503 + 2 * v) = if v = 0 then 1 else 0))
      (7 * N + 6) := by
  unfold TMinit; simp only [sq]
  refine Runs.ins_le (i := .core (.pset 520 0)) trivial ?_ (c := 3 + (N * (5 + 2) + 1) + 1) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 521 503)) trivial ?_ (c := 2 + (N * (5 + 2) + 1) + 1) (by omega)
  refine Runs.ins_le (i := .core (.const 520 0)) trivial ?_ (c := 1 + (N * (5 + 2) + 1) + 1) (by omega)
  refine Runs.ins_le (i := .core (.const 521 1)) trivial ?_ (c := (N * (5 + 2) + 1) + 1) (by omega)
  set y4 := ains (.core (.const 521 1)) (ains (.core (.const 520 0)) (ains (.core (.pcopy 521 503))
    (ains (.core (.pset 520 0)) y))) with hy4
  let Inv : ℕ → MState → Prop := fun v s => s.intMem = y.intMem ∧ s.output = y.output ∧
    s.durations = y.durations ∧ (∀ q, q ≠ 520 → q ≠ 521 → s.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, q ≠ 520 → q ≠ 521 → s.core.regs q = y.core.regs q) ∧ s.core.regs 520 = 0 ∧ s.core.regs 521 = 1 ∧
    s.core.ptrs 520 = v ∧ s.core.ptrs 521 = (y.core.ptrs 503) + 2 * v ∧
    ∀ a, s.core.mem a = if (y.core.ptrs 503) ≤ a ∧ a < (y.core.ptrs 503) + 2 * v then 0 else y.core.mem a
  have h0 : Inv 0 y4 := by
    refine ⟨by simp [hy4], by simp [hy4], by simp [hy4], fun q h1 h2 => ?_, fun q h1 h2 => ?_, by simp [hy4],
      by simp [hy4], by simp [hy4], by simp [hy4], fun a => ?_⟩
    · simp [hy4, Function.update_apply, h1, h2]
    · simp [hy4, Function.update_apply, h1, h2]
    · simp only [hy4]; simp
  refine Runs.seq_le (Runs.forLoop (x := 501) (y := 520) (b := clrA18) Inv N 5
    (fun v s hs => ⟨by rw [hs.2.2.2.1 501 (by decide) (by decide), h501], hs.2.2.2.2.2.2.2.1⟩)
    (fun v hv s hs => ?_) y4 h0) (fun u hu => ?_) (c2 := 1) le_rfl
  · obtain ⟨si, so, sd, sp, sr, s520, s521, p520, p521, sm⟩ := hs
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := clrA18_fin (tick s)
    refine Runs.of_fin clrA18_noLoop ?_ (clrA18_steps _)
    refine ⟨by rw [tick_intMem, c1, tick_intMem, si], by simp only [tick] at c2 ⊢; rw [c2, so],
      by simp only [tick] at c3 ⊢; rw [c3, sd], fun q h1 h2 => ?_, fun q h1 h2 => ?_, ?_, ?_, ?_, ?_, fun a => ?_⟩
    · rw [tick_ptrs, c5 q h1 h2, tick_ptrs, sp q h1 h2]
    · rw [tick_regs, c4, tick_regs, sr q h1 h2]
    · rw [tick_regs, c4, tick_regs, s520]
    · rw [tick_regs, c4, tick_regs, s521]
    · rw [tick_ptrs, c6, tick_ptrs, p520]; push_cast; ring
    · rw [tick_ptrs, c7, tick_ptrs, p521]; push_cast; ring
    · rw [tick_mem, c8]
      simp only [tick_ptrs, tick_regs, tick_mem, p521, s520, Function.update_apply, sm]
      split_ifs <;> first | rfl | (push_cast at *; omega)
  · obtain ⟨sT, ⟨si, so, sd, sp, sr, s520, s521, p520, p521, sm⟩, rfl⟩ := hu
    refine Runs.ins (i := .core (.store 503 521)) trivial ?_
    have key : ∀ a, (ains (.core (.store 503 521)) (tick sT)).core.mem a =
        if a = (y.core.ptrs 503) then 1 else if (y.core.ptrs 503) ≤ a ∧ a < (y.core.ptrs 503) + 2 * N then 0 else y.core.mem a := by
      intro a
      simp only [ains_store, tick_eq, Function.update_apply, sp 503 (by decide) (by decide), s521, sm a, p520]
    refine ⟨?_, ?_, ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun a ha => ?_, fun v hv => ?_⟩
    · simp [si]
    · simp [so]
    · simp [sd]
    · simp [sp q h1 h2]
    · simp [sr q h1 h2]
    · rw [key, if_neg (by omega), if_neg (by omega)]
    · have hv' : (v : ℤ) < N := by exact_mod_cast hv
      have c1 : (ains (.core (.store 503 521)) (tick sT)).core.mem (y.core.ptrs 503 + 2 * v + 1) = 0 := by
        rw [key, if_neg (by omega), if_pos (by omega)]
      have c0 : (ains (.core (.store 503 521)) (tick sT)).core.mem (y.core.ptrs 503 + 2 * v) =
          if v = 0 then 1 else 0 := by
        rw [key]
        by_cases h0 : v = 0
        · rw [if_pos (by simp [h0]), if_pos h0]
        · rw [if_neg (by intro h; apply h0; omega), if_pos (by omega), if_neg h0]
      unfold cAt; rw [c0, c1]
      split_ifs <;> apply Complex.ext <;> simp [cpx]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem TMmain_run (y0 : MState) (l N m : ℕ) (τ : ℕ → ℕ → ℕ) (hlay : TMLay y0 l N m)
    (h500 : y0.core.ptrs 500 = l) (h501 : y0.core.ptrs 501 = N) (h502 : y0.core.ptrs 502 = m)
    (hτ : ∀ w < N, ∀ i < l, y0.intMem (y0.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N)
    (hδ : ∀ v < N, cAt y0.core.mem (y0.core.ptrs 503 + 2 * v) = if v = 0 then 1 else 0) :
    Runs TMmain y0 (fun u => ∃ sT, TMInv y0 l N m τ m sT ∧ u = tick sT)
      (6 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) := by
  unfold TMmain; simp only [sq]
  refine Runs.ins_le (i := .core (.pset 522 0)) trivial ?_ (c := 5 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 526 509)) trivial ?_ (c := 4 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 527 510)) trivial ?_ (c := 3 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 540 1)) trivial ?_ (c := 2 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 541 0)) trivial ?_ (c := 1 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 542 1)) trivial ?_ (c := (m * (N * (l * 25 + 43) + 31 + 2) + 1)) (by omega)
  refine Runs.forLoop (x := 502) (y := 522) (b := jBodyT) (TMInv y0 l N m τ) m _
    (fun j s hs => ⟨by rw [hs.2.2.2.1 502 (by decide), h502], hs.2.2.2.2.2.2.1⟩)
    (fun j hj s hs => jBody_run y0 l N m τ hlay h500 h501 hτ j hj (tick s) hs) _ ?_
  refine ⟨by simp, by simp, by simp, fun q hq => ?_, by simp, by simp, by simp, by simp, by simp,
    fun q hq => ?_, by simp, by simp, by simp, fun a _ _ => by simp, fun v hv => ?_, fun i hi => absurd hi (by omega)⟩
  · have h1 : q ≠ 522 := by rintro rfl; exact hq (by decide)
    have h2 : q ≠ 526 := by rintro rfl; exact hq (by decide)
    have h3 : q ≠ 527 := by rintro rfl; exact hq (by decide)
    simp [Function.update_apply, h1, h2, h3]
  · have h1 : q ≠ 540 := by rintro rfl; exact hq (by decide)
    have h2 : q ≠ 541 := by rintro rfl; exact hq (by decide)
    have h3 : q ≠ 542 := by rintro rfl; exact hq (by decide)
    simp [Function.update_apply, h1, h2, h3]
  · simp only [ains_const, ains_pcopy, ains_pset, tick_eq, Function.update_apply]
    norm_num
    rw [hδ v hv]; simp [kMy, kM]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma kMy_congr (y0 y : MState) (l N : ℕ) (τ : ℕ → ℕ → ℕ) (hτ : ∀ w < N, ∀ i < l, τ w i < N)
    (hc : ∀ i < l, cC y0 i = cC y i) (hs : ∀ w < N, ∀ i < l, sG y0 l w i = sG y l w i) :
    ∀ j, ∀ w < N, kMy y0 l τ j w = kMy y l τ j w := by
  intro j
  induction j with
  | zero => intro w _; rfl
  | succ j ih =>
    intro w hw
    show ∑ i ∈ Finset.range l, cC y0 i * (sG y0 l w i : ℂ) * kMy y0 l τ j (τ w i) =
      ∑ i ∈ Finset.range l, cC y i * (sG y l w i : ℂ) * kMy y l τ j (τ w i)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hc i hi', hs w hw i hi', ih _ (hτ w hw i hi')]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem TM_run (y : MState) (l N m : ℕ) (τ : ℕ → ℕ → ℕ) (hlay : TMLay y l N m) (hN : 1 ≤ N)
    (h500 : y.core.ptrs 500 = l) (h501 : y.core.ptrs 501 = N) (h502 : y.core.ptrs 502 = m)
    (hτ : ∀ w < N, ∀ i < l, y.intMem (y.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N) :
    Runs TM y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ TMPtrs → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ TMRegs → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < y.core.ptrs 503 ∨ y.core.ptrs 504 + 2 * N ≤ a) →
        (a < y.core.ptrs 509 ∨ y.core.ptrs 511 + 2 * m ≤ a) → u.core.mem a = y.core.mem a) ∧
      cpx (u.core.regs 545) (u.core.regs 546) =
        ∑ j ∈ Finset.range m, LindbladStructLearn.Gibbs.qcoef (ncM y l N τ) (zcM y l N τ) j)
      (TMcost l N m) := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := hlay
  have hNl : (0 : ℤ) ≤ N * l := by positivity
  unfold TM TMcost; simp only [sq]
  refine Runs.seq_le (TMinit_run y N h501 hN) (fun y0 h0 => ?_)
    (c2 := (6 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) + (m * (m * 21 + 19) + 7)) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h0
  have p0 : ∀ q, q ≠ 520 → q ≠ 521 → y0.core.ptrs q = y.core.ptrs q := a4
  have hlay0 : TMLay y0 l N m := by
    unfold TMLay; simp only [p0 _ (by decide : (503 : ℕ) ≠ 520) (by decide), p0 504 (by decide) (by decide),
      p0 505 (by decide) (by decide), p0 507 (by decide) (by decide), p0 508 (by decide) (by decide),
      p0 509 (by decide) (by decide), p0 510 (by decide) (by decide), p0 511 (by decide) (by decide)]
    exact ⟨L1, L2, L3, L4, L5, L6, L7⟩
  have hτ0 : ∀ w < N, ∀ i < l, y0.intMem (y0.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N := by
    rw [a1, p0 506 (by decide) (by decide)]; exact hτ
  refine Runs.seq_le (TMmain_run y0 l N m τ hlay0 (by rw [p0 500 (by decide) (by decide), h500])
    (by rw [p0 501 (by decide) (by decide), h501]) (by rw [p0 502 (by decide) (by decide), h502]) hτ0
    (by rw [p0 503 (by decide) (by decide)]; exact a7)) (fun u1 h1 => ?_) (c2 := m * (m * 21 + 19) + 7) le_rfl
  obtain ⟨sT, hT, rfl⟩ := h1
  obtain ⟨si, so, sd, sp, -, -, -, -, -, sr, -, -, -, smem, -, smn⟩ := hT
  have spv : ∀ q, q ∉ mainPtrs → sT.core.ptrs q = y0.core.ptrs q := sp
  have e509 : (tick sT).core.ptrs 509 = y0.core.ptrs 509 := spv 509 (by decide)
  have e510 : (tick sT).core.ptrs 510 = y0.core.ptrs 510 := spv 510 (by decide)
  have e511 : (tick sT).core.ptrs 511 = y0.core.ptrs 511 := spv 511 (by decide)
  have hm : (tick sT).core.ptrs 502 = m := by rw [tick_ptrs, spv 502 (by decide), p0 502 (by decide) (by decide), h502]
  refine (TMq_run (tick sT) m (ncM y0 l N τ) (zcM y0 l N τ) hm
    (fun j hj => by rw [e509, tick_mem]; exact (smn j hj).1)
    (fun j hj => by rw [e510, tick_mem]; exact (smn j hj).2)
    (fun a h1 h2 => by
      rw [e511] at h1 h2; rw [e509, e510]
      simp only [p0 509 (by decide) (by decide), p0 510 (by decide) (by decide), p0 511 (by decide) (by decide)] at *
      omega)).mono (fun u hu => ?_) le_rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, -, b8⟩ := hu
  have m0 : ∀ a, (a < y.core.ptrs 503 ∨ y.core.ptrs 503 + 2 * N ≤ a) → y0.core.mem a = y.core.mem a := a6
  have hc : ∀ i < l, cC y0 i = cC y i := by
    intro i hi
    have hi' : (i : ℤ) < l := by exact_mod_cast hi
    unfold cC; rw [p0 508 (by decide) (by decide)]
    exact cAt_congr (m0 _ (by omega)) (m0 _ (by omega))
  have hs : ∀ w < N, ∀ i < l, sG y0 l w i = sG y l w i := by
    intro w hw i hi
    have hi' : (i : ℤ) < l := by exact_mod_cast hi
    have hw' : (w : ℤ) < N := by exact_mod_cast hw
    have h0 : (0 : ℤ) ≤ w * l := by positivity
    have h1 : (w : ℤ) * l + i < N * l := by
      have h := mul_le_mul_of_nonneg_right (show (w : ℤ) + 1 ≤ N by omega) (show (0 : ℤ) ≤ l by positivity)
      linarith
    unfold sG; rw [p0 507 (by decide) (by decide)]
    exact m0 _ (by omega)
  have hk := kMy_congr y0 y l N τ (fun w hw i hi => (hτ w hw i hi).2) hc hs
  have hTT : ∀ v < N, ∀ r : ℤ, 0 ≤ r → r < 4 → cAt y0.core.mem (y0.core.ptrs 505 + 4 * v + r) =
      cAt y.core.mem (y.core.ptrs 505 + 4 * v + r) := by
    intro v hv r hr0 hr4
    have hv' : (v : ℤ) < N := by exact_mod_cast hv
    rw [p0 505 (by decide) (by decide)]
    refine cAt_congr (m0 _ (by omega)) ?_
    by_cases hr : r = 3
    · subst hr
      have : y0.core.mem (y.core.ptrs 505 + 4 * v + 3 + 1) = y.core.mem (y.core.ptrs 505 + 4 * v + 3 + 1) :=
        m0 _ (by omega)
      exact this
    · exact m0 _ (by omega)
  have hn : ncM y0 l N τ = ncM y l N τ := by
    funext j; unfold ncM; congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv := Finset.mem_range.1 hv
    rw [hk j v hv, hTT v hv 2 (by norm_num) (by norm_num)]
  have hz : zcM y0 l N τ = zcM y l N τ := by
    funext j; unfold zcM; congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv := Finset.mem_range.1 hv
    have := hTT v hv 0 (by norm_num) (by norm_num)
    simp only [add_zero] at this
    rw [hk j v hv, this]
  refine ⟨by rw [b1, tick_intMem, si, a1], by rw [b2]; simp only [tick] at so ⊢; rw [so, a2],
    by rw [b3]; simp only [tick] at sd ⊢; rw [sd, a3], fun q hq => ?_, fun q hq => ?_, fun a h1 h2 => ?_, ?_⟩
  · simp only [TMPtrs, Finset.mem_union, not_or] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    rw [b4 q h3, tick_ptrs, spv q h2, p0 q h1.1 h1.2]
  · simp only [TMRegs, Finset.mem_union, not_or] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    rw [b5 q h3, tick_regs, sr q h2, a5 q h1.1 h1.2]
  · have q503 := p0 503 (by decide) (by decide)
    have q504 := p0 504 (by decide) (by decide)
    have q509 := p0 509 (by decide) (by decide)
    have q510 := p0 510 (by decide) (by decide)
    have q511 := p0 511 (by decide) (by decide)
    rw [b6 a (by rw [e511, q511]; omega), tick_mem, smem a (by rw [q503, q504]; omega) (by rw [q509, q510]; omega),
      m0 a (by omega)]
  · rw [b8, hn, hz]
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
    ∀ (y : MState) (l N m : ℕ) (τ : ℕ → ℕ → ℕ) (hlay : TMLay y l N m) (hN : 1 ≤ N)
    (h500 : y.core.ptrs 500 = l) (h501 : y.core.ptrs 501 = N) (h502 : y.core.ptrs 502 = m)
    (hτ : ∀ w < N, ∀ i < l, y.intMem (y.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N),
    Runs TM y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ TMPtrs → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ TMRegs → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < y.core.ptrs 503 ∨ y.core.ptrs 504 + 2 * N ≤ a) →
        (a < y.core.ptrs 509 ∨ y.core.ptrs 511 + 2 * m ≤ a) → u.core.mem a = y.core.mem a) ∧
      cpx (u.core.regs 545) (u.core.regs 546) =
        ∑ j ∈ Finset.range m, LindbladStructLearn.Gibbs.qcoef (ncM y l N τ) (zcM y l N τ) j)
      (TMcost l N m) :=
  @LindbladStructLearn.Mach.B.TM_run
end LindbladStructLearn.Mach.B
