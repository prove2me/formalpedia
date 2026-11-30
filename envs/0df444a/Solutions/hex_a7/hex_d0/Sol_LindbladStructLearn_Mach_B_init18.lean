-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.init18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:08:15.042798+00:00
-- url     : https://prove2.me/submissions/2062afb9-58bb-4444-9293-4cb3c3de8127

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_8f.hex_b4.Thm_LindbladStructLearn_Mach_B_PARAM18_run
import Theorems.hex_67.hex_48.Thm_LindbladStructLearn_Mach_B_ZINV_run
import Theorems.hex_f5.hex_fd.Thm_LindbladStructLearn_Mach_B_INIT13_run_le

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.single {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins)
    (hout : s.output = none) : DetRun P 1 s (dstep P s) :=
  ⟨fun i hi => by
    have : i = 0 := by omega
    subst this; exact ⟨hout, ins, hpc, hdet⟩, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma core_fetch {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    (coreProgram P)[s.core.pc]? = some ins := by
  unfold coreProgram; rw [List.getElem?_map, h]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma dstep_core {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    dstep P s = ⟨RAMStep (coreProgram P) s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  unfold dstep; rw [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_t {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨t, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_f {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : ¬ s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨s.core.pc + 1, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Plain.isDet {i : Instr} (h : Plain i) : IsDet i := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Plain, IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma dstep_plain {P : Program} {s : MState} {i : Instr} (hf : P[s.core.pc]? = some i)
    (hp : Plain i) : dstep P s = setpc (ains i s) (s.core.pc + 1) := by
  unfold dstep; rw [hf]
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> simp_all [Plain, ains, setpc, RAMStep, core_fetch hf]
  all_goals simp_all [Plain, ains, setpc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_setpc (i : Instr) (s : MState) (a : ℕ) : ains i (setpc s a) = setpc (ains i s) a := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma setpc_setpc (s : MState) (a b : ℕ) : setpc (setpc s a) b = setpc s b := rfl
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
variable {P : Program}
lemma Placed.head {base : ℕ} {i : Instr} {l : List Instr} (h : Placed P base (i :: l)) :
    P[base]? = some i := by
  have := h 0 (by simp); simpa using this
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma getElem?_cons_append_last {α : Type*} (a j : α) (l : List α) :
    (a :: (l ++ [j]))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma getElem?_cons_append_mid {α : Type*} (a j : α) (l r : List α) :
    (a :: (l ++ j :: r))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_t' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) t := by
  rw [ds_pjle_t hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_f' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  rw [ds_pjle_f hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec.detRun {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
end LindbladStructLearn.Mach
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
variable {P : Program}
lemma jle_t' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) t := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma jle_f' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : ¬ s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec2.detRun {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt2.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt2.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt2.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt2.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this

  | @iteRT r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteRF r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_mid {P : Program} (A code B : List Instr) (hP : P = A ++ code ++ B) (base : ℕ) (hb : base = A.length) :
    Placed P base code := by
  intro i hi; subst hP hb
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_gt36 (k : ℕ) (p : ℤ) (hp : 36 ≤ p) (j : ℕ) : 36 < recA k p j := by
  have := p_lt_recA (k := k) p j; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : InRange k n D) (i : ℕ) (h1 : k + 1 ≤ i) (h2 : i ≤ 3 * k) : D i < 4 := by
  have := hD i h2; simp only [Rec.rad, show i ≠ 0 by omega, if_false, show ¬ i ≤ k by omega] at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma pairOf_snd_zero {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) :
    (pairOf n k D).2 = 0 ↔ ∀ r < D 0, D (1 + 2 * k + r) = 0 := by
  have hs := s_le hD
  constructor
  · intro h r hr
    have hsite := site_lt hD r (by omega)
    have := (pairOf_site hD hv r hr ⟨D (1 + r), hsite⟩ rfl).2
    rw [h] at this
    have hl := letter_lt (D := D) hD (1 + 2 * k + r) (by omega) (by omega)
    have e := congrArg Fin.val this
    simp [L2] at e
    omega
  · intro h
    funext i
    by_cases hi : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hi
      rw [(pairOf_site hD hv r hr i he.symm).2]
      apply Fin.ext; simp [L2, h r hr]
    · push Not at hi
      exact (pairOf_off i hi).2
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma pairOf_fst_ne {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) :
    (pairOf n k D).1 ≠ 0 ↔ ∃ r < D 0, D (1 + k + r) ≠ 0 := by
  have hs := s_le hD
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h
    funext i
    by_cases hi : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hi
      rw [(pairOf_site hD hv r hr i he.symm).1]
      apply Fin.ext; simp [L1, hc r hr]
    · push Not at hi
      exact (pairOf_off i hi).1
  · rintro ⟨r, hr, hne⟩ h
    have hsite := site_lt hD r (by omega)
    have := (pairOf_site hD hv r hr ⟨D (1 + r), hsite⟩ rfl).1
    rw [h] at this
    have hl := letter_lt (D := D) hD (1 + k + r) (by omega) (by omega)
    have e := congrArg Fin.val this
    simp [L1] at e
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}

theorem facM_valid (im : ℤ → ℤ) (b : ℤ) (D : ℕ → ℕ) (hD : InRange k n D) (hv : validD k D)
    (hc : ∀ i ≤ 3 * k, im (b + i) = D i) :
    facM k im b = if (pairOf n k D).2 = 0 ∧ (pairOf n k D).1 ≠ 0 then 2 else 0 := by
  classical
  have hs := s_le hD
  have h0 : im b = D 0 := by have := hc 0 (by omega); simpa using this
  have e2 : (∀ r : ℕ, (r : ℤ) < im b → im (b + 1 + 2 * k + r) ≤ 0) ↔ (pairOf n k D).2 = 0 := by
    rw [pairOf_snd_zero hD hv, h0]
    constructor
    · intro h r hr
      have := h r (by exact_mod_cast hr)
      have e := hc (1 + 2 * k + r) (by omega)
      rw [show b + ((1 + 2 * k + r : ℕ) : ℤ) = b + 1 + 2 * k + r by push_cast; ring] at e
      rw [e] at this; omega
    · intro h r hr
      have hr' : r < D 0 := by exact_mod_cast hr
      have e := hc (1 + 2 * k + r) (by omega)
      rw [show b + ((1 + 2 * k + r : ℕ) : ℤ) = b + 1 + 2 * k + r by push_cast; ring] at e
      rw [e, h r (by exact_mod_cast hr)]; simp
  have e1 : (∃ r : ℕ, (r : ℤ) < im b ∧ ¬ im (b + 1 + k + r) ≤ 0) ↔ (pairOf n k D).1 ≠ 0 := by
    rw [pairOf_fst_ne hD hv, h0]
    constructor
    · rintro ⟨r, hr, hne⟩
      have hr' : r < D 0 := by exact_mod_cast hr
      have e := hc (1 + k + r) (by omega)
      rw [show b + ((1 + k + r : ℕ) : ℤ) = b + 1 + k + r by push_cast; ring] at e
      rw [e] at hne
      exact ⟨r, hr', by omega⟩
    · rintro ⟨r, hr, hne⟩
      have e := hc (1 + k + r) (by omega)
      rw [show b + ((1 + k + r : ℕ) : ℤ) = b + 1 + k + r by push_cast; ring] at e
      exact ⟨r, by exact_mod_cast hr, by rw [e]; omega⟩
  unfold facM
  by_cases hA : (pairOf n k D).2 = 0 ∧ (pairOf n k D).1 ≠ 0
  · rw [if_pos hA, if_pos ⟨e2.2 hA.1, e1.2 hA.2⟩]
  · rw [if_neg hA, if_neg]
    rintro ⟨h1, h2⟩; exact hA ⟨e2.1 h1, e1.1 h2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pj_det {P : Program} {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) tg) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.pjle x y tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [pjle_t' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stmt_det {P : Program} {st : Stmt2} {s : MState} {Q : MState → Prop} {c base : ℕ} (h : Runs st s Q c)
    (hP : Placed P base (st.comp base)) (hwf : st.WF) (hout : s.output = none) :
    ∃ u m, DetRun P m (setpc s base) (setpc u (base + st.len)) ∧ m ≤ c ∧ Q u := by
  obtain ⟨u, m, he, hm, hq⟩ := h
  exact ⟨u, m, he.detRun base hP hwf hout, hm, hq⟩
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}

lemma CInv.frame {Prm : RParams} {s s' : MState} (h : CInv n k Prm s)
    (hp : ∀ q, q < 300 → s'.core.ptrs q = s.core.ptrs q) (hi : ∀ z, 0 ≤ z → s'.intMem z = s.intMem z)
    (hm1 : s'.core.mem 1 = s.core.mem 1) (hm2 : s'.core.mem 2 = s.core.mem 2)
    (hm3 : s'.core.mem 3 = s.core.mem 3) : CInv n k Prm s' := by
  have p12 : s'.core.ptrs 12 = s.core.ptrs 12 := hp 12 (by norm_num)
  refine ⟨by rw [hp 0 (by norm_num)]; exact h.p0, by rw [hp 10 (by norm_num)]; exact h.p10,
    by rw [hp 11 (by norm_num)]; exact h.p11, by rw [hp 14 (by norm_num)]; exact h.p14,
    by rw [hp 18 (by norm_num)]; exact h.p18, by rw [hp 43 (by norm_num)]; exact h.p43,
    by rw [hp 45 (by norm_num)]; exact h.p45, by rw [hp 46 (by norm_num)]; exact h.p46,
    by rw [hp 47 (by norm_num)]; exact h.p47, ?_, ?_, ?_, by rw [p12]; exact h.p12,
    by rw [hm1]; exact h.m1, by rw [hm2]; exact h.m2, by rw [hm3]; exact h.m3,
    by rw [hi 1 (by norm_num)]; exact h.i1, h.hT, h.K_eq⟩
  · intro x y
    rw [hi _ (by positivity), hi _ (by positivity)]; exact h.tab x y
  · intro j hj i hi'
    rw [p12, hi _ (by have := h.p12; unfold recA; positivity)]; exact h.recs j hj i hi'
  · rw [p12, hi _ (by have := h.p12; omega)]; exact h.cnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma INIT13_wf : INIT13.WF := by
  simp [INIT13, initBody13, letBody13, sq, Stmt2.WF, Plain, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn,
    rad, rsu, rmu, rdi, skp, p2r]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog18_eq (k : ℕ) : prog18 k = M18 k ++ tail18 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma M18_len (k : ℕ) : (M18 k).length = aT18 k := by
  unfold M18; rw [List.length_set, List.length_set]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_eq (k : ℕ) :
    tail18 k = t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_placed (k : ℕ) (pre code post : List Instr) (h : tail18 k = pre ++ code ++ post)
    (b : ℕ) (hb : aT18 k + pre.length = b) : Placed (prog18 k) b code := by
  subst hb
  refine placed_mid (M18 k ++ pre) code post ?_ _ ?_
  · rw [prog18_eq, h, List.append_assoc, List.append_assoc, List.append_assoc]
  · rw [List.length_append, M18_len]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_get (k : ℕ) (pre code post : List Instr) (h : tail18 k = pre ++ code ++ post)
    (i b : ℕ) (hb : aT18 k + pre.length + i = b) (c : Instr) (hc : code[i]? = some c) :
    (prog18 k)[b]? = some c := by
  have hi : i < code.length := (List.getElem?_eq_some_iff.1 hc).1
  have := tail18_placed k pre code post h _ rfl i hi
  rw [← hb, this, hc]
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m6 (k : ℕ) : (t6 k).length = (INIT18 k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_INIT18 (k : ℕ) : Placed (prog18 k) (aI18 k) ((INIT18 k).comp (aI18 k)) :=
  tail18_placed k (t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5) (t6 k) (t7 k ++ t8 k ++ t9 k ++ t10 k)
    (by simp only [tail18_eq, List.append_assoc]) _
    (by simp only [List.length_append, m1, m2, m3, m4, m5]; unfold aI18 aZ18; omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_INITj18 (k : ℕ) : (prog18 k)[aI18 k + (INIT18 k).len]? = some (.core (.pjle 0 0 (aRd18 k))) :=
  tail18_get k (t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k) (t7 k) (t8 k ++ t9 k ++ t10 k)
    (by simp only [tail18_eq, List.append_assoc]) 0 _
    (by simp only [List.length_append, m1, m2, m3, m4, m5, m6]; unfold aI18 aZ18; omega) _ rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma zBody_wf18  : zBody.WF := by
  simp only [zBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ZINV_wf18  : ZINV.WF := by
  simp only [ZINV, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, zBody_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prl_wf18 (d p : ℕ) : (prl d p).WF := by
  simp only [prl, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MULP_wf18 (d a b c : ℕ) : (MULP d a b c).WF := by
  simp only [MULP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma dbl18_wf18  : dbl18.WF := by
  simp only [dbl18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma mBody_wf18  : mBody.WF := by
  simp only [mBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POW2b_wf18  : POW2b.WF := by
  simp only [POW2b, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PARAM18_wf18 (k : ℕ) : (PARAM18 k).WF := by
  simp only [PARAM18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, prl_wf18, MULP_wf18, dbl18_wf18, mBody_wf18, POW2b_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INIT18_wf18 (k : ℕ) : (INIT18 k).WF := by
  simp only [INIT18, sq, Stmt2.WF]; exact ⟨INIT13_wf, ZINV_wf18, PARAM18_wf18 k⟩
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
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma jrQ_spec (hn : 1 ≤ n) (Q : HIdx n k) : jrQ hn Q < Kc k n ∧ validD k (Dseq k n (jrQ hn Q)) ∧
    pairOf n k (Dseq k n (jrQ hn Q)) = (Q.1, 0) :=
  Classical.choose_spec (rec_complete hn (HtoI Q))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma recA_le_K (k : ℕ) (p : ℤ) (j K : ℕ) (h : j < K) : recA k p j + 3 * k + 3 ≤ recA k p K := by
  unfold recA
  have : (j : ℤ) + 1 ≤ K := by exact_mod_cast h
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma RLay.frame {K d m : ℕ} {β : ℝ} {s s' : MState} (h : RLay n k K d m β s)
    (hp : ∀ q, q < 300 → s'.core.ptrs q = s.core.ptrs q)
    (hi : ∀ z, -14 ≤ z → z ≤ -2 → s'.intMem z = s.intMem z)
    (ht : ∀ z, 0 ≤ z → z < 36 → s'.intMem z = s.intMem z)
    (hm : ∀ z, 4 ≤ z → z ≤ 6 → s'.core.mem z = s.core.mem z) : RLay n k K d m β s' := by
  have p12 : s'.core.ptrs 12 = s.core.ptrs 12 := hp 12 (by norm_num)
  refine ⟨by rw [hp 0 (by norm_num)]; exact h.p0, by rw [hp 10 (by norm_num)]; exact h.p10,
    by rw [hp 11 (by norm_num)]; exact h.p11, by rw [hp 14 (by norm_num)]; exact h.p14,
    by rw [hp 18 (by norm_num)]; exact h.p18, by rw [hp 45 (by norm_num)]; exact h.p45,
    by rw [hp 46 (by norm_num)]; exact h.p46, by rw [hp 47 (by norm_num)]; exact h.p47,
    by rw [p12]; exact h.p12, ?_, h.hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hm 4 (by norm_num) (by norm_num)]; exact h.m4, by rw [hm 5 (by norm_num) (by norm_num)]; exact h.m5,
    by rw [hm 6 (by norm_num) (by norm_num)]; exact h.m6⟩
  · intro x y
    have hx := x.2; have hy := y.2
    rw [ht _ (by positivity) (by omega), ht _ (by positivity) (by omega)]; exact h.tab x y
  all_goals simp only [hi (-2) (by norm_num) (by norm_num), hi (-3) (by norm_num) (by norm_num), hi (-4) (by norm_num) (by norm_num), hi (-5) (by norm_num) (by norm_num), hi (-6) (by norm_num) (by norm_num), hi (-7) (by norm_num) (by norm_num), hi (-8) (by norm_num) (by norm_num), hi (-9) (by norm_num) (by norm_num), hi (-10) (by norm_num) (by norm_num), hi (-11) (by norm_num) (by norm_num), hi (-12) (by norm_num) (by norm_num), hi (-13) (by norm_num) (by norm_num), hi (-14) (by norm_num) (by norm_num), p12]
  exacts [h.c2, h.c3, h.c4, h.c5, h.c6, h.c7, h.c8, h.c9, h.c10, h.c11, h.c12, h.c13, h.c14]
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
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Mach.S13 (resume)
variable {n k : ℕ}
lemma INIT18_wf (k : ℕ) : (INIT18 k).WF := INIT18_wf18 k
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Mach.S13 (resume)
variable {n k : ℕ}
lemma PARAMp_ge : ∀ q ∈ PARAMp, 300 ≤ q := by
  intro q hq
  simp only [PARAMp, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton] at hq
  rcases hq with h | ⟨a, _, rfl⟩ <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Mach.S13 (resume)
variable {n k : ℕ}
theorem init18 (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (H : MState)
    (hS : SInv n k (prmOf k n d β (ε / (5 * 4 ^ k)) δ) H)
    (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1) (hR : 2 ≤ Rt18 k d β) :
    ∃ c V, DetRun (prog18 k) c (resume (aI18 k) H) V ∧
      c ≤ initCost k (Kc k n) + ZINVcost (Kc k n) + PARAMcost k n (Kc k n) d β ε + 1 ∧
      DInv18 (k := k) hn (prmOf k n (T13 ε) β (ε / (5 * 4 ^ k)) δ) d (mOf k d β ε) β
        (yR hn H.core.mem (H.core.ptrs 12)) H.durations 0 0 V ∧
      vT18 k d β (mOf k d β ε) ≤ β * ε / 40 := by
  set p := H.core.ptrs 12 with hp
  set K := Kc k n with hK
  have hp36 : 36 ≤ p := hS.p12
  have hrA : ∀ jr : ℕ, 36 < recA k p jr := recA_gt36 k p hp36
  have hbk : ∀ jr : ℕ, bkA jr ≤ -2 := fun jr => by unfold bkA; omega
  have hη : 5 * 4 ^ k * (ε / (5 * 4 ^ k)) = ε := by field_simp
  set R := resume (aI18 k) H with hR'
  have Rp : R.core.ptrs = H.core.ptrs := rfl
  have Ri : R.intMem = H.intMem := rfl
  have Rm : R.core.mem = H.core.mem := rfl
  have Ro : R.output = none := rfl
  have hcell : ∀ jr < K, validD k (Dseq k n jr) → ∀ i ≤ 3 * k, R.intMem (recA k p jr + i) = Dseq k n jr i := by
    intro jr hjr hv i hi
    rw [Ri, hS.recs jr hjr i hi, A1.recCell_valid k n jr hv]
  have hsz : ∀ jr < K, R.intMem (recA k p jr) = if validD k (Dseq k n jr) then (Dseq k n jr 0 : ℤ) else k + 1 := by
    intro jr hjr
    have := hS.recs jr hjr 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at this
    rw [Ri, this]; unfold A1.recCell; simp
  have hs : ∀ jr < K, 0 ≤ R.intMem (recA k p jr) ∧ R.intMem (recA k p jr) ≤ k + 1 := by
    intro jr hjr
    rw [hsz jr hjr]
    split_ifs
    · have := s_le (Dseq_inRange k n hn jr); constructor <;> omega
    · constructor <;> omega
  
  have h1 := INIT13_run_le k K R p rfl hp36 hS.p14 hS.p18 hS.p46 hS.p10 hs (initCost k K)
    (by unfold initCost; nlinarith)
  have hrun : Runs (INIT18 k) R (fun u3 => ∃ u1 u2 : MState,
      (u1.intMem = Function.update R.intMem (-1) 0 ∧ u1.output = R.output ∧ u1.durations = R.durations ∧
        (∀ q, q < 300 → u1.core.ptrs q = R.core.ptrs q) ∧ u1.core.mem (-1) = 1 / 4 ∧
        (∀ jr < K, u1.core.mem (bkA jr) = facM k R.intMem (recA k p jr) ∧ u1.core.mem (bkA jr - 1) = 0 ∧
          u1.core.mem (bkA jr - 2) = 0 ∧ u1.core.mem (recA k p jr + 3 * k + 1) = 0 ∧
          u1.core.mem (recA k p jr + 3 * k + 2) = 0) ∧
        (∀ z, z ≠ -1 → (∀ jr < K, z ≠ bkA jr ∧ z ≠ bkA jr - 1 ∧ z ≠ bkA jr - 2 ∧
          z ≠ recA k p jr + 3 * k + 1 ∧ z ≠ recA k p jr + 3 * k + 2) → u1.core.mem z = R.core.mem z)) ∧
      (u2.intMem = u1.intMem ∧ u2.output = u1.output ∧ u2.durations = u1.durations ∧
        (∀ q, q < 300 → u2.core.ptrs q = u1.core.ptrs q) ∧
        (∀ jr < K, u2.core.mem (bkA jr) = if u1.intMem (recA k p jr) ≤ k then u1.core.mem (bkA jr) else 0) ∧
        (∀ z, (∀ jr < K, z ≠ bkA jr) → u2.core.mem z = u1.core.mem z)) ∧
      (u3.output = u2.output ∧ u3.durations = u2.durations ∧
        (∀ q, q ∉ PARAMp → u3.core.ptrs q = u2.core.ptrs q) ∧
        (∀ a, a ≠ 1 → (a < -14 ∨ -2 < a) → u3.intMem a = u2.intMem a) ∧
        (∀ a, a ≠ 4 → a ≠ 5 → a ≠ 6 → u3.core.mem a = u2.core.mem a) ∧
        u3.intMem 1 = T13 (5 * 4 ^ k * (ε / (5 * 4 ^ k))) ∧
        RLay n k K d (mOf k d β (5 * 4 ^ k * (ε / (5 * 4 ^ k)))) β u3 ∧
        vT18 k d β (mOf k d β (5 * 4 ^ k * (ε / (5 * 4 ^ k)))) ≤ β * (5 * 4 ^ k * (ε / (5 * 4 ^ k))) / 40))
      (initCost k K + ZINVcost K + PARAMcost k n K d β (5 * 4 ^ k * (ε / (5 * 4 ^ k)))) := by
    refine Runs.seq_le h1 (fun u1 hu1 => ?_) (le_of_eq (add_assoc _ _ _).symm)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hu1
    have u112 : u1.core.ptrs 12 = p := by rw [a4 12 (by norm_num)]; rfl
    have h2 := ZINV_run k K u1 p u112 hp36 (by rw [a4 14 (by norm_num)]; exact hS.p14)
      (by rw [a4 18 (by norm_num)]; exact hS.p18) (by rw [a4 46 (by norm_num)]; exact hS.p46)
    refine Runs.seq_le h2 (fun u2 hu2 => ?_) (le_refl _)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hu2
    have e2p : ∀ q, q < 300 → u2.core.ptrs q = H.core.ptrs q := fun q hq => by rw [b4 q hq, a4 q hq]; rfl
    have e2m : ∀ z : ℤ, 1 ≤ z → z ≤ 36 → u2.core.mem z = H.core.mem z := by
      intro z h1 h2
      rw [b6 z (fun jr _ => by have := hbk jr; omega), a7 z (by omega) (fun jr _ => by
        have := hbk jr; have := hrA jr; omega)]; rfl
    have h3 := PARAM18_run u2 n k K d β (ε / (5 * 4 ^ k)) hk (by rw [e2p 0 (by norm_num)]; exact hS.p0)
      (by rw [e2p 10 (by norm_num)]; exact hS.p10) (by rw [e2p 12 (by norm_num)]; exact hp36)
      (by rw [e2p 14 (by norm_num)]; exact hS.p14) (by rw [e2p 18 (by norm_num)]; exact hS.p18)
      (by rw [e2p 46 (by norm_num)]; exact hS.p46)
      (by rw [e2m 1 le_rfl (by norm_num)]; exact hS.m1) (by rw [e2m 2 (by norm_num) (by norm_num)]; exact hS.m2)
      (by rw [b1, a1, Function.update_of_ne (by norm_num)]; exact hS.i1)
      hβ (by rw [hη]; exact hε) (by rw [hη]; exact hε1) hR
    refine h3.mono (fun u3 hu3 => ⟨u1, u2, ⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5, b6⟩, ?_⟩) le_rfl
    obtain ⟨c1, c2, c3, -, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21,
      c22, c23, c24, c25⟩ := hu3
    have e3p : ∀ q, q < 300 → u3.core.ptrs q = H.core.ptrs q := fun q hq => by
      rw [c3 q (fun h => by have := PARAMp_ge q h; omega)]; exact e2p q hq
    refine ⟨c1, c2, c3, c5, c6, c7, ?_, c25⟩
    have u212 : u2.core.ptrs 12 = p := e2p 12 (by norm_num)
    refine ⟨by rw [e3p 0 (by norm_num)]; exact hS.p0, by rw [e3p 10 (by norm_num)]; exact hS.p10,
      by rw [e3p 11 (by norm_num)]; exact hS.p11, by rw [e3p 14 (by norm_num)]; exact hS.p14,
      by rw [e3p 18 (by norm_num)]; exact hS.p18, by rw [e3p 45 (by norm_num)]; exact hS.p45,
      by rw [e3p 46 (by norm_num)]; exact hS.p46, by rw [e3p 47 (by norm_num)]; exact hS.p47,
      by rw [e3p 12 (by norm_num)]; exact hp36, ?_, c24, by rw [c8, e3p 12 (by norm_num), e2p 12 (by norm_num)],
      c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23⟩
    intro x y
    have hx := x.2; have hy := y.2
    rw [c5 _ (by omega) (by omega), c5 _ (by omega) (by omega), b1, a1, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hS.tab x y
  rw [hη] at hrun
  obtain ⟨u3, m1, d1, hm1, u1, u2, ⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5, b6⟩,
    ⟨c1, c2, c3, c5, c6, c7, hL, hvT⟩⟩ := stmt_det hrun (pl_INIT18 k) (INIT18_wf k) Ro
  have d2 := pj_det (P := prog18 k) (t := u3) (pl_INITj18 k) le_rfl (by rw [c1, b2, a2]; rfl)
  refine ⟨_, _, d1.trans d2, by omega, ?_, hvT⟩
  set V := setpc (tick u3) (aRd18 k) with hV
  have Vm : V.core.mem = u3.core.mem := rfl
  have Vp : V.core.ptrs = u3.core.ptrs := rfl
  have Vi : V.intMem = u3.intMem := rfl
  have e3p : ∀ q, q < 300 → u3.core.ptrs q = H.core.ptrs q := fun q hq => by
    rw [c3 q (fun h => by have := PARAMp_ge q h; omega), b4 q hq, a4 q hq]; rfl
  have V12 : V.core.ptrs 12 = p := by rw [Vp, e3p 12 (by norm_num)]
  
  have m3 : ∀ z, z ≠ 4 → z ≠ 5 → z ≠ 6 → (∀ jr < K, z ≠ bkA jr) → u3.core.mem z = u1.core.mem z := by
    intro z h4 h5 h6 hb; rw [c6 z h4 h5 h6, b6 z hb]
  have hint : ∀ z, z ≠ 1 → z ≠ -1 → (z < -14 ∨ -2 < z) → u3.intMem z = H.intMem z := by
    intro z h1 hm1 h; rw [c5 z h1 h, b1, a1, Function.update_of_ne hm1]; rfl
  refine ⟨rfl, by rw [show V.output = u3.output from rfl, c1, b2, a2]; exact Ro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hm123 : ∀ z : ℤ, 1 ≤ z → z ≤ 3 → V.core.mem z = H.core.mem z := by
      intro z h1 h3
      rw [Vm, m3 z (by omega) (by omega) (by omega) (fun jr _ => by have := hbk jr; omega),
        a7 z (by omega) (fun jr _ => by have := hbk jr; have := hrA jr; omega)]; rfl
    refine ⟨by rw [Vp, e3p 0 (by norm_num)]; exact hS.p0, by rw [Vp, e3p 10 (by norm_num)]; exact hS.p10,
      by rw [Vp, e3p 11 (by norm_num)]; exact hS.p11, by rw [Vp, e3p 14 (by norm_num)]; exact hS.p14,
      by rw [Vp, e3p 18 (by norm_num)]; exact hS.p18, by rw [Vp, e3p 43 (by norm_num)]; exact hS.p43,
      by rw [Vp, e3p 45 (by norm_num)]; exact hS.p45, by rw [Vp, e3p 46 (by norm_num)]; exact hS.p46,
      by rw [Vp, e3p 47 (by norm_num)]; exact hS.p47, ?_, ?_, ?_, by rw [V12]; exact hp36,
      by rw [hm123 1 le_rfl (by norm_num)]; exact hS.m1, by rw [hm123 2 (by norm_num) (by norm_num)]; exact hS.m2,
      by rw [hm123 3 (by norm_num) (by norm_num)]; exact hS.m3, by rw [Vi, c7]; rfl, by simp [prmOf], rfl⟩
    · intro x y
      have hx := x.2; have hy := y.2
      rw [Vi, hint _ (by omega) (by omega) (by omega), hint _ (by omega) (by omega) (by omega)]; exact hS.tab x y
    · intro j hj i hi
      have := recA_le_K k p j K hj
      have := hrA j
      rw [V12, Vi, hint _ (by omega) (by omega) (by omega)]; exact hS.recs j hj i hi
    · rw [V12, Vi, hint _ (by omega) (by omega) (by omega)]; exact hS.cnt
  · exact RLay.frame hL (fun q _ => by rw [Vp]) (fun z _ _ => by rw [Vi]) (fun z _ _ => by rw [Vi])
      (fun z _ _ => by rw [Vm])
  · rw [Vi, c5 _ (by norm_num) (by norm_num), b1, a1]; simp
  · rw [Vm, m3 _ (by norm_num) (by norm_num) (by norm_num) (fun jr _ => by have := hbk jr; omega), a5]; norm_num
  · intro jr hjr
    rw [Vm, c6 _ (by have := hbk jr; omega) (by have := hbk jr; omega) (by have := hbk jr; omega),
      (b5 jr hjr), a1, Function.update_of_ne (by have := hrA jr; omega), (a6 jr hjr).1]
    unfold fR
    by_cases hv : validD k (Dseq k n jr)
    · have hle : R.intMem (recA k p jr) ≤ k := by
        rw [hsz jr hjr, if_pos hv]; exact_mod_cast s_le (Dseq_inRange k n hn jr)
      rw [if_pos hle, facM_valid R.intMem (recA k p jr) (Dseq k n jr) (Dseq_inRange k n hn jr) hv (hcell jr hjr hv)]
      simp only [hv, true_and]
    · have hle : ¬ R.intMem (recA k p jr) ≤ k := by rw [hsz jr hjr, if_neg hv]; omega
      rw [if_neg hle, if_neg (fun h => hv h.1)]
  · intro jr hjr
    have hb : ∀ c : ℤ, 1 ≤ c → c ≤ 2 → V.core.mem (bkA jr - c) = u1.core.mem (bkA jr - c) := by
      intro c h1 h2
      rw [Vm, m3 _ (by have := hbk jr; omega) (by have := hbk jr; omega) (by have := hbk jr; omega)
        (fun jr' _ => by unfold bkA; omega)]
    rw [hb 1 le_rfl (by norm_num), hb 2 (by norm_num) le_rfl, (a6 jr hjr).2.1, (a6 jr hjr).2.2.1]
    unfold bR hamVec; simp
  · intro jr hjr
    have hv1 : ∀ c : ℤ, 1 ≤ c → c ≤ 2 → V.core.mem (recA k p jr + 3 * k + c) = u1.core.mem (recA k p jr + 3 * k + c) := by
      intro c h1 h2
      have := hrA jr
      rw [Vm, m3 _ (by omega) (by omega) (by omega) (fun jr' _ => by have := hbk jr'; omega)]
    rw [V12, hv1 1 le_rfl (by norm_num), hv1 2 (by norm_num) le_rfl, (a6 jr hjr).2.2.2.1, (a6 jr hjr).2.2.2.2]
    unfold vR hv2 hamVec; simp
  · rw [V12]
    funext Q
    have hj := (jrQ_spec hn Q).1
    have hE : ∀ c : ℤ, 1 ≤ c → c ≤ 2 → V.core.mem (recA k p (jrQ hn Q) + c) = H.core.mem (recA k p (jrQ hn Q) + c) := by
      intro c h1 h2
      have := hrA (jrQ hn Q)
      rw [Vm, m3 _ (by omega) (by omega) (by omega) (fun jr' _ => by have := hbk jr'; omega),
        a7 _ (by omega) (fun jr' hjr' => ?_)]
      · rfl
      have hb := hbk jr'
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · intro e
        have := (recA_inj (k := k) p (jrQ hn Q) jr' c (3 * k + 1) (by omega) (by omega) (by omega) (by omega)
          (by linarith)).2
        omega
      · intro e
        have := (recA_inj (k := k) p (jrQ hn Q) jr' c (3 * k + 2) (by omega) (by omega) (by omega) (by omega)
          (by linarith)).2
        omega
    unfold yR cAt
    rw [hE 1 le_rfl (by norm_num), show recA k p (jrQ hn Q) + 1 + 1 = recA k p (jrQ hn Q) + 2 by ring,
      hE 2 (by norm_num) le_rfl]
  · show u3.durations = H.durations
    rw [c2, b3, a3]; rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Mach.S13 (resume)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (H : MState)
    (hS : SInv n k (prmOf k n d β (ε / (5 * 4 ^ k)) δ) H)
    (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1) (hR : 2 ≤ Rt18 k d β),
    ∃ c V, DetRun (prog18 k) c (resume (aI18 k) H) V ∧
      c ≤ initCost k (Kc k n) + ZINVcost (Kc k n) + PARAMcost k n (Kc k n) d β ε + 1 ∧
      DInv18 (k := k) hn (prmOf k n (T13 ε) β (ε / (5 * 4 ^ k)) δ) d (mOf k d β ε) β
        (yR hn H.core.mem (H.core.ptrs 12)) H.durations 0 0 V ∧
      vT18 k d β (mOf k d β ε) ≤ β * ε / 40 :=
  @LindbladStructLearn.Mach.B.init18
end LindbladStructLearn.Mach.B
