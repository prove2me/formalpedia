-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RD1_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:14:58.775731+00:00
-- url     : https://prove2.me/submissions/eb0a996b-d510-4d7a-a6c2-09ef636c89af

import Mathlib
import Definitions.hex_29.hex_b2.Def_LindbladStructLearn_adjTermCoeff
import Definitions.hex_55.hex_39.Def_LindbladStructLearn_adjTermPauli
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_e7.hex_6e.Def_LindbladStructLearn_alg2Law
import Definitions.hex_1f.hex_70.Def_LindbladStructLearn_alg2Rounds
import Definitions.hex_50.hex_ab.Def_LindbladStructLearn_alg2Step
import Definitions.hex_a9.hex_2e.Def_LindbladStructLearn_alg2Weight
import Definitions.hex_f8.hex_31.Def_LindbladStructLearn_alg3Law
import Definitions.hex_0b.hex_f5.Def_LindbladStructLearn_alg4Iter
import Definitions.hex_ae.hex_1d.Def_LindbladStructLearn_Amat
import Definitions.hex_83.hex_eb.Def_LindbladStructLearn_ApproxDegLe
import Definitions.hex_d9.hex_a9.Def_LindbladStructLearn_b1Norm
import Definitions.hex_e7.hex_81.Def_LindbladStructLearn_boolChar
import Definitions.hex_ef.hex_de.Def_LindbladStructLearn_bornAmp
import Definitions.hex_28.hex_df.Def_LindbladStructLearn_branches
import Definitions.hex_1d.hex_a7.Def_LindbladStructLearn_chi
import Definitions.hex_77.hex_23.Def_LindbladStructLearn_confuses
import Definitions.hex_b4.hex_01.Def_LindbladStructLearn_coreProgram
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_dc.hex_46.Def_LindbladStructLearn_decodeLindblad
import Definitions.hex_da.hex_27.Def_LindbladStructLearn_deg
import Definitions.hex_5e.hex_73.Def_LindbladStructLearn_Eell
import Definitions.hex_a4.hex_e8.Def_LindbladStructLearn_eigenProj
import Definitions.hex_1b.hex_53.Def_LindbladStructLearn_Etrunc
import Definitions.hex_89.hex_c1.Def_LindbladStructLearn_expVec
import Definitions.hex_36.hex_da.Def_LindbladStructLearn_ext
import Definitions.hex_a0.hex_67.Def_LindbladStructLearn_FinDist_bind
import Definitions.hex_91.hex_40.Def_LindbladStructLearn_FinDist_expect
import Definitions.hex_40.hex_3c.Def_LindbladStructLearn_FinDist
import Definitions.hex_77.hex_5c.Def_LindbladStructLearn_FinDist_uniform
import Definitions.hex_f9.hex_d0.Def_LindbladStructLearn_Fvec
import Definitions.hex_c2.hex_c9.Def_LindbladStructLearn_goalInput
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_45.hex_10.Def_LindbladStructLearn_Idx
import Definitions.hex_7b.hex_00.Def_LindbladStructLearn_initState
import Definitions.hex_7e.hex_6c.Def_LindbladStructLearn_Instr
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_7e.hex_ca.Def_LindbladStructLearn_IsKLocal
import Definitions.hex_68.hex_1d.Def_LindbladStructLearn_IsLindbladParams
import Definitions.hex_2a.hex_67.Def_LindbladStructLearn_letterMul
import Definitions.hex_1a.hex_35.Def_LindbladStructLearn_letterPhase
import Definitions.hex_a5.hex_7b.Def_LindbladStructLearn_lindbladAdj
import Definitions.hex_de.hex_0e.Def_LindbladStructLearn_lindbladSuper
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_3c.hex_7d.Def_LindbladStructLearn_MState
import Definitions.hex_17.hex_f1.Def_LindbladStructLearn_ntr
import Definitions.hex_54.hex_11.Def_LindbladStructLearn_oneEigenProj
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_ac.hex_97.Def_LindbladStructLearn_pauliAvg
import Definitions.hex_0c.hex_e0.Def_LindbladStructLearn_pauliPhase
import Definitions.hex_b8.hex_b3.Def_LindbladStructLearn_pauliProd
import Definitions.hex_59.hex_91.Def_LindbladStructLearn_paulisOn
import Definitions.hex_6f.hex_b4.Def_LindbladStructLearn_Program
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_53.hex_79.Def_LindbladStructLearn_recordPair
import Definitions.hex_6a.hex_c6.Def_LindbladStructLearn_restrict
import Definitions.hex_52.hex_3c.Def_LindbladStructLearn_roundVec
import Definitions.hex_2d.hex_da.Def_LindbladStructLearn_Supplement_HamiltonianF
import Definitions.hex_a0.hex_9c.Def_LindbladStructLearn_Supplement_HamiltonianModel
import Definitions.hex_e2.hex_13.Def_LindbladStructLearn_Supplement_Learner
import Definitions.hex_ec.hex_cc.Def_LindbladStructLearn_Supplement_Session
import Definitions.hex_66.hex_9e.Def_LindbladStructLearn_toIdx
import Definitions.hex_0b.hex_93.Def_LindbladStructLearn_Vmat
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model
import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols
import Definitions.hex_fd.hex_07.Def_LindbladTolerant_Testing_quantum_instruments
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.trans {m1 m2 : ℕ} {s1 s2 s3 : MState} (h1 : DetRun P m1 s1 s2)
    (h2 : DetRun P m2 s2 s3) : DetRun P (m1 + m2) s1 s3 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  refine ⟨fun i hi => ?_, ?_⟩
  · by_cases hi1 : i < m1
    · exact h1a i hi1
    · have := h2a (i - m1) (by omega)
      rw [← h1b, ← Function.iterate_add_apply, show i - m1 + m1 = i by omega] at this
      exact this
  · rw [add_comm, Function.iterate_add_apply, h1b, h2b]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_work {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).work = s.work + 1 := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_output {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).output = s.output := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_durations {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).durations = s.durations := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma iter_props (s : MState) (m : ℕ)
    (h1 : ∀ i < m, ((dstep P)^[i] s).output = none ∧
      ∃ ins, P[((dstep P)^[i] s).core.pc]? = some ins ∧ IsDet ins) :
    ((dstep P)^[m] s).work = s.work + m ∧ ((dstep P)^[m] s).durations = s.durations ∧
      ((dstep P)^[m] s).output = s.output := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ha, hb, hc⟩ := ih (fun i hi => h1 i (by omega))
    obtain ⟨_, ins, hpc, hdet⟩ := h1 m (by omega)
    rw [Function.iterate_succ_apply', dstep_work hpc hdet, dstep_durations hpc hdet,
      dstep_output hpc hdet, ha, hb, hc]
    exact ⟨by ring, rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.work {m : ℕ} {s s' : MState} (h : DetRun P m s s') : s'.work = s.work + m := by
  rw [← h.2]; exact (iter_props s m h.1).1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.durations {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.durations = s.durations := by
  rw [← h.2]; exact (iter_props s m h.1).2.1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.output {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.output = s.output := by
  rw [← h.2]; exact (iter_props s m h.1).2.2
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_pc (s : MState) (a : ℕ) : (setpc s a).core.pc = a := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_ptrs (s : MState) (a : ℕ) : (setpc s a).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_output (s : MState) (a : ℕ) : (setpc s a).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_output (i : Instr) (s : MState) : (ains i s).output = s.output := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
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
lemma Exec.output {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) : s'.output = s.output := by
  induction h with
  | ins i s _ => exact ains_output i s
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.work {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) : s'.work = s.work + m := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]; ring
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; simp only [tick] at ih1 ⊢; rw [ih1]; ring
  | iteT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.durations {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) :
    s'.durations = s.durations := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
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
@[simp] lemma cset_output (s : MState) (d : ℕ) (c : ℤ) : (cset s d c).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_output (s : MState) : (tick s).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_output' (i : Instr) (s : MState) : (ains i s).output = s.output := ains_output i s
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.trans {s t u : MState} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.tick {s t : MState} (h : Same s t) : Same s (tick t) := h
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_core (s : MState) : (tick s).core = s.core := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_intMem (s : MState) : (tick s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_work (s : MState) : (tick s).work = s.work + 1 := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_durations (s : MState) : (tick s).durations = s.durations := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.trans {s t u : MState} {S : Finset ℕ} (h1 : RegFix s t S) (h2 : RegFix t u S) : RegFix s u S :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun q hq => (h2.2.2.2 q hq).trans (h1.2.2.2 q hq)⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.tick {s t : MState} {S : Finset ℕ} (h : RegFix s t S) : RegFix s (tick t) S := h
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.output {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) : s'.output = s.output := by
  induction h with
  | ins i s _ => exact ains_output i s
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | iteRT _ _ ih => exact ih
  | iteRF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.work {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) : s'.work = s.work + m := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]; ring
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; simp only [tick] at ih1 ⊢; rw [ih1]; ring
  | iteT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
  | iteRT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteRF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.durations {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    s'.durations = s.durations := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | iteRT _ _ ih => exact ih
  | iteRF _ _ ih => exact ih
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
/-- loop rule with an indexed invariant -/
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
variable (s : MState)
@[simp] lemma ains_pset (q : ℕ) (c : ℤ) : ains (.core (.pset q c)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q c, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pcopy (q q' : ℕ) : ains (.core (.pcopy q q')) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q'), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pinc (q : ℕ) : ains (.core (.pinc q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q + 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pdec (q : ℕ) : ains (.core (.pdec q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q - 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_padd (d a b : ℕ) : ains (.pointerAdd d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a + s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_psub (d a b : ℕ) : ains (.pointerSub d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a - s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_iload (d a : ℕ) : ains (.integerLoad d a) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.intMem (s.core.ptrs a)), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_load (d q : ℕ) : ains (.core (.load d q)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.mem (s.core.ptrs q)), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_store (q i : ℕ) : ains (.core (.store q i)) s =
    ⟨⟨s.core.pc, s.core.regs, s.core.ptrs, Function.update s.core.mem (s.core.ptrs q) (s.core.regs i)⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_const (d : ℕ) (c : ℝ) : ains (.core (.const d c)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d c, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_add (d a b : ℕ) : ains (.core (.add d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a + s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_sub (d a b : ℕ) : ains (.core (.sub d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a - s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_mul (d a b : ℕ) : ains (.core (.mul d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a * s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_div (d a b : ℕ) : ains (.core (.div d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a / s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_istore (a b : ℕ) : ains (.integerStore a b) s =
    ⟨s.core, Function.update s.intMem (s.core.ptrs a) (s.core.ptrs b), s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma tick_eq : tick s = ⟨s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_p2r (s : MState) (d a : ℕ) : ains (.pointerReal d a) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.ptrs a : ℝ), s.core.ptrs, s.core.mem⟩, s.intMem, s.output,
      s.durations, s.work + 1⟩ := rfl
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
lemma Runs.seq {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) : Runs (.seq a b) s R (c1 + c2) := by
  obtain ⟨s1, m1, he1, hm1, hq1⟩ := ha
  obtain ⟨s2, m2, he2, hm2, hq2⟩ := hb s1 hq1
  exact ⟨s2, m1 + m2, Exec2.seq he1 he2, by omega, hq2⟩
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
/-- loop rule in `Runs` form: an indexed invariant `Inv j` for `j ≤ T` -/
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
lemma Runs.output {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    Runs st s (fun s' => Q s' ∧ s'.output = s.output ∧ s'.durations = s.durations ∧
      s.work ≤ s'.work ∧ s'.work ≤ s.work + c) c := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm, hq, he.output, he.durations, by rw [he.work]; omega, by rw [he.work]; omega⟩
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
lemma Runs.ins {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} (h : Q (ains i s)) :
    Runs (.ins i) s Q 1 := ⟨ains i s, 1, Exec2.ins i s hp, le_rfl, h⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_intMem (s : MState) : (tick s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_durations (s : MState) : (tick s).durations = s.durations := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.tick {s t : MState} {S : Set ℕ} (h : FrP s t S) : FrP s (Mach.tick t) S :=
  ⟨h.intMem, h.mem, h.regs, h.ptrs, h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.trans {s t u : MState} {S : Set ℕ} (h1 : FrP s t S) (h2 : FrP t u S) : FrP s u S :=
  ⟨h2.intMem.trans h1.intMem, h2.mem.trans h1.mem, h2.regs.trans h1.regs,
    fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), h2.output.trans h1.output, h2.durations.trans h1.durations⟩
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
lemma Runs.ins_one {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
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
/-- loop rule with iteration-dependent costs -/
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma gtFlag_noLoop (f a b d : ℕ) : (gtFlag f a b d).NoLoop := by simp [gtFlag, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma gtFlag_fin (f a b d : ℕ) (x : MState) (hfd : f ≠ d) :
    let y := (gtFlag f a b d).fin x
    y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧ y.durations = x.durations ∧
    y.core.ptrs = Function.update x.core.ptrs f (if x.core.regs b < x.core.regs a then 1 else 0) ∧
    y.core.regs = Function.update x.core.regs d (x.core.regs a - x.core.regs b) ∧
    (gtFlag f a b d).steps x ≤ 4 := by
  intro y
  have hs : (gtFlag f a b d).steps x ≤ 4 :=
    (Stmt2.steps_le_msteps _ _).trans (by simp [gtFlag, sq, Stmt2.msteps])
  by_cases h : x.core.regs a - x.core.regs b ≤ 0
  · have hy : y = ains (.core (.pset f 0)) (tick (ains (.core (.sub d a b)) x)) := by
      simp only [y, gtFlag, sq, Stmt2.fin]; rw [if_pos (by simpa [Function.update_apply, ains_sub, rsu, Stmt2.fin] using h)]; rfl
    rw [hy]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, hs⟩
    simp only [ains_pset, tick_eq, ains_sub]
    rw [if_neg (by linarith)]
  · have hy : y = tick (ains (.core (.pset f 1)) (tick (ains (.core (.sub d a b)) x))) := by
      simp only [y, gtFlag, sq, Stmt2.fin]; rw [if_neg (by simpa [Function.update_apply, ains_sub, rsu, Stmt2.fin] using h)]; rfl
    rw [hy]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, hs⟩
    simp only [ains_pset, tick_eq, ains_sub]
    rw [if_pos (by linarith)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma gam_loop (x : MState) (thr : ℝ) (hthr : 0 < thr) (h54 : x.core.regs 54 = 3) (h55 : x.core.regs 55 = 3 / 4)
    (h56 : x.core.regs 56 = thr) (h101 : x.core.ptrs 101 = 0) (h10 : x.core.ptrs 10 = 0)
    (h102 : x.core.ptrs 102 = if thr < 3 then 1 else 0) :
    Runs (.loop 102 10 gamBody) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧
      y.durations = x.durations ∧ (∀ q, q ≠ 101 → q ≠ 102 → y.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, q ≠ 54 → q ≠ 58 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 101 = gamN 3 thr hthr ∧
      y.core.regs 54 = 3 * (3 / 4) ^ gamN 3 thr hthr) (gamN 3 thr hthr * 8 + 1) := by
  set G := gamN 3 thr hthr
  let Inv : ℕ → MState → Prop := fun i y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
    y.output = x.output ∧ y.durations = x.durations ∧ (∀ q, q ≠ 101 → q ≠ 102 → y.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q ≠ 54 → q ≠ 58 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 101 = i ∧
    y.core.regs 54 = 3 * (3 / 4) ^ i ∧ y.core.ptrs 102 = if thr < 3 * (3 / 4) ^ i then 1 else 0
  refine (Runs.loop (x := 102) (y := 10) Inv G 6 (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp [h101], by simp [h54],
      by simp [h102]⟩).mono (fun z ⟨sT, hT, e⟩ => by
        subst e; exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
          hT.2.2.2.2.2.2.2.1⟩) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, yp, -, -, -, y102⟩ := hy
    have : thr < 3 * (3 / 4 : ℝ) ^ i := by
      have := Nat.find_min (gam_exists 3 thr hthr) hi; push Not at this; exact this
    rw [y102, if_pos this, yp 10 (by decide) (by decide), h10]; norm_num
  · obtain ⟨yi, ym, yo, yd, yp, yr, y101, y54, y102⟩ := hy
    refine Runs.of_fin (by simp [gamBody, sq, Stmt2.NoLoop, Plain, gtFlag_noLoop]) ?_
      ((Stmt2.steps_le_msteps _ _).trans (by simp [gamBody, gtFlag, sq, Stmt2.msteps]))
    set z := ains (.core (.pinc 101)) (ains (.core (.mul 54 54 55)) (tick y)) with hz
    have e : gamBody.fin (tick y) = (gtFlag 102 54 56 58).fin z := rfl
    rw [e]
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := gtFlag_fin 102 54 56 58 z (by decide)
    simp only [tick_eq]
    have z54 : z.core.regs 54 = 3 * (3 / 4) ^ (i + 1) := by
      simp [hz, Function.update_apply, y54, yr 55 (by decide) (by decide), h55]; ring
    have z56 : z.core.regs 56 = thr := by
      simp [hz, Function.update_apply, yr 56 (by decide) (by decide), h56]
    refine ⟨g1.trans yi, g2.trans ym, g3.trans yo, g4.trans yd, fun q a1 a2 => ?_, fun q a1 a2 => ?_, ?_, ?_, ?_⟩
    · rw [g5, Function.update_apply, if_neg a2]; simp [hz, Function.update_apply, a1, yp q a1 a2]
    · rw [g6, Function.update_apply, if_neg a2]; simp [hz, Function.update_apply, a1, yr q a1 a2]
    · rw [g5, Function.update_apply, if_neg (by decide)]; simp [hz, y101]
    · rw [g6, Function.update_apply, if_neg (by decide), z54]
    · rw [g5, Function.update_apply, if_pos rfl, z54, z56]
  · obtain ⟨-, -, -, -, yp, -, -, -, y102⟩ := hy
    have : ¬ thr < 3 * (3 / 4 : ℝ) ^ G := by
      have := Nat.find_spec (gam_exists 3 thr hthr); push Not; exact this
    rw [y102, if_neg this, yp 10 (by decide) (by decide), h10]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma j_loop (x : MState) (X : ℝ) (h61 : x.core.regs 61 = X) (h62 : x.core.regs 62 = 1)
    (h105 : x.core.ptrs 105 = 0) (h10 : x.core.ptrs 10 = 0)
    (h108 : x.core.ptrs 108 = if 1 < X then 1 else 0) :
    Runs (.loop 108 10 jBody) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧
      y.durations = x.durations ∧ (∀ q, q ≠ 105 → q ≠ 108 → y.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, q ≠ 58 → q ≠ 62 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 105 = jN X ∧
      y.core.regs 62 = 2 ^ jN X) (jN X * 8 + 1) := by
  set J := jN X
  let Inv : ℕ → MState → Prop := fun i y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
    y.output = x.output ∧ y.durations = x.durations ∧ (∀ q, q ≠ 105 → q ≠ 108 → y.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q ≠ 58 → q ≠ 62 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 105 = i ∧
    y.core.regs 62 = 2 ^ i ∧ y.core.ptrs 108 = if (2 : ℝ) ^ i < X then 1 else 0
  refine (Runs.loop (x := 108) (y := 10) Inv J 6 (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp [h105], by simp [h62],
      by simp [h108]⟩).mono (fun z ⟨sT, hT, e⟩ => by
        subst e; exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
          hT.2.2.2.2.2.2.2.1⟩) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, yp, -, -, -, y108⟩ := hy
    have : (2 : ℝ) ^ i < X := by
      have := Nat.find_min (j_exists X) hi; push Not at this; exact this
    rw [y108, if_pos this, yp 10 (by decide) (by decide), h10]; norm_num
  · obtain ⟨yi, ym, yo, yd, yp, yr, y105, y62, y108⟩ := hy
    refine Runs.of_fin (by simp [jBody, sq, Stmt2.NoLoop, Plain, gtFlag_noLoop]) ?_
      ((Stmt2.steps_le_msteps _ _).trans (by simp [jBody, gtFlag, sq, Stmt2.msteps]))
    set z := ains (.core (.pinc 105)) (ains (.core (.add 62 62 62)) (tick y)) with hz
    have e : jBody.fin (tick y) = (gtFlag 108 61 62 58).fin z := rfl
    rw [e]
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := gtFlag_fin 108 61 62 58 z (by decide)
    simp only [tick_eq]
    have z62 : z.core.regs 62 = 2 ^ (i + 1) := by simp [hz, Function.update_apply, y62]; ring
    have z61 : z.core.regs 61 = X := by simp [hz, Function.update_apply, yr 61 (by decide) (by decide), h61]
    refine ⟨g1.trans yi, g2.trans ym, g3.trans yo, g4.trans yd, fun q a1 a2 => ?_, fun q a1 a2 => ?_, ?_, ?_, ?_⟩
    · rw [g5, Function.update_apply, if_neg a2]; simp [hz, Function.update_apply, a1, yp q a1 a2]
    · rw [g6, Function.update_apply, if_neg a1]; simp [hz, Function.update_apply, a2, yr q a1 a2]
    · rw [g5, Function.update_apply, if_neg (by decide)]; simp [hz, y105]
    · rw [g6, Function.update_apply, if_neg (by decide), z62]
    · rw [g5, Function.update_apply, if_pos rfl, z62, z61]
  · obtain ⟨-, -, -, -, yp, -, -, -, y108⟩ := hy
    have : ¬ (2 : ℝ) ^ J < X := by have := Nat.find_spec (j_exists X); push Not; exact this
    rw [y108, if_neg this, yp 10 (by decide) (by decide), h10]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma ceil_loop (x : MState) (rl : ℝ) (hrl : 0 ≤ rl) (h67 : x.core.regs 67 = rl) (h70 : x.core.regs 70 = 0)
    (h107 : x.core.ptrs 107 = 0) (h10 : x.core.ptrs 10 = 0)
    (h109 : x.core.ptrs 109 = if 0 < rl then 1 else 0) :
    Runs (.loop 109 10 ceilBody) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧
      y.durations = x.durations ∧ (∀ q, q ≠ 107 → q ≠ 109 → y.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, q ≠ 58 → q ≠ 70 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 107 = ⌈rl⌉₊ ∧
      y.core.regs 70 = ⌈rl⌉₊) (⌈rl⌉₊ * 8 + 1) := by
  set C := ⌈rl⌉₊
  let Inv : ℕ → MState → Prop := fun i y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
    y.output = x.output ∧ y.durations = x.durations ∧ (∀ q, q ≠ 107 → q ≠ 109 → y.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q ≠ 58 → q ≠ 70 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 107 = i ∧
    y.core.regs 70 = i ∧ y.core.ptrs 109 = if (i : ℝ) < rl then 1 else 0
  refine (Runs.loop (x := 109) (y := 10) Inv C 6 (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp [h107], by simp [h70],
      by simp [h109]⟩).mono (fun z ⟨sT, hT, e⟩ => by
        subst e; exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
          hT.2.2.2.2.2.2.2.1⟩) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, yp, -, -, -, y109⟩ := hy
    have : (i : ℝ) < rl := Nat.lt_ceil.1 hi
    rw [y109, if_pos this, yp 10 (by decide) (by decide), h10]; norm_num
  · obtain ⟨yi, ym, yo, yd, yp, yr, y107, y70, y109⟩ := hy
    refine Runs.of_fin (by simp [ceilBody, sq, Stmt2.NoLoop, Plain, gtFlag_noLoop]) ?_
      ((Stmt2.steps_le_msteps _ _).trans (by simp [ceilBody, gtFlag, sq, Stmt2.msteps]))
    set z := ains (.pointerReal 70 107) (ains (.core (.pinc 107)) (tick y)) with hz
    have e : ceilBody.fin (tick y) = (gtFlag 109 67 70 58).fin z := rfl
    rw [e]
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := gtFlag_fin 109 67 70 58 z (by decide)
    simp only [tick_eq]
    have z70 : z.core.regs 70 = ((i + 1 : ℕ) : ℝ) := by simp [hz, Function.update_apply, y107]
    have z67 : z.core.regs 67 = rl := by simp [hz, Function.update_apply, yr 67 (by decide) (by decide), h67]
    refine ⟨g1.trans yi, g2.trans ym, g3.trans yo, g4.trans yd, fun q a1 a2 => ?_, fun q a1 a2 => ?_, ?_, ?_, ?_⟩
    · rw [g5, Function.update_apply, if_neg a2]; simp [hz, Function.update_apply, a1, yp q a1 a2]
    · rw [g6, Function.update_apply, if_neg a1]; simp [hz, Function.update_apply, a2, yr q a1 a2]
    · rw [g5, Function.update_apply, if_neg (by decide)]; simp [hz, y107]
    · rw [g6, Function.update_apply, if_neg (by decide), z70]
    · rw [g5, Function.update_apply, if_pos rfl, z70, z67]
  · obtain ⟨-, -, -, -, yp, -, -, -, y109⟩ := hy
    have : ¬ (C : ℝ) < rl := not_lt.2 (Nat.le_ceil rl)
    rw [y109, if_neg this, yp 10 (by decide) (by decide), h10]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
lemma lev_step (t m : ℝ) (hm : 0 ≤ m) (x : MState) (h55 : x.core.regs 55 = 3 / 4) (h50 : x.core.regs 50 = t)
    (h10 : x.core.ptrs 10 = 0) (ℓ : ℕ) (y : MState) (hy : levInv t m x ℓ y) :
    Runs levBody (tick y) (fun z => levInv t m x (ℓ + 1) (tick z)) (levCost m ℓ) := by
  classical
  obtain ⟨yo, yd, yp, yr, y106, y67, y68, yL, yZ⟩ := hy
  have hstr : levBody = .seq (pin 106) (.seq (rmu 67 67 55) (.seq (ps 107 0) (.seq (rcn 70 0)
      (.seq (gtFlag 109 67 70 58) (.seq (.loop 109 10 ceilBody) (sq [p2r 69 106, rmu 68 68 50, rdi 68 68 69,
        p2r 70 107, rdi 71 68 70, pad 110 76 106, ist 110 107, rst 110 71])))))) := rfl
  rw [hstr]
  unfold levCost
  refine Runs.ins_pred (i := .core (.pinc 106)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.mul 67 67 55)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 107 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.const 70 0)) trivial ?_ (by omega)
  set y4 := ains (.core (.const 70 0)) (ains (.core (.pset 107 0)) (ains (.core (.mul 67 67 55))
    (ains (.core (.pinc 106)) (tick y)))) with hy4
  set rl := m * (3 / 4) ^ (ℓ + 1)
  have hrl : 0 ≤ rl := by positivity
  have y4_67 : y4.core.regs 67 = rl := by
    simp [hy4, Function.update_apply, y67, yr 55 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), h55, rl]; ring
  refine Runs.seq_pred (Runs.fin (gtFlag_noLoop 109 67 70 58) y4) (fun y5 hy5 => ?_)
    (c1 := (gtFlag 109 67 70 58).steps y4) ?_
  rotate_left
  · have := (gtFlag_fin 109 67 70 58 y4 (by decide)).2.2.2.2.2.2; omega
  subst hy5
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := gtFlag_fin 109 67 70 58 y4 (by decide)
  set y5 := (gtFlag 109 67 70 58).fin y4 with hy5
  have hc := ceil_loop y5 rl hrl (by rw [f6, Function.update_apply, if_neg (by decide), y4_67])
    (by rw [f6, Function.update_apply, if_neg (by decide)]; simp [hy4]) (by rw [f5]; simp [hy4])
    (by rw [f5]; simp [hy4, yp 10 (by decide) (by decide) (by decide) (by decide), h10])
    (by rw [f5, y4_67]; simp [hy4])
  have hml : mlev m (ℓ + 1) = ⌈rl⌉₊ := rfl
  refine Runs.seq_pred hc (fun y6 hy6 => ?_) (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hy6
  refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ ((Stmt2.steps_le_msteps _ _).trans
    (by simp [sq, Stmt2.msteps]; omega))
  -- facts about y6
  have y6p : ∀ q, q ≠ 106 → q ≠ 107 → q ≠ 109 → q ≠ 110 → y6.core.ptrs q = x.core.ptrs q := by
    intro q a1 a2 a3 a4
    rw [c5 q a2 a3, f5, Function.update_apply, if_neg a3]
    simp [hy4, Function.update_apply, a1, a2, yp q a1 a2 a3 a4]
  have y6_106 : y6.core.ptrs 106 = ℓ + 1 := by
    rw [c5 106 (by decide) (by decide), f5, Function.update_apply, if_neg (by decide)]
    simp [hy4, y106]
  have y6r : ∀ q, q ≠ 58 → q ≠ 67 → q ≠ 68 → q ≠ 69 → q ≠ 70 → q ≠ 71 → y6.core.regs q = x.core.regs q := by
    intro q a1 a2 a3 a4 a5 a6
    rw [c6 q a1 a5, f6, Function.update_apply, if_neg a1]
    simp [hy4, Function.update_apply, a2, a5, yr q a1 a2 a3 a4 a5 a6]
  have y6_68 : y6.core.regs 68 = t ^ ℓ / ℓ.factorial := by
    rw [c6 68 (by decide) (by decide), f6, Function.update_apply, if_neg (by decide)]
    simp [hy4, Function.update_apply, y68]
  have y6_67 : y6.core.regs 67 = rl := by
    rw [c6 67 (by decide) (by decide), f6, Function.update_apply, if_neg (by decide), y4_67]
  have y6i : y6.intMem = y.intMem := by rw [c1, f1]; simp [hy4]
  have y6m : y6.core.mem = y.core.mem := by rw [c2, f2]; simp [hy4]
  have y6_50 : y6.core.regs 50 = t := by
    rw [y6r 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h50]
  have y6_76 : y6.core.ptrs 76 = x.core.ptrs 76 := y6p 76 (by decide) (by decide) (by decide) (by decide)
  have hml0 : (0 : ℝ) < mlev m (ℓ + 1) ∨ mlev m (ℓ + 1) = 0 := by
    rcases Nat.eq_zero_or_pos (mlev m (ℓ + 1)) with h | h
    · right; exact h
    · left; exact_mod_cast h
  simp only [sq, Stmt2.fin, p2r, rmu, rdi, pad, ist, rst, ains_p2r, ains_mul, ains_div, ains_padd, ains_istore,
    ains_store, tick_eq]
  refine ⟨c3.trans (f3.trans (by simp [hy4, yo])), c4.trans (f4.trans (by simp [hy4, yd])),
    fun q a1 a2 a3 a4 => ?_, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, ?_, ?_, fun l hl1 hl2 => ?_, fun z hz => ?_⟩
  · simp only [Function.update_apply, if_neg a4]; exact y6p q a1 a2 a3 a4
  · simp only [Function.update_apply, if_neg a4, if_neg a6, if_neg a3, if_neg a5]
    exact y6r q a1 a2 a3 a4 a5 a6
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [y6_106]; push_cast; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [y6_67]
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [y6_68, y6_50, y6_106, Nat.factorial_succ]; push_cast
    field_simp; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [y6_76, y6_106]
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hl2) with h | h
    · have hne : x.core.ptrs 76 + (l : ℤ) ≠ x.core.ptrs 76 + ((ℓ + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [if_neg (by push_cast at hne ⊢; exact hne), if_neg (by push_cast at hne ⊢; exact hne), y6i, y6m]
      exact yL l hl1 (by omega)
    · subst h
      rw [if_pos (by push_cast; ring), if_pos (by push_cast; ring)]
      refine ⟨by rw [c7]; rfl, ?_⟩
      unfold flev
      rw [y6_68, y6_50, c7, Nat.factorial_succ, hml]
      push_cast
      rcases Nat.eq_zero_or_pos ⌈rl⌉₊ with h0 | hpos
      · rw [h0]; simp
      · have : (0 : ℝ) < ⌈rl⌉₊ := by exact_mod_cast hpos
        field_simp; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [y6_76, y6_106]
    have hne : z ≠ x.core.ptrs 76 + ((ℓ + 1 : ℕ) : ℤ) := hz (ℓ + 1) (by omega) le_rfl
    rw [if_neg (by push_cast at hne ⊢; exact hne), if_neg (by push_cast at hne ⊢; exact hne), y6i, y6m]
    exact yZ z (fun l hl1 hl2 => hz l hl1 (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma lev_loop (t m : ℝ) (hm : 0 ≤ m) (x : MState) (Γ : ℕ) (h101 : x.core.ptrs 101 = Γ)
    (h106 : x.core.ptrs 106 = 0) (h55 : x.core.regs 55 = 3 / 4) (h50 : x.core.regs 50 = t)
    (h10 : x.core.ptrs 10 = 0) (h67 : x.core.regs 67 = m) (h68 : x.core.regs 68 = 1) :
    Runs (.loop 101 106 levBody) x (fun y => ∃ sT, levInv t m x Γ sT ∧ y = tick sT)
      (∑ ℓ ∈ Finset.range Γ, (levCost m ℓ + 2) + 1) := by
  refine Runs.loopV (x := 101) (y := 106) (levInv t m x) Γ (levCost m)
    (fun ℓ hℓ y hy => ⟨?_, lev_step t m hm x h55 h50 h10 ℓ y hy⟩) (fun y hy => ?_) x ?_
  · rw [hy.2.2.1 101 (by decide) (by decide) (by decide) (by decide), h101, hy.2.2.2.2.1]
    exact_mod_cast not_le.2 hℓ
  · rw [hy.2.2.1 101 (by decide) (by decide) (by decide) (by decide), h101, hy.2.2.2.2.1]
  · exact ⟨rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, by simp [h106], by simp [h67],
      by simp [h68], fun l h1 h2 => absurd h2 (by omega), fun _ _ => ⟨rfl, rfl⟩⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma RD1_eq : RD1 = (.seq (ps 100 1) (.seq (rld 50 100) (.seq (pin 100) (.seq (rld 51 100) (.seq (pin 100) (.seq (rld 52 100) (.seq (rmu 53 50 51) (.seq (rcn 57 8) (.seq (rdi 56 53 57) (.seq (rcn 54 3) (.seq (rcn 55 (3 / 4)) (.seq (ps 101 0) (.seq (gtFlag 102 54 56 58) (.seq (.loop 102 10 gamBody) (.seq (ps 100 1) (.seq (ild 103 100) (.seq (.ite 103 11 (pcp 103 11) skp) (.seq (p2r 59 14) (.seq (p2r 60 103) (.seq (rmu 61 59 60) (.seq (rmu 61 61 57) (.seq (rdi 61 61 52) (.seq (rcn 62 1) (.seq (ps 105 0) (.seq (gtFlag 108 61 62 58) (.seq (.loop 108 10 jBody) (.seq (p2r 64 105) (.seq (rcn 65 768) (.seq (rmu 63 64 65) (.seq (rmu 66 53 53) (.seq (rdi 63 63 66) (.seq (rad 67 63 25) (.seq (rcn 68 1) (.seq (ps 106 0) (.loop 101 106 levBody))))))))))))))))))))))))))))))))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 16000000 in
theorem RD1_run (P : RParams) (h : 0 < P.teta) (hd : 0 < P.delta) (s : MState)
    (m1 : s.core.mem 1 = P.t) (m2 : s.core.mem 2 = P.eta) (m3 : s.core.mem 3 = P.delta)
    (i1 : s.intMem 1 = P.T) (hT : 0 ≤ P.T) (h14 : s.core.ptrs 14 = P.K) (h10 : s.core.ptrs 10 = 0)
    (h11 : s.core.ptrs 11 = 1) (h25 : s.core.regs 25 = 0) :
    Runs RD1 s (RD1Post P h s) (rd1Cost P h) := by
  classical
  rw [RD1_eq]
  refine Runs.ins_pred (i := .core (.pset 100 1)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.load 50 100)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.pinc 100)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.load 51 100)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.pinc 100)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.load 52 100)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.mul 53 50 51)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.const 57 8)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.div 56 53 57)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.const 54 3)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.const 55 (3 / 4))) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.pset 101 0)) trivial ?_ (by unfold rd1Cost; omega)
  set s12 := (ains (.core (.pset 101 0)) (ains (.core (.const 55 (3 / 4))) (ains (.core (.const 54 3)) (ains (.core (.div 56 53 57)) (ains (.core (.const 57 8)) (ains (.core (.mul 53 50 51)) (ains (.core (.load 52 100)) (ains (.core (.pinc 100)) (ains (.core (.load 51 100)) (ains (.core (.pinc 100)) (ains (.core (.load 50 100)) (ains (.core (.pset 100 1)) s)))))))))))) with hs12
  have s12r : ∀ q, q < 50 ∨ 71 < q → s12.core.regs q = s.core.regs q := by
    intro q hq
    simp only [hs12, ains_pset, ains_load, ains_pinc, ains_mul, ains_const, ains_div, Function.update_apply]
    split_ifs <;> first | rfl | omega
  have s12p : ∀ q, q < 100 ∨ 110 < q → s12.core.ptrs q = s.core.ptrs q := by
    intro q hq
    simp only [hs12, ains_pset, ains_load, ains_pinc, ains_mul, ains_const, ains_div, Function.update_apply]
    split_ifs <;> first | rfl | omega
  have e53 : s12.core.regs 53 = P.teta := by simp [hs12, Function.update_apply, m1, m2, RParams.teta]
  have e56 : s12.core.regs 56 = P.teta / 8 := by simp [hs12, Function.update_apply, m1, m2, RParams.teta]
  have e54 : s12.core.regs 54 = 3 := by simp [hs12, Function.update_apply]
  have e55 : s12.core.regs 55 = 3 / 4 := by simp [hs12, Function.update_apply]
  have e52 : s12.core.regs 52 = P.delta := by simp [hs12, Function.update_apply, m3]
  have e50 : s12.core.regs 50 = P.t := by simp [hs12, Function.update_apply, m1]
  have thr0 : 0 < P.teta / 8 := by positivity
  have hG : gamN 3 (P.teta / 8) thr0 = P.Gam h := rfl
  have hJ : P.J = jN P.X := rfl
  -- Γ
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := gtFlag_fin 102 54 56 58 s12 (by decide)
  refine Runs.seq_pred (Runs.fin (gtFlag_noLoop 102 54 56 58) s12) (fun s13 hs13 => ?_)
    (c1 := (gtFlag 102 54 56 58).steps s12) (by unfold rd1Cost; omega)
  subst hs13
  set s13 := (gtFlag 102 54 56 58).fin s12 with hs13
  have hg := gam_loop s13 (P.teta / 8) thr0 (by rw [f6]; simp [e54]) (by rw [f6]; simp [e55])
    (by rw [f6]; simp [e56]) (by rw [f5]; simp [hs12]) (by rw [f5]; simp [s12p 10 (by omega), h10])
    (by rw [f5]; simp [e54, e56])
  refine Runs.seq_pred hg (fun s14 hs14 => ?_) (by unfold rd1Cost; unfold RParams.Gam; omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs14
  refine Runs.ins_pred (i := .core (.pset 100 1)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .integerLoad 103 100) trivial ?_ (by unfold rd1Cost; omega)
  set s16 := (ains (.integerLoad 103 100) (ains (.core (.pset 100 1)) s14)) with hs16
  have s16_103 : s16.core.ptrs 103 = P.T := by
    simp [hs16, Function.update_apply, a1, f1, hs12, i1]
  -- T' = max T 1
  let Q17 : MState → Prop := fun y => y.intMem = s16.intMem ∧ y.core.mem = s16.core.mem ∧
    y.core.regs = s16.core.regs ∧ y.output = s16.output ∧ y.durations = s16.durations ∧
    (∀ q, q ≠ 103 → y.core.ptrs q = s16.core.ptrs q) ∧ y.core.ptrs 103 = max P.T 1
  have s16_11 : s16.core.ptrs 11 = 1 := by
    simp [hs16, Function.update_apply, a5 11 (by decide) (by decide), f5, s12p 11 (by omega), h11]
  refine Runs.seq_pred (Q := Q17) (c1 := 3) ?_ (fun s17 hs17 => ?_) (by unfold rd1Cost; omega)
  · by_cases hT1 : P.T ≤ 1
    · have c : s16.core.ptrs 103 ≤ s16.core.ptrs 11 := by rw [s16_103, s16_11]; exact hT1
      refine (Runs.ite_t (c := 1) c (Runs.ins_one (i := .core (.pcopy 103 11)) trivial ?_ le_rfl)).mono
        (fun _ h => h) (by omega)
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by simp [Function.update_apply, hq], ?_⟩
      simp [s16_11]; omega
    · have c : ¬ s16.core.ptrs 103 ≤ s16.core.ptrs 11 := by rw [s16_103, s16_11]; exact hT1
      refine (Runs.ite_f (c := 1) c (Runs.ins_one (i := .core (.pcopy 0 0)) trivial ?_ le_rfl)).mono
        (fun _ h => h) (by omega)
      simp only [ains_pcopy, tick_eq, Function.update_eq_self]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => rfl, ?_⟩
      rw [s16_103]; omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hs17
  refine Runs.ins_pred (i := .pointerReal 59 14) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .pointerReal 60 103) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.mul 61 59 60)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.mul 61 61 57)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.div 61 61 52)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.const 62 1)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.pset 105 0)) trivial ?_ (by unfold rd1Cost; omega)
  set s24 := (ains (.core (.pset 105 0)) (ains (.core (.const 62 1)) (ains (.core (.div 61 61 52)) (ains (.core (.mul 61 61 57)) (ains (.core (.mul 61 59 60)) (ains (.pointerReal 60 103) (ains (.pointerReal 59 14) s17))))))) with hs24
  have e61 : s24.core.regs 61 = P.X := by
    simp [hs24, Function.update_apply, b7, b6 14 (by decide), b3, hs16, a5 14 (by decide) (by decide),
      a6 52 (by decide) (by decide), a6 57 (by decide) (by decide), f6, f5, s12p 14 (by omega), h14, e52,
      hs12, RParams.X, m3]
    try ring
  have s24p : ∀ q, q ≠ 103 → q ≠ 105 → s24.core.ptrs q = s16.core.ptrs q := by
    intro q a1 a2; simp [hs24, Function.update_apply, a2, b6 q a1]
  have s24r : ∀ q, q < 59 ∨ 62 < q → s24.core.regs q = s16.core.regs q := by
    intro q hq; simp only [hs24, ains_p2r, ains_mul, ains_div, ains_const, ains_pset, Function.update_apply, b3]
    split_ifs <;> first | rfl | omega
  have s16r : ∀ q, q ≠ 54 → q ≠ 58 → s16.core.regs q = s12.core.regs q := by
    intro q a1 a2; simp only [hs16, ains_pset, ains_iload]; rw [a6 q a1 a2, f6, Function.update_apply, if_neg a2]
  have s16i : s16.intMem = s.intMem := by
    simp only [hs16, ains_pset, ains_iload]; rw [a1, f1]; simp [hs12]
  have s16m : s16.core.mem = s.core.mem := by
    simp only [hs16, ains_pset, ains_iload]; rw [a2, f2]; simp [hs12]
  -- j0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := gtFlag_fin 108 61 62 58 s24 (by decide)
  refine Runs.seq_pred (Runs.fin (gtFlag_noLoop 108 61 62 58) s24) (fun s25 hs25 => ?_)
    (c1 := (gtFlag 108 61 62 58).steps s24) (by unfold rd1Cost; omega)
  subst hs25
  set s25 := (gtFlag 108 61 62 58).fin s24 with hs25
  have hj := j_loop s25 P.X (by rw [g6]; simp [e61]) (by rw [g6]; simp [hs24])
    (by rw [g5]; simp [hs24]) (by rw [g5]; simp [s24p 10 (by decide) (by decide), hs16, Function.update_apply,
      a5 10 (by decide) (by decide), f5, s12p 10 (by omega), h10, b6 10 (by decide)])
    (by rw [g5, Function.update_self, e61, show s24.core.regs 62 = 1 by simp [hs24]])
  refine Runs.seq_pred hj (fun s26 hs26 => ?_) (by unfold rd1Cost; unfold RParams.J; omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hs26
  refine Runs.ins_pred (i := .pointerReal 64 105) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.const 65 768)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.mul 63 64 65)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.mul 66 53 53)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.div 63 63 66)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.add 67 63 25)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.const 68 1)) trivial ?_ (by unfold rd1Cost; omega)
  refine Runs.ins_pred (i := .core (.pset 106 0)) trivial ?_ (by unfold rd1Cost; omega)
  set s34 := (ains (.core (.pset 106 0)) (ains (.core (.const 68 1)) (ains (.core (.add 67 63 25)) (ains (.core (.div 63 63 66)) (ains (.core (.mul 66 53 53)) (ains (.core (.mul 63 64 65)) (ains (.core (.const 65 768)) (ains (.pointerReal 64 105) s26)))))))) with hs34
  have s26r : ∀ q, q ≠ 58 → q ≠ 62 → s26.core.regs q = s24.core.regs q := by
    intro q a1 a2; rw [c6 q a1 a2, g6, Function.update_apply, if_neg a1]
  have s26p : ∀ q, q ≠ 105 → q ≠ 108 → s26.core.ptrs q = s24.core.ptrs q := by
    intro q a1 a2; rw [c5 q a1 a2, g5, Function.update_apply, if_neg a2]
  have s34p : ∀ q, q ≠ 106 → s34.core.ptrs q = s26.core.ptrs q := by
    intro q a1; simp [hs34, Function.update_apply, a1]
  have s34r : ∀ q, q < 63 ∨ 68 < q → s34.core.regs q = s26.core.regs q := by
    intro q hq; simp only [hs34, ains_p2r, ains_mul, ains_div, ains_const, ains_pset, ains_add, Function.update_apply]
    split_ifs <;> first | rfl | omega
  have r53 : s26.core.regs 53 = P.teta := by
    rw [s26r 53 (by decide) (by decide), s24r 53 (by omega), s16r 53 (by decide) (by decide), e53]
  have r25 : s26.core.regs 25 = 0 := by
    rw [s26r 25 (by decide) (by decide), s24r 25 (by omega), s16r 25 (by decide) (by decide), s12r 25 (by omega), h25]
  have hm : P.m = P.J * 768 / (P.teta * P.teta) := rfl
  have s34_63 : s34.core.regs 63 = P.m := by
    simp [hs34, Function.update_apply, c7, r53, hm, hJ]
  have hm0 : 0 ≤ P.m := by rw [hm]; positivity
  have s34_101 : s34.core.ptrs 101 = P.Gam h := by
    rw [s34p 101 (by decide), s26p 101 (by decide) (by decide), s24p 101 (by decide) (by decide)]
    simp [hs16, Function.update_apply, a7, hG]
  have s34_55 : s34.core.regs 55 = 3 / 4 := by
    rw [s34r 55 (by omega), s26r 55 (by decide) (by decide), s24r 55 (by omega), s16r 55 (by decide) (by decide), e55]
  have s34_50 : s34.core.regs 50 = P.t := by
    rw [s34r 50 (by omega), s26r 50 (by decide) (by decide), s24r 50 (by omega), s16r 50 (by decide) (by decide), e50]
  have s34_10 : s34.core.ptrs 10 = 0 := by
    rw [s34p 10 (by decide), s26p 10 (by decide) (by decide), s24p 10 (by decide) (by decide)]
    simp [hs16, Function.update_apply, a5 10 (by decide) (by decide), f5, s12p 10 (by omega), h10]
  have s34_67 : s34.core.regs 67 = P.m := by simp [hs34, Function.update_apply, c7, r53, hm, hJ, r25]
  have hl := lev_loop P.t P.m hm0 s34 (P.Gam h) s34_101 (by simp [hs34]) s34_55 s34_50 s34_10 s34_67
    (by simp [hs34])
  refine hl.mono (fun y ⟨sT, hT, e⟩ => ?_) (by unfold rd1Cost; omega)
  subst e
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, lL, lZ⟩ := hT
  have s34i : s34.intMem = s.intMem := by
    simp only [hs34, ains_p2r, ains_mul, ains_div, ains_const, ains_pset, ains_add]
    rw [c1, g1]; simp only [hs24, ains_p2r, ains_mul, ains_div, ains_const, ains_pset]; rw [b1, s16i]
  have s34m : s34.core.mem = s.core.mem := by
    simp only [hs34, ains_p2r, ains_mul, ains_div, ains_const, ains_pset, ains_add]
    rw [c2, g2]; simp only [hs24, ains_p2r, ains_mul, ains_div, ains_const, ains_pset]; rw [b2, s16m]
  have s34_76 : s34.core.ptrs 76 = s.core.ptrs 76 := by
    rw [s34p 76 (by decide), s26p 76 (by decide) (by decide), s24p 76 (by decide) (by decide)]
    simp [hs16, Function.update_apply, a5 76 (by decide) (by decide), f5, s12p 76 (by omega)]
  refine ⟨?_, ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, fun l h1 h2 => ?_, fun z hz => ?_⟩
  · show sT.output = _
    rw [l1]; simp only [hs34, ains_p2r, ains_mul, ains_div, ains_const, ains_pset, ains_add]
    rw [c3, g3]; simp only [hs24, ains_p2r, ains_mul, ains_div, ains_const, ains_pset]; rw [b4]
    simp only [hs16, ains_pset, ains_iload]; rw [a3, f3]; simp [hs12]
  · show sT.durations = _
    rw [l2]; simp only [hs34, ains_p2r, ains_mul, ains_div, ains_const, ains_pset, ains_add]
    rw [c4, g4]; simp only [hs24, ains_p2r, ains_mul, ains_div, ains_const, ains_pset]; rw [b5]
    simp only [hs16, ains_pset, ains_iload]; rw [a4, f4]; simp [hs12]
  · show sT.core.ptrs q = _
    rw [l3 q (by omega) (by omega) (by omega) (by omega), s34p q (by omega), s26p q (by omega) (by omega),
      s24p q (by omega) (by omega)]
    simp only [hs16, ains_pset, ains_iload, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), a5 q (by omega) (by omega), f5, Function.update_apply, if_neg (by omega)]
    exact s12p q hq
  · show sT.core.regs q = _
    rw [l4 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), s34r q (by omega),
      s26r q (by omega) (by omega), s24r q (by omega), s16r q (by omega) (by omega)]
    exact s12r q hq
  · show sT.core.ptrs 101 = _
    rw [l3 101 (by decide) (by decide) (by decide) (by decide), s34_101]
  · show sT.core.ptrs 105 = _
    rw [l3 105 (by decide) (by decide) (by decide) (by decide), s34p 105 (by decide), c7, hJ]
  · show sT.core.regs 50 = _
    rw [l4 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s34_50]
  · show sT.core.regs 63 = _
    rw [l4 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s34_63]
  · show sT.intMem _ = _ ∧ sT.core.mem _ = _
    rw [← s34_76]; exact lL l h1 h2
  · show sT.intMem _ = _ ∧ sT.core.mem _ = _
    rw [← s34i, ← s34m]; exact lZ z (fun l h1 h2 => by rw [s34_76]; exact hz l h1 h2)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma PreOut.tick {k n M T : ℕ} {t : ℝ} {x u : MState} (h : PreOut k n M T t x u) : PreOut k n M T t x (tick u) :=
  { out := h.out, dur := h.dur, mem := h.mem, p0 := h.p0, p1 := h.p1, p2 := h.p2, p3 := h.p3, p4 := h.p4,
    p10 := h.p10, p11 := h.p11, p18 := h.p18, p43 := h.p43, p45 := h.p45, p46 := h.p46, p47 := h.p47,
    p250 := h.p250, r0 := h.r0, r4 := h.r4, r5 := h.r5, r6 := h.r6, int := h.int }
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
theorem _root_.solution :
    ∀ (P : RParams) (h : 0 < P.teta) (hd : 0 < P.delta) (s : MState)
    (m1 : s.core.mem 1 = P.t) (m2 : s.core.mem 2 = P.eta) (m3 : s.core.mem 3 = P.delta)
    (i1 : s.intMem 1 = P.T) (hT : 0 ≤ P.T) (h14 : s.core.ptrs 14 = P.K) (h10 : s.core.ptrs 10 = 0)
    (h11 : s.core.ptrs 11 = 1) (h25 : s.core.regs 25 = 0),
    Runs RD1 s (RD1Post P h s) (rd1Cost P h) :=
  @LindbladStructLearn.Mach.B.RD1_run
end LindbladStructLearn.Mach.B
