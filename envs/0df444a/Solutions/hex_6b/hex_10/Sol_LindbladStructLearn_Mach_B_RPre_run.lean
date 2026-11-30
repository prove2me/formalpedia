-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RPre_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:14:59.38767+00:00
-- url     : https://prove2.me/submissions/6bf3ed30-62f2-4172-bb6e-f75950209962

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
import Theorems.hex_6d.hex_c4.Thm_LindbladStructLearn_Mach_B_RB_run
import Theorems.hex_31.hex_89.Thm_LindbladStructLearn_Mach_B_RC_run
import Theorems.hex_55.hex_54.Thm_LindbladStructLearn_Mach_B_RD1_run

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
/-- counting loop `loop x y b` with `p_x = N` and counter `p_y = j` -/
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
lemma lstR_length_le (k : ℕ) (im : ℤ → ℤ) (p i : ℤ) (J : ℕ) : (lstR k im p i J).length ≤ J := by
  unfold lstR
  exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma nbits_spec (N : ℕ) : N ≤ 2 ^ nbits N := Nat.find_spec (⟨N, Nat.lt_two_pow_self.le⟩ : ∃ b, N ≤ 2 ^ b)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma nbits_min (N : ℕ) {i : ℕ} (h : i < nbits N) : 2 ^ i < N := by
  have := Nat.find_min (⟨N, Nat.lt_two_pow_self.le⟩ : ∃ b, N ≤ 2 ^ b) h
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma nbits_le (N : ℕ) : nbits N ≤ N := Nat.find_min' _ Nat.lt_two_pow_self.le
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- generic add loop: `loop x y [pad a a b, pin y]` adds `N·p_b` to `p_a` -/
lemma add_loop' (a b x y : ℕ) (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y) (hxa : x ≠ a) (hxy : x ≠ y) (N : ℕ)
    (t : MState) (hx : t.core.ptrs x = N) (hy : t.core.ptrs y = 0) :
    Runs (.loop x y (sq [pad a a b, pin y])) t (fun u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ a → q ≠ y → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs a = t.core.ptrs a + N * t.core.ptrs b ∧ u.core.ptrs y = N) (N * 4 + 1) := by
  let Inv : ℕ → MState → Prop := fun i u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ a → q ≠ y → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs a = t.core.ptrs a + i * t.core.ptrs b ∧ u.core.ptrs y = i
  refine (Runs.forLoop (x := x) (y := y) Inv N 2 (fun i u hu => ⟨by rw [hu.2.2.2.2.2.1 x hxa hxy, hx],
    hu.2.2.2.2.2.2.2⟩) (fun i hi u hu => ?_) t ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, by simp, by simp [hy]⟩).mono
    (fun w ⟨sT, hT, e⟩ => by subst e; exact hT) (le_of_eq (by ring))
  obtain ⟨ui, um, ur, uo, ud, up, ua, uy⟩ := hu
  refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
  simp only [sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq]
  refine ⟨ui, um, ur, uo, ud, fun q q1 q2 => ?_, ?_, ?_⟩
  · simp [Function.update_apply, q1, q2, up q q1 q2]
  · simp [Function.update_apply, hay, ua, up b (Ne.symm hab) hby]; ring
  · simp [Function.update_apply, uy, Ne.symm hay]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- generic doubling loop: `loop x p [pad p p p, pin c]` from `p_p = 1`, `p_c = 0` until `N ≤ p_p` -/
lemma dbl_loop (x p c : ℕ) (hxp : x ≠ p) (hxc : x ≠ c) (hpc : p ≠ c) (N : ℕ) (t : MState) (hx : t.core.ptrs x = N)
    (hp : t.core.ptrs p = 1) (hc : t.core.ptrs c = 0) :
    Runs (.loop x p (sq [pad p p p, pin c])) t (fun v => v.intMem = t.intMem ∧ v.core.mem = t.core.mem ∧
      v.output = t.output ∧ v.durations = t.durations ∧ v.core.regs = t.core.regs ∧
      (∀ q, q ≠ p → q ≠ c → v.core.ptrs q = t.core.ptrs q) ∧
      v.core.ptrs p = 2 ^ nbits N ∧ v.core.ptrs c = nbits N) (nbits N * 4 + 1) := by
  let Inv : ℕ → MState → Prop := fun i v => v.intMem = t.intMem ∧ v.core.mem = t.core.mem ∧
      v.output = t.output ∧ v.durations = t.durations ∧ v.core.regs = t.core.regs ∧
      (∀ q, q ≠ p → q ≠ c → v.core.ptrs q = t.core.ptrs q) ∧ v.core.ptrs p = 2 ^ i ∧ v.core.ptrs c = i
  refine (Runs.loop (x := x) (y := p) Inv (nbits N) 2 (fun i hi v hv => ⟨?_, ?_⟩) (fun v hv => ?_) t
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, by simp [hp], by simp [hc]⟩).mono
    (fun w ⟨sT, hT, e⟩ => by subst e; exact hT) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, -, vp, v1, -⟩ := hv
    rw [vp x hxp hxc, hx, v1]
    have := nbits_min N hi
    exact_mod_cast not_le.2 this
  · obtain ⟨vi, vm, vo, vd, vr, vp, v1, v2⟩ := hv
    refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
    simp only [sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq]
    refine ⟨vi, vm, vo, vd, vr, fun q a1 a2 => ?_, ?_, ?_⟩
    · simp [Function.update_apply, a1, a2, vp q a1 a2]
    · simp [Function.update_apply, v1, pow_succ, hpc]; ring
    · simp [Function.update_apply, v2, Ne.symm hpc]
  · obtain ⟨-, -, -, -, -, vp, v1, -⟩ := hv
    rw [vp x hxp hxc, hx, v1]
    exact_mod_cast nbits_spec N
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma rd2_step (n k BGs Γ : ℕ) (ml : ℕ → ℕ) (x : MState) (h48 : x.core.ptrs 48 = 8 * k)
    (h45 : x.core.ptrs 45 = 2) (h111 : x.core.ptrs 111 = x.core.ptrs 76 + Γ - 1)
    (hLT : ∀ l : ℕ, 1 ≤ l → l ≤ Γ → x.intMem (x.core.ptrs 76 + l) = ml l)
    (i : ℕ) (hi : i < Γ) (y : MState) (hy : rd2Inv n k BGs ml x i y) :
    Runs rd2Body (tick y) (fun z => rd2Inv n k BGs ml x (i + 1) (tick z)) (rd2Cost k ml i) := by
  obtain ⟨ym, yr, yo, yd, yp, y115, y116, y112, y113, y111, y114, yST, yZ⟩ := hy
  have hstr : rd2Body = .seq (pin 115) (.seq (pad 116 116 48) (.seq (ps 117 1) (.seq (ps 118 0)
      (.seq (.loop 116 117 dblBody) (.seq (pad 111 111 45) (.seq (ist 111 118) (.seq (pin 111) (.seq (ist 111 117)
      (.seq (pde 111) (.seq (pad 112 112 118) (.seq (pad 112 112 114) (.seq (pad 120 76 115) (.seq (ild 121 120)
      (.seq (ps 119 0) (.loop 121 119 gBody))))))))))))))) := rfl
  rw [hstr]
  unfold rd2Cost
  refine Runs.ins_pred (i := .core (.pinc 115)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 116 116 48) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 117 1)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 118 0)) trivial ?_ (by omega)
  set y4 := ains (.core (.pset 118 0)) (ains (.core (.pset 117 1)) (ains (.pointerAdd 116 116 48)
    (ains (.core (.pinc 115)) (tick y)))) with hy4
  have y4_116 : y4.core.ptrs 116 = (8 * k * (i + 1) : ℕ) := by
    simp [hy4, Function.update_apply, y116, yp 48 (by omega), h48]; ring
  have hd := dbl_loop 116 117 118 (by decide) (by decide) (by decide) (8 * k * (i + 1)) y4 y4_116
    (by simp [hy4]) (by simp [hy4])
  have hbs : bsv k i = nbits (8 * k * (i + 1)) := rfl
  refine Runs.seq_pred hd (fun y5 hy5 => ?_) (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hy5
  refine Runs.ins_pred (i := .pointerAdd 111 111 45) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerStore 111 118) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 111)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerStore 111 117) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pdec 111)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 112 112 118) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 112 112 114) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 120 76 115) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerLoad 121 120) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 119 0)) trivial ?_ (by omega)
  set y15 := ains (.core (.pset 119 0)) (ains (.integerLoad 121 120) (ains (.pointerAdd 120 76 115)
    (ains (.pointerAdd 112 112 114) (ains (.pointerAdd 112 112 118) (ains (.core (.pdec 111))
    (ains (.integerStore 111 117) (ains (.core (.pinc 111)) (ains (.integerStore 111 118)
    (ains (.pointerAdd 111 111 45) y5))))))))) with hy15
  have y5p : ∀ q, q ≠ 115 → q ≠ 116 → q ≠ 117 → q ≠ 118 → y5.core.ptrs q = y.core.ptrs q := by
    intro q a0 a1 a2 a3; rw [d6 q a2 a3]; simp [hy4, Function.update_apply, a0, a1, a2, a3]
  have y5_115 : y5.core.ptrs 115 = i + 1 := by rw [d6 115 (by decide) (by decide)]; simp [hy4, y115]
  have y5_116 : y5.core.ptrs 116 = 8 * k * (i + 1) := by rw [d6 116 (by decide) (by decide), y4_116]; push_cast; ring
  have y5i : y5.intMem = y.intMem := d1
  have hF := yp 76 (by omega)
  have hLTi : y.intMem (x.core.ptrs 76 + ((i + 1 : ℕ) : ℤ)) = ml (i + 1) := by
    rw [yZ _ (fun s hs => by rw [h111]; constructor <;> omega)]
    exact hLT (i + 1) (by omega) (by omega)
  have y15_113 : y15.core.ptrs 113 = GLs n k BGs ml i := by
    simp [hy15, Function.update_apply, y5p 113 (by decide) (by decide) (by decide) (by decide), y113]
  have y15_112 : y15.core.ptrs 112 = szL n k BGs (i + 1) := by
    simp [hy15, Function.update_apply, y5p 112 (by decide) (by decide) (by decide) (by decide), y112, d8,
      y5p 114 (by decide) (by decide) (by decide) (by decide), y114, szL, Finset.sum_range_succ, hbs]
    ring
  have y15_121 : y15.core.ptrs 121 = ml (i + 1) := by
    simp [hy15, Function.update_apply, y5p 76 (by decide) (by decide) (by decide) (by decide), hF, y5_115, y5i]
    rw [y5p 111 (by decide) (by decide) (by decide) (by decide), y5p 45 (by decide) (by decide) (by decide)
      (by decide), y111, yp 45 (by omega), h45, h111]
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast at hLTi; exact hLTi
  have ha := add_loop' 113 112 121 119 (by decide) (by decide) (by decide) (by decide) (by decide) (ml (i + 1)) y15
    y15_121 (by simp [hy15])
  refine (ha.mono (fun z hz => ?_) (by omega))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hz
  have y15p : ∀ q, q < 111 ∨ 121 < q → y15.core.ptrs q = y.core.ptrs q := by
    intro q hq; simp only [hy15, ains_pset, ains_iload, ains_padd, ains_pdec, ains_istore, ains_pinc,
      Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact y5p q (by omega) (by omega) (by omega) (by omega)
  have y15i : y15.intMem = Function.update (Function.update y.intMem (x.core.ptrs 111 + 2 + 2 * i) (bsv k i))
      (x.core.ptrs 111 + 3 + 2 * i) (2 ^ bsv k i) := by
    simp only [hy15, ains_pset, ains_iload, ains_padd, ains_pdec, ains_istore, ains_pinc, Function.update_apply,
      ↓reduceIte, Nat.reduceEqDiff]
    rw [y5i, y5p 111 (by decide) (by decide) (by decide) (by decide), y111, d8, d7, hbs,
      y5p 45 (by decide) (by decide) (by decide) (by decide), yp 45 (by omega), h45]
    congr 1
    · congr 1; ring
    · ring
  refine ⟨a2.trans (by simp [hy15, d2, hy4, ym]), a3.trans (by simp [hy15, d5, hy4, yr]),
    a4.trans (by simp [hy15, d3, hy4, yo]), a5.trans (by simp [hy15, d4, hy4, yd]), fun q hq => ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, fun s' hs' => ?_, fun w hw => ?_⟩
  · show z.core.ptrs q = _
    rw [a6 q (by omega) (by omega), y15p q hq]; exact yp q hq
  · show z.core.ptrs 115 = _
    rw [a6 115 (by decide) (by decide)]; simp [hy15, Function.update_apply, y5_115]
  · show z.core.ptrs 116 = _
    rw [a6 116 (by decide) (by decide)]; simp [hy15, Function.update_apply, y5_116]; try ring
  · show z.core.ptrs 112 = _
    rw [a6 112 (by decide) (by decide), y15_112]
  · show z.core.ptrs 113 = _
    rw [a7, y15_113, y15_112]; simp [GLs, Finset.sum_range_succ]; try ring
  · show z.core.ptrs 111 = _
    rw [a6 111 (by decide) (by decide)]
    simp [hy15, Function.update_apply, y5p 111 (by decide) (by decide) (by decide) (by decide), y111,
      y5p 45 (by decide) (by decide) (by decide) (by decide), yp 45 (by omega), h45]; try ring
  · show z.core.ptrs 114 = _
    rw [a6 114 (by decide) (by decide)]
    simp [hy15, Function.update_apply, y5p 114 (by decide) (by decide) (by decide) (by decide), y114]
  · show z.intMem _ = _ ∧ z.intMem _ = _
    rw [a1, y15i]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with h | h
    · rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
        Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega)]
      exact yST s' h
    · subst h
      rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_pos rfl,
        Function.update_apply, if_pos rfl]
      exact ⟨rfl, rfl⟩
  · show z.intMem _ = _
    rw [a1, y15i, Function.update_apply, if_neg (hw i (by omega)).2, Function.update_apply,
      if_neg (hw i (by omega)).1]
    exact yZ w (fun s' hs' => hw s' (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
theorem RD2_run (n k Γ BGs : ℕ) (ml : ℕ → ℕ) (s : MState) (h101 : s.core.ptrs 101 = Γ) (h0 : s.core.ptrs 0 = n)
    (h45 : s.core.ptrs 45 = 2) (h43 : s.core.ptrs 43 = 3) (hBG : s.core.ptrs 79 + s.core.ptrs 78 + 3 = BGs)
    (hLT : ∀ l : ℕ, 1 ≤ l → l ≤ Γ → s.intMem (s.core.ptrs 76 + l) = ml l) :
    Runs (RD2 k) s (fun y => ∃ sT, rd2Inv n k BGs ml (rd2Start k s) Γ sT ∧ y = tick sT)
      (11 + (∑ i ∈ Finset.range Γ, (rd2Cost k ml i + 2) + 1)) := by
  have hstr : RD2 k = .seq (ps 48 (8 * k)) (.seq (pad 112 0 0) (.seq (ps 113 0) (.seq (pad 114 79 78)
      (.seq (pad 114 114 43) (.seq (pad 111 76 101) (.seq (pin 111) (.seq (pde 111) (.seq (pde 111) (.seq (ps 115 0)
      (.seq (ps 116 0) (.loop 101 115 rd2Body))))))))))) := rfl
  rw [hstr]
  refine Runs.ins_pred (i := .core (.pset 48 (8 * k))) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 112 0 0) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 113 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 114 79 78) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 114 114 43) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 111 76 101) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 111)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pdec 111)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pdec 111)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 115 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 116 0)) trivial ?_ (by omega)
  have x0 : rd2Start k s = ains (.core (.pset 116 0)) (ains (.core (.pset 115 0)) (ains (.core (.pdec 111))
    (ains (.core (.pdec 111)) (ains (.core (.pinc 111)) (ains (.pointerAdd 111 76 101) (ains (.pointerAdd 114 114 43)
    (ains (.pointerAdd 114 79 78) (ains (.core (.pset 113 0)) (ains (.pointerAdd 112 0 0)
    (ains (.core (.pset 48 (8 * k))) s)))))))))) := rfl
  rw [← x0]
  set x := rd2Start k s with hx
  have xi : x.intMem = s.intMem := by simp [hx, rd2Start]
  have x76 : x.core.ptrs 76 = s.core.ptrs 76 := by simp [hx, rd2Start, Function.update_apply]
  have x111 : x.core.ptrs 111 = x.core.ptrs 76 + Γ - 1 := by
    simp [hx, rd2Start, Function.update_apply, h101]; try ring
  have x48 : x.core.ptrs 48 = 8 * k := by simp [hx, rd2Start, Function.update_apply]
  have x45 : x.core.ptrs 45 = 2 := by simp [hx, rd2Start, Function.update_apply, h45]
  have x101 : x.core.ptrs 101 = Γ := by simp [hx, rd2Start, Function.update_apply, h101]
  refine (Runs.loopV (x := 101) (y := 115) (rd2Inv n k BGs ml x) Γ (rd2Cost k ml)
    (fun i hi y hy => ⟨?_, rd2_step n k BGs Γ ml x x48 x45 x111
      (fun l h1 h2 => by rw [xi, x76]; exact hLT l h1 h2) i hi y hy⟩) (fun y hy => ?_) x ?_).mono
    (fun _ h => h) (by omega)
  · rw [hy.2.2.2.2.1 101 (by omega), x101, hy.2.2.2.2.2.1]; exact_mod_cast not_le.2 hi
  · rw [hy.2.2.2.2.1 101 (by omega), x101, hy.2.2.2.2.2.1]
  · refine ⟨rfl, rfl, rfl, rfl, fun q _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun s' hs' => absurd hs' (by omega),
      fun z _ => rfl⟩
    · simp [hx, rd2Start]
    · simp [hx, rd2Start]
    · simp [hx, rd2Start, Function.update_apply, h0, szL]; ring
    · simp [hx, rd2Start, Function.update_apply, GLs]
    · simp
    · simp [hx, rd2Start, Function.update_apply, h43, ← hBG]; try ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
theorem RD2tail_run (k Γ : ℕ) (s : MState) (h101 : s.core.ptrs 101 = Γ) (h46 : s.core.ptrs 46 = k) :
    let LLb := s.core.ptrs 76 + 3 * Γ + 2
    let BB := LLb + k * (Γ + 1) + 1
    Runs RD2tail s (fun y => y.intMem = s.intMem ∧ y.core.mem = s.core.mem ∧ y.core.regs = s.core.regs ∧
      y.output = s.output ∧ y.durations = s.durations ∧
      (∀ q, q < 130 ∨ 137 < q → y.core.ptrs q = s.core.ptrs q) ∧
      y.core.ptrs 133 = LLb ∧ y.core.ptrs 132 = BB ∧ y.core.ptrs 137 = BB ∧ y.core.ptrs 130 = 0)
      (14 + k * 4 + 1) := by
  intro LLb BB
  have hstr : RD2tail = .seq (pad 133 76 101) (.seq (pad 133 133 101) (.seq (pad 133 133 101) (.seq (pin 133)
      (.seq (pin 133) (.seq (pcp 134 101) (.seq (pin 134) (.seq (pcp 135 133) (.seq (ps 136 0)
      (.seq (.loop 46 136 kBody) (.seq (pcp 132 135) (.seq (pin 132) (.seq (pcp 137 132) (ps 130 0))))))))))))) := rfl
  rw [hstr]
  refine Runs.ins_pred (i := .pointerAdd 133 76 101) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 133 133 101) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 133 133 101) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 133)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 133)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 134 101)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 134)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 135 133)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 136 0)) trivial ?_ (by omega)
  set x := ains (.core (.pset 136 0)) (ains (.core (.pcopy 135 133)) (ains (.core (.pinc 134))
    (ains (.core (.pcopy 134 101)) (ains (.core (.pinc 133)) (ains (.core (.pinc 133))
    (ains (.pointerAdd 133 133 101) (ains (.pointerAdd 133 133 101) (ains (.pointerAdd 133 76 101) s)))))))) with hx
  have ha := add_loop' 135 134 46 136 (by decide) (by decide) (by decide) (by decide) (by decide) k x
    (by simp [hx, Function.update_apply, h46]) (by simp [hx])
  refine Runs.seq_pred (kBody.eq_def ▸ ha) (fun y hy => ?_) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hy
  refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps]; omega)
  simp only [sq, Stmt2.fin, pcp, pin, ps, ains_pcopy, ains_pinc, ains_pset, tick_eq]
  have x133 : x.core.ptrs 133 = LLb := by simp [hx, Function.update_apply, h101, LLb]; ring
  have y133 : y.core.ptrs 133 = LLb := by rw [a6 133 (by decide) (by decide), x133]
  have y135 : y.core.ptrs 135 = BB - 1 := by
    rw [a7]; simp [hx, Function.update_apply, h101, LLb, BB]; ring
  refine ⟨a1.trans (by simp [hx]), a2.trans (by simp [hx]), a3.trans (by simp [hx]), a4.trans (by simp [hx]),
    a5.trans (by simp [hx]), fun q hq => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), a6 q (by omega) (by omega)]
    simp [hx, Function.update_apply]; omega
  · simp [Function.update_apply, y133]
  · simp [Function.update_apply, y135]
  · simp [Function.update_apply, y135]
  · simp [Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rcStart_intMem (v : MState) : (rcStart v).intMem = v.intMem := by simp [rcStart]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rcStart_mem (v : MState) : (rcStart v).core.mem = v.core.mem := by simp [rcStart]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rcStart_ptrs (v : MState) (q : ℕ) (h1 : q ≠ 55) (h2 : q ≠ 57) (h3 : q ≠ 58) (h4 : q ≠ 59) (h5 : q ≠ 74)
    (h6 : q ≠ 78) : (rcStart v).core.ptrs q = v.core.ptrs q := by
  simp [rcStart, Function.update_apply, h1, h2, h3, h4, h5, h6]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma lstR_lt (k : ℕ) (im : ℤ → ℤ) (p i : ℤ) (J : ℕ) (u : ℕ) (hu : u < (lstR k im p i J).length) :
    (lstR k im p i J).getD u 0 < J := by
  rw [List.getD_eq_getElem _ _ hu]
  classical
  have hm : (lstR k im p i J)[u] ∈ (List.range J).filter (fun j => decide (idxR k im p j ∧ memR k im p j i)) :=
    List.getElem_mem hu
  simpa using (List.mem_filter.1 hm).1
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rcPre_of (n k K : ℕ) (s v : MState) (pre : RBPre n k K s) (post : RBPost n k K s v) (hK : 0 < K) :
    RCPre n k K (rcStart v) := by
  have hp : ∀ q, q ≠ 55 → q ≠ 57 → q ≠ 58 → q ≠ 59 → q ≠ 74 → q ≠ 78 → (rcStart v).core.ptrs q = v.core.ptrs q :=
    rcStart_ptrs v
  have hi := rcStart_intMem v
  have hpv : ∀ q, q ∉ RBset → v.core.ptrs q = s.core.ptrs q := post.ptrs
  refine {
    p0 := by rw [hp 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hpv 0 (by simp [RBset])]; exact pre.p0
    p10 := by rw [hp 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hpv 10 (by simp [RBset])]; exact pre.p10
    p18 := by rw [hp 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hpv 18 (by simp [RBset])]; exact pre.p18
    r25 := by simp [rcStart, Function.update_apply]
    r39 := by simp [rcStart, Function.update_apply]
    r42 := by simp [rcStart, Function.update_apply]
    p55 := by simp [rcStart, Function.update_apply]
    p57 := by simp [rcStart, Function.update_apply]
    p58 := by simp [rcStart, Function.update_apply]
    p59 := by simp [rcStart, Function.update_apply]
    p74 := by simp [rcStart, Function.update_apply]
    p78 := by simp [rcStart, Function.update_apply]
    q53 := by
      rw [hp 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact post.q53
    q70 := by
      rw [hp 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact post.q70
    q71 := by
      rw [hp 71 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact post.q71
    q54 := by
      rw [hp 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact post.q54
    q77 := by rw [hp 77 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact post.q77
    q76 := by
      rw [hp 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact post.q76
    Kpos := hK
    nc0 := fun j hj => by
      rw [hi, hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        post.cnt j (by positivity) (by exact_mod_cast hj)]
      exact ⟨by positivity, by exact_mod_cast lstR_length_le _ _ _ _ _⟩
    lb := fun j hj => by
      unfold Lj
      rw [hi, hp 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        post.lb j (by positivity) (by exact_mod_cast hj)]
    cc0 := fun j hj u hu => by
      have hN : Nj (rcStart v) j = (lstR k s.intMem (s.core.ptrs 12) j K).length := by
        unfold Nj
        rw [hi, hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          post.cnt j (by positivity) (by exact_mod_cast hj)]
        simp
      rw [hN] at hu
      unfold Lj
      rw [hi, hp 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 77 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        post.lb j (by positivity) (by exact_mod_cast hj), post.q77]
      have := (post.lst j (by positivity) (by exact_mod_cast hj) u hu).2
      push_cast at this ⊢; exact this
    recb := fun j hj u hu => by
      have hN : Nj (rcStart v) j = (lstR k s.intMem (s.core.ptrs 12) j K).length := by
        unfold Nj
        rw [hi, hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          post.cnt j (by positivity) (by exact_mod_cast hj)]
        simp
      rw [hN] at hu
      unfold Lj
      rw [hi, hp 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hp 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        post.lb j (by positivity) (by exact_mod_cast hj), (post.lst j (by positivity) (by exact_mod_cast hj) u hu).1,
        post.q52]
      have hlt := lstR_lt k s.intMem (s.core.ptrs 12) j K u hu
      unfold recA
      have : ((lstR k s.intMem (s.core.ptrs 12) (↑j) K).getD u 0 : ℤ) + 1 ≤ K := by exact_mod_cast hlt
      nlinarith }
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma two_pow_nbits_le (N : ℕ) : 2 ^ nbits N ≤ 2 * N + 1 := by
  rcases Nat.eq_zero_or_pos (nbits N) with h | h
  · rw [h]; omega
  · have := nbits_min N (show nbits N - 1 < nbits N by omega)
    have e : 2 ^ nbits N = 2 * 2 ^ (nbits N - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma length_filter_range (q : ℕ → Prop) [DecidablePred q] (K : ℕ) :
    ((List.range K).filter (fun j => decide (q j))).length = ∑ jr ∈ Finset.range K, if q jr then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : q K <;> simp [h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma sum_lstR_le (n k K : ℕ) (im : ℤ → ℤ) (p : ℤ) :
    ∑ j ∈ Finset.range n, (lstR k im p j K).length ≤ k * K := by
  have e : ∀ j, (lstR k im p j K).length =
      ∑ jr ∈ Finset.range K, if (idxR k im p jr ∧ memR k im p jr j) then 1 else 0 := by
    intro j; unfold lstR; convert length_filter_range (fun jr => idxR k im p jr ∧ memR k im p jr j) K
  simp only [e]
  rw [Finset.sum_comm]
  calc ∑ jr ∈ Finset.range K, ∑ j ∈ Finset.range n, (if (idxR k im p jr ∧ memR k im p jr j) then 1 else 0)
      ≤ ∑ jr ∈ Finset.range K, k := by
        refine Finset.sum_le_sum (fun jr _ => ?_)
        by_cases hi : idxR k im p jr
        · have hsz := hi.1
          rw [← Finset.card_filter (fun j : ℕ => idxR k im p jr ∧ memR k im p jr (j : ℤ)) (Finset.range n)]
          calc ((Finset.range n).filter (fun j : ℕ => idxR k im p jr ∧ memR k im p jr (j : ℤ))).card
              ≤ ((Finset.range (szR k im p jr).toNat).image (fun r => (siteR k im p jr r).toNat)).card := by
                apply Finset.card_le_card
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_range] at hj
                obtain ⟨r, hr, hs⟩ := hj.2.2
                simp only [Finset.mem_image, Finset.mem_range]
                exact ⟨r, by omega, by rw [hs]; simp⟩
            _ ≤ (Finset.range (szR k im p jr).toNat).card := Finset.card_image_le
            _ ≤ k := by rw [Finset.card_range]; omega
        · simp [hi]
    _ = k * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rcCost_le (n k K : ℕ) (v0 : MState) (hN : ∑ j ∈ Finset.range n, Nj v0 j ≤ k * K) :
    rcCost v0 n ≤ rcBound n k K := by
  unfold rcCost rcBound
  have hs : ∀ j ∈ Finset.range n, siteCost (Nj v0 j) (bpj v0 j) + 2 ≤ 700 * Nj v0 j + 700 := by
    intro j hj
    have h2 := two_pow_nbits_le (Nj v0 j)
    have h3 := nbits_le (Nj v0 j)
    unfold siteCost bpj
    omega
  have h1 := Finset.sum_le_sum hs
  have h2 : ∑ j ∈ Finset.range n, (700 * Nj v0 j + 700) = 700 * ∑ j ∈ Finset.range n, Nj v0 j + 700 * n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm n]
  rw [h2] at h1
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RPre_eq (k : ℕ) : RPre k = .seq (RB k) (.seq RC (.seq RD1 (.seq (RD2 k) RD2tail))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 16000000 in
theorem RPre_run (n k K : ℕ) (P : RParams) (h : 0 < P.teta) (hd : 0 < P.delta) (s : MState)
    (hs : RStart n k K P s) : Runs (RPre k) s (RPreOut n k K P h s) (RPreCost n k K P h) := by
  rw [RPre_eq]
  unfold RPreCost rbCost
  refine Runs.seq_pred (RB_run hs.pre) (fun v hv => ?_) (by omega)
  have hRC := rcPre_of n k K s v hs.pre hv hs.Kpos
  have hRCrun := (RC_run n k K v hRC).mono (fun _ h => h) (rcCost_le n k K (rcStart v) (by
    have hNj : ∀ j ∈ Finset.range n, Nj (rcStart v) j = (lstR k s.intMem (s.core.ptrs 12) j K).length := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      unfold Nj
      rw [rcStart_intMem, show (rcStart v).core.ptrs 52 = v.core.ptrs 52 from rcStart_ptrs v 52 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), hv.cnt j (by positivity) (by exact_mod_cast hj')]
      simp
    rw [Finset.sum_congr rfl hNj]
    exact sum_lstR_le n k K s.intMem (s.core.ptrs 12)))
  refine Runs.seq_pred hRCrun (fun w hw => ?_) (by omega)
  obtain ⟨sT, hT, rfl⟩ := hw
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := hT
  have vp : ∀ q, q ∉ RBset → v.core.ptrs q = s.core.ptrs q := hv.ptrs
  have v0p := rcStart_ptrs v
  have sTp : ∀ q, q ∉ RCSp → sT.core.ptrs q = (rcStart v).core.ptrs q := c4
  have hw0 : ∀ q, q ≠ 79 → q ∉ RCSp → q ≠ 55 → q ≠ 57 → q ≠ 58 → q ≠ 59 → q ≠ 74 → q ≠ 78 → q ∉ RBset →
      (ains (.pointerAdd 79 78 43) (tick sT)).core.ptrs q = s.core.ptrs q := by
    intro q h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [ains_padd, tick_eq, Function.update_apply, if_neg h1]
    rw [sTp q h2, v0p q h3 h4 h5 h6 h7 h8, vp q h9]
  set w := ains (.pointerAdd 79 78 43) (tick sT) with hwd
  have hp12 := hs.p12
  have h52 : v.core.ptrs 52 = s.core.ptrs 12 + 1 + K * (3 * k + 3) + K := by rw [hv.q52]; unfold recA; ring
  have wmem : w.core.mem = sT.core.mem := by rw [hwd]; simp
  have wi : w.intMem = sT.intMem := by rw [hwd]; simp
  have wr : w.core.regs = sT.core.regs := by rw [hwd]; simp
  have hLj : ∀ j' < n, Lj (rcStart v) j' = v.core.ptrs 52 + 6 * n + j' * K := by
    intro j' hj'; rw [hRC.lb j' hj', hRC.q54, v0p 52 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  have hKk : (0 : ℤ) ≤ K * (3 * k + 3) := by positivity
  have mlow : ∀ z, z < v.core.ptrs 52 → w.core.mem z = s.core.mem z := by
    intro z hz
    have hav : ∀ j' < n, ∀ u < Nj (rcStart v) j', z ≠ Lj (rcStart v) j' + u := by
      intro j' hj' u hu
      rw [hLj j' hj']
      have : (0:ℤ) ≤ j' * K := by positivity
      omega
    rw [wmem, c17 z hav, rcStart_mem, hv.mem]
  have ilow : ∀ z, z < v.core.ptrs 50 → w.intMem z = s.intMem z := by
    intro z hz
    have h50 : v.core.ptrs 50 = s.core.ptrs 12 + 1 + K * (3 * k + 3) := by rw [hv.q50]; unfold recA; ring
    have q70 := hRC.q70; have q71 := hRC.q71; have q76 := hRC.q76; have q77 := hRC.q77
    rw [v0p 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at q70
    rw [v0p 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at q71
    rw [hRC.q54, v0p 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at q76
    have hnK : (0:ℤ) ≤ n * K := by positivity
    have a1 : ¬ ((rcStart v).core.ptrs 70 ≤ z ∧ z < (rcStart v).core.ptrs 70 + n) := by
      rintro ⟨h1, -⟩; rw [q70] at h1; omega
    have a2 : ¬ ((rcStart v).core.ptrs 71 ≤ z ∧ z < (rcStart v).core.ptrs 71 + n) := by
      rintro ⟨h1, -⟩; rw [q71] at h1; omega
    have a3 : ¬ ((rcStart v).core.ptrs 76 ≤ z ∧ z < celj (rcStart v) n) := by
      rintro ⟨h1, -⟩; rw [q76] at h1; omega
    have a4 : ∀ j' < n, ∀ u < Nj (rcStart v) j', z ≠ Lj (rcStart v) j' + u + (rcStart v).core.ptrs 77 := by
      intro j' hj' u hu
      rw [hLj j' hj', q77]
      have : (0:ℤ) ≤ j' * K := by positivity
      omega
    rw [wi, c15 z a1 a2 a3 a4, rcStart_intMem, hv.low z hz]
  have hRD1 := RD1_run P h hd w
    (by rw [mlow 1 (by omega)]; exact hs.m1) (by rw [mlow 2 (by omega)]; exact hs.m2)
    (by rw [mlow 3 (by omega)]; exact hs.m3)
    (by rw [ilow 1 (by rw [hv.q50]; unfold recA; omega)]; exact hs.i1) hs.hT
    (by rw [hw0 14 (by decide) (by simp [RCSp]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp [RBset]), hs.pre.p14, hs.K_eq])
    (by rw [hw0 10 (by decide) (by simp [RCSp]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp [RBset]), hs.pre.p10])
    (by rw [hw0 11 (by decide) (by simp [RCSp]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp [RBset]), hs.p11])
    (by rw [wr, c3 25 (by simp [RCSr])]; simp [rcStart, Function.update_apply])
  refine Runs.seq_pred hRD1 (fun w1 hw1 => ?_) (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hw1
  have w43 : w.core.ptrs 43 = 3 := by
    rw [hw0 43 (by decide) (by simp [RCSp]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp [RBset]), hs.p43]
  have w78 : w.core.ptrs 78 = maxbp (rcStart v) n := by rw [hwd]; simp [Function.update_apply, c11]
  have w79 : w.core.ptrs 79 = maxbp (rcStart v) n + 3 := by
    rw [hwd]; simp [Function.update_apply, c11]
    rw [sTp 43 (by simp [RCSp]), v0p 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      vp 43 (by simp [RBset]), hs.p43]
  have hRD2 := RD2_run n k (P.Gam h) (2 * maxbp (rcStart v) n + 6) (mlev P.m) w1 d5
    (by rw [d3 0 (by omega), hw0 0 (by decide) (by simp [RCSp]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp [RBset]), hs.pre.p0])
    (by rw [d3 45 (by omega), hw0 45 (by decide) (by simp [RCSp]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp [RBset]), hs.p45])
    (by rw [d3 43 (by omega), w43])
    (by rw [d3 79 (by omega), d3 78 (by omega), w79, w78]; push_cast; ring)
    (fun l h1 h2 => by rw [d3 76 (by omega)]; exact (d9 l h1 h2).1)
  refine Runs.seq_pred hRD2 (fun w2 hw2 => ?_) (by omega)
  obtain ⟨sT2, hT2, rfl⟩ := hw2
  have hp2 := hT2.2.2.2.2.1
  have r101 : (tick sT2).core.ptrs 101 = P.Gam h := by
    show sT2.core.ptrs 101 = _
    rw [hp2 101 (by omega)]; simp [rd2Start, Function.update_apply, d5]
  have r46 : (tick sT2).core.ptrs 46 = k := by
    show sT2.core.ptrs 46 = _
    rw [hp2 46 (by omega)]; simp [rd2Start, Function.update_apply]
    rw [d3 46 (by omega), hw0 46 (by decide) (by simp [RCSp]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp [RBset]), hs.pre.p46]
  refine (RD2tail_run k (P.Gam h) (tick sT2) r101 r46).mono (fun y hy => ?_) (by omega)
  exact ⟨v, sT, w1, sT2, hv, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩, hT2, hy⟩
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
    ∀ (n k K : ℕ) (P : RParams) (h : 0 < P.teta) (hd : 0 < P.delta) (s : MState)
    (hs : RStart n k K P s),
    Runs (RPre k) s (RPreOut n k K P h s) (RPreCost n k K P h) :=
  @LindbladStructLearn.Mach.B.RPre_run
end LindbladStructLearn.Mach.B
