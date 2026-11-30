-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RB_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:06:59.020793+00:00
-- url     : https://prove2.me/submissions/f6d9c41d-9202-4a8f-ada7-7818eedd7da4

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
import Theorems.hex_6f.hex_94.Thm_LindbladStructLearn_Mach_A1_core3_exec
import Theorems.hex_c9.hex_36.Thm_LindbladStructLearn_Mach_A1_exit_mass
import Theorems.hex_5e.hex_c5.Thm_LindbladStructLearn_Mach_A1_exit_reach
import Theorems.hex_c3.hex_dc.Thm_LindbladStructLearn_Mach_A1_iterOuter_frame
import Theorems.hex_8f.hex_23.Thm_LindbladStructLearn_Mach_A1_odo_loop
import Theorems.hex_10.hex_d5.Thm_LindbladStructLearn_Mach_A1_outerLoop_mass
import Theorems.hex_f0.hex_24.Thm_LindbladStructLearn_Mach_A1_outerLoop_reach
import Theorems.hex_22.hex_b4.Thm_LindbladStructLearn_Mach_A1_prob_good
import Theorems.hex_27.hex_a0.Thm_LindbladStructLearn_Mach_A1_S0_run
import Theorems.hex_35.hex_78.Thm_LindbladStructLearn_Mach_A1_S2_exec
import Theorems.hex_06.hex_17.Thm_LindbladStructLearn_Mach_A1_S3_exec
import Theorems.hex_21.hex_3d.Thm_LindbladStructLearn_Mach_A1_siteBody_sem
import Theorems.hex_3e.hex_cf.Thm_LindbladStructLearn_Mach_A1_site_loop
import Theorems.hex_a9.hex_b1.Thm_LindbladStructLearn_Mach_A1_st0_facts
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail
import Theorems.hex_5c.hex_48.Thm_LindbladStructLearn_Mach_A1_validBody_fin
import Theorems.hex_d1.hex_83.Thm_LindbladStructLearn_Mach_A1_valid_loop
import Theorems.hex_91.hex_e3.Thm_LindbladStructLearn_Mach_A1_xEnd_facts

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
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
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_work {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).work = s.work + 1 := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_output {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).output = s.output := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_durations {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).durations = s.durations := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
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
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.work {m : ℕ} {s s' : MState} (h : DetRun P m s s') : s'.work = s.work + m := by
  rw [← h.2]; exact (iter_props s m h.1).1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.durations {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.durations = s.durations := by
  rw [← h.2]; exact (iter_props s m h.1).2.1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.output {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.output = s.output := by
  rw [← h.2]; exact (iter_props s m h.1).2.2
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_pc (s : MState) (a : ℕ) : (setpc s a).core.pc = a := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_ptrs (s : MState) (a : ℕ) : (setpc s a).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_output (s : MState) (a : ℕ) : (setpc s a).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_output (i : Instr) (s : MState) : (ains i s).output = s.output := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma cset_output (s : MState) (d : ℕ) (c : ℤ) : (cset s d c).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_output (s : MState) : (tick s).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_output' (i : Instr) (s : MState) : (ains i s).output = s.output := ains_output i s
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.trans {s t u : MState} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pset (q : ℕ) (c : ℤ) : ains (.core (.pset q c)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q c, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pcopy (q q' : ℕ) : ains (.core (.pcopy q q')) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q'), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pinc (q : ℕ) : ains (.core (.pinc q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q + 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pdec (q : ℕ) : ains (.core (.pdec q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q - 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_padd (d a b : ℕ) : ains (.pointerAdd d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a + s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_psub (d a b : ℕ) : ains (.pointerSub d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a - s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_iload (d a : ℕ) : ains (.integerLoad d a) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.intMem (s.core.ptrs a)), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_load (d q : ℕ) : ains (.core (.load d q)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.mem (s.core.ptrs q)), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_store (q i : ℕ) : ains (.core (.store q i)) s =
    ⟨⟨s.core.pc, s.core.regs, s.core.ptrs, Function.update s.core.mem (s.core.ptrs q) (s.core.regs i)⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_const (d : ℕ) (c : ℝ) : ains (.core (.const d c)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d c, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_add (d a b : ℕ) : ains (.core (.add d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a + s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_sub (d a b : ℕ) : ains (.core (.sub d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a - s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_mul (d a b : ℕ) : ains (.core (.mul d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a * s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_div (d a b : ℕ) : ains (.core (.div d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a / s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_istore (a b : ℕ) : ains (.integerStore a b) s =
    ⟨s.core, Function.update s.intMem (s.core.ptrs a) (s.core.ptrs b), s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma tick_eq : tick s = ⟨s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_p2r (s : MState) (d a : ℕ) : ains (.pointerReal d a) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.ptrs a : ℝ), s.core.ptrs, s.core.mem⟩, s.intMem, s.output,
      s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) : Runs (.seq a b) s R (c1 + c2) := by
  obtain ⟨s1, m1, he1, hm1, hq1⟩ := ha
  obtain ⟨s2, m2, he2, hm2, hq2⟩ := hb s1 hq1
  exact ⟨s2, m1 + m2, Exec2.seq he1 he2, by omega, hq2⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.fin {st : Stmt2} (h : st.NoLoop) (s : MState) :
    Runs st s (fun s' => s' = st.fin s) (st.steps s) :=
  ⟨st.fin s, st.steps s, st.exec_fin h s, le_rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.of_fin {st : Stmt2} (h : st.NoLoop) {s : MState} {Q : MState → Prop} {c : ℕ}
    (hQ : Q (st.fin s)) (hc : st.steps s ≤ c) : Runs st s Q c :=
  (Runs.fin h s).mono (fun s' e => e ▸ hQ) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_t {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : s.core.ptrs x ≤ s.core.ptrs y) (ha : Runs a (tick s) Q c) : Runs (.ite x y a b) s Q (c + 1) := by
  obtain ⟨s1, m, he, hm, hq⟩ := ha
  exact ⟨s1, m + 1, Exec2.iteT hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_f {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) (hb : Runs b (tick s) (fun s' => Q (tick s')) c) :
    Runs (.ite x y a b) s Q (c + 2) := by
  obtain ⟨s1, m, he, hm, hq⟩ := hb
  exact ⟨tick s1, m + 2, Exec2.iteF hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.output {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    Runs st s (fun s' => Q s' ∧ s'.output = s.output ∧ s'.durations = s.durations ∧
      s.work ≤ s'.work ∧ s'.work ≤ s.work + c) c := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm, hq, he.output, he.durations, by rw [he.work]; omega, by rw [he.work]; omega⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_seq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q c) : Runs (.seq (.ins i) b) s Q (c + 1) := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', 1 + m, Exec2.seq (Exec2.ins i s hp) he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} (h : Q (ains i s)) :
    Runs (.ins i) s Q 1 := ⟨ains i s, 1, Exec2.ins i s hp, le_rfl, h⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_intMem (s : MState) : (tick s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_durations (s : MState) : (tick s).durations = s.durations := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.tick {s t : MState} {S : Set ℕ} (h : FrP s t S) : FrP s (Mach.tick t) S :=
  ⟨h.intMem, h.mem, h.regs, h.ptrs, h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.trans {s t u : MState} {S : Set ℕ} (h1 : FrP s t S) (h2 : FrP t u S) : FrP s u S :=
  ⟨h2.intMem.trans h1.intMem, h2.mem.trans h1.mem, h2.regs.trans h1.regs,
    fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), h2.output.trans h1.output, h2.durations.trans h1.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_le {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c c' : ℕ}
    (h : Runs b (ains i s) Q c) (hc : c + 1 ≤ c') : Runs (.seq (.ins i) b) s Q c' :=
  (Runs.ins_seq hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_le {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) (hc : c1 + c2 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_one {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma RB_noLoop_parts (k : ℕ) : RB2body.NoLoop ∧ addRBbody.NoLoop ∧ (p1body k).NoLoop := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [RB2body, addRBbody, p1body, sq, Stmt2.NoLoop, ild, ist, pad, pin, ps, skp, pcp, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RB0_run (K : ℕ) (s : MState) (h14 : s.core.ptrs 14 = K) :
    Runs RB0 s (fun t => FrP s t {50, 51} ∧
      t.core.ptrs 50 = s.core.ptrs 12 + 1 + K * s.core.ptrs 18) (K * 4 + 5) := by
  let s0 := ains (.core (.pset 51 0)) (ains (.core (.pinc 50)) (ains (.core (.pcopy 50 12)) s))
  let Inv : ℕ → MState → Prop := fun j t => FrP s t {50, 51} ∧ t.core.ptrs 51 = j ∧
    t.core.ptrs 50 = s.core.ptrs 12 + 1 + j * s.core.ptrs 18
  have hs0 : Inv 0 s0 := by
    refine ⟨⟨rfl, rfl, rfl, fun q hq => ?_, rfl, rfl⟩, by simp [s0], by simp [s0]⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
    simp [s0, Function.update_apply, hq.1, hq.2]
  have hl := Runs.forLoop (x := 14) (y := 51) (b := sq [pad 50 50 18, pin 51]) Inv K 2
    (fun j t ht => ⟨by rw [ht.1.ptrs 14 (by simp)]; exact h14, ht.2.1⟩)
    (fun j _ t ht => by
      refine Runs.of_fin (by simp [sq, pad, pin, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
      obtain ⟨hf, h51, h50⟩ := ht
      refine ⟨⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [sq, pad, pin, Stmt2.fin, ains_padd, ains_pinc, tick_eq, Function.update_apply] <;>
        try simp [hf.intMem, hf.mem, hf.regs, hf.output, hf.durations]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
        simp [hq.1, hq.2, hf.ptrs q (by simp [hq.1, hq.2])]
      · simp [h51]
      · simp [h50, hf.ptrs 18 (by simp)]; push_cast; ring) s0 hs0
  have := Runs.ins_seq (i := .core (.pcopy 50 12)) trivial
    (Runs.ins_seq (i := .core (.pinc 50)) trivial (Runs.ins_seq (i := .core (.pset 51 0)) trivial hl))
  refine this.mono (fun t ht => ?_) (by omega)
  obtain ⟨sT, ⟨hf, _, h50⟩, rfl⟩ := ht
  exact ⟨hf.tick, h50⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RB1_fin (s : MState) :
    let t := RB1.fin s
    FrP s t {52, 53, 70, 71, 72, 73, 54} ∧
    t.core.ptrs 52 = s.core.ptrs 50 + s.core.ptrs 14 ∧ t.core.ptrs 53 = s.core.ptrs 50 + s.core.ptrs 14 + s.core.ptrs 0 ∧
    t.core.ptrs 70 = s.core.ptrs 50 + s.core.ptrs 14 + 2 * s.core.ptrs 0 ∧
    t.core.ptrs 71 = s.core.ptrs 50 + s.core.ptrs 14 + 3 * s.core.ptrs 0 ∧
    t.core.ptrs 72 = s.core.ptrs 50 + s.core.ptrs 14 + 4 * s.core.ptrs 0 ∧
    t.core.ptrs 73 = s.core.ptrs 50 + s.core.ptrs 14 + 5 * s.core.ptrs 0 ∧
    t.core.ptrs 54 = s.core.ptrs 50 + s.core.ptrs 14 + 6 * s.core.ptrs 0 ∧ RB1.steps s = 7 := by
  intro t
  simp only [t, RB1, sq, Stmt2.fin, Stmt2.steps, pad, ains_padd, Function.update_apply]
  refine ⟨⟨rfl, rfl, rfl, fun q hq => ?_, rfl, rfl⟩, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
    simp [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2]
  · and_intros <;> simp <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 2000000 in
lemma RB2_run (n : ℕ) (t : MState) (h0 : t.core.ptrs 0 = n) (h10 : t.core.ptrs 10 = 0)
    (hLB : t.core.ptrs 53 = t.core.ptrs 52 + n) (hQA : t.core.ptrs 72 = t.core.ptrs 52 + 4 * n)
    (hIN : t.core.ptrs 73 = t.core.ptrs 52 + 5 * n) :
    Runs RB2 t (RB2post n t) (n * 14 + 10) := by
  set NC := t.core.ptrs 52
  set LST := t.core.ptrs 54
  set K := t.core.ptrs 14
  let s0 := ains (.core (.pcopy 74 73)) (ains (.core (.pcopy 59 72)) (ains (.core (.pcopy 58 53))
    (ains (.core (.pcopy 57 52)) (ains (.core (.pcopy 56 54)) (ains (.core (.pset 55 0)) t)))))
  let Inv : ℕ → MState → Prop := fun i u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
    u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ∉ ({55, 56, 57, 58, 59, 74} : Set ℕ) → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 55 = i ∧ u.core.ptrs 56 = LST + i * K ∧ u.core.ptrs 57 = NC + i ∧
    u.core.ptrs 58 = NC + n + i ∧ u.core.ptrs 59 = NC + 4 * n + i ∧ u.core.ptrs 74 = NC + 5 * n + i ∧
    (∀ i' : ℕ, i' < i → u.intMem (NC + i') = 0 ∧ u.intMem (NC + n + i') = LST + i' * K ∧
        u.intMem (NC + 4 * n + i') = 0 ∧ u.intMem (NC + 5 * n + i') = 0) ∧
    (∀ z, ¬ (NC ≤ z ∧ z < NC + i) → ¬ (NC + n ≤ z ∧ z < NC + n + i) → ¬ (NC + 4 * n ≤ z ∧ z < NC + 4 * n + i) →
      ¬ (NC + 5 * n ≤ z ∧ z < NC + 5 * n + i) → u.intMem z = t.intMem z)
  have hs0 : Inv 0 s0 := by
    refine ⟨rfl, rfl, rfl, rfl, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi' => absurd hi' (by omega),
      fun z _ _ _ _ => rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
      simp [s0, Function.update_apply, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]
    all_goals simp [s0, Function.update_apply, hLB, hQA, hIN, LST, NC]
  have hl := Runs.forLoop (x := 0) (y := 55) (b := RB2body) Inv n 10
    (fun j u hu => ⟨by rw [hu.2.2.2.2.1 0 (by simp)]; exact h0, hu.2.2.2.2.2.1⟩)
    (fun j hj u hu => by
      refine Runs.of_fin (RB_noLoop_parts 0).1 ?_ (by simp [RB2body, sq, Stmt2.steps])
      obtain ⟨hm, hr, ho, hd, hp, h55, h56, h57, h58, h59, h74, hA, hB⟩ := hu
      have e10 : u.core.ptrs 10 = 0 := by rw [hp 10 (by simp)]; exact h10
      have e14 : u.core.ptrs 14 = K := hp 14 (by simp)
      simp only [RB2body, sq, Stmt2.fin, ist, pin, pad, ains_istore, ains_pinc, ains_padd, tick_eq]
      refine ⟨hm, hr, ho, hd, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi' => ?_, fun z z1 z2 z3 z4 => ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
        simp [Function.update_apply, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2,
          hp q (by simp [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2])]
      · simp [Function.update_apply, h55]
      · simp [Function.update_apply, h56, e14]; ring
      · simp [Function.update_apply, h57]; ring
      · simp [Function.update_apply, h58]; ring
      · simp [Function.update_apply, h59]; ring
      · simp [Function.update_apply, h74]; ring
      · have hn : (0 : ℤ) < n := by omega
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
        · obtain ⟨a1, a2, a3, a4⟩ := hA i' hlt
          simp only [Function.update_apply, h57, h58, h59, h74]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> first | omega | assumption)
        · subst heq
          simp only [Function.update_apply, h57, h58, h59, h74, e10, h56]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> first | omega | rfl)
      · simp only [Function.update_apply, h57, h58, h59, h74]
        push_cast at z1 z2 z3 z4
        split_ifs <;> first | omega | exact hB z (by omega) (by omega) (by omega) (by omega))
    s0 hs0
  have tail := Runs.seq (b := sq [pcp 75 56, psb 77 56 54, pad 76 75 77]) (R := RB2post n t) hl (fun u hu => by
      obtain ⟨sT, hT, rfl⟩ := hu
      refine Runs.of_fin (c := 3) (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
      unfold RB2post
      obtain ⟨hm, hr, ho, hd, hp, h55, h56, h57, h58, h59, h74, hA, hB⟩ := hT
      simp only [sq, pcp, psb, pad, Stmt2.fin, ains_padd, ains_psub, ains_pcopy, tick_eq, Function.update_apply]
      refine ⟨hm, hr, ho, hd, fun q hq => ?_, ?_, ?_, ?_, fun i hi => hA i hi, fun z z1 z2 => ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
        simp [hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2, hp q (by simp [hq.1, hq.2.1, hq.2.2.1,
          hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1])]
      · simp [h56, hp 54 (by simp), LST, K]
      · simp [h56, hp 54 (by simp), LST, K]
      · simp [h56, hp 54 (by simp), LST, K]
      · exact hB z (by omega) (by omega) (by omega) (by omega))
  have h1 := Runs.ins_seq (i := .core (.pcopy 74 73)) trivial tail
  have h2 := Runs.ins_seq (i := .core (.pcopy 59 72)) trivial h1
  have h3 := Runs.ins_seq (i := .core (.pcopy 58 53)) trivial h2
  have h4 := Runs.ins_seq (i := .core (.pcopy 57 52)) trivial h3
  have h5 := Runs.ins_seq (i := .core (.pcopy 56 54)) trivial h4
  have h6 := Runs.ins_seq (i := .core (.pset 55 0)) trivial h5
  exact h6.mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- P1-nonzero flag loop -/
lemma p1_loop (k : ℕ) (t : MState) (s : ℕ) (a : ℤ) (h63 : t.core.ptrs 63 = s) (h65 : t.core.ptrs 65 = 0)
    (h66 : t.core.ptrs 66 = a) (h64 : t.core.ptrs 64 = 0) (h10 : t.core.ptrs 10 = 0) :
    Runs (.loop 63 65 (p1body k)) t (fun u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 64 → q ≠ 65 → q ≠ 66 → q ≠ 67 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 64 = (if ∃ r : ℕ, r < s ∧ 0 < t.intMem (a + r) then 1 else 0)) (s * 8 + 1) := by
  classical
  let Inv : ℕ → MState → Prop := fun r u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 64 → q ≠ 65 → q ≠ 66 → q ≠ 67 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 65 = r ∧ u.core.ptrs 66 = a + r ∧
      u.core.ptrs 64 = (if ∃ r' : ℕ, r' < r ∧ 0 < t.intMem (a + r') then 1 else 0)
  have hl := Runs.forLoop (x := 63) (y := 65) (b := p1body k) Inv s 6
    (fun r u hu => ⟨by rw [hu.2.2.2.2.2.1 63 (by decide) (by decide) (by decide) (by decide)]; exact h63,
      hu.2.2.2.2.2.2.1⟩)
    (fun r hr u hu => by
      obtain ⟨hi, hm, hrg, ho, hd, hp, h65', h66', h64'⟩ := hu
      have e10 : u.core.ptrs 10 = 0 := by rw [hp 10 (by decide) (by decide) (by decide) (by decide)]; exact h10
      by_cases hc : 0 < t.intMem (a + r)
      · have hc' : ¬ u.intMem (u.core.ptrs 66) ≤ u.core.ptrs 10 := by rw [h66', hi, e10]; exact not_le.2 hc
        refine Runs.of_fin (by simp [p1body, sq, Stmt2.NoLoop, Plain])
          ?_ (by simp [p1body, sq, Stmt2.steps, Stmt2.fin, hc'])
        simp only [p1body, sq, Stmt2.fin, ild, ps, pin, skp, pcp, ains_iload, ains_pset, ains_pinc, ains_pcopy,
          tick_eq, Function.update_eq_self, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
        dsimp only [Inv]
        rw [if_neg hc']
        refine ⟨hi, hm, hrg, ho, hd, fun q q1 q2 q3 q4 => ?_, ?_, ?_, ?_⟩
        · simp [q1, q2, q3, q4, hp q q1 q2 q3 q4]
        · simp [h65']
        · simp [h66']; ring
        · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [if_pos ⟨r, by omega, hc⟩]
      · have hc' : u.intMem (u.core.ptrs 66) ≤ u.core.ptrs 10 := by rw [h66', hi, e10]; exact not_lt.1 hc
        refine Runs.of_fin (by simp [p1body, sq, Stmt2.NoLoop, Plain])
          ?_ (by simp [p1body, sq, Stmt2.steps, Stmt2.fin, hc'])
        simp only [p1body, sq, Stmt2.fin, ild, ps, pin, skp, pcp, ains_iload, ains_pset, ains_pinc, ains_pcopy,
          tick_eq, Function.update_eq_self, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
        dsimp only [Inv]
        rw [if_pos hc']
        have key : (∃ r' : ℕ, r' < r + 1 ∧ 0 < t.intMem (a + ↑r')) ↔ (∃ r' : ℕ, r' < r ∧ 0 < t.intMem (a + ↑r')) := by
          constructor
          · rintro ⟨r', h1, h2⟩
            refine ⟨r', ?_, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
            · exact h
            · subst h; exact absurd h2 hc
          · rintro ⟨r', h1, h2⟩; exact ⟨r', by omega, h2⟩
        refine ⟨hi, hm, hrg, ho, hd, fun q q1 q2 q3 q4 => ?_, ?_, ?_, ?_⟩
        · by_cases hq0 : q = 0
          · subst hq0; simp [Function.update_apply, hp 0 (by decide) (by decide) (by decide) (by decide)]
          · simp [Function.update_apply, hq0, q1, q2, q3, q4, hp q q1 q2 q3 q4]
        · simp [Function.update_apply, h65']
        · simp [Function.update_apply, h66']; ring
        · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, h64']
          push_cast
          simp only [key])
    t ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, h65, by simp [h66], by simp [h64]⟩
  refine hl.mono (fun u hu => ?_) (by omega)
  obtain ⟨sT, ⟨hi, hm, hrg, ho, hd, hp, _, _, h64'⟩, rfl⟩ := hu
  exact ⟨hi, hm, hrg, ho, hd, hp, h64'⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stride_lt {a a' c c' K : ℤ} (h : a < a') (hc : c < K) (hc' : 0 ≤ c') (hK : 0 ≤ K) :
    a * K + c < a' * K + c' := by
  have : (a + 1) * K ≤ a' * K := mul_le_mul_of_nonneg_right (by omega) hK
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stride_ne {a a' c c' K : ℤ} (h : a ≠ a') (hc : 0 ≤ c) (hc1 : c < K) (hc' : 0 ≤ c') (hc1' : c' < K) :
    a * K + c ≠ a' * K + c' := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ne_of_lt (stride_lt h hc1 hc' (by omega))
  · exact ne_of_gt (stride_lt h hc1' hc (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stride_lt' {a c K n : ℤ} (ha : a < n) (hc : c < K) (hK : 0 ≤ K) : a * K + c < n * K := by
  have : (a + 1) * K ≤ n * K := mul_le_mul_of_nonneg_right (by omega) hK
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
lemma add_loop (n : ℕ) (t : MState) (s : ℕ) (K : ℤ) (hK : 0 < K)
    (h63 : t.core.ptrs 63 = s) (h65 : t.core.ptrs 65 = 0) (h66 : t.core.ptrs 66 = t.core.ptrs 60 + 1)
    (h10 : t.core.ptrs 10 = 0) (h77 : t.core.ptrs 77 = n * K)
    (hLB : t.core.ptrs 53 = t.core.ptrs 52 + n)
    (LST : ℤ) (hLST : LST = t.core.ptrs 52 + 6 * n)
    (hrec : t.core.ptrs 60 + 1 + s ≤ t.core.ptrs 52)
    (hLBv : ∀ i : ℤ, 0 ≤ i → i < n → t.intMem (t.core.ptrs 52 + n + i) = LST + i * K)
    (site : ℕ → ℤ) (hsiteE : ∀ r : ℕ, r < s → t.intMem (t.core.ptrs 60 + 1 + r) = site r)
    (c : ℤ → ℤ) (hcE : ∀ i, t.intMem (t.core.ptrs 52 + i) = c i)
    (hsite : ∀ r < s, 0 ≤ site r ∧ site r < n)
    (hinc : ∀ r r', r < r' → r' < s → site r < site r')
    (hc : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ c i ∧ c i < K) :
    Runs (.loop 63 65 addRBbody) t (addInv t (t.core.ptrs 52) LST K (n * K) (t.core.ptrs 60) n site c s)
      (s * 15 + 1) := by
  classical
  set NC := t.core.ptrs 52
  set b := t.core.ptrs 60
  have hsd : ∀ r r', r < s → r' < s → site r = site r' → r = r' := by
    intro r r' h1 h2 he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd he (ne_of_lt (hinc r r' h h2))
    · exact absurd he (ne_of_gt (hinc r' r h h1))
  have hl := Runs.forLoop (x := 63) (y := 65) (b := addRBbody) (addInv t NC LST K (n * K) b n site c) s 13
    (fun r u hu => ⟨by rw [hu.2.2.2.2.1 63 (by simp)]; exact h63, hu.2.2.2.2.2.1⟩)
    (fun r hr u hu => by
      obtain ⟨hm, hrg, ho, hd, hp, h65', h66', hN, hL, hZ⟩ := hu
      have p52 : u.core.ptrs 52 = NC := hp 52 (by simp)
      have p53 : u.core.ptrs 53 = NC + n := by rw [hp 53 (by simp)]; exact hLB
      have p60 : u.core.ptrs 60 = b := hp 60 (by simp)
      have p10 : u.core.ptrs 10 = 0 := by rw [hp 10 (by simp)]; exact h10
      have p77 : u.core.ptrs 77 = n * K := by rw [hp 77 (by simp)]; exact h77
      -- site read
      have rs : u.intMem (b + 1 + r) = site r := by
        rw [← hsiteE r hr]
        apply hZ _ (by omega)
        intro r' hr'
        obtain ⟨a0, a1⟩ := hsite r' (by omega)
        have := hc (site r') a0 a1
        constructor <;> nlinarith
      set i := site r with hi
      have hs0 : 0 ≤ i := (hsite r hr).1
      have hs1 : i < n := (hsite r hr).2
      have rN : u.intMem (NC + i) = c i := by
        rw [hN i hs0 hs1, if_neg]; · simp
        rintro ⟨r', hr', he⟩; exact absurd (hsd r' r (by omega) hr he) (by omega)
      have rLB : u.intMem (NC + n + i) = LST + i * K := by
        rw [hZ _ (by omega) (fun r' hr' => by
          obtain ⟨a0, a1⟩ := hsite r' (by omega); have := hc (site r') a0 a1
          constructor <;> nlinarith)]
        exact hLBv i hs0 hs1
      obtain ⟨hc0, hc1⟩ := hc i hs0 hs1
      refine Runs.of_fin (by simp [addRBbody, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [addRBbody, sq, Stmt2.steps])
      simp only [addRBbody]
      simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
      simp only [h66', p52, p53, p60, p10, p77, rs, rN]
      simp only [show (NC + n + i) = NC + ↑n + i from rfl, rLB]
      refine ⟨hm, hrg, ho, hd, fun q hq => ?_, ?_, ?_, fun i' hi0 hi1 => ?_, fun r' hr' => ?_, fun z hz1 hz2 => ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
        simp [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2,
          hp q (by simp [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
            hq.2.2.2.2.2.2.2])]
      · simp [h65']
      · simp [h66']; ring
      · have hne : ∀ r'' < r, site r'' ≠ i := fun r'' h e => absurd (hsd r'' r (by omega) hr e) (by omega)
        have hLc : ∀ (a cc : ℤ), 0 ≤ a → a < n → 0 ≤ cc → cc < K → NC + i' ≠ LST + a * K + cc ∧
            NC + i' ≠ LST + a * K + cc + n * K := by
          intro a cc h1 h2 h3 h4
          have : 0 ≤ a * K := mul_nonneg h1 hK.le
          constructor <;> nlinarith
        obtain ⟨l1, l2⟩ := hLc i (c i) hs0 hs1 hc0 hc1
        simp only [Function.update_apply]
        by_cases he : i' = i
        · subst he
          rw [if_pos rfl, if_pos ⟨r, by omega, rfl⟩]
        · rw [if_neg (by omega), if_neg l2, if_neg l1, hN i' hi0 hi1]
          congr 1
          by_cases hx : ∃ r'' < r, site r'' = i'
          · rw [if_pos hx, if_pos (by obtain ⟨r'', h1, h2⟩ := hx; exact ⟨r'', by omega, h2⟩)]
          · rw [if_neg hx, if_neg]
            rintro ⟨r'', h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
            · exact hx ⟨r'', h, h2⟩
            · subst h; exact he h2.symm
      · obtain ⟨a0, a1⟩ := hsite r' (by omega)
        obtain ⟨c0, c1⟩ := hc (site r') a0 a1
        have hnK : 0 ≤ (n : ℤ) * K := mul_nonneg (by omega) hK.le
        have hlt := stride_lt' a1 c1 hK.le
        have hlt2 := stride_lt' hs1 hc1 hK.le
        have hp0 : 0 ≤ site r' * K := mul_nonneg a0 hK.le
        have hp1 : 0 ≤ i * K := mul_nonneg hs0 hK.le
        simp only [Function.update_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | h
        · have hne : site r' ≠ i := fun e => absurd (hsd r' r (by omega) hr e) (by omega)
          have d1 := stride_ne hne c0 c1 hc0 hc1
          obtain ⟨e1, e2⟩ := hL r' h
          refine ⟨?_, ?_⟩
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), e1]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), e2]
        · subst h
          refine ⟨?_, ?_⟩
          · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          · rw [if_neg (by omega), if_pos rfl]
      · simp only [Function.update_apply]
        obtain ⟨z1, z2⟩ := hz2 r (by omega)
        rw [if_neg (by omega), if_neg z2, if_neg z1]
        exact hZ z hz1 (fun r' hr' => hz2 r' (by omega)))
    t ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, h65, by simp [h66], fun i _ _ => by simp [← hcE, NC],
      fun r' hr' => absurd hr' (by omega), fun z _ _ => rfl⟩
  refine hl.mono (fun u hu => ?_) (by omega)
  obtain ⟨sT, hT, rfl⟩ := hu
  exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma lstR_succ (k : ℕ) (im : ℤ → ℤ) (p i : ℤ) (J : ℕ) :
    lstR k im p i (J + 1) = lstR k im p i J ++ (if idxR k im p J ∧ memR k im p J i then [J] else []) := by
  unfold lstR
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : idxR k im p J ∧ memR k im p J i <;> simp [h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma lstR_length_le (k : ℕ) (im : ℤ → ℤ) (p i : ℤ) (J : ℕ) : (lstR k im p i J).length ≤ J := by
  unfold lstR
  exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_succ (k : ℕ) (p : ℤ) (j : ℕ) : recA k p (j + 1) = recA k p j + (3 * k + 3) := by
  unfold recA; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_le (k : ℕ) (p : ℤ) {j J : ℕ} (h : j ≤ J) : recA k p j ≤ recA k p J := by
  unfold recA
  have : (j : ℤ) * (3 * k + 3) ≤ J * (3 * k + 3) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma rb3Mem_noIdx {n k K : ℕ} {t u : MState} {j : ℕ} (pre : RB3Pre n k K t) (hj : j < K)
    (hm : rb3Mem n k K t j u) (hi : ¬ idxR k t.intMem (t.core.ptrs 12) j) (v : ℤ → ℤ)
    (hv : v = Function.update u.intMem (t.core.ptrs 50 + j) 0) (w : MState) (hw : w.intMem = v) :
    rb3Mem n k K t (j + 1) w := by
  classical
  obtain ⟨hF, hN, hL, hZ⟩ := hm
  have hNC := pre.p52
  have hLST := pre.p54
  have hK : (0 : ℤ) < K := by omega
  have lst_eq : ∀ i, lstR k t.intMem (t.core.ptrs 12) i (j + 1) = lstR k t.intMem (t.core.ptrs 12) i j := by
    intro i; rw [lstR_succ, if_neg (fun h => hi h.1), List.append_nil]
  unfold rb3Mem
  rw [hw, hv]
  refine ⟨fun j' hj' => ?_, fun i i0 i1 => ?_, fun i i0 i1 v' hv' => ?_, fun z hz => ?_⟩
  · simp only [Function.update_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
    · rw [if_neg (by omega)]; exact hF j' h
    · subst h; rw [if_pos rfl, if_neg hi]
  · rw [Function.update_apply, if_neg (by omega), lst_eq]; exact hN i i0 i1
  · rw [lst_eq] at hv' ⊢
    have := lstR_length_le k t.intMem (t.core.ptrs 12) i j
    have h0 : 0 ≤ i * K := mul_nonneg i0 hK.le
    have hnK : 0 ≤ (n : ℤ) * K := mul_nonneg (by omega) hK.le
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
    exact hL i i0 i1 v' hv'
  · rw [Function.update_apply, if_neg (by omega)]; exact hZ z hz
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open Classical in
lemma rb3Mem_idx {n k K : ℕ} {t u : MState} {j : ℕ} (pre : RB3Pre n k K t) (hj : j < K)
    (hm : rb3Mem n k K t j u) (hi : idxR k t.intMem (t.core.ptrs 12) j)
    (u1 : MState) (hu1 : u1.intMem = Function.update u.intMem (t.core.ptrs 50 + j) 1)
    (w : MState)
    (hw : addInv u1 (t.core.ptrs 52) (t.core.ptrs 54) K (n * K) (recA k (t.core.ptrs 12) j) n
      (siteR k t.intMem (t.core.ptrs 12) j) (fun i => u1.intMem (t.core.ptrs 52 + i))
      (szR k t.intMem (t.core.ptrs 12) j).toNat w) :
    rb3Mem n k K t (j + 1) w := by
  obtain ⟨hF, hN, hL, hZ⟩ := hm
  obtain ⟨-, -, -, -, -, -, -, wN, wL, wZ⟩ := hw
  beta_reduce at wN wL wZ
  have hNC := pre.p52
  have hLST := pre.p54
  have hK : (0 : ℤ) < K := by omega
  have hnK : 0 ≤ (n : ℤ) * K := mul_nonneg (by omega) hK.le
  obtain ⟨sz0, -, hwf⟩ := pre.wf j hj
  obtain ⟨hs, hinc⟩ := hwf hi.1
  have hsz : ((szR k t.intMem (t.core.ptrs 12) j).toNat : ℤ) = szR k t.intMem (t.core.ptrs 12) j := Int.toNat_of_nonneg sz0
  have memiff : ∀ i, memR k t.intMem (t.core.ptrs 12) j i ↔ ∃ r' < (szR k t.intMem (t.core.ptrs 12) j).toNat, siteR k t.intMem (t.core.ptrs 12) j r' = i := by
    intro i; unfold memR; constructor
    · rintro ⟨r, h1, h2⟩; exact ⟨r, by omega, h2⟩
    · rintro ⟨r, h1, h2⟩; exact ⟨r, by omega, h2⟩
  -- counts before
  have c_eq : ∀ i : ℤ, 0 ≤ i → i < n → u1.intMem (t.core.ptrs 52 + i) = (lstR k t.intMem (t.core.ptrs 12) i j).length := by
    intro i i0 i1
    rw [hu1, Function.update_apply, if_neg (by omega)]; exact hN i i0 i1
  have lst_succ : ∀ i, lstR k t.intMem (t.core.ptrs 12) i (j + 1) = lstR k t.intMem (t.core.ptrs 12) i j ++ (if memR k t.intMem (t.core.ptrs 12) j i then [j] else []) := by
    intro i; rw [lstR_succ]; by_cases h : memR k t.intMem (t.core.ptrs 12) j i <;> simp [h, hi]
  refine ⟨fun j' hj' => ?_, fun i i0 i1 => ?_, fun i i0 i1 v' hv' => ?_, fun z hz => ?_⟩
  · -- flags
    have hz1 : ¬ (t.core.ptrs 52 ≤ t.core.ptrs 50 + j' ∧ t.core.ptrs 50 + j' < t.core.ptrs 52 + n) := by omega
    rw [wZ _ hz1 (fun r' hr' => by
      obtain ⟨a0, a1, -⟩ := hs r' (by omega)
      have := lstR_length_le k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j
      rw [c_eq _ a0 a1]
      have : 0 ≤ siteR k t.intMem (t.core.ptrs 12) j r' * K := mul_nonneg a0 hK.le
      constructor <;> omega), hu1, Function.update_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
    · rw [if_neg (by omega)]; exact hF j' h
    · subst h; rw [if_pos rfl, if_pos hi]
  · rw [wN i i0 i1, c_eq i i0 i1, lst_succ, List.length_append]
    by_cases h : memR k t.intMem (t.core.ptrs 12) j i
    · rw [if_pos ((memiff i).1 h), if_pos h]; simp
    · rw [if_neg (fun h' => h ((memiff i).2 h')), if_neg h]; simp
  · rw [lst_succ] at hv' ⊢
    have hlen := lstR_length_le k t.intMem (t.core.ptrs 12) i j
    have h0 : 0 ≤ i * K := mul_nonneg i0 hK.le
    by_cases hmem : memR k t.intMem (t.core.ptrs 12) j i
    · rw [if_pos hmem] at hv' ⊢
      simp only [List.length_append, List.length_singleton] at hv'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with h | h
      · -- old entry
        rw [List.getD_append _ _ _ _ h]
        have hz1 : ¬ (t.core.ptrs 52 ≤ t.core.ptrs 54 + i * K + v' ∧ t.core.ptrs 54 + i * K + v' < t.core.ptrs 52 + n) := by
          omega
        obtain ⟨r0, hr0, hsr⟩ := (memiff i).1 hmem
        have key : ∀ r' < (szR k t.intMem (t.core.ptrs 12) j).toNat, t.core.ptrs 54 + i * K + v' ≠ t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K +
            u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') ∧ t.core.ptrs 54 + i * K + v' ≠
            t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K + u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') + n * K := by
          intro r' hr'
          obtain ⟨a0, a1, -⟩ := hs r' (by omega)
          rw [c_eq _ a0 a1]
          have hl2 := lstR_length_le k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j
          have hp0 : 0 ≤ siteR k t.intMem (t.core.ptrs 12) j r' * K := mul_nonneg a0 hK.le
          by_cases hsi : siteR k t.intMem (t.core.ptrs 12) j r' = i
          · rw [hsi]; constructor <;> omega
          · have d := stride_ne hsi (by omega : (0:ℤ) ≤ (lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length)
              (by omega : ((lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length : ℤ) < K) (by omega : (0:ℤ) ≤ v')
              (by omega : (v' : ℤ) < K)
            have hlt := stride_lt' a1 (by omega : ((lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length : ℤ) < K) hK.le
            have hlt2 := stride_lt' i1 (by omega : (v' : ℤ) < K) hK.le
            constructor <;> omega
        have key2 : ∀ r' < (szR k t.intMem (t.core.ptrs 12) j).toNat, t.core.ptrs 54 + i * K + v' + n * K ≠ t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K +
            u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') ∧ t.core.ptrs 54 + i * K + v' + n * K ≠
            t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K + u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') + n * K := by
          intro r' hr'
          obtain ⟨a1, a2⟩ := key r' hr'
          obtain ⟨a0, a3, -⟩ := hs r' (by omega)
          rw [c_eq _ a0 a3] at a1 a2 ⊢
          have hl2 := lstR_length_le k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j
          have hp0 : 0 ≤ siteR k t.intMem (t.core.ptrs 12) j r' * K := mul_nonneg a0 hK.le
          have hlt := stride_lt' a3 (by omega : ((lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length : ℤ) < K) hK.le
          have hlt2 := stride_lt' i1 (by omega : (v' : ℤ) < K) hK.le
          constructor <;> omega
        rw [wZ _ hz1 key, wZ _ (by omega) key2, hu1, Function.update_apply, Function.update_apply,
          if_neg (by omega), if_neg (by omega)]
        exact hL i i0 i1 v' h
      · -- new entry
        subst h
        obtain ⟨r0, hr0, hsr⟩ := (memiff i).1 hmem
        obtain ⟨e1, e2⟩ := wL r0 hr0
        rw [hsr, c_eq i i0 i1] at e1 e2
        refine ⟨?_, e2⟩
        rw [e1, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    · rw [if_neg hmem, List.append_nil] at hv' ⊢
      have hz1 : ¬ (t.core.ptrs 52 ≤ t.core.ptrs 54 + i * K + v' ∧ t.core.ptrs 54 + i * K + v' < t.core.ptrs 52 + n) := by
        omega
      have key : ∀ r' < (szR k t.intMem (t.core.ptrs 12) j).toNat, t.core.ptrs 54 + i * K + v' ≠ t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K +
          u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') ∧ t.core.ptrs 54 + i * K + v' ≠
          t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K + u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') + n * K := by
        intro r' hr'
        obtain ⟨a0, a1, -⟩ := hs r' (by omega)
        rw [c_eq _ a0 a1]
        have hl2 := lstR_length_le k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j
        have hp0 : 0 ≤ siteR k t.intMem (t.core.ptrs 12) j r' * K := mul_nonneg a0 hK.le
        have hsi : siteR k t.intMem (t.core.ptrs 12) j r' ≠ i := fun e => hmem ((memiff i).2 ⟨r', hr', e⟩)
        have d := stride_ne hsi (by omega : (0:ℤ) ≤ (lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length)
          (by omega : ((lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length : ℤ) < K) (by omega : (0:ℤ) ≤ v')
          (by omega : (v' : ℤ) < K)
        have hlt := stride_lt' a1 (by omega : ((lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length : ℤ) < K) hK.le
        have hlt2 := stride_lt' i1 (by omega : (v' : ℤ) < K) hK.le
        constructor <;> omega
      have key2 : ∀ r' < (szR k t.intMem (t.core.ptrs 12) j).toNat, t.core.ptrs 54 + i * K + v' + n * K ≠ t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K +
          u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') ∧ t.core.ptrs 54 + i * K + v' + n * K ≠
          t.core.ptrs 54 + siteR k t.intMem (t.core.ptrs 12) j r' * K + u1.intMem (t.core.ptrs 52 + siteR k t.intMem (t.core.ptrs 12) j r') + n * K := by
        intro r' hr'
        obtain ⟨a1, a2⟩ := key r' hr'
        obtain ⟨a0, a3, -⟩ := hs r' (by omega)
        rw [c_eq _ a0 a3] at a1 a2 ⊢
        have hl2 := lstR_length_le k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j
        have hp0 : 0 ≤ siteR k t.intMem (t.core.ptrs 12) j r' * K := mul_nonneg a0 hK.le
        have hlt := stride_lt' a3 (by omega : ((lstR k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j).length : ℤ) < K) hK.le
        have hlt2 := stride_lt' i1 (by omega : (v' : ℤ) < K) hK.le
        constructor <;> omega
      rw [wZ _ hz1 key, wZ _ (by omega) key2, hu1, Function.update_apply, Function.update_apply,
        if_neg (by omega), if_neg (by omega)]
      exact hL i i0 i1 v' hv'
  · -- frame
    have hz1 : ¬ (t.core.ptrs 52 ≤ z ∧ z < t.core.ptrs 52 + n) := by omega
    rw [wZ _ hz1 (fun r' hr' => by
      obtain ⟨a0, a1, -⟩ := hs r' (by omega)
      rw [c_eq _ a0 a1]
      have := lstR_length_le k t.intMem (t.core.ptrs 12) (siteR k t.intMem (t.core.ptrs 12) j r') j
      have : 0 ≤ siteR k t.intMem (t.core.ptrs 12) j r' * K := mul_nonneg a0 hK.le
      constructor <;> omega), hu1, Function.update_apply, if_neg (by omega)]
    exact hZ z hz
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RBS_mem {q : ℕ} : q ∈ RBS ↔ q = 60 ∨ q = 61 ∨ q = 62 ∨ q = 63 ∨ q = 64 ∨ q = 65 ∨ q = 66 ∨ q = 67 ∨
    q = 68 ∨ q = 69 ∨ q = 80 ∨ q = 81 ∨ q = 82 := by
  simp [RBS]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma bodyRB_step {n k K : ℕ} {t : MState} (pre : RB3Pre n k K t) (j : ℕ) (hj : j < K) (u : MState)
    (hu : rb3Inv n k K t j u) :
    Runs (bodyRB k) (tick u) (fun v => rb3Inv n k K t (j + 1) (tick v)) (30 * k + 40) := by
  classical
  obtain ⟨⟨hm, hr, ho, hd, hp⟩, h60, h61, h62, hM⟩ := hu
  have q18 : u.core.ptrs 18 = 3 * k + 3 := by rw [hp 18 (by simp [RBS])]; exact pre.p18
  have q46 : u.core.ptrs 46 = k := by rw [hp 46 (by simp [RBS])]; exact pre.p46
  have q10 : u.core.ptrs 10 = 0 := by rw [hp 10 (by simp [RBS])]; exact pre.p10
  have q52 : u.core.ptrs 52 = t.core.ptrs 52 := hp 52 (by simp [RBS])
  have q53 : u.core.ptrs 53 = t.core.ptrs 52 + n := by rw [hp 53 (by simp [RBS])]; exact pre.p53
  have q77 : u.core.ptrs 77 = n * K := by rw [hp 77 (by simp [RBS])]; exact pre.p77
  have hK : (0 : ℤ) < K := by omega
  set b := recA k (t.core.ptrs 12) j with hb
  have hbK : b + (3 * k + 3) ≤ t.core.ptrs 50 := by
    rw [pre.p50, hb, ← recA_succ]; exact recA_le k _ hj
  obtain ⟨sz0, szk, hwf⟩ := pre.wf j hj
  have hread : ∀ z, z < t.core.ptrs 50 → u.intMem z = t.intMem z := fun z hz => hM.2.2.2 z (Or.inl hz)
  have rsz : u.intMem b = szR k t.intMem (t.core.ptrs 12) j := by rw [hread b (by omega)]; rfl
  -- tail of the body: pointer updates
  have tail : ∀ v : MState, rb3Fr t v → v.core.ptrs 60 = b → v.core.ptrs 61 = t.core.ptrs 50 + j →
      v.core.ptrs 62 = j → rb3Mem n k K t (j + 1) v →
      Runs (sq [pad 60 60 18, pin 61, pin 62]) v (fun w => rb3Inv n k K t (j + 1) (tick w)) 3 := by
    intro v ⟨vm, vr, vo, vd, vp⟩ v60 v61 v62 vM
    refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
    have v18 : v.core.ptrs 18 = 3 * k + 3 := by rw [vp 18 (by simp [RBS])]; exact pre.p18
    simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
    refine ⟨⟨vm, vr, vo, vd, fun q hq => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [RBS_mem] at hq; push Not at hq
      simp [hq.1, hq.2.1, hq.2.2.1, vp q (by rw [RBS_mem]; push Not; exact hq)]
    · simp [v60, v18, hb, recA_succ]
    · simp [v61]; ring
    · simp [v62]
    · exact vM
  let Mid : MState → Prop := fun v => rb3Fr t v ∧ v.core.ptrs 60 = b ∧ v.core.ptrs 61 = t.core.ptrs 50 + j ∧
    v.core.ptrs 62 = j ∧ rb3Mem n k K t (j + 1) v
  have hstruct : bodyRB k = .seq (.ins (.integerLoad 63 60)) (.seq (.ite 63 46 (validRB k) (ist 61 10))
      (sq [pad 60 60 18, pin 61, pin 62])) := rfl
  rw [hstruct]
  set u1 := ains (.integerLoad 63 60) (tick u) with hu1
  have u1p : ∀ q, q ≠ 63 → u1.core.ptrs q = u.core.ptrs q := by intro q hq; simp [hu1, Function.update_apply, hq]
  have u163 : u1.core.ptrs 63 = szR k t.intMem (t.core.ptrs 12) j := by simp [hu1, h60, rsz]
  have u1i : u1.intMem = u.intMem := rfl
  refine Runs.ins_le (i := .integerLoad 63 60) (c := 30 * k + 39) trivial (Runs.seq_le (Q := Mid) ?_
    (fun v ⟨a1, a2, a3, a4, a5⟩ => tail v a1 a2 a3 a4 a5) (c1 := 30 * k + 36) (le_refl _)) (le_refl _)
  by_cases hv : szR k t.intMem (t.core.ptrs 12) j ≤ k
  · -- valid record
    obtain ⟨hs, hinc⟩ := hwf hv
    have c63 : u1.core.ptrs 63 ≤ u1.core.ptrs 46 := by rw [u163, u1p 46 (by decide), q46]; exact hv
    refine (Runs.ite_t (c := 25 * k + 20) c63 ?_).mono (fun _ h => h) (by omega)
    set sn := (szR k t.intMem (t.core.ptrs 12) j).toNat with hsn
    have hsnz : (sn : ℤ) = szR k t.intMem (t.core.ptrs 12) j := Int.toNat_of_nonneg sz0
    have hsnk : sn ≤ k := by omega
    have hstructV : validRB k = .seq (.ins (.core (.pset 64 0))) (.seq (.ins (.core (.pset 65 0)))
        (.seq (.ins (.pointerAdd 66 60 46)) (.seq (.ins (.core (.pinc 66))) (.seq (.loop 63 65 (p1body k))
          (.seq (.ins (.integerStore 61 64)) (.ite 64 10 skp addRB)))))) := rfl
    rw [hstructV]
    refine Runs.ins_le (i := .core (.pset 64 0)) (c := 25 * k + 19) trivial ?_ (by omega)
    refine Runs.ins_le (i := .core (.pset 65 0)) (c := 25 * k + 18) trivial ?_ (by omega)
    refine Runs.ins_le (i := .pointerAdd 66 60 46) (c := 25 * k + 17) trivial ?_ (by omega)
    refine Runs.ins_le (i := .core (.pinc 66)) (c := 25 * k + 16) trivial ?_ (by omega)
    set w4 := ains (.core (.pinc 66)) (ains (.pointerAdd 66 60 46) (ains (.core (.pset 65 0))
      (ains (.core (.pset 64 0)) (tick u1)))) with hw4
    have w4p : ∀ q, q ≠ 63 → q ≠ 64 → q ≠ 65 → q ≠ 66 → w4.core.ptrs q = u.core.ptrs q := by
      intro q a1 a2 a3 a4; simp [hw4, hu1, Function.update_apply, a1, a2, a3, a4]
    have w4i : w4.intMem = u.intMem := rfl
    have hp1 := p1_loop k w4 sn (b + k + 1) (by simp [hw4, hu1, h60, rsz, hsnz])
      (by simp [hw4]) (by simp [hw4, hu1, h60, q46]; try ring) (by simp [hw4]) (by simp [hw4, hu1, q10])
    refine Runs.seq_le hp1 (fun v hv => ?_) (c2 := 15 * k + 7) (by nlinarith)
    obtain ⟨vi, vm, vr, vo, vd, vp, v64⟩ := hv
    have l1eq : ∀ r : ℕ, r < sn → w4.intMem (b + k + 1 + r) = l1R k t.intMem (t.core.ptrs 12) j r := by
      intro r hr
      rw [w4i, hread _ (by omega)]
      unfold l1R; congr 1; simp only [hb]; try ring
    have flag_iff : (∃ r : ℕ, r < sn ∧ 0 < w4.intMem (b + k + 1 + r)) ↔ idxR k t.intMem (t.core.ptrs 12) j := by
      unfold idxR
      constructor
      · rintro ⟨r, h1, h2⟩; rw [l1eq r h1] at h2; exact ⟨hv, r, by omega, h2⟩
      · rintro ⟨-, r, h1, h2⟩; exact ⟨r, by omega, by rw [l1eq r (by omega)]; exact h2⟩
    refine Runs.ins_le (i := .integerStore 61 64) (c := 15 * k + 6) trivial ?_ (by omega)
    set v1 := ains (.integerStore 61 64) v with hv1
    have v1p : ∀ q, v1.core.ptrs q = v.core.ptrs q := fun q => rfl
    have v61 : v.core.ptrs 61 = t.core.ptrs 50 + j := by
      rw [vp 61 (by decide) (by decide) (by decide) (by decide), w4p 61 (by decide) (by decide) (by decide)
        (by decide), h61]
    have vfr : ∀ q, q ∉ RBS → v.core.ptrs q = t.core.ptrs q := by
      intro q hq
      rw [RBS_mem] at hq; push Not at hq
      rw [vp q hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.1,
        w4p q hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1]
      exact hp q (by rw [RBS_mem]; push Not; exact hq)
    have v60 : v.core.ptrs 60 = b := by
      rw [vp 60 (by decide) (by decide) (by decide) (by decide), w4p 60 (by decide) (by decide) (by decide)
        (by decide), h60]
    have v62 : v.core.ptrs 62 = j := by
      rw [vp 62 (by decide) (by decide) (by decide) (by decide), w4p 62 (by decide) (by decide) (by decide)
        (by decide), h62]
    have v10 : v.core.ptrs 10 = 0 := by
      rw [vp 10 (by decide) (by decide) (by decide) (by decide), w4p 10 (by decide) (by decide) (by decide)
        (by decide), q10]
    by_cases hidx : idxR k t.intMem (t.core.ptrs 12) j
    · -- add to lists
      have f1 : v.core.ptrs 64 = 1 := by rw [v64, if_pos ((flag_iff).2 hidx)]
      have c64 : ¬ v1.core.ptrs 64 ≤ v1.core.ptrs 10 := by rw [v1p, v1p, f1, v10]; norm_num
      refine (Runs.ite_f (c := 15 * k + 4) c64 ?_).mono (fun _ h => h) (by omega)
      have hstructA : addRB = .seq (.ins (.core (.pset 65 0))) (.seq (.ins (.core (.pcopy 66 60)))
          (.seq (.ins (.core (.pinc 66))) (.loop 63 65 addRBbody))) := rfl
      rw [hstructA]
      refine Runs.ins_le (i := .core (.pset 65 0)) (c := 15 * k + 3) trivial ?_ (by omega)
      refine Runs.ins_le (i := .core (.pcopy 66 60)) (c := 15 * k + 2) trivial ?_ (by omega)
      refine Runs.ins_le (i := .core (.pinc 66)) (c := 15 * k + 1) trivial ?_ (by omega)
      set t' := ains (.core (.pinc 66)) (ains (.core (.pcopy 66 60)) (ains (.core (.pset 65 0)) (tick v1))) with ht'
      have t'p : ∀ q, q ≠ 65 → q ≠ 66 → t'.core.ptrs q = v.core.ptrs q := by
        intro q a1 a2; simp [ht', hv1, Function.update_apply, a1, a2]
      have t'i : t'.intMem = Function.update u.intMem (t.core.ptrs 50 + j) 1 := by
        simp [ht', hv1, v61, f1, vi, w4i]
      have t'52 : t'.core.ptrs 52 = t.core.ptrs 52 := by rw [t'p 52 (by decide) (by decide)]; exact vfr 52 (by simp [RBS])
      have t'60 : t'.core.ptrs 60 = b := by rw [t'p 60 (by decide) (by decide)]; exact v60
      have t'63 : t'.core.ptrs 63 = sn := by
        rw [t'p 63 (by decide) (by decide), vp 63 (by decide) (by decide) (by decide) (by decide)]
        simp [hw4, u163, hsnz]
      have hNC := pre.p52
      have hFLb : b + (3 * k + 3) ≤ t.core.ptrs 50 := hbK
      obtain ⟨hMF, hMN, hML, hMZ⟩ := hM
      have hal := add_loop n t' sn K hK t'63 (by simp [ht']) (by simp [ht', Function.update_apply])
        (by rw [t'p 10 (by decide) (by decide)]; exact v10)
        (by rw [t'p 77 (by decide) (by decide), vfr 77 (by simp [RBS])]; exact pre.p77)
        (by rw [t'p 53 (by decide) (by decide), vfr 53 (by simp [RBS]), t'52]; exact pre.p53)
        (t.core.ptrs 54) (by rw [t'52]; exact pre.p54) (by rw [t'60, t'52]; omega)
        (fun i i0 i1 => by
          rw [t'i, t'52, Function.update_apply, if_neg (by omega), hMZ _ (Or.inr ⟨by omega, by
            have := pre.p54; omega⟩)]
          exact pre.lb i i0 i1)
        (siteR k t.intMem (t.core.ptrs 12) j)
        (fun r hr => by
          rw [t'i, t'60, Function.update_apply, if_neg (by omega), hread _ (by omega)]; rfl)
        (fun i => t'.intMem (t'.core.ptrs 52 + i)) (fun i => rfl)
        (fun r hr => ⟨(hs r (by omega)).1, (hs r (by omega)).2.1⟩)
        (fun r r' h1 h2 => hinc r r' h1 (by omega))
        (fun i i0 i1 => by
          rw [t'i, t'52, Function.update_apply, if_neg (by omega), hMN i i0 i1]
          have := lstR_length_le k t.intMem (t.core.ptrs 12) i j
          constructor <;> omega)
      refine hal.mono (fun w hw => ?_) (by nlinarith)
      have hw' := hw
      obtain ⟨wm, wr, wo, wd, wp, -, -, -, -, -⟩ := hw
      rw [t'52, t'60] at hw'
      refine ⟨⟨wm.trans (vm.trans hm), wr.trans (vr.trans hr), wo.trans (vo.trans ho), wd.trans (vd.trans hd),
        fun q hq => ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [RBS_mem] at hq; push Not at hq
        show w.core.ptrs q = _
        rw [wp q (by simp [hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1,
          hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.1,
          hq.2.2.2.2.2.2.2.2.2.2.2.2]), t'p q hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1]
        exact vfr q (by rw [RBS_mem]; push Not; exact hq)
      · show w.core.ptrs 60 = b
        rw [wp 60 (by simp), t'60]
      · show w.core.ptrs 61 = _
        rw [wp 61 (by simp), t'p 61 (by decide) (by decide), v61]
      · show w.core.ptrs 62 = _
        rw [wp 62 (by simp), t'p 62 (by decide) (by decide), v62]
      · exact rb3Mem_idx pre hj ⟨hMF, hMN, hML, hMZ⟩ hidx t' t'i w hw'
    · -- not an index record
      have f0 : v.core.ptrs 64 = 0 := by rw [v64, if_neg (fun h => hidx ((flag_iff).1 h))]
      have c64 : v1.core.ptrs 64 ≤ v1.core.ptrs 10 := by rw [v1p, v1p, f0, v10]
      refine (Runs.ite_t (c := 1) c64 ?_).mono (fun _ h => h) (by omega)
      refine Runs.ins_one (i := .core (.pcopy 0 0)) (c := 1) trivial ?_ le_rfl
      simp only [ains_pcopy, tick_eq, Function.update_eq_self]
      refine ⟨⟨vm.trans hm, vr.trans hr, vo.trans ho, vd.trans hd, fun q hq => ?_⟩, ?_, ?_, ?_, ?_⟩
      · exact vfr q hq
      · exact v60
      · exact v61
      · exact v62
      · refine rb3Mem_noIdx pre hj hM hidx _ rfl _ ?_
        simp [hv1, v61, f0, vi, w4i]
  · -- invalid record
    have c63 : ¬ u1.core.ptrs 63 ≤ u1.core.ptrs 46 := by rw [u163, u1p 46 (by decide), q46]; exact hv
    refine (Runs.ite_f (c := 1) c63 ?_).mono (fun _ h => h) (by omega)
    refine Runs.ins_one (i := .integerStore 61 10) (c := 1) trivial ?_ le_rfl
    simp only [ist, ains_istore, tick_eq]
    refine ⟨⟨hm, hr, ho, hd, fun q hq => ?_⟩, ?_, ?_, ?_, ?_⟩
    · by_cases h63 : q = 63
      · subst h63; exact absurd (by simp [RBS]) hq
      · simp [hu1, Function.update_apply, h63, hp q hq]
    · simp [hu1, h60]
    · simp [hu1, h61]
    · simp [hu1, h62]
    · refine rb3Mem_noIdx pre hj hM (fun h => hv h.1) _ rfl _ ?_
      simp [hu1, h61, q10]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
theorem RB3_run {n k K : ℕ} {t : MState} (pre : RB3Pre n k K t) :
    Runs (RB3 k) t (fun v => ∃ sT, rb3Inv n k K t K sT ∧ v = tick sT) (K * (30 * k + 42) + 5) := by
  have hstruct : RB3 k = .seq (.ins (.core (.pcopy 60 12))) (.seq (.ins (.core (.pinc 60)))
      (.seq (.ins (.core (.pcopy 61 50))) (.seq (.ins (.core (.pset 62 0))) (.loop 14 62 (bodyRB k))))) := rfl
  rw [hstruct]
  refine Runs.ins_le (i := .core (.pcopy 60 12)) (c := K * (30 * k + 42) + 4) trivial ?_ (by omega)
  refine Runs.ins_le (i := .core (.pinc 60)) (c := K * (30 * k + 42) + 3) trivial ?_ (by omega)
  refine Runs.ins_le (i := .core (.pcopy 61 50)) (c := K * (30 * k + 42) + 2) trivial ?_ (by omega)
  refine Runs.ins_le (i := .core (.pset 62 0)) (c := K * (30 * k + 42) + 1) trivial ?_ (by omega)
  refine (Runs.forLoop (x := 14) (y := 62) (rb3Inv n k K t) K (30 * k + 40)
    (fun j u hu => ⟨by rw [hu.1.2.2.2.2 14 (by simp [RBS])]; exact pre.p14, hu.2.2.2.1⟩)
    (fun j hj u hu => bodyRB_step pre j hj u hu) _ ?_).mono (fun _ h => h) (by ring_nf; omega)
  classical
  refine ⟨⟨rfl, rfl, rfl, rfl, fun q hq => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [RBS_mem] at hq; push Not at hq
    simp [Function.update_apply, hq.1, hq.2.1, hq.2.2.1]
  · simp [recA]
  · simp
  · simp
  · refine ⟨fun j' hj' => absurd hj' (by omega), fun i i0 i1 => ?_, fun i i0 i1 v hv => ?_, fun z _ => rfl⟩
    · simp [lstR, pre.nc0 i i0 i1]
    · simp [lstR] at hv
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma recA_lt_of {k : ℕ} {p : ℤ} {j K : ℕ} (hj : j < K) (c : ℤ) (hc : c ≤ 3 * k + 2) :
    recA k p j + c < recA k p K := by
  have := recA_le k p (Nat.succ_le_of_lt hj)
  rw [recA_succ] at this; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma szR_congr {k K : ℕ} {p : ℤ} {im im' : ℤ → ℤ} (h : RecAgree k p K im im') {j : ℕ} (hj : j < K) :
    szR k im p j = szR k im' p j := h _ (by have := recA_lt_of (k := k) (p := p) hj 0 (by omega); simpa using this)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma idxR_congr {k K : ℕ} {p : ℤ} {im im' : ℤ → ℤ} (h : RecAgree k p K im im') {j : ℕ} (hj : j < K) :
    idxR k im p j ↔ idxR k im' p j := by
  unfold idxR
  rw [szR_congr h hj]
  constructor
  · rintro ⟨h1, r, h2, h3⟩
    refine ⟨h1, r, h2, ?_⟩
    unfold l1R at h3 ⊢
    rw [← h _ (by have := recA_lt_of (k := k) (p := p) hj (1 + k + r) (by omega); linarith)]; exact h3
  · rintro ⟨h1, r, h2, h3⟩
    refine ⟨h1, r, h2, ?_⟩
    unfold l1R at h3 ⊢
    rw [h _ (by have := recA_lt_of (k := k) (p := p) hj (1 + k + r) (by omega); linarith)]; exact h3
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma memR_congr {k K : ℕ} {p : ℤ} {im im' : ℤ → ℤ} (h : RecAgree k p K im im') {j : ℕ} (hj : j < K)
    (hk : szR k im p j ≤ k) (i : ℤ) : memR k im p j i ↔ memR k im' p j i := by
  unfold memR
  have e := szR_congr h hj
  constructor
  · rintro ⟨r, h2, h3⟩
    refine ⟨r, by omega, ?_⟩
    unfold siteR at h3 ⊢
    rw [← h _ (by have := recA_lt_of (k := k) (p := p) hj (1 + r) (by omega); linarith)]; exact h3
  · rintro ⟨r, h2, h3⟩
    refine ⟨r, by omega, ?_⟩
    unfold siteR at h3 ⊢
    rw [h _ (by have := recA_lt_of (k := k) (p := p) hj (1 + r) (by omega); linarith)]; exact h3
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma lstR_congr {k K : ℕ} {p : ℤ} {im im' : ℤ → ℤ} (h : RecAgree k p K im im') (i : ℤ) :
    lstR k im p i K = lstR k im' p i K := by
  classical
  unfold lstR
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  by_cases hi : idxR k im p j
  · have hi' := (idxR_congr h hj).1 hi
    rw [decide_eq_decide]
    constructor
    · rintro ⟨-, hm⟩; exact ⟨hi', (memR_congr h hj hi.1 i).1 hm⟩
    · rintro ⟨-, hm⟩; exact ⟨hi, (memR_congr h hj hi.1 i).2 hm⟩
  · have hi' : ¬ idxR k im' p j := fun h' => hi ((idxR_congr h hj).2 h')
    simp [hi, hi']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma RecWF_congr {n k K : ℕ} {p : ℤ} {im im' : ℤ → ℤ} (h : RecAgree k p K im im') (hw : RecWF n k im p K) :
    RecWF n k im' p K := by
  intro j hj
  obtain ⟨a, b, c⟩ := hw j hj
  have e := szR_congr h hj
  have hs : ∀ r : ℕ, (r : ℤ) < szR k im p j → szR k im p j ≤ k →
      siteR k im p j r = siteR k im' p j r ∧ l1R k im p j r = l1R k im' p j r := by
    intro r hr hk
    unfold siteR l1R
    exact ⟨h _ (by have := recA_lt_of (k := k) (p := p) hj (1 + r) (by omega); linarith),
      h _ (by have := recA_lt_of (k := k) (p := p) hj (1 + k + r) (by omega); linarith)⟩
  rw [← e]
  refine ⟨a, b, fun hk => ?_⟩
  obtain ⟨c1, c2⟩ := c hk
  refine ⟨fun r hr => ?_, fun r r' h1 h2 => ?_⟩
  · obtain ⟨s1, s2⟩ := hs r hr hk
    rw [← s1, ← s2]; exact c1 r hr
  · rw [← (hs r (by omega) hk).1, ← (hs r' h2 hk).1]; exact c2 r r' h1 h2
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
theorem RB_run {n k K : ℕ} {s : MState} (pre : RBPre n k K s) :
    Runs (RB k) s (RBPost n k K s) (K * 4 + 5 + 7 + (n * 14 + 10) + (K * (30 * k + 42) + 5)) := by
  classical
  have hstruct : RB k = .seq RB0 (.seq RB1 (.seq RB2 (RB3 k))) := rfl
  rw [hstruct]
  refine Runs.seq_le (RB0_run K s pre.p14) (fun v0 ⟨f0, h50⟩ => ?_)
    (c2 := 7 + (n * 14 + 10) + (K * (30 * k + 42) + 5)) (le_of_eq (by ring))
  refine Runs.seq_le (Runs.fin (st := RB1) (by simp [RB1, sq, Stmt2.NoLoop, Plain]) v0) (fun v1 hv1 => ?_)
    (c2 := (n * 14 + 10) + (K * (30 * k + 42) + 5)) (by simp [RB1, sq, Stmt2.steps]; omega)
  · obtain ⟨g1, g52, g53, g70, g71, g72, g73, g54, -⟩ := RB1_fin v0
    subst hv1
    set v1 := RB1.fin v0 with hv1
    have v0p : ∀ q, q ≠ 50 → q ≠ 51 → v0.core.ptrs q = s.core.ptrs q := fun q a b =>
      f0.ptrs q (by simp [a, b])
    have v1p : ∀ q, q ∉ ({50, 51, 52, 53, 70, 71, 72, 73, 54} : Set ℕ) → v1.core.ptrs q = s.core.ptrs q := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
      rw [g1.ptrs q (by simp [hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]), v0p q hq.1 hq.2.1]
    have n0 : v0.core.ptrs 0 = n := by rw [v0p 0 (by decide) (by decide)]; exact pre.p0
    have k14 : v0.core.ptrs 14 = K := by rw [v0p 14 (by decide) (by decide)]; exact pre.p14
    refine Runs.seq_le (RB2_run n v1 (by rw [v1p 0 (by simp)]; exact pre.p0)
      (by rw [v1p 10 (by simp)]; exact pre.p10) (by rw [g53, g52, n0]) (by rw [g72, g52, n0])
      (by rw [g73, g52, n0])) (fun v2 hv2 => ?_) (c2 := K * (30 * k + 42) + 5) le_rfl
    obtain ⟨m2, r2, o2, d2, p2, q75, q77, q76, hA, hB⟩ := hv2
    have v2p : ∀ q, q ∉ RBset → v2.core.ptrs q = s.core.ptrs q := by
      intro q hq
      have e1 : q ∉ ({55, 56, 57, 58, 59, 74, 75, 76, 77} : Set ℕ) := fun h => hq (by
        simp only [RBset, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; omega)
      have e2 : q ∉ ({50, 51, 52, 53, 70, 71, 72, 73, 54} : Set ℕ) := fun h => hq (by
        simp only [RBset, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; omega)
      rw [p2 q e1, v1p q e2]
    have NCv : v2.core.ptrs 52 = v1.core.ptrs 52 := p2 52 (by simp)
    have v2_12 : v2.core.ptrs 12 = s.core.ptrs 12 := v2p 12 (by simp [RBset])
    have hFL : v2.core.ptrs 50 = recA k (s.core.ptrs 12) K := by
      rw [p2 50 (by simp), g1.ptrs 50 (by simp), h50, pre.p18]; unfold recA; ring
    have hFL52 : v2.core.ptrs 52 = v2.core.ptrs 50 + K := by
      rw [NCv, g52, k14, p2 50 (by simp), g1.ptrs 50 (by simp)]
    have hn0 : v2.core.ptrs 0 = n := by rw [v2p 0 (by simp [RBset])]; exact pre.p0
    have agree : RecAgree k (s.core.ptrs 12) K s.intMem v2.intMem := by
      intro z hz
      rw [hB z (by rw [NCv] at hFL52; rw [← hFL] at hz; omega) (by rw [NCv] at hFL52; rw [← hFL] at hz; omega),
        g1.intMem, f0.intMem]
    have pre3 : RB3Pre n k K v2 := {
      p18 := by rw [v2p 18 (by simp [RBset])]; exact pre.p18
      p46 := by rw [v2p 46 (by simp [RBset])]; exact pre.p46
      p10 := by rw [v2p 10 (by simp [RBset])]; exact pre.p10
      p14 := by rw [v2p 14 (by simp [RBset])]; exact pre.p14
      p0 := hn0
      p77 := by rw [q77, v1p 14 (by simp), pre.p14]
      p50 := by rw [hFL, v2_12]
      p52 := hFL52
      p53 := by rw [p2 53 (by simp), g53, NCv, g52, n0]
      p54 := by rw [p2 54 (by simp), g54, NCv, g52, n0]
      nc0 := fun i i0 i1 => by
        obtain ⟨a, -, -, -⟩ := hA i.toNat (by omega)
        rw [← NCv, show (i.toNat : ℤ) = i from Int.toNat_of_nonneg i0] at a; exact a
      lb := fun i i0 i1 => by
        obtain ⟨-, a, -, -⟩ := hA i.toNat (by omega)
        rw [← NCv, show (i.toNat : ℤ) = i from Int.toNat_of_nonneg i0] at a
        rw [a, p2 54 (by simp), v1p 14 (by simp), pre.p14]
      wf := by rw [v2_12]; exact RecWF_congr agree pre.wf }
    refine (RB3_run pre3).mono (fun v hv => ?_) le_rfl
    obtain ⟨sT, ⟨⟨m3, r3, o3, d3, p3⟩, -, -, -, hF, hN, hL, hZ⟩, rfl⟩ := hv
    rw [v2_12] at hF hN hL
    have lst_eq : ∀ i, lstR k v2.intMem (s.core.ptrs 12) i K = lstR k s.intMem (s.core.ptrs 12) i K :=
      fun i => (lstR_congr agree i).symm
    have idx_eq : ∀ j < K, (idxR k v2.intMem (s.core.ptrs 12) j ↔ idxR k s.intMem (s.core.ptrs 12) j) :=
      fun j hj => (idxR_congr agree hj).symm
    have sTp : ∀ q, q ∉ RBS → sT.core.ptrs q = v2.core.ptrs q := p3
    have n2 : v2.core.ptrs 0 = n := hn0
    have hpost : RBPost n k K s sT := {
      mem := m3.trans (m2.trans (g1.mem.trans f0.mem))
      regs := r3.trans (r2.trans (g1.regs.trans f0.regs))
      output := o3.trans (o2.trans (g1.output.trans f0.output))
      durations := d3.trans (d2.trans (g1.durations.trans f0.durations))
      ptrs := fun q hq => by
        rw [sTp q (fun h => hq (by simp only [RBS, RBset, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; omega))]
        exact v2p q hq
      q50 := by rw [sTp 50 (by simp [RBS]), hFL]
      q52 := by rw [sTp 52 (by simp [RBS]), hFL52, hFL]
      q53 := by rw [sTp 53 (by simp [RBS]), sTp 52 (by simp [RBS]), pre3.p53]
      q70 := by
        rw [sTp 70 (by simp [RBS]), sTp 52 (by simp [RBS]), p2 70 (by simp), g70, NCv, g52, n0]; try ring
      q71 := by
        rw [sTp 71 (by simp [RBS]), sTp 52 (by simp [RBS]), p2 71 (by simp), g71, NCv, g52, n0]; try ring
      q72 := by
        rw [sTp 72 (by simp [RBS]), sTp 52 (by simp [RBS]), p2 72 (by simp), g72, NCv, g52, n0]
      q73 := by
        rw [sTp 73 (by simp [RBS]), sTp 52 (by simp [RBS]), p2 73 (by simp), g73, NCv, g52, n0]
      q54 := by rw [sTp 54 (by simp [RBS]), sTp 52 (by simp [RBS]), pre3.p54]
      q75 := by
        rw [sTp 75 (by simp [RBS]), sTp 54 (by simp [RBS]), q75, p2 54 (by simp), v1p 14 (by simp), pre.p14]
      q77 := by rw [sTp 77 (by simp [RBS]), q77, v1p 14 (by simp), pre.p14]
      q76 := by
        rw [sTp 76 (by simp [RBS]), sTp 54 (by simp [RBS]), q76, p2 54 (by simp), v1p 14 (by simp), pre.p14]
      flag := fun j hj => by
        rw [sTp 50 (by simp [RBS]), hF j hj]
        by_cases h : idxR k s.intMem (s.core.ptrs 12) j
        · rw [if_pos ((idx_eq j hj).2 h), if_pos h]
        · rw [if_neg (fun h' => h ((idx_eq j hj).1 h')), if_neg h]
      cnt := fun i i0 i1 => by
        rw [sTp 52 (by simp [RBS]), hN i i0 i1, lst_eq]
      lst := fun i i0 i1 u hu => by
        rw [sTp 54 (by simp [RBS])]
        rw [← lst_eq] at hu ⊢
        exact hL i i0 i1 u hu
      lb := fun i i0 i1 => by
        rw [sTp 53 (by simp [RBS]), sTp 54 (by simp [RBS]), pre3.p53, hZ _ (Or.inr ⟨by omega, by
          rw [pre3.p54]; omega⟩)]
        exact pre3.lb i i0 i1
      qa := fun i i0 i1 => by
        obtain ⟨-, -, a3, a4⟩ := hA i.toNat (by omega)
        rw [show (i.toNat : ℤ) = i from Int.toNat_of_nonneg i0] at a3 a4
        rw [sTp 72 (by simp [RBS]), sTp 73 (by simp [RBS]), hZ _ (Or.inr ⟨by
            rw [p2 72 (by simp), g72, NCv, g52]; omega, by rw [pre3.p54, p2 72 (by simp), g72, NCv, g52]; omega⟩),
          hZ _ (Or.inr ⟨by rw [p2 73 (by simp), g73, NCv, g52]; omega, by
            rw [pre3.p54, p2 73 (by simp), g73, NCv, g52]; omega⟩)]
        rw [p2 72 (by simp), g72, NCv] at *
        rw [p2 73 (by simp), g73] at *
        exact ⟨by rw [← a3]; congr 1; omega, by rw [← a4]; congr 1; omega⟩
      low := fun z hz => by
        rw [sTp 50 (by simp [RBS])] at hz
        rw [hZ z (Or.inl hz)]
        exact (agree z (by rw [← hFL]; exact hz)).symm
      mid := fun z hz1 hz2 => by
        rw [sTp 53 (by simp [RBS]), pre3.p53] at hz1
        rw [sTp 72 (by simp [RBS]), p2 72 (by simp), g72, n0] at hz2
        have e52 : v2.core.ptrs 52 = v0.core.ptrs 50 + v0.core.ptrs 14 := by rw [NCv, g52]
        have e54 := pre3.p54
        rw [hZ z (Or.inr ⟨by omega, by omega⟩), hB z (by rw [NCv] at e52; omega) (by rw [NCv] at e52; omega),
          g1.intMem, f0.intMem] }
    exact ⟨hpost.mem, hpost.regs, hpost.output, hpost.durations, hpost.ptrs, hpost.q50, hpost.q52, hpost.q53,
      hpost.q70, hpost.q71, hpost.q72, hpost.q73, hpost.q54, hpost.q75, hpost.q77, hpost.q76, hpost.flag,
      hpost.cnt, hpost.lst, hpost.lb, hpost.qa, hpost.low, hpost.mid⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g71 {k : ℕ} {P : Program} (hP : Agrees P k) : P[71]? = (prog k)[71]? := hP 71 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g72 {k : ℕ} {P : Program} (hP : Agrees P k) : P[72]? = (prog k)[72]? := hP 72 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g73 {k : ℕ} {P : Program} (hP : Agrees P k) : P[73]? = (prog k)[73]? := hP 73 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma PreOut.tick {k n M T : ℕ} {t : ℝ} {x u : MState} (h : PreOut k n M T t x u) : PreOut k n M T t x (tick u) :=
  { out := h.out, dur := h.dur, mem := h.mem, p0 := h.p0, p1 := h.p1, p2 := h.p2, p3 := h.p3, p4 := h.p4,
    p10 := h.p10, p11 := h.p11, p18 := h.p18, p43 := h.p43, p45 := h.p45, p46 := h.p46, p47 := h.p47,
    p250 := h.p250, r0 := h.r0, r4 := h.r4, r5 := h.r5, r6 := h.r6, int := h.int }
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
theorem _root_.solution :
    ∀ {n k K : ℕ} {s : MState} (pre : RBPre n k K s),
    Runs (RB k) s (RBPost n k K s) (K * 4 + 5 + 7 + (n * 14 + 10) + (K * (30 * k + 42) + 5)) :=
  @LindbladStructLearn.Mach.B.RB_run
end LindbladStructLearn.Mach.B
