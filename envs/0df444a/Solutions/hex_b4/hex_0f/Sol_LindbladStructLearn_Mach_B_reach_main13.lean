-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.reach_main13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:51:48.468352+00:00
-- url     : https://prove2.me/submissions/527eb214-59ad-4c6c-a713-2349ce9cc104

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
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Theorems.hex_2f.hex_91.Thm_LindbladStructLearn_Mach_B_phase1P
import Theorems.hex_74.hex_4a.Thm_LindbladStructLearn_Mach_B_round_step13
import Theorems.hex_f5.hex_fd.Thm_LindbladStructLearn_Mach_B_INIT13_run_le
import Theorems.hex_5f.hex_3a.Thm_LindbladStructLearn_Mach_B_start_main
import Theorems.hex_12.hex_12.Thm_LindbladStructLearn_Mach_B_post_round

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_succ (N : ℕ) (s s' : MState) :
    Reach P n evo (N + 1) s s' ↔ ∃ b ∈ branches P n evo s, b.1 ≠ 0 ∧ Reach P n evo N b.2 s' :=
  Iff.rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (x : MState) :
    Reach P n evo (N + 1) s x ↔ Reach P n evo N s' x := by
  rw [reach_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halted {s : MState} (h : Halted s) : branches P n evo s = [(1, s)] := by
  unfold branches Halted at *
  simp [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_halted {s : MState} (h : Halted s) (N : ℕ) (x : MState) :
    Reach P n evo N s x ↔ x = s := by
  induction N with
  | zero => exact Iff.rfl
  | succ N ih => rw [reach_det (branches_halted h), ih]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_det_run (f : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (f^[i] s) = [(1, f^[i+1] s)]) (N : ℕ) (x : MState) :
    Reach P n evo (N + m) s x ↔ Reach P n evo N (f^[m] s) x := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact reach_det (h m (by omega)) N x
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_det (P : Program) (s : MState) (ins : Instr) (hpc : P[s.core.pc]? = some ins)
    (hdet : IsDet ins) (hout : s.output = none) :
    branches P n evo s = [(1, dstep P s)] := by
  unfold branches dstep
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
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
lemma DetRun.reach {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (x : MState) :
    Reach P n evo (N + m) s x ↔ Reach P n evo N s' x := by
  rw [← h.2]
  apply reach_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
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
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halt {s : MState} {a : ℕ} (h : P[s.core.pc]? = some (.halt a)) (hout : s.output = none) :
    branches P n evo s = [(1, haltSt s a)] := by
  unfold branches; simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]; rw [h]
  simp only [haltSt]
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
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S0_len (k : ℕ) : (S0 k).len = 71 := by
  simp [S0, seqs, tableEntries, Stmt.len, iload, pset, padd, istore, rconst, preal, rdiv]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S2_len (k : ℕ) : (S2 k).len = 95 := by
  simp [S2, body2, copyBody, validBody, within, beyond, inval, odoBody, seqs, Stmt.len, iload, pset,
    padd, istore, pinc, pdec, pcopy, skip]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S3_len (k : ℕ) : (S3 k).len = 106 := by
  simp [S3, body3, core3, sampBody, siteBody, caseE, seqs, Stmt.len, iload, pset, padd, psub, istore, pinc,
    rconst, rmul, radd, rsub, rstore, skip]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma r_jt {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) (N : ℕ) (z : MState) :
    Reach P n evo (N + 1) (setpc t a) z ↔ Reach P n evo N (setpc (tick t) tg) z := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) _ hf trivial hout
  rw [reach_det h, pjle_t' hf hc]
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
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma rad_pos (k n : ℕ) (hn : 1 ≤ n) (i : ℕ) : 0 < rad k n i := by
  unfold rad; split_ifs <;> omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_high (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ) (i : ℕ), q < i → (incAt k n q D).1 i = D i
  | 0, D, i, hi => by
      simp only [incAt]
      split_ifs <;> simp [Function.update_of_ne (show i ≠ 0 by omega)]
  | q + 1, D, i, hi => by
      simp only [incAt]
      split_ifs
      · simp [Function.update_of_ne (show i ≠ q + 1 by omega)]
      · rw [incAt_high k n q _ i (by omega)]
        simp [Function.update_of_ne (show i ≠ q + 1 by omega)]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_inRange (k n : ℕ) (hn : 1 ≤ n) : ∀ (q : ℕ) (D : ℕ → ℕ),
    (∀ i ≤ q, D i < rad k n i) → ∀ i ≤ q, (incAt k n q D).1 i < rad k n i
  | 0, D, hD, i, hi => by
      obtain rfl : i = 0 := by omega
      simp only [incAt]
      split_ifs with h1
      · simpa using h1
      · simpa using rad_pos k n hn 0
  | q + 1, D, hD, i, hi => by
      simp only [incAt]
      split_ifs with h1
      · by_cases hiq : i = q + 1
        · subst hiq; simpa using h1
        · show Function.update D (q + 1) (D (q + 1) + 1) i < rad k n i
          rw [Function.update_of_ne hiq]; exact hD i hi
      · have hD' : ∀ j ≤ q, Function.update D (q + 1) 0 j < rad k n j := by
          intro j hj
          rw [Function.update_of_ne (show j ≠ q + 1 by omega)]; exact hD j (by omega)
        rcases Nat.lt_or_ge i (q + 1) with hi' | hi'
        · exact incAt_inRange k n hn q _ hD' i (by omega)
        · obtain rfl : i = q + 1 := by omega
          rw [incAt_high k n q _ (q + 1) (by omega)]
          simpa using rad_pos k n hn (q + 1)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma Dseq_succ (k n j : ℕ) : Dseq k n (j + 1) = succD k n (Dseq k n j) :=
  Function.iterate_succ_apply' _ _ _
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_inRange (k n : ℕ) (hn : 1 ≤ n) (j : ℕ) : InRange k n (Dseq k n j) := by
  unfold InRange
  induction j with
  | zero => intro i _; simpa [Dseq] using rad_pos k n hn i
  | succ j ih =>
      rw [Dseq_succ, succD]
      exact incAt_inRange k n hn _ _ ih
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_pos (k n : ℕ) (hn : 1 ≤ n) : 0 < Kc k n :=
  Finset.prod_pos (fun i _ => rad_pos k n hn i)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma s_le (hD : InRange k n D) : D 0 ≤ k := by
  have := hD 0 (by omega); simp [rad] at this; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_strict (hv : validD k D) (hs : D 0 ≤ k) {r r' : ℕ} (h : r < r') (h' : r' < D 0) :
    D (1 + r) < D (1 + r') := by
  induction r' with
  | zero => omega
  | succ m ih =>
    have step : D (1 + m) < D (1 + (m + 1)) := ((hv m (by omega)).2 (by omega)).2 (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
    · exact lt_trans (ih h1 (by omega)) step
    · subst h1; exact step
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_inj (hv : validD k D) (hs : D 0 ≤ k) {r r' : ℕ} (h : r < D 0) (h' : r' < D 0)
    (he : D (1 + r) = D (1 + r')) : r = r' := by
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · have := site_strict hv hs h1 h'; omega
  · exact h1
  · have := site_strict hv hs h1 h; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma pairOf_site (hD : InRange k n D) (hv : validD k D) (r : ℕ) (hr : r < D 0) (i : Fin n)
    (hi : (i : ℕ) = D (1 + r)) :
    (pairOf n k D).1 i = L1 k D r ∧ (pairOf n k D).2 i = L2 k D r := by
  have hs := s_le hD
  have key : ∀ h : ∃ r', r' < D 0 ∧ D (1 + r') = (i : ℕ), Nat.find h = r := fun h =>
    site_inj hv hs (Nat.find_spec h).1 hr ((Nat.find_spec h).2.trans hi)
  unfold pairOf
  dsimp only
  constructor
  · split_ifs with h
    · apply Fin.ext; simp only [L1]; rw [key h]
    · exact absurd ⟨r, hr, hi.symm⟩ h
  · split_ifs with h
    · apply Fin.ext; simp only [L2]; rw [key h]
    · exact absurd ⟨r, hr, hi.symm⟩ h
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma pairOf_off (i : Fin n) (hi : ∀ r < D 0, D (1 + r) ≠ i) :
    (pairOf n k D).1 i = 0 ∧ (pairOf n k D).2 i = 0 := by
  unfold pairOf
  dsimp only
  have : ¬ ∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ) := fun ⟨r, hr, he⟩ => hi r hr he
  simp only [dif_neg this, and_self]
end LindbladStructLearn.Rec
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
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma recCell_valid (k n j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h
  · subst h; rfl
  · rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_add (b : ℕ) : ∀ (a : ℕ) (s x : MState),
    Reach P n evo (a + b) s x ↔ ∃ y, Reach P n evo a s y ∧ Reach P n evo b y x := by
  intro a
  induction a with
  | zero => intro s x; simp only [zero_add, Reach]; exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨y, hy, h⟩ => hy ▸ h⟩
  | succ a ih =>
    intro s x
    rw [show a + 1 + b = (a + b) + 1 by ring, reach_succ]
    constructor
    · rintro ⟨br, hbr, h0, hr⟩
      obtain ⟨y, h1, h2⟩ := (ih br.2 x).mp hr
      exact ⟨y, by rw [reach_succ]; exact ⟨br, hbr, h0, h1⟩, h2⟩
    · rintro ⟨y, h1, h2⟩
      rw [reach_succ] at h1
      obtain ⟨br, hbr, h0, hr⟩ := h1
      exact ⟨br, hbr, h0, (ih br.2 x).mpr ⟨y, hr, h2⟩⟩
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
lemma Runs.seq {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) : Runs (.seq a b) s R (c1 + c2) := by
  obtain ⟨s1, m1, he1, hm1, hq1⟩ := ha
  obtain ⟨s2, m2, he2, hm2, hq2⟩ := hb s1 hq1
  exact ⟨s2, m1 + m2, Exec2.seq he1 he2, by omega, hq2⟩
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
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma pXs_ne_zero (S : Finset (Fin n)) (hS : S.Nonempty) : pXs S ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  intro h
  have := congrFun h i
  simp [pXs, hi] at this
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma support_pXs (S : Finset (Fin n)) : support (pXs S) = S := by
  ext i; simp [support, pXs]
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma pairSupport_pXs (S : Finset (Fin n)) : pairSupport (pXs S, pXs S) = S := by
  simp [pairSupport, support_pXs]
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma single_mem (k : ℕ) (hk : 1 ≤ k) (s : Fin n) :
    (pXs ({s} : Finset (Fin n)), pXs ({s} : Finset (Fin n))).1 ≠ 0 ∧
      (pairSupport (pXs ({s} : Finset (Fin n)), pXs {s})).card ≤ k := by
  refine ⟨pXs_ne_zero _ ⟨s, by simp⟩, ?_⟩
  rw [pairSupport_pXs]; simpa using hk
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_succ (N : ℕ) (s : MState) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = ((branches P n evo s).map fun b => b.1 * wexp P n evo N b.2 f).sum := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = wexp P n evo N s' f := by
  rw [wexp_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det_run (g : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (g^[i] s) = [(1, g^[i+1] s)]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N (g^[m] s) f := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact wexp_det (h m (by omega)) N f
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.wexp {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N s' f := by
  rw [← h.2]
  apply wexp_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
variable {n k : ℕ}
lemma roundPlaced_of (P : Program) (k : ℕ) (hpl : Placed P aR (roundCode k)) (hh : P[aH]? = some (.halt 12)) :
    RoundPlaced P k := by
  unfold roundCode at hpl
  have h1 := hpl.left.left.left
  have h2 := hpl.left.left.right
  have h3 := hpl.left.right
  have h4 := hpl.right
  rw [Stmt2.comp_length] at h2
  rw [List.length_append, Stmt2.comp_length] at h3
  rw [List.length_append, List.length_append, Stmt2.comp_length, Stmt2.comp_length] at h4
  have hcl : (coinCode (aCoin k)).length = 6 := rfl
  rw [hcl] at h3 h4
  have e2 : aR + (RPre k).len = aCoin k := rfl
  have e3 : aR + ((RPre k).len + 6) = aPost k := by unfold aPost aCoin; ring
  rw [e2] at h2; rw [e3] at h3
  refine ⟨h1, h2, h3, ?_, hh⟩
  have := h4 0 Nat.zero_lt_one
  rw [add_zero] at this
  rw [show aJ k = aR + ((RPre k).len + 6 + RPostX.len) by unfold aJ aPost aCoin; ring, this]; rfl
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
open Classical in
lemma reach_wexp_pos {P : Program} {evo : ℝ → Super (Qubits n) (Qubits n)} :
    ∀ (N : ℕ) (s x : MState), Reach P n evo N s x → wexp P n evo N s (fun y => if y = x then 1 else 0) ≠ 0 := by
  intro N
  induction N with
  | zero => intro s x hr; simp only [Reach] at hr; subst hr; simp [wexp]
  | succ N ih =>
    intro s x hr
    obtain ⟨b, hb, hb0, hrb⟩ := hr
    simp only [wexp]
    intro hsum
    have hle : b.1 * wexp P n evo N b.2 (fun y => if y = x then 1 else 0) ≤
        ((branches P n evo s).map fun b => b.1 * wexp P n evo N b.2 (fun y => if y = x then 1 else 0)).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨b, hb, rfl⟩)
    rw [hsum, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with h1 | h1
    · exact hb0 h1
    · exact ih _ _ hrb h1
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog_length (k : ℕ) : (A1.prog k).length = 298 := by
  simp [A1.prog, Stmt.comp_length, A1.S0_len, A1.S2_len, A1.S3_len, A1.S1, A1.a1, A1.a2, A1.a3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma len_A (k : ℕ) (ins : Instr) : (((A1.prog k).take 297).set 0 ins).length = 297 := by
  rw [List.length_set, List.length_take, prog_length]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundCode_length (k : ℕ) : (roundCode k).length = (RPre k).len + 6 + RPostX.len + 1 := by
  simp [roundCode, Stmt2.comp_length, coinCode]; omega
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_eq (k : ℕ) : prog55 k = (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k)))) ++
    (COPY.comp 297 ++ [.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) := by
  simp [prog55]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_agrees (k : ℕ) : A1.Agrees (prog55 k) k := by
  intro i h1 h2
  rw [prog55_eq, List.getElem?_append_left (by rw [len_A]; exact h2), List.getElem?_set_ne (by omega),
    List.getElem?_take_of_lt h2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_COPY (k : ℕ) : Placed (prog55 k) 297 (COPY.comp 297) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k)))) _ ([.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)])
    (by simp [prog55]) 297 (by rw [len_A])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_halt (k : ℕ) : (prog55 k)[aH]? = some (.halt 12) := by
  have := placed_mid (P := prog55 k) (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297)
    [.halt 12] (roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) (by simp [prog55]) aH
    (by simp only [List.length_append, len_A, Stmt2.comp_length, aH])
  have h0 := this 0 (by simp)
  simpa using h0
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_round (k : ℕ) : Placed (prog55 k) aR (roundCode k) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++ [.halt 12])
    (roundCode k) ((PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) (by simp [prog55]) aR
    (by simp only [List.length_append, len_A, Stmt2.comp_length, aR, aH, List.length_singleton])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundPlaced55 (k : ℕ) : RoundPlaced (prog55 k) k := roundPlaced_of _ k (placed_round k) (prog55_halt k)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_PRE (k : ℕ) : Placed (prog55 k) (aPRE k) ((PRE k).comp (aPRE k)) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++ [.halt 12] ++
    roundCode k) ((PRE k).comp (aPRE k)) [.core (.pjle 0 0 71)] (by simp [prog55]) (aPRE k)
    (by simp only [List.length_append, len_A, Stmt2.comp_length, roundCode_length, aPRE, aJ, aPost, aCoin, aR, aH,
      List.length_singleton]; omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_jmp71 (k : ℕ) : (prog55 k)[aPRE k + (PRE k).len]? = some (.core (.pjle 0 0 71)) := by
  have := placed_mid (P := prog55 k) (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++
    [.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k)) [.core (.pjle 0 0 71)] [] (by simp [prog55])
    (aPRE k + (PRE k).len)
    (by simp only [List.length_append, len_A, Stmt2.comp_length, roundCode_length, aPRE, aJ, aPost, aCoin, aR, aH,
      List.length_singleton]; omega)
  have h0 := this 0 (by simp)
  simpa using h0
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_spec (X : ℝ) : X ≤ 2 ^ jN X := Nat.find_spec (j_exists X)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_pos (X : ℝ) (hX : 1 < X) : 1 ≤ jN X := by
  by_contra h; push_neg at h
  have h0 : jN X = 0 := by omega
  have := jN_spec X; rw [h0] at this; norm_num at this; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
/-- a default index (a single-site `X` pair) exists -/
lemma idx_nonempty (k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : Nonempty (Idx n k) :=
  ⟨⟨(Dis53.pXs ({⟨0, hn⟩} : Finset (Fin n)), Dis53.pXs {⟨0, hn⟩}), Dis53.single_mem k hk ⟨0, hn⟩⟩⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma prm_teta (k n T : ℕ) (t η δ : ℝ) : (prmOf k n T t η δ).teta = t * η := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma gam_spec (P : RParams) (h : 0 < P.teta) : 3 * (3 / 4 : ℝ) ^ (P.Gam h) ≤ P.teta / 8 :=
  Nat.find_spec (gam_exists 3 (P.teta / 8) (by positivity))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma X_gt (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : 1 < (prmOf k n T t η δ).X := by
  unfold RParams.X prmOf
  simp only
  have hK : (1 : ℝ) ≤ (Kc k n : ℝ) := by exact_mod_cast Kc_pos k n hn
  have hT : (1 : ℝ) ≤ ((max (T : ℤ) 1 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [lt_div_iff₀ hδ]; nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma m_pos (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < (prmOf k n T t η δ).m := by
  unfold RParams.m RParams.J
  have := jN_pos _ (X_gt k n T hn t η δ hδ hδ1)
  have : (1 : ℝ) ≤ (jN (prmOf k n T t η δ).X : ℝ) := by exact_mod_cast this
  rw [prm_teta]; positivity
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma budget (k n T : ℕ) (t η δ : ℝ) (htη : 0 < t * η) :
    2 * (3 * (t * η) / 8) + 4 * (3 / 4 : ℝ) ^ ((prmOf k n T t η δ).Gam (by rw [prm_teta]; exact htη) + 1) +
      t * η / 8 ≤ (prmOf k n T t η δ).t * η := by
  have hg : 3 * (3 / 4 : ℝ) ^ ((prmOf k n T t η δ).Gam (by rw [prm_teta]; exact htη)) ≤ t * η / 8 :=
    gam_spec (prmOf k n T t η δ) (by rw [prm_teta]; exact htη)
  rw [pow_succ]
  show _ ≤ t * η
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
variable {n k : ℕ}
lemma CInv.of_SInv {Prm : RParams} {s : MState} (h : SInv n k Prm s) : CInv n k Prm s :=
  ⟨h.p0, h.p10, h.p11, h.p14, h.p18, h.p43, h.p45, h.p46, h.p47, h.tab, h.recs, h.cnt, h.p12, h.m1, h.m2, h.m3,
    h.i1, h.hT, h.K_eq⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma getElem?_set_ne' {α : Type} (l : List α) (z i : ℕ) (a : α) (h : i ≠ z) : (l.set z a)[i]? = l[i]? := by
  rw [List.getElem?_set]; simp [Ne.symm h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma coreProgram_set (Q : Program) (z : ℕ) (a : Instr) (i : ℕ) (h : i ≠ z) :
    (coreProgram (Q.set z a))[i]? = (coreProgram Q)[i]? := by
  unfold coreProgram
  rw [List.getElem?_map, List.getElem?_map, getElem?_set_ne' _ _ _ _ h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma ramStep_eq (R R' : RAMProgram) (c : RAMConfig) (h : R[c.pc]? = R'[c.pc]?) : RAMStep R c = RAMStep R' c := by
  unfold RAMStep; rw [h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_set_ne (Q : Program) (z : ℕ) (a : Instr) (s : MState) (h : s.core.pc ≠ z) :
    branches (Q.set z a) n evo s = branches Q n evo s := by
  have h1 := getElem?_set_ne' Q z s.core.pc a h
  have h2 := ramStep_eq (coreProgram (Q.set z a)) (coreProgram Q) s.core (coreProgram_set Q z a _ h)
  unfold branches
  simp only [h1, h2]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- a halted successor of an unhalted state comes from a halt instruction at its pc -/
lemma branches_halted_succ (P : Program) (s : MState) (hout : s.output = none) :
    ∀ b ∈ branches P n evo s, Halted b.2 → b.2.core.pc = s.core.pc + 1 := by
  intro b hb hH
  unfold branches at hb
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false] at hb
  unfold Halted at hH
  revert hb
  rcases hP : P[s.core.pc]? with _ | ins
  · simp; intro hb; rw [hb] at hH; simp [hout] at hH
  · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hP]
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rcases hb with hb | hb <;> (rw [hb] at hH; simp [hout] at hH)
    · split_ifs
      · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
      · intro hb; simp only [List.mem_map] at hb
        obtain ⟨w, _, rfl⟩ := hb
        simp [hout] at hH
    · intro hb; simp at hb; rw [hb]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma setpc_self (s : MState) : setpc s s.core.pc = s := by
  cases s; rename_i c i o d w; cases c; rfl
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma resume_halt (s : MState) (a tg : ℕ) (hout : s.output = none) :
    resume tg (haltSt s a) = setpc (tick s) tg := by
  cases s; rename_i c i o d w; cases c; simp_all [resume, haltSt, setpc, tick]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
theorem sim_reach (Q : Program) (z a tg : ℕ) (hz : Q[z]? = some (.core (.pjle 0 0 tg))) :
    ∀ N (s s' : MState), s.output = none → Reach Q n evo N s s' →
      (Reach (Q.set z (.halt a)) n evo N s s' ∧ (Halted s' → s'.core.pc ≠ z + 1)) ∨
      ∃ i < N, ∃ u, Reach (Q.set z (.halt a)) n evo i s u ∧ u.output = none ∧ u.core.pc = z ∧
        Reach Q n evo (N - (i + 1)) (setpc (tick u) tg) s' := by
  intro N
  induction N with
  | zero =>
    intro s s' hs hr
    have : s' = s := hr
    subst this
    left; refine ⟨rfl, fun h => ?_⟩
    unfold Halted at h; rw [hs] at h; cases h
  | succ N ih =>
    intro s s' hs hr
    by_cases hpc : s.core.pc = z
    · right
      refine ⟨0, by omega, s, rfl, hs, hpc, ?_⟩
      rw [← setpc_self s, hpc] at hr
      rw [r_jt hz le_rfl hs] at hr
      rw [show N + 1 - (0 + 1) = N by omega]
      convert hr using 2
    · rw [reach_succ] at hr
      obtain ⟨b, hb, hb0, hr⟩ := hr
      have hbP : b ∈ branches (Q.set z (.halt a)) n evo s := by rw [branches_set_ne Q z _ s hpc]; exact hb
      by_cases hb2 : b.2.output = none
      · rcases ih b.2 s' hb2 hr with ⟨h1, h2⟩ | ⟨i, hi, u, h1, h2, h3, h4⟩
        · left; exact ⟨⟨b, hbP, hb0, h1⟩, h2⟩
        · right
          refine ⟨i + 1, by omega, u, ⟨b, hbP, hb0, h1⟩, h2, h3, ?_⟩
          rw [show N + 1 - (i + 1 + 1) = N - (i + 1) by omega]; exact h4
      · have hH : Halted b.2 := by unfold Halted; cases h : b.2.output <;> simp_all
        have hpc2 := branches_halted_succ Q s hs b hb hH
        rw [reach_halted hH] at hr
        subst hr
        left
        refine ⟨⟨b, hbP, hb0, (reach_halted hH N _).2 rfl⟩, fun _ => by omega⟩
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_eq (k : ℕ) : prog13 k = M13 k ++ tail13 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma len55 (k : ℕ) : (prog55 k).length = aPRE k + (PRE k).len + 1 := by
  simp only [prog55, List.length_append, len_A, Stmt2.comp_length, roundCode_length, List.length_singleton,
    aPRE, aJ, aPost, aCoin, aR, aH]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma M13_len (k : ℕ) : (M13 k).length = aT13 k := by simp [M13, aT13]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_lt_aJ (k : ℕ) : aH < aJ k := by unfold aJ aPost aCoin aR; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aJ_lt_aT (k : ℕ) : aJ k < aT13 k := by rw [aT13, len55]; unfold aPRE; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_gt (k : ℕ) : 297 < aH := by
  unfold aH; have : 0 < COPY.len := by simp [COPY, sq, Stmt2.len]
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma get13 (k i : ℕ) (hi : i < aT13 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (prog13 k)[i]? = (prog55 k)[i]? := by
  rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; exact hi)]
  unfold M13
  rw [List.getElem?_set_ne (Ne.symm hJ), List.getElem?_set_ne (Ne.symm hH), List.getElem?_set_ne (Ne.symm h0)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma getA1 (k i : ℕ) (hi : i < aT13 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (paux1 k)[i]? = (prog55 k)[i]? := by
  unfold paux1; rw [List.getElem?_set_ne (Ne.symm hH), get13 k i hi h0 hH hJ]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma getA2 (k i : ℕ) (hi : i < aT13 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (paux2 k)[i]? = (prog55 k)[i]? := by
  unfold paux2; rw [List.getElem?_set_ne (Ne.symm hJ), get13 k i hi h0 hH hJ]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma placed_transfer {P P' : Program} {base : ℕ} {code : List Instr} (h : Placed P' base code)
    (he : ∀ i < code.length, P[base + i]? = P'[base + i]?) : Placed P base code := by
  intro i hi; rw [he i hi]; exact h i hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_len (k : ℕ) : aT13 k ≤ (prog13 k).length := by
  rw [prog13_eq, List.length_append, M13_len]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_get_mod (k : ℕ) :
    (prog13 k)[0]? = some (.core (.pjle 0 0 (aT13 k))) ∧
    (prog13 k)[aH]? = some (.core (.pjle 0 0 (aI13 k))) ∧
    (prog13 k)[aJ k]? = some (.core (.pjle 0 0 (aU13 k))) := by
  have hl : (prog55 k).length = aT13 k := rfl
  have h1 : 0 < aT13 k := by have := aJ_lt_aT k; omega
  have h2 := aJ_lt_aT k
  have h3 := aH_lt_aJ k
  refine ⟨?_, ?_, ?_⟩
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; exact h1)]
    unfold M13
    rw [List.getElem?_set_ne (by have := aH_gt k; omega), List.getElem?_set_ne (by have := aH_gt k; omega),
      List.getElem?_set_self (by rw [hl]; exact h1)]
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; omega)]
    unfold M13
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hl]; omega)]
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; omega)]
    unfold M13
    rw [List.getElem?_set_self (by simp [hl]; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux1_halt (k : ℕ) : (paux1 k)[aH]? = some (.halt 12) := by
  unfold paux1; rw [List.getElem?_set_self (by have := prog13_len k; have := aH_lt_aJ k; have := aJ_lt_aT k; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux2_halt (k : ℕ) : (paux2 k)[aJ k]? = some (.halt 12) := by
  unfold paux2; rw [List.getElem?_set_self (by have := prog13_len k; have := aJ_lt_aT k; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux1_agrees (k : ℕ) : A1.Agrees (paux1 k) k := by
  intro i h1 h2
  rw [getA1 k i (by have := aJ_lt_aT k; have := aH_lt_aJ k; have := aH_gt k; omega) (by omega)
    (by have := aH_gt k; omega) (by have := aH_lt_aJ k; have := aH_gt k; omega)]
  exact prog55_agrees k i h1 h2
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux1_PRE (k : ℕ) : Placed (paux1 k) (aPRE k) ((PRE k).comp (aPRE k)) := by
  refine placed_transfer (placed_PRE k) fun i hi => ?_
  rw [Stmt2.comp_length] at hi
  have := aJ_lt_aT k; have := aH_lt_aJ k; have := len55 k
  rw [getA1 k _ (by rw [aT13]; omega) (by unfold aPRE at *; omega) (by unfold aPRE at *; omega)
    (by unfold aPRE at *; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux1_jmp71 (k : ℕ) : (paux1 k)[aPRE k + (PRE k).len]? = some (.core (.pjle 0 0 71)) := by
  have := aJ_lt_aT k; have := aH_lt_aJ k; have := len55 k
  rw [getA1 k _ (by rw [aT13]; omega) (by unfold aPRE at *; omega) (by unfold aPRE at *; omega)
    (by unfold aPRE at *; omega)]
  exact prog55_jmp71 k
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux1_COPY (k : ℕ) : Placed (paux1 k) 297 (COPY.comp 297) := by
  refine placed_transfer (placed_COPY k) fun i hi => ?_
  rw [Stmt2.comp_length] at hi
  have := aJ_lt_aT k; have := aH_lt_aJ k
  have e : aH = 297 + COPY.len := rfl
  rw [getA1 k _ (by omega) (by omega) (by omega) (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux2_round (k : ℕ) : RoundPlaced13 (paux2 k) k := by
  have RP := roundPlaced55 k
  have h1 := aJ_lt_aT k; have h2 := aH_lt_aJ k
  have hR : aR + (RPre k).len = aCoin k := rfl
  have hC : aCoin k + 6 = aPost k := rfl
  have hP : aPost k + RPostX.len = aJ k := rfl
  refine ⟨placed_transfer RP.pre fun i hi => ?_, placed_transfer RP.coin fun i hi => ?_,
    placed_transfer RP.post fun i hi => ?_, paux2_halt k⟩
  · rw [Stmt2.comp_length] at hi
    rw [getA2 k _ (by omega) (by unfold aR; omega) (by unfold aR; omega) (by omega)]
  · have hl : (coinCode (aCoin k)).length = 6 := rfl
    rw [hl] at hi
    rw [getA2 k _ (by omega) (by unfold aCoin aR at *; omega) (by unfold aCoin aR at *; omega) (by omega)]
  · rw [Stmt2.comp_length] at hi
    rw [getA2 k _ (by omega) (by unfold aPost aCoin aR at *; omega) (by unfold aPost aCoin aR at *; omega)
      (by omega)]

/-! placements of the appended code -/
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail13_eq (k : ℕ) : tail13 k = s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ s9 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail_placed (k : ℕ) (pre code post : List Instr) (h : tail13 k = pre ++ code ++ post) :
    Placed (prog13 k) (aT13 k + pre.length) code :=
  placed_mid (M13 k ++ pre) code post (by rw [prog13_eq, h]; simp) _ (by simp [M13_len])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail_get (k : ℕ) (pre post : List Instr) (c : Instr) (h : tail13 k = pre ++ [c] ++ post) :
    (prog13 k)[aT13 k + pre.length]? = some c := by
  have := tail_placed k pre [c] post h 0 (by simp)
  simpa using this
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l6 (k : ℕ) : (s6 k).length = INIT13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l8 (k : ℕ) : (s8 k).length = UPD13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_INIT (k : ℕ) : Placed (prog13 k) (aI13 k) (INIT13.comp (aI13 k)) := by
  have := tail_placed k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5) (s6 k) (s7 ++ s8 k ++ s9 k)
    (by simp only [tail13_eq, List.append_assoc])
  simp only [List.length_append, l1, l3] at this
  have e : aT13 k + (PRE13a.len + (s2 k).length + (PRE13b k).len + (s4 k).length + s5.length) = aI13 k := by
    simp [s2, s4, s5, aI13, aZ13]; omega
  rw [e] at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_INITj (k : ℕ) : (prog13 k)[aI13 k + INIT13.len]? = some (.core (.pjle 0 0 aR)) := by
  have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k) (s8 k ++ s9 k)
    (.core (.pjle 0 0 aR)) (by simp only [tail13_eq, s7, List.append_assoc])
  simp only [List.length_append, l1, l3, l6] at this
  have e : aT13 k + (PRE13a.len + (s2 k).length + (PRE13b k).len + (s4 k).length + s5.length + INIT13.len) =
      aI13 k + INIT13.len := by
    simp [s2, s4, s5, aI13, aZ13]; omega
  rw [e] at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_UPDj (k : ℕ) : (prog13 k)[aU13 k + UPD13.len]? = some (.core (.pjle 310 309 (aF13 k))) ∧
    (prog13 k)[aU13 k + UPD13.len + 1]? = some (.core (.pjle 0 0 aR)) ∧
    (prog13 k)[aF13 k]? = some (.halt 12) := by
  have e : ∀ L : List Instr, aT13 k + (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ L).length =
      aU13 k + UPD13.len + L.length := by
    intro L
    simp only [List.length_append, l1, l3, l6, l8]
    simp [s2, s4, s5, s7, aU13, aI13, aZ13]; omega
  refine ⟨?_, ?_, ?_⟩
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ [])
      [.core (.pjle 0 0 aR), .halt 12] (.core (.pjle 310 309 (aF13 k)))
      (by simp only [tail13_eq, s9, List.append_assoc, List.append_nil]; rfl)
    rw [e] at this; simpa using this
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ [.core (.pjle 310 309 (aF13 k))])
      [.halt 12] (.core (.pjle 0 0 aR))
      (by simp only [tail13_eq, s9, List.append_assoc]; rfl)
    rw [e] at this; simpa using this
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++
      [.core (.pjle 310 309 (aF13 k)), .core (.pjle 0 0 aR)]) [] (.halt 12)
      (by simp only [tail13_eq, s9, List.append_assoc]; rfl)
    rw [e] at this; simpa [aF13] using this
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
/-- the factor of a valid record: `2` iff its pair is `(P, I)` with `P ≠ I` -/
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
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma T13_spec {ε : ℝ} (hε : 0 < ε) : (∀ j < T13 ε, (2 : ℝ) ^ j * ε < 1) ∧ 1 ≤ (2 : ℝ) ^ (T13 ε) * ε := by
  constructor
  · intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (1 / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (1 / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    rw [lt_div_iff₀ hε] at h2; linarith
  · have h1 : Real.logb 2 (1 / ε) ≤ (T13 ε : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 (1 / ε) ≤ 2 ^ (T13 ε : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    rw [div_le_iff₀ hε] at h2; linarith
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
lemma PB.add {X Y : Op (Qubits n)} {m : ℕ} {B B' : ℝ} (h : PB X m B) (h' : PB Y m B') :
    PB (X + Y) m (B + B') := by
  obtain ⟨c, hX, hb, hs⟩ := h
  obtain ⟨d, hY, hb', hs'⟩ := h'
  refine ⟨c + d, ?_, ?_, ?_⟩
  · rw [hX, hY, ← Finset.sum_add_distrib]; simp [add_smul]
  · calc ∑ R, ‖(c + d) R‖ ≤ ∑ R, (‖c R‖ + ‖d R‖) :=
          Finset.sum_le_sum fun R _ => norm_add_le _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ B + B' := add_le_add hb hb'
  · intro R hR
    by_cases hc : c R = 0
    · have : d R ≠ 0 := by simpa [hc] using hR
      exact hs' R this
    · exact hs R hc
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hamVec_eq_zero_of {x : HIdx n k → ℂ} {P : Pauli n × Pauli n}
    (h : ¬ (P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k)) : hamVec x P = 0 := by
  unfold hamVec; rw [dif_neg h]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hv2_local (x : HIdx n k → ℂ) : ext (toIdx (k := k) (hv2 x)) = hv2 x := by
  classical
  funext P
  unfold ext toIdx
  by_cases h : P.1 ≠ 0 ∧ (pairSupport P).card ≤ k
  · rw [dif_pos h]
  · rw [dif_neg h]
    by_cases h2 : P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k
    · exfalso; apply h
      refine ⟨h2.2.1, ?_⟩
      have : pairSupport P = support P.1 := by
        unfold pairSupport; rw [h2.1]
        have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
        rw [this, Finset.union_empty]
      rw [this]; exact h2.2.2
    · simp [hv2, hamVec_eq_zero_of h2]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
/-- `CInv` only reads pointer cells below `300`, integer cells at nonnegative addresses and real
cells `1, 2, 3` -/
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
/-- after Phase I: the initialization block sets up round `0` of Algorithm 5 with `x = 0` -/
theorem init_round (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (Prm : RParams) (θ : ℝ) (E0 : Idx n k → ℂ)
    (H : MState) (hS : SInv n k Prm H) (hE : EAcc hn d0 E0 θ H) :
    ∃ m V, DetRun (prog13 k) m (resume (aI13 k) H) V ∧ m ≤ initCost k (Kc k n) + 1 ∧
      DInv hn d0 Prm θ E0 H.durations 0 (0 : HIdx n k → ℂ) V := by
  classical
  set p := H.core.ptrs 12 with hp
  set K := Kc k n with hK
  have hp36 : 36 ≤ p := hS.p12
  set R := resume (aI13 k) H with hR
  have eR : setpc R (aI13 k) = R := rfl
  have Rp : R.core.ptrs = H.core.ptrs := rfl
  have Ri : R.intMem = H.intMem := rfl
  have Rm : R.core.mem = H.core.mem := rfl
  have hcell : ∀ jr < K, validD k (Dseq k n jr) → ∀ i ≤ 3 * k, R.intMem (recA k p jr + i) = Dseq k n jr i := by
    intro jr hjr hv i hi
    rw [Ri, hS.recs jr hjr i hi, A1.recCell_valid k n jr hv]
  have hs : ∀ jr < K, 0 ≤ R.intMem (recA k p jr) ∧ R.intMem (recA k p jr) ≤ k + 1 := by
    intro jr hjr
    have := hS.recs jr hjr 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at this
    rw [Ri, this]
    unfold A1.recCell
    simp only [if_true]
    split_ifs
    · have := s_le (Dseq_inRange k n hn jr); constructor <;> omega
    · constructor <;> omega
  have hrun := INIT13_run_le k K R p rfl hp36 hS.p14 hS.p18 hS.p46 hS.p10 hs (initCost k K)
    (by unfold initCost; nlinarith)
  obtain ⟨u, m1, d1, hm1, i1, o1, du1, pf1, mt1, rec1, fr1⟩ := stmt_det hrun (pl_INIT k) INIT13_wf rfl
  rw [eR] at d1
  have uo : u.output = none := by rw [o1]; rfl
  have d2 := pj_det (P := prog13 k) (t := u) (pl_INITj k) le_rfl uo
  refine ⟨_, _, d1.trans d2, by omega, ?_⟩
  set V := setpc (tick u) aR with hV
  have Vm : V.core.mem = u.core.mem := rfl
  have Vp : V.core.ptrs = u.core.ptrs := rfl
  have Vi : V.intMem = u.intMem := rfl
  have V12 : V.core.ptrs 12 = p := by rw [Vp, pf1 12 (by norm_num), Rp]
  have hbk : ∀ jr : ℕ, bkA jr ≤ -2 := fun jr => by unfold bkA; omega
  have hrA : ∀ jr : ℕ, 36 < recA k p jr := recA_gt36 k p hp36
  have hfr : ∀ z, 0 < z → (∀ jr < K, z ≠ recA k p jr + 3 * k + 1 ∧ z ≠ recA k p jr + 3 * k + 2) →
      u.core.mem z = H.core.mem z := by
    intro z hz hz3
    rw [fr1 z (by omega) (fun jr hjr => ?_)]; · rfl
    have := hbk jr
    exact ⟨by omega, by omega, by omega, (hz3 jr hjr).1, (hz3 jr hjr).2⟩
  have hm123 : ∀ z : ℤ, 1 ≤ z → z ≤ 3 → u.core.mem z = H.core.mem z := by
    intro z h1 h3
    apply hfr z (by omega)
    intro jr _; have := hrA jr; constructor <;> intro e <;> omega
  have hfrE : ∀ jr < K, ∀ c : ℤ, 1 ≤ c → c ≤ 2 → u.core.mem (recA k p jr + c) = H.core.mem (recA k p jr + c) := by
    intro jr hjr c hc1 hc2
    apply hfr _ (by have := hrA jr; omega)
    intro jr' _
    constructor
    · intro e
      have := (recA_inj (k := k) p jr jr' c (3 * k + 1) (by omega) (by omega) (by omega) (by omega)
        (by linarith)).2
      omega
    · intro e
      have := (recA_inj (k := k) p jr jr' c (3 * k + 2) (by omega) (by omega) (by omega) (by omega)
        (by linarith)).2
      omega
  refine ⟨rfl, uo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine CInv.frame (CInv.of_SInv hS) (fun q hq => ?_) (fun z hz => ?_) ?_ ?_ ?_
    · rw [Vp, pf1 q hq]; rfl
    · rw [Vi, i1, Function.update_of_ne (by omega)]; rfl
    · rw [Vm, hm123 1 (by norm_num) (by norm_num)]
    · rw [Vm, hm123 2 (by norm_num) (by norm_num)]
    · rw [Vm, hm123 3 (by norm_num) (by norm_num)]
  · rw [Vi, i1]; simp
  · rw [Vm, mt1]; ring
  · intro jr hjr hv
    rw [Vm, (rec1 jr hjr).1]
    exact facM_valid R.intMem (recA k p jr) (Dseq k n jr) (Dseq_inRange k n hn jr) hv (hcell jr hjr hv)
  · intro jr hjr hv _ _
    rw [Vm, (rec1 jr hjr).2.1, (rec1 jr hjr).2.2.1]
    simp [hamVec]
  · intro jr hjr hv
    rw [Vm, V12, (rec1 jr hjr).2.2.2.1, (rec1 jr hjr).2.2.2.2]
    simp [hv2, hamVec]
  · intro jr hjr hv hp1
    have e : Ehat k V jr = Ehat k H jr := by
      unfold Ehat
      rw [Vm, V12, hfrE jr hjr 1 le_rfl (by norm_num), hfrE jr hjr 2 (by norm_num) le_rfl]
    rw [e]; exact hE jr hjr hv hp1
  · show u.durations = H.durations
    rw [du1]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
open Classical in
/-- every state reached by a round (with the end halt at `aJ`) is one of its end states -/
theorem round_reach13 (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (Prm : RParams) (h : 0 < Prm.teta)
    (hd : 0 < Prm.delta) (hm : 0 < Prm.m) (ht : 0 < Prm.t) (evo : ℝ → Super (Qubits n) (Qubits n))
    (θ : ℝ) (E0 : Idx n k → ℂ) (D0 : List ℝ) (j : ℕ) (x : HIdx n k → ℂ) (V : MState)
    (hD : DInv hn d0 Prm θ E0 D0 j x V) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k Prm h v0 ≤ Cr) (N : ℕ) (hCr : Cr ≤ N)
    (s : MState) (hs : Reach (paux2 k) n evo N V s) :
    RFacts (n := n) (k := k) Prm V s ∧ s.work ≤ V.work + Cr := by
  have fval : ∀ jr < Kc k n, validD k (Dseq k n jr) →
      V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 1) =
        (ext (toIdx (k := k) (hv2 x)) (pairOf n k (Dseq k n jr))).re ∧
      V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 2) =
        (ext (toIdx (k := k) (hv2 x)) (pairOf n k (Dseq k n jr))).im := by
    intro jr hjr hv; rw [hv2_local]; exact hD.val jr hjr hv
  obtain ⟨G, U, C, hw, hC, hU, -⟩ := round_step13 (paux2_round k) (evo := evo) hn hk d0 (toIdx (hv2 x)) Prm h hd
    hm ht V hD.pc hD.out hD.C fval N Cr hN hCr (fun y => if y = s then 1 else 0)
  have hpos := reach_wexp_pos N _ _ hs
  rw [hw] at hpos
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hUb : U b = s := by
    by_contra hne; apply hb; simp [hne]
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hU b
  rw [← hUb]
  exact ⟨⟨u1, u2, u3, u4, u5, u7, u8, u9⟩, u6.trans (by omega)⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
lemma halted_of_out {s : MState} {p : ℤ} (h : s.output = some p) : Halted s := by
  unfold Halted; rw [h]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
/-- the halt-substitution decomposition, resolved: a run of the full program from a state of a block
that ends at a halt `z` within `W` steps continues from the resumed end state -/
theorem reach_split (Q : Program) (z tg : ℕ) (hz : Q[z]? = some (.core (.pjle 0 0 tg)))
    (evo : ℝ → Super (Qubits n) (Qubits n)) (W : ℕ) (V : MState) (hV : V.output = none)
    (Good : MState → Prop) (hG : ∀ y, Reach (Q.set z (.halt 12)) n evo W V y → Good y)
    (hGh : ∀ y, Good y → Halted y ∧ y.core.pc = z + 1) (N : ℕ) (hW : W ≤ N) (s : MState)
    (hs : Reach Q n evo N V s) :
    ∃ y, Good y ∧ ∃ i ≤ W, Reach Q n evo (N - i) (resume tg y) s := by
  have hzl : z < Q.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hz; cases hz
  have hPz : (Q.set z (.halt 12))[z]? = some (.halt 12) := by rw [List.getElem?_set_self hzl]
  rcases sim_reach Q z 12 tg hz N V s hV hs with ⟨h1, h2⟩ | ⟨i, hi, u, hu, huo, hupc, hrest⟩
  · exfalso
    obtain ⟨y, hy1, hy2⟩ := (reach_add (N - W) W V s).1 (by rw [show W + (N - W) = N by omega]; exact h1)
    have hy := hGh y (hG y hy1)
    rw [(reach_halted hy.1 _ _).1 hy2] at h1 h2
    exact h2 hy.1 hy.2
  · -- the halt step
    have hb := branches_halt (P := Q.set z (.halt 12)) (n := n) (evo := evo) (s := u) (a := 12)
      (by rw [hupc]; exact hPz) huo
    have hy1 : Reach (Q.set z (.halt 12)) n evo (i + 1) V (haltSt u 12) :=
      (reach_add 1 i V _).2 ⟨u, hu, by rw [reach_succ, hb]; exact ⟨_, List.mem_singleton_self _, one_ne_zero, rfl⟩⟩
    have hHalt : Halted (haltSt u 12) := by unfold Halted haltSt; rfl
    have hiW : i + 1 ≤ W := by
      by_contra hc
      obtain ⟨y, hy1', hy2'⟩ := (reach_add (i - W) W V u).1 (by rw [show W + (i - W) = i by omega]; exact hu)
      have hy := hGh y (hG y hy1')
      rw [(reach_halted hy.1 _ _).1 hy2'] at huo
      unfold Halted at hy; rw [huo] at hy; exact absurd hy.1 (by simp)
    have hyW : Reach (Q.set z (.halt 12)) n evo W V (haltSt u 12) := by
      rw [show W = (i + 1) + (W - (i + 1)) by omega]
      exact (reach_add (W - (i + 1)) (i + 1) V _).2 ⟨_, hy1, (reach_halted hHalt _ _).2 rfl⟩
    refine ⟨haltSt u 12, hG _ hyW, i + 1, hiW, ?_⟩
    rw [resume_halt u 12 tg huo]
    rw [show N - (i + 1) = N - (i + 1) from rfl]
    exact hrest
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 16000000 in
/-- every run from the start of round `j` halts within the budget of the remaining rounds -/
theorem rounds_reach (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (Prm : RParams) (h : 0 < Prm.teta)
    (hd : 0 < Prm.delta) (hm : 0 < Prm.m) (ht : 0 < Prm.t) (evo : ℝ → Super (Qubits n) (Qubits n))
    (θ : ℝ) (E0 : Idx n k → ℂ) (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k Prm h v0 ≤ Cr) :
    ∀ r j, j + r = T → 1 ≤ r → ∀ x V, DInv hn d0 Prm θ E0 D0 j x V → ∀ N, r * Br13 k n Cr ≤ N →
      ∀ s, Reach (prog13 k) n evo N V s → Halted s ∧ s.work ≤ V.work + r * Br13 k n Cr ∧ s.durations = D0 := by
  intro r
  induction r with
  | zero => intro j _ h1; omega
  | succ r ih =>
    intro j hjr _ x V hD N hN' s hs
    have hBr : Br13 k n Cr = Cr + updCost (Kc k n) + 3 := rfl
    have hN2 : r * Br13 k n Cr + Br13 k n Cr ≤ N := by rw [← Nat.succ_mul]; exact hN'
    obtain ⟨y, ⟨hRF, hyw⟩, i, hi, hrest⟩ := reach_split (prog13 k) (aJ k) (aU13 k) (prog13_get_mod k).2.2 evo Cr V
      hD.out (fun y => RFacts (n := n) (k := k) Prm V y ∧ y.work ≤ V.work + Cr)
      (fun y hy => round_reach13 hn hk d0 Prm h hd hm ht evo θ E0 D0 j x V hD Cr hN Cr le_rfl y hy)
      (fun y hy => ⟨halted_of_out hy.1.out, hy.1.pc⟩) N (by omega) s hs
    obtain ⟨mb, ub, db, hmb, hcase⟩ := post_round hn hk d0 Prm θ E0 D0 T hT j (by omega) x V hD y hRF _ rfl _ rfl
    have hwb : ub.work = y.work + mb := by rw [db.work]; rfl
    obtain ⟨N', hN''⟩ : ∃ N', N - i = N' + mb := ⟨N - i - mb, by omega⟩
    rw [hN'', db.reach] at hrest
    rcases hcase with ⟨hlt, hD'⟩ | ⟨heq, hpc, hout, hdur, -⟩
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨s1, s2, s3⟩ := ih (j + 1) (by omega) hr1 _ ub hD' N' (by omega) s hrest
      refine ⟨s1, ?_, s3⟩
      rw [Nat.succ_mul]; omega
    · have hr0 : r = 0 := by omega
      subst hr0
      obtain ⟨N'', rfl⟩ : ∃ N'', N' = N'' + 1 := ⟨N' - 1, by omega⟩
      have hb := branches_halt (P := prog13 k) (n := n) (evo := evo) (s := ub) (a := 12)
        (by rw [hpc]; exact (pl_UPDj k).2.2) hout
      rw [reach_succ, hb] at hrest
      obtain ⟨b, hbm, -, hb2⟩ := hrest
      rw [List.mem_singleton] at hbm; subst hbm
      have hH : Halted (haltSt ub 12) := by unfold Halted haltSt; rfl
      rw [(reach_halted hH _ _).1 hb2]
      refine ⟨hH, ?_, hdur⟩
      show ub.work + 1 ≤ _
      omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 16000000 in
/-- main branch: every run has halted by `Ntot13` steps, within the work budget -/
theorem reach_main13 (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (hε1 : ε < 1) (evo : ℝ → Super (Qubits n) (Qubits n))
    (h : 0 < (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ) h v0 ≤ Cr)
    (N : ℕ) (hNt : Ntot13 k n g ε δ Cr ≤ N) (s : MState) (hs : Reach (prog13 k) n evo N (s13 n g ε δ) s) :
    Halted s ∧ s.work ≤ Ntot13 k n g ε δ Cr ∧
      s.durations = List.replicate (Mval k n (1 / (400 * k) / g) (ε * (1 / 20)) δ) (1 / (400 * k) / g) := by
  set t : ℝ := 1 / (400 * k) / g with htdef
  set η : ℝ := ε * (1 / 20) with hηdef
  set T := T13 ε with hTdef
  set Prm := prmOf k n T t η δ with hPrm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < t := by rw [htdef]; positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have htη : 0 < t * η := by positivity
  obtain ⟨m0, x, d0r, hm0, xo, xd, x10, xI, x1, x2, x3, xw⟩ := start_main k n g ε δ hε hεg hε1
  obtain ⟨d0⟩ := idx_nonempty (n := n) k hk hn
  obtain ⟨HG, -, hreach, hfacts⟩ := phase1P (P := paux1 k) k n T (paux1_agrees k) (paux1_PRE k) (paux1_jmp71 k)
    (paux1_COPY k) (paux1_halt k) hk hn t η δ ht htη hδ evo (Mval k n t η δ) rfl x xo xd x10 xI x1 x2 x3
  have hm0' : m0 ≤ 11 + pre13bCost T := hm0
  have hT0 : 1 ≤ T := by
    by_contra hc
    have hT0 : T = 0 := by omega
    have := (T13_spec hε).2
    rw [← hTdef, hT0] at this; simp at this; linarith
  set W1 := phase1Cost k n t η δ
  have hNt' : Ntot13 k n g ε δ Cr = 11 + pre13bCost T + W1 + (initCost k (Kc k n) + 1) + T * Br13 k n Cr := rfl
  obtain ⟨N1, rfl⟩ : ∃ N1, N = N1 + m0 := ⟨N - m0, by omega⟩
  rw [d0r.reach] at hs
  obtain ⟨y, ⟨G, rfl⟩, i, hi, hrest⟩ := reach_split (prog13 k) aH (aI13 k) (prog13_get_mod k).2.1 evo W1
    (setpc x (aPRE k)) (by simpa using xo) (fun y => ∃ G, y = HG G) (fun y hy => hreach W1 le_rfl y hy)
    (fun y ⟨G, hG⟩ => by rw [hG]; exact ⟨halted_of_out (hfacts G).1.out, (hfacts G).1.pc⟩) N1 (by omega) s hs
  obtain ⟨f1, f2, f3, -⟩ := hfacts G
  -- a trivially valid accuracy bound for the reach analysis
  set θ : ℝ := ∑ jr ∈ Finset.range (Kc k n), ‖Ehat k (HG G) jr‖
  have hE : EAcc hn d0 (0 : Idx n k → ℂ) θ (HG G) := by
    intro jr hjr _ _
    rw [Pi.zero_apply, sub_zero]
    exact Finset.single_le_sum (f := fun jr => ‖Ehat k (HG G) jr‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hjr)
  obtain ⟨mi, V0, di, hmi, hD0⟩ := init_round hn hk d0 Prm θ _ (HG G) f1 hE
  obtain ⟨N2, hN2⟩ : ∃ N2, N1 - i = N2 + mi := ⟨N1 - i - mi, by omega⟩
  rw [hN2, di.reach] at hrest
  have hd : 0 < Prm.delta := hδ
  have hm := m_pos k n T hn t η δ htη hδ hδ1
  obtain ⟨s1, s2, s3⟩ := rounds_reach hn hk d0 Prm h hd hm ht evo θ 0 (HG G).durations T rfl Cr hN T 0
    (by omega) hT0 0 V0 hD0 N2 (by omega) s hrest
  refine ⟨s1, ?_, by rw [s3, f2]⟩
  have hV0 : V0.work = (HG G).work + mi := by rw [di.work]; rfl
  rw [hNt']; omega
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open Classical in
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (hε1 : ε < 1) (evo : ℝ → Super (Qubits n) (Qubits n))
    (h : 0 < (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ) h v0 ≤ Cr)
    (N : ℕ) (hNt : Ntot13 k n g ε δ Cr ≤ N) (s : MState) (hs : Reach (prog13 k) n evo N (s13 n g ε δ) s),
    Halted s ∧ s.work ≤ Ntot13 k n g ε δ Cr ∧
      s.durations = List.replicate (Mval k n (1 / (400 * k) / g) (ε * (1 / 20)) δ) (1 / (400 * k) / g) :=
  @LindbladStructLearn.Mach.B.reach_main13
end LindbladStructLearn.Mach.B
