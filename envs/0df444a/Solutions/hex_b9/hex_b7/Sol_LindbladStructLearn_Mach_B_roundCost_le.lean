-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.roundCost_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:31.722824+00:00
-- url     : https://prove2.me/submissions/124327f2-6cf3-414b-9b69-e6af085f0afc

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
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_succ (l : ℕ) : cumL ml (l + 1) = cumL ml l + ml (l + 1) := by
  unfold cumL; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_ge (hml : ∀ l, 1 ≤ ml l) (l : ℕ) : l ≤ cumL ml l := by
  induction l with
  | zero => simp [cumL]
  | succ l ih => rw [cumL_succ]; have := hml (l + 1); omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_mono {a b : ℕ} (h : a ≤ b) : cumL ml a ≤ cumL ml b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma lv_spec (hml : ∀ l, 1 ≤ ml l) (g : ℕ) : cumL ml (lv ml g) ≤ g ∧ g < cumL ml (lv ml g + 1) := by
  classical
  constructor
  · exact Nat.findGreatest_spec (P := fun l => cumL ml l ≤ g) (Nat.zero_le g) (by simp [cumL])
  · by_contra hc
    push_neg at hc
    have hle : lv ml g ≤ g := Nat.findGreatest_le g
    by_cases h1 : lv ml g + 1 ≤ g
    · exact Nat.findGreatest_is_greatest (P := fun l => cumL ml l ≤ g) (Nat.lt_succ_self _) h1 hc
    · have := cumL_ge ml hml (lv ml g + 1); omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma lv_eq (hml : ∀ l, 1 ≤ ml l) (l i : ℕ) (hi : i < ml (l + 1)) : lv ml (cumL ml l + i) = l := by
  obtain ⟨h1, h2⟩ := lv_spec ml hml (cumL ml l + i)
  rw [cumL_succ] at h2
  rcases lt_trichotomy (lv ml (cumL ml l + i)) l with h | h | h
  · have := cumL_mono ml (show lv ml (cumL ml l + i) + 1 ≤ l by omega)
    rw [cumL_succ] at this; omega
  · exact h
  · have := cumL_mono ml (show l + 1 ≤ lv ml (cumL ml l + i) by omega)
    rw [cumL_succ] at this; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma ix_eq (hml : ∀ l, 1 ≤ ml l) (l i : ℕ) (hi : i < ml (l + 1)) : ix ml (cumL ml l + i) = i := by
  unfold ix; rw [lv_eq ml hml l i hi]; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
/-- partial sums over the flattened blocks -/
lemma flat_partial {M : Type*} [AddCommMonoid M] (hml : ∀ l, 1 ≤ ml l) (F : ℕ → ℕ → M) :
    ∀ l, ∀ i ≤ ml (l + 1), ∑ g ∈ Finset.range (cumL ml l + i), F (lv ml g) (ix ml g) =
      ∑ l' ∈ Finset.range l, ∑ i' ∈ Finset.range (ml (l' + 1)), F l' i' + ∑ i' ∈ Finset.range i, F l i' := by
  intro l
  induction l with
  | zero =>
    intro i hi
    induction i with
    | zero => simp [cumL]
    | succ i ih =>
      rw [show cumL ml 0 + (i + 1) = (cumL ml 0 + i) + 1 by ring, Finset.sum_range_succ, ih (by omega),
        Finset.sum_range_succ (fun i' => F 0 i'), lv_eq ml hml 0 i (by omega), ix_eq ml hml 0 i (by omega)]
      simp [add_assoc]
  | succ l ihl =>
    intro i hi
    induction i with
    | zero =>
      rw [add_zero, cumL_succ, ihl (ml (l + 1)) le_rfl, Finset.sum_range_succ (fun l' =>
        ∑ i' ∈ Finset.range (ml (l' + 1)), F l' i')]
      simp
    | succ i ih =>
      rw [show cumL ml (l + 1) + (i + 1) = (cumL ml (l + 1) + i) + 1 by ring, Finset.sum_range_succ, ih (by omega),
        Finset.sum_range_succ (fun i' => F (l + 1) i'), lv_eq ml hml (l + 1) i (by omega),
        ix_eq ml hml (l + 1) i (by omega), add_assoc]
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma flat_sum {M : Type*} [AddCommMonoid M] (hml : ∀ l, 1 ≤ ml l) (F : ℕ → ℕ → M) (L : ℕ) :
    ∑ g ∈ Finset.range (cumL ml L), F (lv ml g) (ix ml g) =
      ∑ l ∈ Finset.range L, ∑ i ∈ Finset.range (ml (l + 1)), F l i := by
  cases L with
  | zero => simp [cumL]
  | succ L =>
    rw [cumL_succ, flat_partial ml hml F L (ml (L + 1)) le_rfl, Finset.sum_range_succ (fun l =>
      ∑ i ∈ Finset.range (ml (l + 1)), F l i)]
end LindbladStructLearn.Mach.Flat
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
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
lemma mlev_pos (P : RParams) (hm : 0 < P.m) (l : ℕ) : 1 ≤ mlev P.m l := by
  unfold mlev
  have : 0 < P.m * (3 / 4) ^ l := by positivity
  exact Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma bsv_le (k s : ℕ) : bsv k s ≤ 8 * k * (s + 1) := nbits_le _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma pow_bsv_le (k s : ℕ) : 2 ^ bsv k s ≤ 16 * k * (s + 1) + 1 := by
  have := two_pow_nbits_le (8 * k * (s + 1)); unfold bsv; nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma sum_lev_le (ml : ℕ → ℕ) (Γ : ℕ) (f : ℕ → ℕ) (A : ℕ) (hf : ∀ ℓ, 1 ≤ ℓ → f ℓ ≤ A * ℓ ^ 2) :
    ∑ l ∈ Finset.range Γ, ml (l + 1) * f (l + 1) ≤ A * levS ml Γ := by
  unfold levS; rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun l _ => ?_)
  have := hf (l + 1) (by omega)
  calc ml (l + 1) * f (l + 1) ≤ ml (l + 1) * (A * (l + 1) ^ 2) := Nat.mul_le_mul_left _ this
    _ = A * (ml (l + 1) * (l + 1) ^ 2) := by ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma sum_ml_le (ml : ℕ → ℕ) (Γ : ℕ) : ∑ l ∈ Finset.range Γ, ml (l + 1) ≤ levS ml Γ := by
  have := sum_lev_le ml Γ (fun _ => 1) 1 (fun ℓ hℓ => by nlinarith)
  simpa using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma quad_bound (ℓ A B C : ℕ) (hℓ : 1 ≤ ℓ) : A + ℓ * (B + C * ℓ) ≤ (A + B + C) * ℓ ^ 2 := by
  have h1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
  have h2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have e : (A + B + C) * ℓ ^ 2 = A * ℓ ^ 2 + B * ℓ ^ 2 + C * ℓ ^ 2 := by ring
  have e2 : ℓ * (B + C * ℓ) = B * ℓ + C * ℓ ^ 2 := by ring
  rw [e, e2]
  have := Nat.mul_le_mul_left A h1
  have := Nat.mul_le_mul_left B h2
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma bsv_le' (k s ℓ : ℕ) (hs : s < ℓ) : bsv k s ≤ 8 * k * ℓ :=
  (bsv_le k s).trans (Nat.mul_le_mul_left _ (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma pow_bsv_le' (k s ℓ : ℕ) (hs : s < ℓ) : 2 ^ bsv k s ≤ 16 * k * ℓ + 1 :=
  (pow_bsv_le k s).trans (by have := Nat.mul_le_mul_left (16 * k) (show s + 1 ≤ ℓ by omega); omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma blockCost_le (n k BG BG' ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    blockCost n k BG BG' ℓ + 2 ≤ (11 * n + 91 + 12 * (BG + BG') + 96 * k) * ℓ ^ 2 := by
  unfold blockCost stepCost
  have hs : ∀ s ∈ Finset.range ℓ, 12 * (bsv k s + 3 + BG + BG') + 40 + 2 ≤ (78 + 12 * (BG + BG')) + 96 * k * ℓ := by
    intro s hs; have := bsv_le' k s ℓ (Finset.mem_range.1 hs); nlinarith
  have h1 := Finset.sum_le_sum hs
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have := quad_bound ℓ (11 * n + 13) (78 + 12 * (BG + BG')) (96 * k) hℓ
  have e : (11 * n + 13 + (78 + 12 * (BG + BG')) + 96 * k) = 11 * n + 91 + 12 * (BG + BG') + 96 * k := by ring
  rw [e] at this
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma blkCost_le (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) : blkCost k ℓ + 2 ≤ (188 + 402 * k) * ℓ ^ 2 := by
  unfold blkCost stepsCost stepCostB
  have hs : ∀ s ∈ Finset.range ℓ, 140 + 9 * 2 ^ bsv k s + 132 * k + 2 ≤ (151 + 132 * k) + 144 * k * ℓ := by
    intro s hs; have := pow_bsv_le' k s ℓ (Finset.mem_range.1 hs); nlinarith
  have h1 := Finset.sum_le_sum hs
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have := quad_bound ℓ (37 + 99 * k + 27 * k * ℓ) (151 + 132 * k) (144 * k) hℓ
  have h3 : 27 * k * ℓ ≤ 27 * k * ℓ ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have e : (37 + 99 * k + 27 * k * ℓ + (151 + 132 * k) + 144 * k) * ℓ ^ 2 =
      (188 + 375 * k) * ℓ ^ 2 + 27 * k * ℓ * ℓ ^ 2 := by ring
  have h4 : 27 * k * ℓ * ℓ ^ 2 ≤ 27 * k * ℓ ^ 2 * ℓ ^ 2 := Nat.mul_le_mul_right _ h3
  have e5 : (188 + 402 * k) * ℓ ^ 2 = (188 + 375 * k) * ℓ ^ 2 + 27 * k * ℓ ^ 2 := by ring
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma bbits_le (n k BG BG' ℓ : ℕ) (hℓ : 1 ≤ ℓ) : bbits n k BG BG' ℓ ≤ (2 * n + 3 + BG + BG' + 8 * k) * ℓ ^ 2 := by
  unfold bbits bitOff
  have hs : ∀ s ∈ Finset.range ℓ, bsv k s + 3 + BG + BG' ≤ (3 + BG + BG') + 8 * k * ℓ := by
    intro s hs; have := bsv_le' k s ℓ (Finset.mem_range.1 hs); nlinarith
  have h1 := Finset.sum_le_sum hs
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have := quad_bound ℓ (2 * n) (3 + BG + BG') (8 * k) hℓ
  have e : 2 * n + (3 + BG + BG') + 8 * k = 2 * n + 3 + BG + BG' + 8 * k := by ring
  rw [e] at this
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
variable (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (hm : 0 < P.m)
lemma rd1Cost_le : rd1Cost P h ≤ 43 + 27 * P.Gam h + 8 * P.J + 8 * levS (mlev P.m) (P.Gam h) := by
  unfold rd1Cost levCost
  have h1 := sum_ml_le (mlev P.m) (P.Gam h)
  have e : ∑ ℓ ∈ Finset.range (P.Gam h), (17 + 8 * mlev P.m (ℓ + 1) + 2) =
      19 * P.Gam h + 8 * ∑ ℓ ∈ Finset.range (P.Gam h), mlev P.m (ℓ + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  rw [e]; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
variable (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (hm : 0 < P.m)
lemma rd2_le : ∑ i ∈ Finset.range (P.Gam h), (rd2Cost k (mlev P.m) i + 2) ≤
    P.Gam h * (18 + 32 * k * P.Gam h) + 4 * levS (mlev P.m) (P.Gam h) := by
  unfold rd2Cost
  have h1 := sum_ml_le (mlev P.m) (P.Gam h)
  have hs : ∀ i ∈ Finset.range (P.Gam h), 16 + 4 * bsv k i + 4 * mlev P.m (i + 1) + 2 ≤
      (18 + 32 * k * P.Gam h) + 4 * mlev P.m (i + 1) := by
    intro i hi; have := bsv_le' k i (P.Gam h) (Finset.mem_range.1 hi); nlinarith
  have h2 := Finset.sum_le_sum hs
  have h3 : ∑ i ∈ Finset.range (P.Gam h), ((18 + 32 * k * P.Gam h) + 4 * mlev P.m (i + 1)) =
      P.Gam h * (18 + 32 * k * P.Gam h) + 4 * ∑ i ∈ Finset.range (P.Gam h), mlev P.m (i + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  rw [h3] at h2
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
variable (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (hm : 0 < P.m)
lemma Gbits_le : Gbits n k P h v0 ≤ (2 * n + 6 + 2 * maxbp v0 n + 8 * k) * levS (mlev P.m) (P.Gam h) := by
  unfold Gbits
  have := sum_lev_le (mlev P.m) (P.Gam h) (bbits n k (maxbp v0 n + 3) (maxbp v0 n))
    (2 * n + 6 + 2 * maxbp v0 n + 8 * k) (fun ℓ hℓ => by
      have := bbits_le n k (maxbp v0 n + 3) (maxbp v0 n) ℓ hℓ
      calc _ ≤ _ := this
        _ = _ := by ring)
  exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
variable (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (hm : 0 < P.m)
lemma rd3Cost_le : rd3Cost n k P h v0 ≤ 7 + 8 * P.Gam h +
    (11 * n + 127 + 24 * maxbp v0 n + 96 * k) * levS (mlev P.m) (P.Gam h) := by
  unfold rd3Cost lvlCost
  have := sum_lev_le (mlev P.m) (P.Gam h) (fun ℓ => blockCost n k (maxbp v0 n + 3) (maxbp v0 n) ℓ + 2)
    (11 * n + 127 + 24 * maxbp v0 n + 96 * k) (fun ℓ hℓ => by
      have := blockCost_le n k (maxbp v0 n + 3) (maxbp v0 n) ℓ hℓ
      calc _ ≤ _ := this
        _ = _ := by ring)
  have e : ∑ l ∈ Finset.range (P.Gam h), (5 + (mlev P.m (l + 1) * (blockCost n k (maxbp v0 n + 3) (maxbp v0 n)
      (l + 1) + 2) + 1) + 2) = 8 * P.Gam h + ∑ l ∈ Finset.range (P.Gam h), mlev P.m (l + 1) *
        (blockCost n k (maxbp v0 n + 3) (maxbp v0 n) (l + 1) + 2) := by
    rw [show (8 * P.Gam h) = ∑ _l ∈ Finset.range (P.Gam h), 8 by simp; ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  rw [e]; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
variable (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (hm : 0 < P.m)
lemma RECost_le (hm : 0 < P.m) : RECost k (cumL (mlev P.m) (P.Gam h)) (Kc k n) (fun g => lv (mlev P.m) g + 1) ≤
    11 + Kc k n * (16 + (188 + 402 * k) * levS (mlev P.m) (P.Gam h)) := by
  unfold RECost recCost
  have hml := mlev_pos P hm
  have hf := flat_sum (mlev P.m) hml (fun l _ => blkCost k (l + 1) + 2) (P.Gam h)
  have e : ∑ g ∈ Finset.range (cumL (mlev P.m) (P.Gam h)), (blkCost k (lv (mlev P.m) g + 1) + 2) =
      ∑ l ∈ Finset.range (P.Gam h), mlev P.m (l + 1) * (blkCost k (l + 1) + 2) := by
    rw [hf]; refine Finset.sum_congr rfl (fun l _ => by simp [mul_comm])
  have := sum_lev_le (mlev P.m) (P.Gam h) (fun ℓ => blkCost k ℓ + 2) (188 + 402 * k)
    (fun ℓ hℓ => blkCost_le k ℓ hℓ)
  rw [e]
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
lemma poly_ineq (k K n B S J Γ r1 r2 g r3 re : ℕ)
    (a1 : r1 ≤ 43 + 27 * Γ + 8 * J + 8 * S) (a2 : r2 ≤ 18 * Γ + 32 * (k * (Γ * Γ)) + 4 * S)
    (a3 : g ≤ 2 * (n * S) + 6 * S + 2 * (B * S) + 8 * (k * S))
    (a4 : r3 ≤ 7 + 8 * Γ + (11 * (n * S) + 127 * S + 24 * (B * S) + 96 * (k * S)))
    (a5 : re ≤ 11 + (16 * K + 188 * (K * S) + 402 * (k * K * S))) :
    K * 4 + 5 + 7 + (n * 14 + 10) + (K * (30 * k + 42) + 5) + (11 + 700 * (k * K + n)) + r1 +
      (11 + (r2 + 1)) + (14 + k * 4 + 1) + (g * 6 + 1) + (r3 + (5 + (re + (3 + (K * 22 + 1))))) + 2 ≤
    3000 * (k + 1) * (K + n + B + 1) * (S + J + Γ * Γ + 1) := by
  have hΓ : Γ ≤ Γ * Γ + 1 := by nlinarith [Nat.le_mul_self Γ]
  have hexp : 3000 * (k + 1) * (K + n + B + 1) * (S + J + Γ * Γ + 1) =
      3000 * (k * K * S + k * K * J + k * K * (Γ * Γ) + k * K + k * n * S + k * n * J + k * n * (Γ * Γ) + k * n +
        k * B * S + k * B * J + k * B * (Γ * Γ) + k * B + k * S + k * J + k * (Γ * Γ) + k +
        K * S + K * J + K * (Γ * Γ) + K + n * S + n * J + n * (Γ * Γ) + n + B * S + B * J + B * (Γ * Γ) + B +
        S + J + Γ * Γ + 1) := by ring
  rw [hexp]
  have e5 : K * (30 * k + 42) = 30 * (k * K) + 42 * K := by ring
  have e6 : 700 * (k * K + n) = 700 * (k * K) + 700 * n := by ring
  rw [e5, e6]
  linarith [Nat.zero_le (k * K * S), Nat.zero_le (k * K * J), Nat.zero_le (k * K * (Γ * Γ)), Nat.zero_le (k * n * S), Nat.zero_le (k * n * J), Nat.zero_le (k * n * (Γ * Γ)), Nat.zero_le (k * B * S), Nat.zero_le (k * B * J), Nat.zero_le (k * B * (Γ * Γ)), Nat.zero_le (k * B), Nat.zero_le (k * n), Nat.zero_le (k * J), Nat.zero_le (k * (Γ * Γ)), Nat.zero_le (K * S), Nat.zero_le (K * J), Nat.zero_le (K * (Γ * Γ)), Nat.zero_le (n * S), Nat.zero_le (n * J), Nat.zero_le (n * (Γ * Γ)), Nat.zero_le (B * S), Nat.zero_le (B * J), Nat.zero_le (B * (Γ * Γ)), Nat.zero_le (k * S), Nat.zero_le (Γ * Γ), Nat.zero_le (k * K)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
theorem roundCost_le (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (hm : 0 < P.m) :
    roundCost n k P h v0 ≤ 3000 * (k + 1) * (Kc k n + n + maxbp v0 n + 1) *
      (levS (mlev P.m) (P.Gam h) + P.J + P.Gam h * P.Gam h + 1) := by
  have a1 := rd1Cost_le P h
  have a2 := rd2_le k P h
  have a3 := Gbits_le n k P h v0
  have a4 := rd3Cost_le n k P h v0
  have a5 := RECost_le n k P h hm
  unfold roundCost RPreCost rbCost rcBound postCost
  set S := levS (mlev P.m) (P.Gam h)
  set J := P.J
  set Γ := P.Gam h
  set K := Kc k n
  set B := maxbp v0 n
  have e1 : Γ * (18 + 32 * k * Γ) = 18 * Γ + 32 * (k * (Γ * Γ)) := by ring
  have e2 : (2 * n + 6 + 2 * B + 8 * k) * S = 2 * (n * S) + 6 * S + 2 * (B * S) + 8 * (k * S) := by ring
  have e3 : (11 * n + 127 + 24 * B + 96 * k) * S = 11 * (n * S) + 127 * S + 24 * (B * S) + 96 * (k * S) := by ring
  have e4 : K * (16 + (188 + 402 * k) * S) = 16 * K + 188 * (K * S) + 402 * (k * K * S) := by ring
  rw [e1] at a2; rw [e2] at a3; rw [e3] at a4; rw [e4] at a5
  exact poly_ineq k K n B S J Γ _ _ _ _ _ a1 a2 a3 a4 a5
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
theorem _root_.solution :
    ∀ (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (hm : 0 < P.m),
    roundCost n k P h v0 ≤ 3000 * (k + 1) * (Kc k n + n + maxbp v0 n + 1) *
      (levS (mlev P.m) (P.Gam h) + P.J + P.Gam h * P.Gam h + 1) :=
  @LindbladStructLearn.Mach.B.roundCost_le
end LindbladStructLearn.Mach.B
