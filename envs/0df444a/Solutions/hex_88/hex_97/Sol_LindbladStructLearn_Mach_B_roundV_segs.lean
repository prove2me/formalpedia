-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.roundV_segs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:43:35.988802+00:00
-- url     : https://prove2.me/submissions/c4855667-1151-41be-a258-107b868ecdd2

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
import Theorems.hex_2b.hex_99.Thm_LindbladStructLearn_Mach_B_Gbits_eq
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail
import Theorems.hex_04.hex_05.Thm_LindbladStructLearn_Mach_B_blkVal_dec

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma bitBase_succ (n k BG BG' : ℕ) (ml : ℕ → ℕ) (b0 : ℤ) (L : ℕ) :
    bitBase n k BG BG' ml b0 (L + 1) = bitBase n k BG BG' ml b0 L + ml (L + 1) * bbits n k BG BG' (L + 1) := by
  unfold bitBase; rw [Finset.sum_range_succ]; push_cast; ring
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
lemma ix_lt (hml : ∀ l, 1 ≤ ml l) (g : ℕ) : ix ml g < ml (lv ml g + 1) := by
  have := lv_spec ml hml g; rw [cumL_succ] at this; unfold ix; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma g_eq (g : ℕ) (hml : ∀ l, 1 ≤ ml l) : g = cumL ml (lv ml g) + ix ml g := by
  have := (lv_spec ml hml g).1; unfold ix; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma coinStep_facts (t : MState) (c : ℤ) :
    let u := coinStep t c
    u.intMem = Function.update t.intMem (t.core.ptrs 132) c ∧ u.core.mem = t.core.mem ∧
    u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ≠ 130 → q ≠ 132 → q ≠ 138 → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 130 = t.core.ptrs 130 + 1 ∧ u.core.ptrs 132 = t.core.ptrs 132 + 1 := by
  intro u
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q h1 h2 h3 => ?_, ?_, ?_⟩ <;>
    simp [u, coinStep, cset, Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma bitAt_tail {r : ℕ} (b : Fin (r + 1) → Fin 2) (i : ℤ) (hi : 0 ≤ i) :
    bitAt (Fin.tail b) i = bitAt b (i + 1) := by
  unfold bitAt
  by_cases h : 0 ≤ i ∧ i < r
  · rw [dif_pos h, dif_pos (by push_cast; omega)]
    simp only [Fin.tail]
    congr 3; apply Fin.ext; simp; omega
  · rw [dif_neg h, dif_neg (by push_cast; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma bitAt_zero {r : ℕ} (b : Fin (r + 1) → Fin 2) : bitAt b 0 = ((b 0 : ℕ) : ℤ) := by
  unfold bitAt; rw [dif_pos ⟨le_rfl, by exact_mod_cast Nat.succ_pos r⟩]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- after `r` coin iterations: the bits are written from `p132`, nothing else changes -/
lemma coinRun_facts : ∀ (r : ℕ) (t : MState) (b : Fin r → Fin 2),
    let u := coinRun r t b
    (∀ z, u.intMem z = if t.core.ptrs 132 ≤ z ∧ z < t.core.ptrs 132 + r then bitAt b (z - t.core.ptrs 132)
      else t.intMem z) ∧
    u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ≠ 130 → q ≠ 132 → q ≠ 138 → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 130 = t.core.ptrs 130 + r ∧ u.core.ptrs 132 = t.core.ptrs 132 + r := by
  intro r
  induction r with
  | zero =>
    intro t b u
    refine ⟨fun z => ?_, rfl, rfl, rfl, rfl, fun q _ _ _ => rfl, by simp [u, coinRun], by simp [u, coinRun]⟩
    simp only [u, coinRun]; rw [if_neg (by omega)]
  | succ r ih =>
    intro t b u
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := coinStep_facts t ((b 0 : ℕ) : ℤ)
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih (coinStep t ((b 0 : ℕ) : ℤ)) (Fin.tail b)
    have hu : u = coinRun r (coinStep t ((b 0 : ℕ) : ℤ)) (Fin.tail b) := rfl
    rw [hu]
    refine ⟨fun z => ?_, by rw [i2, a2], by rw [i3, a3], by rw [i4, a4], by rw [i5, a5],
      fun q h1 h2 h3 => by rw [i6 q h1 h2 h3, a6 q h1 h2 h3], by rw [i7, a7]; push_cast; ring,
      by rw [i8, a8]; push_cast; ring⟩
    rw [i1 z, a8, a1]
    by_cases hz : t.core.ptrs 132 + 1 ≤ z ∧ z < t.core.ptrs 132 + 1 + r
    · rw [if_pos hz, if_pos (by push_cast; omega), bitAt_tail b _ (by omega)]
      congr 1; ring
    · rw [if_neg hz]
      by_cases h0 : z = t.core.ptrs 132
      · rw [h0, Function.update_self, if_pos (by push_cast; omega), sub_self, bitAt_zero]
      · rw [Function.update_of_ne h0, if_neg (by push_cast; omega)]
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
namespace LindbladStructLearn.Mach.Seg
open scoped BigOperators
lemma segs_val {T : ℕ} (L : Fin T → ℕ) (b : Fin (∑ g, L g) → Fin 2) (g : Fin T) (i : Fin (L g)) :
    segs L b g i = b ⟨∑ g' : Fin g, L (Fin.castLE g.2.le g') + i, by
      have := (finSigmaFinEquiv (m := T) (n := L) ⟨g, i⟩).isLt
      rwa [finSigmaFinEquiv_apply] at this⟩ := by
  simp only [segs]; congr 1; apply Fin.ext; simp
end LindbladStructLearn.Mach.Seg
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma bitOff_eq_Wst (k BG BG' m : ℕ) : bitOff k BG BG' m = Wst k BG BG' 0 m := by
  unfold bitOff Wst; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
open LindbladStructLearn.Rec (Kc)
variable {n k : ℕ}
lemma bBit_succ (n k BG BG' : ℕ) (ml : ℕ → ℕ) (b0 : ℤ) (hml : ∀ l, 1 ≤ ml l) (g : ℕ) :
    bBit n k BG BG' ml b0 (g + 1) = bBit n k BG BG' ml b0 g + bbits n k BG BG' (lv ml g + 1) := by
  have hg := g_eq ml g hml
  have hlt := ix_lt ml hml g
  by_cases hc : ix ml g + 1 < ml (lv ml g + 1)
  · have e : g + 1 = cumL ml (lv ml g) + (ix ml g + 1) := by omega
    unfold bBit
    rw [e, lv_eq ml hml _ _ hc, ix_eq ml hml _ _ hc]
    push_cast; ring
  · have e : g + 1 = cumL ml (lv ml g + 1) + 0 := by rw [cumL_succ]; omega
    have h0 : 0 < ml (lv ml g + 1 + 1) := hml _
    unfold bBit
    rw [e, lv_eq ml hml _ 0 h0, ix_eq ml hml _ 0 h0, bitBase_succ]
    have : ix ml g + 1 = ml (lv ml g + 1) := by omega
    push_cast
    rw [show ((ml (lv ml g + 1) : ℕ) : ℤ) = (ix ml g : ℤ) + 1 by rw [← this]; push_cast; ring]
    ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
open LindbladStructLearn.Rec (Kc)
variable {n k : ℕ}
lemma bBit_eq (n k BG BG' : ℕ) (ml : ℕ → ℕ) (b0 : ℤ) (hml : ∀ l, 1 ≤ ml l) (g : ℕ) :
    bBit n k BG BG' ml b0 g = b0 + ∑ g' ∈ Finset.range g, (bbits n k BG BG' (lv ml g' + 1) : ℤ) := by
  induction g with
  | zero =>
    have h0 : 0 < ml (0 + 1) := hml _
    have e : (0 : ℕ) = cumL ml 0 + 0 := by simp [cumL]
    unfold bBit; rw [e, lv_eq ml hml 0 0 h0, ix_eq ml hml 0 0 h0]; simp [bitBase, cumL]
  | succ g ih => rw [bBit_succ n k BG BG' ml b0 hml, ih, Finset.sum_range_succ]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
open LindbladStructLearn.Rec (Kc)
variable {n k : ℕ}
lemma bbits_eq (n k BG BG' ℓ : ℕ) : bbits n k BG BG' ℓ = 2 * n + Wst k BG BG' 0 ℓ := by
  unfold bbits; rw [bitOff_eq_Wst]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
open LindbladStructLearn.Rec (Kc)
variable {n k : ℕ}
set_option maxHeartbeats 16000000 in
theorem roundV_segs (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (x : Idx n k → ℂ) {P : RParams} {h : 0 < P.teta}
    (hm : 0 < P.m) {s y v0 : MState} (L : Lay n k (Kc k n) P h s y v0) (b : Fin (Gbits n k P h v0) → Fin 2)
    (jr : ℕ) :
    roundV hn d0 x P h s v0 (afterCoins y (Gbits n k P h v0) b).intMem jr =
      ∑ g : Fin (cumL (mlev P.m) (P.Gam h)),
        Yblk x (machTab hn d0 v0 s.intMem (s.core.ptrs 12) (Kc k n)) (maxbp v0 n + 3) (maxbp v0 n)
          (Rec.pairOf n k (Rec.Dseq k n jr)) (lv (mlev P.m) g + 1) (flev P.t P.m (lv (mlev P.m) g + 1))
          (segs (segL n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m) _)
            (fun i => b (Fin.cast (Gbits_eq n k P h hm v0).symm i)) g) := by
  set BG := maxbp v0 n + 3 with hBG
  set BG' := maxbp v0 n with hBG'
  set ml := mlev P.m with hml
  set T := cumL ml (P.Gam h) with hT
  set Lg := segL n k BG BG' ml T with hLg
  have hmlp : ∀ l, 1 ≤ ml l := mlev_pos P hm
  obtain ⟨c1, -, -, -, -, -, -, -⟩ := coinRun_facts (Gbits n k P h v0) y b
  have y132 := L.q132
  unfold roundV
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  have hGT := Gbits_eq n k P h hm v0
  have hoffe : ((∑ g' : Fin g, Lg (Fin.castLE g.2.le g') : ℕ) : ℤ) =
      ∑ g' ∈ Finset.range (g : ℕ), (bbits n k BG BG' (lv ml g' + 1) : ℤ) := by
    have e1 : ∀ g' : Fin g, Lg (Fin.castLE g.2.le g') = bbits n k BG BG' (lv ml g' + 1) := fun g' => by
      simp only [hLg, segL, Fin.val_castLE]; rw [bbits_eq]
    rw [Finset.sum_congr rfl (fun g' _ => e1 g'),
      Fin.sum_univ_eq_sum_range (fun i => bbits n k BG BG' (lv ml i + 1)) g]
    push_cast; rfl
  have hbo := bBit_eq n k BG BG' ml (celj v0 n + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1) hmlp g
  have key : ∀ i : ℕ, i < 2 * n + Wst k BG BG' 0 (lv ml g + 1) →
      (afterCoins y (Gbits n k P h v0) b).intMem
        (bBit n k BG BG' ml (celj v0 n + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1) g + i) =
      bitsN (segs Lg (fun i => b (Fin.cast hGT.symm i)) g) i := by
    intro i hi
    have hlt := (finSigmaFinEquiv (m := T) (n := Lg) ⟨g, ⟨i, hi⟩⟩).isLt
    rw [finSigmaFinEquiv_apply] at hlt
    simp only at hlt
    have hGT' : Gbits n k P h v0 = ∑ i, Lg i := hGT
    show (coinRun _ y b).intMem _ = _
    rw [c1, y132, hbo, ← hoffe]
    generalize hS : (∑ g' : Fin g, Lg (Fin.castLE g.2.le g')) = S at hlt ⊢
    rw [if_pos (by rw [hGT']; constructor <;> omega)]
    unfold bitAt bitsN
    rw [dif_pos (by rw [hGT']; constructor <;> omega), dif_pos (show i < Lg g from hi), segs_val]
    have e : ((celj v0 n + 3 * ↑(P.Gam h) + 2 + ↑k * (↑(P.Gam h) + 1) + 1 + (S : ℤ) + (i : ℤ) -
        (celj v0 n + 3 * ↑(P.Gam h) + 2 + ↑k * (↑(P.Gam h) + 1) + 1)).toNat) = S + i := by omega
    simp only [e, hS]
    rfl
  rw [blkVal_dec x _ BG BG' _ _ _ _ _ (segs Lg (fun i => b (Fin.cast hGT.symm i)) g) key]
  rfl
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
open LindbladStructLearn.Rec (Kc)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (x : Idx n k → ℂ) {P : RParams} {h : 0 < P.teta}
    (hm : 0 < P.m) {s y v0 : MState} (L : Lay n k (Kc k n) P h s y v0) (b : Fin (Gbits n k P h v0) → Fin 2)
    (jr : ℕ),
    roundV hn d0 x P h s v0 (afterCoins y (Gbits n k P h v0) b).intMem jr =
      ∑ g : Fin (cumL (mlev P.m) (P.Gam h)),
        Yblk x (machTab hn d0 v0 s.intMem (s.core.ptrs 12) (Kc k n)) (maxbp v0 n + 3) (maxbp v0 n)
          (Rec.pairOf n k (Rec.Dseq k n jr)) (lv (mlev P.m) g + 1) (flev P.t P.m (lv (mlev P.m) g + 1))
          (segs (segL n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m) _)
            (fun i => b (Fin.cast (Gbits_eq n k P h hm v0).symm i)) g) :=
  @LindbladStructLearn.Mach.B.roundV_segs
end LindbladStructLearn.Mach.B
