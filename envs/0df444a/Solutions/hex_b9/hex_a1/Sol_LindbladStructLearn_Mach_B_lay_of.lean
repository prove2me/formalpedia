-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.lay_of
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:00.059825+00:00
-- url     : https://prove2.me/submissions/fed98706-db92-4734-b4b9-d019cd224e94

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
lemma lstR_length_le (k : ℕ) (im : ℤ → ℤ) (p i : ℤ) (J : ℕ) : (lstR k im p i J).length ≤ J := by
  unfold lstR
  exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RCSp_mem {q : ℕ} : q ∈ RCSp ↔ q = 55 ∨ q = 57 ∨ q = 58 ∨ q = 59 ∨ q = 74 ∨ q = 76 ∨ q = 78 ∨
    (83 ≤ q ∧ q ≤ 98) := by
  simp only [RCSp, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma celj_succ (v0 : MState) (j : ℕ) : celj v0 (j + 1) = celj v0 j + ncj v0 j := by
  unfold celj; rw [Finset.sum_range_succ]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma celj_mono (v0 : MState) {a b : ℕ} (h : a ≤ b) : celj v0 a ≤ celj v0 b := by
  unfold celj
  have : ∑ i ∈ Finset.range a, (ncj v0 i : ℤ) ≤ ∑ i ∈ Finset.range b, (ncj v0 i : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun i _ _ => by positivity)
  omega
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
lemma rd2Start_intMem (k : ℕ) (w : MState) : (rd2Start k w).intMem = w.intMem := by simp [rd2Start]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rd2Start_mem (k : ℕ) (w : MState) : (rd2Start k w).core.mem = w.core.mem := by simp [rd2Start]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rd2Start_p111 (k : ℕ) (w : MState) : (rd2Start k w).core.ptrs 111 = w.core.ptrs 76 + w.core.ptrs 101 - 1 := by
  simp [rd2Start, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rd2Start_output (k : ℕ) (w : MState) : (rd2Start k w).output = w.output := by simp [rd2Start]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rd2Start_durations (k : ℕ) (w : MState) : (rd2Start k w).durations = w.durations := by simp [rd2Start]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rd2Start_regs (k : ℕ) (w : MState) : (rd2Start k w).core.regs = w.core.regs := by simp [rd2Start]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rd2Start_ptrs (k : ℕ) (w : MState) (q : ℕ) (h : q < 111 ∨ 116 < q) (h48 : q ≠ 48) :
    (rd2Start k w).core.ptrs q = w.core.ptrs q := by
  simp only [rd2Start, ains_pset, ains_pdec, ains_pinc, ains_padd, Function.update_apply]
  repeat rw [if_neg (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- the RD phases only write at or above the level table base `F = p76` -/
lemma rd_frame (n k K : ℕ) (P : RParams) (h : 0 < P.teta) (s y v sT w1 sT2 : MState)
    (hd1 : RD1Post P h (ains (.pointerAdd 79 78 43) (tick sT)) w1)
    (hd2 : rd2Inv n k (2 * maxbp (rcStart v) n + 6) (mlev P.m) (rd2Start k w1) (P.Gam h) sT2)
    (hy : y.intMem = sT2.intMem ∧ y.core.mem = sT2.core.mem) :
    ∀ z, z ≤ sT.core.ptrs 76 → y.intMem z = sT.intMem z ∧ y.core.mem z = sT.core.mem z := by
  intro z hz
  obtain ⟨-, -, d3, -, d5, -, -, -, -, d10⟩ := hd1
  obtain ⟨e1, -, -, -, -, -, -, -, -, -, -, -, e13⟩ := hd2
  have w76 : (ains (.pointerAdd 79 78 43) (tick sT)).core.ptrs 76 = sT.core.ptrs 76 := by
    simp [Function.update_apply]
  have hF := d10 z (fun l h1 h2 => by rw [w76]; omega)
  have h111 := rd2Start_p111 k w1
  rw [d5, d3 76 (by omega), w76] at h111
  have hst : ∀ s' < P.Gam h, z ≠ (rd2Start k w1).core.ptrs 111 + 2 + 2 * s' ∧
      z ≠ (rd2Start k w1).core.ptrs 111 + 3 + 2 * s' := fun s' hs' => by rw [h111]; constructor <;> omega
  rw [hy.1, hy.2, e13 z hst, rd2Start_intMem, hF.1, e1, rd2Start_mem, hF.2]
  constructor <;> simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RBset_mem {q : ℕ} : q ∈ RBset ↔ (50 ≤ q ∧ q ≤ 77) ∨ (80 ≤ q ∧ q ≤ 82) := by
  simp only [RBset, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 32000000 in
theorem lay_of (n k K : ℕ) (P : RParams) (h : 0 < P.teta) (s y : MState) (hs : RStart n k K P s)
    (hy : RPreOut n k K P h s y) : ∃ v0, Lay n k K P h s y v0 := by
  obtain ⟨v, sT, w1, sT2, hv, hrc, hd1, hd2, hy2⟩ := hy
  have hRC := rcPre_of n k K s v hs.pre hv hs.Kpos
  set v0 := rcStart v with hv0
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := hrc
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10⟩ := hy2
  have hRD := rd_frame n k K P h s y v sT w1 sT2 hd1 hd2 ⟨y1, y2⟩
  rw [c10] at hRD
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hd1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := hd2
  -- pointer chains
  have v0p := rcStart_ptrs v
  have vp : ∀ q, q ∉ RBset → v.core.ptrs q = s.core.ptrs q := hv.ptrs
  have wp : ∀ q, q ≠ 79 → (ains (.pointerAdd 79 78 43) (tick sT)).core.ptrs q = sT.core.ptrs q := fun q hq => by
    simp [Function.update_apply, hq]
  have yp : ∀ q, q < 100 → q ≠ 79 → q ≠ 48 → y.core.ptrs q = sT.core.ptrs q := fun q h1 h2 h3 => by
    rw [y6 q (by omega), e5 q (by omega), rd2Start_ptrs k w1 q (by omega) h3, d3 q (by omega), wp q h2]
  have ys : ∀ q, q < 48 → q ∉ RBset → y.core.ptrs q = s.core.ptrs q := fun q a1 a3 => by
    rw [yp q (by omega) (by omega) (by omega), c4 q (by rw [RCSp_mem]; omega),
      v0p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), vp q a3]
  have yv : ∀ q, 48 < q → q < 79 → q ∉ RCSp → y.core.ptrs q = v0.core.ptrs q := fun q a1 a2 a3 => by
    rw [yp q (by omega) (by omega) (by omega), c4 q a3]
  have hp12 := hs.p12
  have vv : ∀ q, q ≠ 55 → q ≠ 57 → q ≠ 58 → q ≠ 59 → q ≠ 74 → q ≠ 78 → v0.core.ptrs q = v.core.ptrs q :=
    fun q a1 a2 a3 a4 a5 a6 => v0p q a1 a2 a3 a4 a5 a6
  have V52 : v0.core.ptrs 52 = recA k (s.core.ptrs 12) K + K := by
    rw [vv 52 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hv.q52]
  have V72 : v0.core.ptrs 72 = v0.core.ptrs 52 + 4 * n := by
    rw [vv 72 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      vv 52 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hv.q72]
  have V73 : v0.core.ptrs 73 = v0.core.ptrs 52 + 5 * n := by
    rw [vv 73 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      vv 52 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hv.q73]
  have V50 : v0.core.ptrs 50 = recA k (s.core.ptrs 12) K := by
    rw [vv 50 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hv.q50]
  have hE0 : (0 : ℤ) ≤ K * (3 * k + 3) := by positivity
  have hnK : (0 : ℤ) ≤ n * K := by positivity
  have hrecA : recA k (s.core.ptrs 12) K = s.core.ptrs 12 + 1 + K * (3 * k + 3) := by unfold recA; ring
  have hF0 : v0.core.ptrs 76 ≤ celj v0 n := by
    have := celj_mono v0 (Nat.zero_le n); simpa [celj] using this
  -- the RC frame on the regions below the cells
  have rcF : ∀ z, (z < v0.core.ptrs 70 ∨ (v0.core.ptrs 72 ≤ z ∧ z < v0.core.ptrs 54 + n * K)) →
      sT.intMem z = v0.intMem z := by
    intro z hz
    have q70' := hRC.q70; have q71' := hRC.q71; have q54' := hRC.q54; have q76' := hRC.q76
    have q77' := hRC.q77
    refine c15 z (fun ⟨h1, h2⟩ => ?_) (fun ⟨h1, h2⟩ => ?_) (fun ⟨h1, h2⟩ => ?_) (fun j' hj' u hu e => ?_)
    · omega
    · omega
    · omega
    · rw [hRC.lb j' hj'] at e
      have : (0 : ℤ) ≤ j' * K := by positivity
      omega
  have q70' := hRC.q70; have q71' := hRC.q71; have q54' := hRC.q54; have q76' := hRC.q76; have q53' := hRC.q53
  have q77' := hRC.q77
  have hFE : recA k (s.core.ptrs 12) K + K + 6 * n + 2 * (n * K) ≤ celj v0 n := by omega
  -- full chain for regions below the BPJ table / in the QA-LST range
  have chain : ∀ z, (z < v0.core.ptrs 70 ∨ (v0.core.ptrs 72 ≤ z ∧ z < v0.core.ptrs 54 + n * K)) →
      y.intMem z = v.intMem z := by
    intro z hz
    rw [(hRD z (by omega)).1, rcF z hz, rcStart_intMem]
  have hvp52 : v.core.ptrs 52 = v0.core.ptrs 52 := (vv 52 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hvp53 : v.core.ptrs 53 = v0.core.ptrs 53 := (vv 53 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hvp54 : v.core.ptrs 54 = v0.core.ptrs 54 := (vv 54 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hvp72 : v.core.ptrs 72 = v0.core.ptrs 72 := (vv 72 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hvp73 : v.core.ptrs 73 = v0.core.ptrs 73 := (vv 73 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hvp50 : v.core.ptrs 50 = recA k (s.core.ptrs 12) K := hv.q50
  have hvp12 : v.core.ptrs 12 = s.core.ptrs 12 := vp 12 (by rw [RBset_mem]; omega)
  have hw76 : (ains (.pointerAdd 79 78 43) (tick sT)).core.ptrs 76 = celj v0 n := by rw [wp 76 (by omega), c10]
  have hx111 : (rd2Start k w1).core.ptrs 111 = celj v0 n + P.Gam h - 1 := by
    rw [rd2Start_p111, d3 76 (by omega), hw76, d5]
  have hsT2_76 : sT2.core.ptrs 76 = celj v0 n := by
    rw [e5 76 (by omega), rd2Start_ptrs k w1 76 (by omega) (by omega), d3 76 (by omega), hw76]
  have hNjv : ∀ j < n, Nj v0 j = (lstR k s.intMem (s.core.ptrs 12) j K).length := by
    intro j hj; unfold Nj
    rw [rcStart_intMem, ← hvp52, hv.cnt j (by positivity) (by exact_mod_cast hj)]; simp
  have hlbv : ∀ j < n, Lj v0 j = v0.core.ptrs 54 + j * K := hRC.lb
  have hq47 : y.core.ptrs 47 = 4 := by
    rw [yp 47 (by omega) (by omega) (by omega), c4 47 (by rw [RCSp_mem]; omega),
      v0p 47 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), vp 47 (by rw [RBset_mem]; omega)]
    exact hs.p47
  refine ⟨v0, {
    q0 := by rw [ys 0 (by omega) (by rw [RBset_mem]; omega)]; exact hs.pre.p0
    q10 := by rw [ys 10 (by omega) (by rw [RBset_mem]; omega)]; exact hs.pre.p10
    q11 := by rw [ys 11 (by omega) (by rw [RBset_mem]; omega)]; exact hs.p11
    q12 := ys 12 (by omega) (by rw [RBset_mem]; omega)
    q14 := by rw [ys 14 (by omega) (by rw [RBset_mem]; omega)]; exact hs.pre.p14
    q18 := by rw [ys 18 (by omega) (by rw [RBset_mem]; omega)]; exact hs.pre.p18
    q43 := by rw [ys 43 (by omega) (by rw [RBset_mem]; omega)]; exact hs.p43
    q45 := by rw [ys 45 (by omega) (by rw [RBset_mem]; omega)]; exact hs.p45
    q46 := by rw [ys 46 (by omega) (by rw [RBset_mem]; omega)]; exact hs.pre.p46
    q47 := hq47
    q50 := by rw [yv 50 (by omega) (by omega) (by rw [RCSp_mem]; omega), V50]
    v52 := V52
    v53 := q53'
    v70 := q70'
    v71 := q71'
    v72 := V72
    v73 := V73
    v54 := q54'
    v77 := q77'
    v76 := q76'
    q52 := yv 52 (by omega) (by omega) (by rw [RCSp_mem]; omega)
    q53 := yv 53 (by omega) (by omega) (by rw [RCSp_mem]; omega)
    q70 := yv 70 (by omega) (by omega) (by rw [RCSp_mem]; omega)
    q71 := yv 71 (by omega) (by omega) (by rw [RCSp_mem]; omega)
    q72 := yv 72 (by omega) (by omega) (by rw [RCSp_mem]; omega)
    q73 := yv 73 (by omega) (by omega) (by rw [RCSp_mem]; omega)
    q76 := by rw [yp 76 (by omega) (by omega) (by omega), c10]
    q78 := by rw [yp 78 (by omega) (by omega) (by omega), c11]
    q79 := by
      rw [y6 79 (by omega), e5 79 (by omega), rd2Start_ptrs k w1 79 (by omega) (by omega), d3 79 (by omega)]
      simp [Function.update_apply, c11]
      rw [c4 43 (by rw [RCSp_mem]; omega), v0p 43 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        vp 43 (by rw [RBset_mem]; omega), hs.p43]
    q101 := by rw [y6 101 (by omega), e5 101 (by omega), rd2Start_ptrs k w1 101 (by omega) (by omega), d5]
    q113 := by rw [y6 113 (by omega), e9]
    q130 := y10
    q133 := by rw [y7, hsT2_76]
    q132 := by rw [y8, hsT2_76]
    q137 := by rw [y9, hsT2_76]
    low := fun z hz => by
      rw [chain z (by left; omega), hv.low z (by rw [hvp50]; exact hz)]
    flag := fun j hj => by
      have h1 := hv.flag j hj
      rw [hvp50] at h1
      rw [chain (recA k (s.core.ptrs 12) K + j) (by left; omega), h1]
    nc := fun j hj => by
      have h1 := hv.cnt j (by positivity) (by exact_mod_cast hj)
      rw [hvp52] at h1
      rw [chain (v0.core.ptrs 52 + j) (by left; omega), h1, hNjv j hj]
    nl := hNjv
    lbv := fun j hj => by
      rw [chain (v0.core.ptrs 53 + j) (by left; omega)]; unfold Lj; rw [rcStart_intMem]
    lbe := hlbv
    lst := fun j hj u hu => by
      have hu' : u < (lstR k s.intMem (s.core.ptrs 12) j K).length := by rw [← hNjv j hj]; exact hu
      have hj' : (j : ℤ) * K + u < n * K := by
        have : (u : ℤ) < K := by
          have := lstR_length_le k s.intMem (s.core.ptrs 12) j K; omega
        have : ((j : ℤ) + 1) * K ≤ n * K := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
        linarith
      have h1 := (hv.lst j (by positivity) (by exact_mod_cast hj) u hu').1
      rw [hvp54] at h1
      have hjK : (0 : ℤ) ≤ j * K := by positivity
      rw [hlbv j hj, chain (v0.core.ptrs 54 + j * K + u) (by right; constructor <;> omega), h1]
      rfl
    bp := fun j hj => by
      rw [(hRD _ (by omega)).1, (c12 j hj).1]
    cb := fun j hj => by
      rw [(hRD _ (by omega)).1, (c12 j hj).2]
    cell := fun j hj c hc => by
      have := celj_mono v0 (show j + 1 ≤ n by omega)
      rw [celj_succ] at this
      rw [(hRD _ (by omega)).1, c13 j hj c hc]
    qa := fun i hi => by
      have h1 := hv.qa i (by positivity) (by exact_mod_cast hi)
      rw [hvp72, hvp73] at h1
      rw [chain (v0.core.ptrs 72 + i) (by right; constructor <;> omega),
        chain (v0.core.ptrs 73 + i) (by right; constructor <;> omega)]
      exact h1
    lt := fun l h1 h2 => by
      rw [y1, e13 _ (fun s' hs' => by rw [hx111]; constructor <;> omega), rd2Start_intMem, ← hw76]
      exact (d9 l h1 h2).1
    st := fun j hj => by
      have := e12 j hj
      rw [hx111] at this
      rw [y1]
      constructor
      · rw [show celj v0 n + (P.Gam h : ℤ) + 1 + 2 * j = celj v0 n + P.Gam h - 1 + 2 + 2 * j by ring]; exact this.1
      · rw [show celj v0 n + (P.Gam h : ℤ) + 1 + 2 * j + 1 = celj v0 n + P.Gam h - 1 + 3 + 2 * j by ring]
        exact this.2
    mlow := fun z hz => by
      rw [(hRD z (by omega)).2, c17 z (fun j' hj' u hu => by
        rw [hlbv j' hj']; have : (0 : ℤ) ≤ j' * K := by positivity
        omega), rcStart_mem, hv.mem]
    pt := fun j hj u hu => by
      have hj' : Lj v0 j + u < celj v0 n := by
        rw [hlbv j hj]
        have : (u : ℤ) < K := by
          have := lstR_length_le k s.intMem (s.core.ptrs 12) j K; rw [hNjv j hj] at hu; omega
        have : ((j : ℤ) + 1) * K ≤ n * K := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
        linarith
      rw [(hRD _ hj'.le).2, c16 j hj u hu]
    ltr := fun l h1 h2 => by
      rw [y2, e1, rd2Start_mem, ← hw76]; exact (d9 l h1 h2).2
    r50 := by rw [y3, e2, rd2Start_regs]; exact d7
    out := by
      rw [y4, e3, rd2Start_output, d1]
      show sT.output = _
      rw [c1]; simp [hv0, rcStart]; exact hv.output
    dur := by
      rw [y5, e4, rd2Start_durations, d2]
      show sT.durations = _
      rw [c2]; simp [hv0, rcStart]; exact hv.durations
    v0lst := fun j hj u hu => by
      have hu' : u < (lstR k s.intMem (s.core.ptrs 12) j K).length := by rw [← hNjv j hj]; exact hu
      have h1 := (hv.lst j (by positivity) (by exact_mod_cast hj) u hu').1
      rw [hvp54] at h1
      rw [rcStart_intMem, hlbv j hj, h1]
      rfl
    v0m := by rw [rcStart_mem, hv.mem] }⟩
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
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Mach.CW
theorem _root_.solution :
    ∀ (n k K : ℕ) (P : RParams) (h : 0 < P.teta) (s y : MState) (hs : RStart n k K P s)
    (hy : RPreOut n k K P h s y),
    ∃ v0, Lay n k K P h s y v0 :=
  @LindbladStructLearn.Mach.B.lay_of
end LindbladStructLearn.Mach.B
