-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.blockE_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:07.391094+00:00
-- url     : https://prove2.me/submissions/46b6f43f-2c07-4809-9263-1970ed066ccc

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
import Theorems.hex_45.hex_bc.Thm_LindbladStructLearn_Mach_B_steps_loop
import Theorems.hex_de.hex_4e.Thm_LindbladStructLearn_Mach_B_blockHead
import Theorems.hex_fb.hex_20.Thm_LindbladStructLearn_Mach_B_blockTail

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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_mul {n : ℕ} (a b : Fin n → Op Bool) :
    tens a * tens b = tens (fun i => a i * b i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_trace {n : ℕ} (a : Fin n → Op Bool) :
    (tens a).trace = ∏ i, (a i).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma ntr_tens {n : ℕ} (a : Fin n → Op Bool) :
    ntr (tens a) = ∏ i, (a i).trace / 2 := by
  rw [ntr, tens_trace, Finset.prod_div_distrib]
  simp
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliMatrix_eq_tens {n : ℕ} (p : Pauli n) :
    pauliMatrix p = tens (fun i => onePauli (p i)) := rfl
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma trace_onePauli_mul (a c : Fin 4) :
    (onePauli a * onePauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [onePauli, Matrix.trace, Matrix.mul_apply] <;> norm_num
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_support_iff (p : Pauli n) (i : Fin n) : i ∈ support p ↔ p i ≠ 0 := by
  simp [support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_self (x : Fin 4) : letterMul x x = 0 := by
  fin_cases x <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma not_mem_support_iff (p : Pauli n) (i : Fin n) : i ∉ support p ↔ p i = 0 := by
  simp [support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma restrict_support_sub (S : Finset (Fin n)) (Q : Pauli n) : support (restrict S Q) ⊆ S := by
  intro i hi
  rw [mem_support_iff] at hi
  by_contra h
  exact hi (by simp [restrict, h])
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_paulisOn_restrict (S : Finset (Fin n)) (A : Pauli n) : restrict S A ∈ paulisOn S := by
  simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact restrict_support_sub S A
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliProd_mem (S : Finset (Fin n)) (P Q : Pauli n) (hP : support P ⊆ S) (hQ : support Q ⊆ S) :
    support (pauliProd P Q) ⊆ S := by
  intro i hi
  rw [mem_support_iff] at hi
  by_contra h
  apply hi
  have h1 := (not_mem_support_iff P i).1 (fun x => h (hP x))
  have h2 := (not_mem_support_iff Q i).1 (fun x => h (hQ x))
  simp [pauliProd, h1, h2, letterMul_self]
end LindbladStructLearn.AAux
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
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
lemma memOff_succ (k BG BG' s : ℕ) : memOff k BG BG' (s + 1) = memOff k BG BG' s + (bsv k s + BG + BG' + 8) := by
  unfold memOff; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma support_pauliProd (P Q : Pauli n) : support (pauliProd P Q) ⊆ support P ∪ support Q := by
  intro i hi
  rw [mem_support_iff] at hi
  rw [Finset.mem_union, mem_support_iff, mem_support_iff]
  by_contra h
  push Not at h
  apply hi
  simp [pauliProd, h.1, h.2, letterMul_self]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma support_adjTermPauli (b : Pauli n × Pauli n) (Q : Pauli n) :
    support (adjTermPauli b Q) ⊆ support Q ∪ pairSupport b := by
  intro i hi
  have h1 := support_pauliProd _ _ hi
  rw [Finset.mem_union] at h1 ⊢
  rcases h1 with h1 | h1
  · have h2 := support_pauliProd _ _ h1
    rw [Finset.mem_union] at h2
    rcases h2 with h2 | h2
    · right; exact Finset.mem_union_right _ h2
    · left; exact h2
  · right; exact Finset.mem_union_left _ h1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma newSites_nodup (L : List (Fin n)) (b : Idx n k) : (newSites L b).Nodup :=
  (Finset.sort_nodup _ _).filter _
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma newSites_length (L : List (Fin n)) (b : Idx n k) : (newSites L b).length ≤ (pairSupport b.1).card :=
  (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma stepR_good (x : Idx n k → ℂ) (D : Tables n k) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (h : GoodSt σ) (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) :
    GoodSt (stepR x D σ ω) ∧ (stepR x D σ ω).2.2.length ≤ σ.2.2.length + k := by
  obtain ⟨c, Q, L⟩ := σ
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hl : ¬ L.length = 0 := by simpa using h1
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · exact ⟨⟨h1, h2, h3⟩, by simp⟩
  · simp only
    set b := D.e (L.get ⟨(ω.1 % 2 ^ D.bsel L.length) % L.length, _⟩) u
    refine ⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩
    · refine List.Nodup.append h2 (newSites_nodup L b) ?_
      intro a ha hb'
      simp [newSites] at hb'
      exact hb'.2 ha
    · intro i hi
      have := support_adjTermPauli b.1 Q hi
      rw [List.toFinset_append, Finset.mem_union]
      rcases Finset.mem_union.1 this with h | h
      · exact Or.inl (h3 h)
      · by_cases hiL : i ∈ L
        · exact Or.inl (List.mem_toFinset.2 hiL)
        · right; rw [List.mem_toFinset]; simp [newSites, h, hiL]
    · rw [List.length_append]
      have := (newSites_length L b).trans (hk b)
      omega
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length c0 Q0 sitesL)
variable {n k : ℕ}
lemma stepR_good (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (h : GoodSt σ) (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) :
    GoodSt (stepR x D s σ ω) ∧ (stepR x D s σ ω).2.2.length ≤ σ.2.2.length + k := by
  obtain ⟨c, Q, L⟩ := σ
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hl : ¬ L.length = 0 := by simpa using h1
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · exact ⟨⟨h1, h2, h3⟩, by simp⟩
  · simp only
    set b := D.e (L.get ⟨ω.1 % L.length, _⟩) u
    refine ⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩
    · refine List.Nodup.append h2 (newSites_nodup L b) ?_
      intro a ha hb'
      simp [newSites] at hb'
      exact hb'.2 ha
    · intro i hi
      have := support_adjTermPauli b.1 Q hi
      rw [List.toFinset_append, Finset.mem_union]
      rcases Finset.mem_union.1 this with h | h
      · exact Or.inl (h3 h)
      · by_cases hiL : i ∈ L
        · exact Or.inl (List.mem_toFinset.2 hiL)
        · right; rw [List.mem_toFinset]; simp [newSites, h, hiL]
    · rw [List.length_append]
      have := (newSites_length L b).trans (hk b)
      omega
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
lemma st0_good (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (ρ : Pauli n) : GoodSt (st0 P ρ) := by
  have hS : (sitesL P).toFinset = pairSupport P := by simp [sitesL]
  have hR : restrict (pairSupport P) ρ ∈ paulisOn (pairSupport P) := mem_paulisOn_restrict _ _
  show sitesL P ≠ [] ∧ (sitesL P).Nodup ∧ support (Q0 P (restrict (pairSupport P) ρ)) ⊆ (sitesL P).toFinset
  refine ⟨?_, Finset.sort_nodup _ _, ?_⟩
  · intro h
    have : pairSupport P = ∅ := by rw [← hS, h]; rfl
    apply hP0
    funext i; by_contra hi
    have : i ∈ pairSupport P := Finset.mem_union_left _ (by simpa [support] using hi)
    simp_all
  · rw [hS]
    simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    exact pauliProd_mem _ _ _ (pauliProd_mem _ _ _ Finset.subset_union_right hR) Finset.subset_union_left
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
lemma pathF_good (x : Idx n k → ℂ) (D : U.Tables n k) (s0 : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × ℕ)
    (σ : ℂ × Pauli n × List (Fin n)) (h : GoodSt σ) (m : ℕ) :
    GoodSt (pathF x D s0 ω m σ) ∧ (pathF x D s0 ω m σ).2.2.length ≤ σ.2.2.length + k * m := by
  induction m with
  | zero => exact ⟨h, by simp [pathF]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := U.stepR_good x D (s0 + m) (pathF x D s0 ω m σ) (ω m) ih.1 (fun b => b.2.2)
    exact ⟨h1, by simp only [pathF]; rw [Nat.mul_succ]; omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
lemma TabE_of' (k : ℕ) (y y' : MState) (h : TabE k y) (hi : ∀ z, 0 ≤ z → z < 36 → y'.intMem z = y.intMem z)
    (hp : ∀ p, p = 46 ∨ p = 170 ∨ p = 171 ∨ p = 47 ∨ p = 11 ∨ p = 10 ∨ p = 45 → y'.core.ptrs p = y.core.ptrs p) :
    TabE k y' := by
  have ht : Tab y'.intMem := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    rw [hi _ (by positivity) (by push_cast; omega), hi _ (by positivity) (by push_cast; omega)]
    exact h.tab a b
  exact ⟨ht, by rw [hp 46 (by omega)]; exact h.p46, by rw [hp 170 (by omega)]; exact h.p170,
    by rw [hp 171 (by omega)]; exact h.p171, by rw [hp 47 (by omega)]; exact h.p47,
    by rw [hp 11 (by omega)]; exact h.p11, by rw [hp 10 (by omega)]; exact h.p10, by rw [hp 45 (by omega)]; exact h.p45⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.AAux LindbladStructLearn.FourierAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL)
variable {n k : ℕ}
lemma ntr_pauli_eq (Q R : Pauli n) : ntr (pauliMatrix Q * pauliMatrix R) = if Q = R then 1 else 0 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens]
  simp only [trace_onePauli_mul]
  by_cases h : Q = R
  · rw [if_pos h]; subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, Q i ≠ R i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.AAux LindbladStructLearn.FourierAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL)
variable {n k : ℕ}
lemma pathF_prefix (x : Idx n k → ℂ) (D : U.Tables n k) (s0 : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × ℕ)
    (σ : ℂ × Pauli n × List (Fin n)) (m : ℕ) : ∃ M, (pathF x D s0 ω m σ).2.2 = σ.2.2 ++ M := by
  induction m with
  | zero => exact ⟨[], by simp [pathF]⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih
    simp only [pathF]
    unfold U.stepR
    split_ifs with h
    · exact ⟨M, hM⟩
    · simp only
      split
      · exact ⟨M, hM⟩
      · have aux : ∀ L X : List (Fin n), L = σ.2.2 ++ M → ∃ M', L ++ X = σ.2.2 ++ M' :=
          fun L X h => ⟨M ++ X, by rw [h, List.append_assoc]⟩
        exact aux _ _ hM
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma blockE_eq : blockE = .seq (ild 164 163) (.seq (rld 82 163) (.seq (pcp 165 163) (.seq (pin 165)
    (.seq (pad 166 165 0) (.seq (ps 167 0) (.seq (ps 168 0) (.seq (ps 172 0) (.seq (pcp 173 160) (.seq (pin 173)
    (.seq (.loop 169 172 initBody) (.seq (ipow 168 83 84) (.seq (pcp 185 156) (.seq (ps 225 0)
    (.seq (.loop 164 225 stepE) blkTail)))))))))))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
lemma SCtx_of2 {NC LB BPJ CB A72 A133 : ℤ} {BG BG' : ℕ} {y t : MState} (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y)
    (hp : ∀ p, p < 163 ∨ p = 170 ∨ p = 171 ∨ p = 201 ∨ p = 205 ∨ p = 224 → t.core.ptrs p = y.core.ptrs p)
    (hi : ∀ z, 0 ≤ z → z < 36 → t.intMem z = y.intMem z) : SCtx n k NC LB BPJ CB A72 A133 BG BG' t where
  tab := TabE_of' k y t hS.tab hi (fun p h => hp p (by omega))
  p52 := by rw [hp 52 (by omega)]; exact hS.p52
  p53 := by rw [hp 53 (by omega)]; exact hS.p53
  p70 := by rw [hp 70 (by omega)]; exact hS.p70
  p71 := by rw [hp 71 (by omega)]; exact hS.p71
  p72 := by rw [hp 72 (by omega)]; exact hS.p72
  p73 := by rw [hp 73 (by omega)]; exact hS.p73
  p133 := by rw [hp 133 (by omega)]; exact hS.p133
  p79 := by rw [hp 79 (by omega)]; exact hS.p79
  p78 := by rw [hp 78 (by omega)]; exact hS.p78
  p43 := by rw [hp 43 (by omega)]; exact hS.p43
  p201 := by rw [hp 201 (by omega)]; exact hS.p201
  p205 := by rw [hp 205 (by omega)]; exact hS.p205
  p18 := by rw [hp 18 (by omega)]; exact hS.p18
  p224 := by rw [hp 224 (by omega)]; exact hS.p224
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
lemma memOff_mono (k BG BG' : ℕ) {s t : ℕ} (h : s ≤ t) : memOff k BG BG' s ≤ memOff k BG BG' t :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
set_option maxHeartbeats 16000000 in
lemma blockE_run (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ)
    (P : Pauli n × Pauli n) (hP1 : P.1 ≠ 0) (hPk : (pairSupport P).card ≤ k) (ρ : Pauli n) (y : MState)
    (rec blk st0' bp0 : ℤ) (ℓ : ℕ) (f : ℝ) (siteP : ℕ → Fin n) (bits : ℤ → ℤ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (hrec : RecSites k M0 rec P siteP) (hrecRO : ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (rec + i))
    (h0 : y.core.ptrs 0 = n) (h160 : y.core.ptrs 160 = rec) (h163 : y.core.ptrs 163 = blk)
    (h169 : y.core.ptrs 169 = (pairSupport P).card) (h156 : y.core.ptrs 156 = st0')
    (hℓ : M0 blk = ℓ) (hf : y.core.mem blk = f) (hρ : ∀ j : Fin n, M0 (blk + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ))
    (hbRO : ∀ i : ℕ, i < bsz n k BG BG' ℓ → ROr A72 A133 n cap (blk + i))
    (hsteps : ∀ s < ℓ, StepAt M0 bits BG BG' (blk + 1 + n + memOff k BG BG' s) (bp0 + bitOff k BG BG' s) (bsv k s))
    (hST : ∀ s < ℓ, M0 (st0' + 2 * s) = bsv k s ∧ ROr A72 A133 n cap (st0' + 2 * s))
    (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s)
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133) (hcap : k + k * ℓ ≤ cap) :
    let σℓ := pathF x D 0 (omBlk k BG BG' bits bp0) ℓ (U.st0 P ρ)
    Runs blockE y (BlockOut n y M0 A72 A133 cap
      ((f : ℂ) * (σℓ.1 * ntr (pauliMatrix σℓ.2.1 * pauliMatrix (restrict (pairSupport P) ρ))))
      (blk + bsz n k BG BG' ℓ)) (blkCost k ℓ) := by
  intro σℓ
  have hlen0 : (U.st0 P ρ).2.2.length ≤ k := by
    show (sitesL P).length ≤ k; rw [show (sitesL P).length = (pairSupport P).card from Finset.length_sort _]; exact hPk
  rw [blockE_eq]
  unfold blkCost
  refine blockHead M0 cap NC LB BPJ CB A72 A133 BG BG' P hP1 hPk ρ y rec blk st0' ℓ f siteP hS hfr hclean hrec hrecRO
    h0 h160 h163 h169 h156 hℓ hf hρ (fun i hi => hbRO i (by unfold bsz; omega)) hA72 hA
    (by have := Nat.zero_le (k * ℓ); omega) _ _ _ (fun y1 hy1 => ?_)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := hy1
  have hS1 : SCtx n k NC LB BPJ CB A72 A133 BG BG' y1 := SCtx_of2 hS (fun p hp => e6 p (by omega))
    (fun z h0 h36 => by rw [e2 z (by unfold ROr; left; omega), hfr z (by unfold ROr; left; omega)])
  have hT1 : TabsAt D x M0 y1.core.mem NC LB BPJ CB (ROr A72 A133 n cap) := by rw [e3]; exact hT
  have hsteps' := steps_loop D x M0 cap NC LB BPJ CB A72 A133 BG BG' ℓ (U.st0 P ρ) y1 bits (blk + 1 + n) bp0 st0'
    hS1 e1 e2 hT1 (U.st0_good P hP1 ρ) hlen0 hcap
    (fun s hs => ⟨hsteps s hs, fun i hi => by
      have hm := memOff_mono k BG BG' (show s + 1 ≤ ℓ by omega)
      rw [memOff_succ] at hm
      have := hbRO (1 + n + memOff k BG BG' s + i) (by unfold bsz; omega)
      push_cast at this; rw [show blk + 1 + (n : ℤ) + (memOff k BG BG' s : ℕ) + (i : ℤ) =
        blk + (1 + n + (memOff k BG BG' s : ℕ) + i) by ring]; exact this⟩)
    hST hOK hBG hBG' hbs hA72 hA e7 e9 e10 e11
  refine Runs.seq_pred hsteps' (fun y2 hy2 => ?_) (by omega)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hy2
  obtain ⟨hg1, hg2⟩ := pathF_good x D 0 (omBlk k BG BG' bits bp0) (U.st0 P ρ) (U.st0_good P hP1 ρ) ℓ
  obtain ⟨M, hM⟩ := pathF_prefix x D 0 (omBlk k BG BG' bits bp0) (U.st0 P ρ) ℓ
  have y2p : ∀ p, p < 164 ∨ p = 169 ∨ p = 170 ∨ p = 171 ∨ p = 201 ∨ p = 205 ∨ p = 224 ∨ 225 < p →
      y2.core.ptrs p = y.core.ptrs p := fun p hp => by
    rw [f6 p (by omega), e6 p (by omega)]
  have htail := blockTail A72 A133 P ρ σℓ M y2 blk f1 hM hg1.2.1 hg1.2.2
    (by rw [y2p 72 (by omega)]; exact hS.p72) (by rw [y2p 73 (by omega)]; exact hS.p73)
    (by rw [y2p 133 (by omega)]; exact hS.p133) (by rw [y2p 10 (by omega)]; exact hS.tab.p10) hA
    (by rw [y2p 169 (by omega)]; exact h169) (by rw [f6 165 (by omega)]; exact e8)
    (fun j => by
      have hro := hbRO (1 + (j : ℕ)) (by have := j.isLt; unfold bsz; omega)
      push_cast at hro; rw [← add_assoc] at hro
      rw [f2 _ hro]; exact hρ j)
  have hσ : σℓ = pathF x D 0 (fun m => omDec bits (bp0 + ↑(bitOff k BG BG' m)) (bsv k m) BG BG') ℓ (U.st0 P ρ) := rfl
  have hσl : σℓ.2.2.length = (pathF x D 0 (omBlk k BG BG' bits bp0) ℓ (U.st0 P ρ)).2.2.length := rfl
  refine htail.mono (fun t ht => ?_) (by have := hg2; omega)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := ht
  refine ⟨?_, g2, fun z hz => ?_, by rw [g4, f3, e3], by rw [g5, f4, e4], by rw [g6, f5, e5], fun p hp => ?_, ?_,
    fun q hq => ?_⟩
  · rw [g1, f10 80 (by omega), f10 81 (by omega), e13 80 (by omega) (by omega) (by omega),
      e13 81 (by omega) (by omega) (by omega), f10 82 (by omega), e12, f1.c, ntr_pauli_eq, hσ]
    split_ifs <;> push_cast <;> ring
  · rw [g3 z (by unfold ROr at hz; omega), f2 z hz]
  · rw [g7 p (by omega) (by omega) (by omega), y2p p (by omega)]
  · rw [g8, f7]; unfold bsz; push_cast; ring
  · rw [g9 q (by omega) (by omega) (by omega) (by omega) (by omega), f10 q (by omega),
      e13 q (by omega) (by omega) (by omega)]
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
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ)
    (P : Pauli n × Pauli n) (hP1 : P.1 ≠ 0) (hPk : (pairSupport P).card ≤ k) (ρ : Pauli n) (y : MState)
    (rec blk st0' bp0 : ℤ) (ℓ : ℕ) (f : ℝ) (siteP : ℕ → Fin n) (bits : ℤ → ℤ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (hrec : RecSites k M0 rec P siteP) (hrecRO : ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (rec + i))
    (h0 : y.core.ptrs 0 = n) (h160 : y.core.ptrs 160 = rec) (h163 : y.core.ptrs 163 = blk)
    (h169 : y.core.ptrs 169 = (pairSupport P).card) (h156 : y.core.ptrs 156 = st0')
    (hℓ : M0 blk = ℓ) (hf : y.core.mem blk = f) (hρ : ∀ j : Fin n, M0 (blk + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ))
    (hbRO : ∀ i : ℕ, i < bsz n k BG BG' ℓ → ROr A72 A133 n cap (blk + i))
    (hsteps : ∀ s < ℓ, StepAt M0 bits BG BG' (blk + 1 + n + memOff k BG BG' s) (bp0 + bitOff k BG BG' s) (bsv k s))
    (hST : ∀ s < ℓ, M0 (st0' + 2 * s) = bsv k s ∧ ROr A72 A133 n cap (st0' + 2 * s))
    (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s)
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133) (hcap : k + k * ℓ ≤ cap),
    let σℓ := pathF x D 0 (omBlk k BG BG' bits bp0) ℓ (U.st0 P ρ)
    Runs blockE y (BlockOut n y M0 A72 A133 cap
      ((f : ℂ) * (σℓ.1 * ntr (pauliMatrix σℓ.2.1 * pauliMatrix (restrict (pairSupport P) ρ))))
      (blk + bsz n k BG BG' ℓ)) (blkCost k ℓ) :=
  @LindbladStructLearn.Mach.B.blockE_run
end LindbladStructLearn.Mach.B
