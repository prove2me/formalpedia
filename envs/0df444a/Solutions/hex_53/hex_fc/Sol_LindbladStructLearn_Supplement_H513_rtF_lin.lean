-- Prove2me | solution 1 for LindbladStructLearn.Supplement.H513.rtF_lin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:52:42.030398+00:00
-- url     : https://prove2.me/submissions/306f879b-5761-4488-ac48-d09be7d7c3e1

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
import Theorems.hex_d5.hex_d9.Thm_LindbladStructLearn_Mach_U_level_expect
import Theorems.hex_00.hex_a6.Thm_LindbladStructLearn_Mach_U_level_norm
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail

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
lemma onePauli_zero : onePauli 0 = 1 := by
  ext x y; cases x <;> cases y <;> simp [onePauli]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma trace_onePauli_mul (a c : Fin 4) :
    (onePauli a * onePauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [onePauli, Matrix.trace, Matrix.mul_apply] <;> norm_num
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma twirl (M : Op Bool) :
    ∑ r : Fin 4, onePauli r * M * onePauli r = (2 * M.trace) • (1 : Op Bool) := by
  ext x y
  simp only [Fin.sum_univ_four, Matrix.add_apply]
  cases x <;> cases y <;>
    simp [onePauli, Matrix.mul_apply, Matrix.trace] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma paulisOn_eq_piFinset {n : ℕ} (S : Finset (Fin n)) :
    paulisOn S = Fintype.piFinset (fun i => if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) := by
  ext R
  rw [paulisOn, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and, support, Finset.subset_iff, Finset.mem_filter]
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, if_false, Finset.mem_singleton]
      by_contra hR
      exact hi (h hR)
  · intro h i hi
    by_contra hiS
    have := h i
    simp [hiS] at this
    exact hi this
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliAvg_prod {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin 4 → ℂ) :
    pauliAvg S (fun R => ∏ i, f i (R i)) =
      ∏ i, (if i ∈ S then (∑ r, f i r) / 4 else f i 0) := by
  rw [pauliAvg, paulisOn_eq_piFinset, ← Finset.prod_univ_sum]
  have h4 : (4 : ℂ) ^ S.card = ∏ i, (if i ∈ S then (4 : ℂ) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h4, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ S <;> simp [hi]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma onePauli_mul (a b : Fin 4) :
    onePauli a * onePauli b = letterPhase a b • onePauli (letterMul a b) := by
  ext x y
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;>
    simp [onePauli, letterPhase, letterMul, Matrix.mul_apply]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tens_smul (c : Fin n → ℂ) (a : Fin n → Op Bool) :
    tens (fun i => c i • a i) = (∏ i, c i) • tens a := by
  ext x y
  simp [tens, Finset.prod_mul_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_mul (P Q : Pauli n) :
    pauliMatrix P * pauliMatrix Q = pauliPhase P Q • pauliMatrix (pauliProd P Q) := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul]
  simp_rw [onePauli_mul]
  rw [tens_smul]
  rfl
end LindbladStructLearn.AAux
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_zero : pauliMatrix (0 : Pauli n) = 1 := by
  rw [pauliMatrix_eq_tens]
  simp only [Pi.zero_apply, onePauli_zero]
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliAvg_sub (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R - g R) = pauliAvg S f - pauliAvg S g := by
  simp [pauliAvg, Finset.sum_sub_distrib, sub_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ntr_add (A B : Op (Qubits n)) : ntr (A + B) = ntr A + ntr B := by
  simp [ntr, Matrix.trace_add, add_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_self (x : Fin 4) : letterPhase x x = 1 := by
  fin_cases x <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_zero_left (x : Fin 4) : letterPhase 0 x = 1 := by
  fin_cases x <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_zero_right (x : Fin 4) : letterPhase x 0 = 1 := by
  fin_cases x <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_letterPhase (a b : Fin 4) : ‖letterPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_comm (a b : Fin 4) : letterMul a b = letterMul b a := by
  fin_cases a <;> fin_cases b <;> rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_assoc (a b c : Fin 4) : letterMul (letterMul a b) c = letterMul a (letterMul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
end LindbladStructLearn.AAux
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
lemma applySuper_eq_mulVec (g : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) (i j : Qubits n) :
    applySuper g X i j = Matrix.mulVec g (fun p => X p.1 p.2) (i, j) := by
  simp [applySuper, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_mul (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper (g * h) X = applySuper g (applySuper h X) := by
  ext i j
  rw [applySuper_eq_mulVec, applySuper_eq_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext p
  rw [applySuper_eq_mulVec]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma card_paulisOn (S : Finset (Fin n)) : (paulisOn S).card = 4 ^ S.card := by
  rw [paulisOn_eq_piFinset, Fintype.card_piFinset]
  have : ∀ i, ((if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) : Finset (Fin 4)).card =
      if i ∈ S then 4 else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_pauliPhase (P Q : Pauli n) : ‖pauliPhase P Q‖ = 1 := by
  rw [pauliPhase, norm_prod]; simp [norm_letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma card_OmP (D : U.Tables n k) (ℓ : ℕ) : (U.OmP D 0 ℓ).card = U.cardP D 0 ℓ := by
  unfold U.OmP U.cardP
  rw [Fintype.card_piFinset, Fin.prod_univ_eq_prod_range (fun i => (U.Om D (0 + i)).card)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
theorem term_bound (x : Idx n k → ℂ) (D : U.Tables n k) (hT : U.TabOK D) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * U.pTerm D j u) (t : ℝ) (ht : 0 ≤ t)
    (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (hP : (pairSupport P).card ≤ k) (ℓ : ℕ) :
    ‖((t : ℂ) ^ ℓ / (ℓ.factorial : ℂ)) * Eell ℓ (ext x) P‖ ≤ (8 / 3 * K1 * k * t) ^ ℓ := by
  classical
  have h := U.level_expect x D hT (fun b => b.2.2) t P hP0 hP ℓ
  set N0 : ℕ := 4 ^ n * U.cardP D 0 ℓ with hN0
  have hN0pos : 0 < N0 := by
    rw [hN0]; apply Nat.mul_pos (by positivity)
    unfold U.cardP; apply Finset.prod_pos; intro i _; unfold U.Om
    simp only [Finset.card_product, Finset.card_range]; positivity
  have hb : ‖∑ ρ : Pauli n, ∑ ω ∈ U.OmP D 0 ℓ, U.lval x D t P ℓ ρ ω‖ ≤ N0 * (8 / 3 * K1 * k * t) ^ ℓ := by
    calc _ ≤ ∑ ρ : Pauli n, ∑ ω ∈ U.OmP D 0 ℓ, ‖U.lval x D t P ℓ ρ ω‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ρ _ => norm_sum_le _ _))
      _ ≤ ∑ _ρ : Pauli n, ∑ _ω ∈ U.OmP D 0 ℓ, (8 / 3 * K1 * k * t) ^ ℓ :=
          Finset.sum_le_sum (fun ρ _ => Finset.sum_le_sum (fun ω _ =>
            U.level_norm x D hT (fun b => b.2.2) K1 hK hq t ht P hP0 hP ℓ ρ ω))
      _ = N0 * (8 / 3 * K1 * k * t) ^ ℓ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_OmP]
          rw [hN0]; push_cast
          rw [show (Fintype.card (Pauli n) : ℝ) = 4 ^ n by simp [Pauli]]; ring
  rw [h, norm_mul, Complex.norm_natCast] at hb
  have hN0r : (0 : ℝ) < N0 := by exact_mod_cast hN0pos
  exact le_of_mul_le_mul_left hb hN0r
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
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_mul (a b c d : Op I) : leftRight a b * leftRight c d = leftRight (a * c) (d * b) := by
  funext ij rs
  simp only [leftRight, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_add_left (a a' b : Op I) : leftRight (a + a') b = leftRight a b + leftRight a' b := by
  funext ij rs; simp [leftRight, add_mul]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_add_right (a b b' : Op I) : leftRight a (b + b') = leftRight a b + leftRight a b' := by
  funext ij rs; simp [leftRight, mul_add]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_smul_left (c : ℂ) (a b : Op I) : leftRight (c • a) b = c • leftRight a b := by
  funext ij rs; simp [leftRight, mul_assoc]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_smul_right (c : ℂ) (a b : Op I) : leftRight a (c • b) = c • leftRight a b := by
  funext ij rs; simp [leftRight]; ring
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_one_one : leftRight (1 : Op I) 1 = 1 := by
  funext ij rs
  simp only [leftRight, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ij.1 = rs.1 <;> by_cases h2 : rs.2 = ij.2 <;> simp [h1, h2] <;> exact fun h => h2 h.symm
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_left_pow (a : Op I) (m : ℕ) : leftRight a 1 ^ m = leftRight (a ^ m) 1 := by
  induction m with
  | zero => simp [leftRight_one_one]
  | succ m ih => rw [pow_succ, ih, leftRight_mul, pow_succ, one_mul]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_right_pow (b : Op I) (m : ℕ) : leftRight 1 b ^ m = leftRight 1 (b ^ m) := by
  induction m with
  | zero => simp [leftRight_one_one]
  | succ m ih => rw [pow_succ, ih, leftRight_mul, mul_one, pow_succ']
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
/-- an exponential is preserved by a continuous linear map that preserves powers -/
lemma exp_map_of_pow {A B : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (f : A →L[ℂ] B) (hpow : ∀ (x : A) (m : ℕ), f (x ^ m) = (f x) ^ m) (x : A) :
    f (NormedSpace.exp x) = NormedSpace.exp (f x) := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mapL f
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f x)
  simp only [map_smul, hpow] at h1
  exact h1.unique h2
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma exp_drift_aux (G : Op I) (s : ℝ) :
    NormedSpace.exp (leftRight ((s : ℂ) • G) 1) = leftRight (NormedSpace.exp ((s : ℂ) • G)) 1 ∧
    NormedSpace.exp (leftRight 1 ((s : ℂ) • Gᴴ)) = leftRight 1 (NormedSpace.exp ((s : ℂ) • Gᴴ)) := by
  let _ : NormedRing (Op I) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op I) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Super I I) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super I I) := Matrix.linftyOpNormedAlgebra
  let φ : Op I →L[ℂ] Super I I :=
    ⟨{ toFun := fun a => leftRight a 1
       map_add' := fun a b => leftRight_add_left a b 1
       map_smul' := fun c a => leftRight_smul_left c a 1 }, by
      show Continuous fun a : Op I => leftRight a 1
      unfold leftRight; fun_prop⟩
  let ψ : Op I →L[ℂ] Super I I :=
    ⟨{ toFun := fun b => leftRight 1 b
       map_add' := fun a b => leftRight_add_right 1 a b
       map_smul' := fun c a => leftRight_smul_right c 1 a }, by
      show Continuous fun b : Op I => leftRight 1 b
      unfold leftRight; fun_prop⟩
  have hφ : ∀ (x : Op I) (m : ℕ), φ (x ^ m) = (φ x) ^ m := fun x m => (leftRight_left_pow x m).symm
  have hψ : ∀ (x : Op I) (m : ℕ), ψ (x ^ m) = (ψ x) ^ m := fun x m => (leftRight_right_pow x m).symm
  have e1 := (exp_map_of_pow φ hφ ((s : ℂ) • G)).symm
  have e2 := (exp_map_of_pow ψ hψ ((s : ℂ) • Gᴴ)).symm
  constructor
  · exact e1
  · exact e2
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma applySuper_add' (g h : Super (Qubits n) (Qubits n)) (y : Op (Qubits n)) :
    applySuper (g + h) y = applySuper g y + applySuper h y := by
  funext i j; simp [applySuper, add_mul, Finset.sum_add_distrib]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_pauli_eq' (Q R : Pauli n) : ntr (pauliMatrix Q * pauliMatrix R) = if Q = R then 1 else 0 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens]
  simp only [trace_onePauli_mul]
  by_cases h : Q = R
  · rw [if_pos h]; subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, Q i ≠ R i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB_pauli (R : Pauli n) : PB (pauliMatrix R) (support R).card 1 := by
  classical
  refine ⟨Pi.single R 1, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single R (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp
  · rw [Finset.sum_eq_single R (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp
  · intro S hS
    by_cases h : S = R
    · subst h; exact le_rfl
    · simp [Pi.single_apply, h] at hS
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB_zero (m : ℕ) : PB (0 : Op (Qubits n)) m 0 :=
  ⟨0, by simp, by simp, by simp⟩
end LindbladStructLearn.Supplement.H513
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
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.smul {X : Op (Qubits n)} {m : ℕ} {B : ℝ} (h : PB X m B) (a : ℂ) : PB (a • X) m (‖a‖ * B) := by
  obtain ⟨c, hX, hb, hs⟩ := h
  refine ⟨fun R => a * c R, ?_, ?_, ?_⟩
  · rw [hX, Finset.smul_sum]; simp [smul_smul]
  · simp only [norm_mul]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · intro R hR; exact hs R (right_ne_zero_of_mul hR)
end LindbladStructLearn.Supplement.H513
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
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB_sum {ι : Type*} (s : Finset ι) (X : ι → Op (Qubits n)) (m : ℕ) (B : ι → ℝ)
    (h : ∀ i ∈ s, PB (X i) m (B i)) : PB (∑ i ∈ s, X i) m (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PB_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! Commutators of Paulis -/
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliProd_comm (P Q : Pauli n) : pauliProd P Q = pauliProd Q P := by
  funext i; simp [pauliProd, letterMul_comm]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliProd_right_cancel (P Q : Pauli n) : pauliProd (pauliProd P Q) Q = P := by
  funext i; simp [pauliProd, letterMul_assoc, letterMul_self]
  rcases (P i) with ⟨a, ha⟩
  interval_cases a <;> rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma comm_pauli (P R : Pauli n) :
    pauliMatrix P * pauliMatrix R - pauliMatrix R * pauliMatrix P =
      (pauliPhase P R - pauliPhase R P) • pauliMatrix (pauliProd P R) := by
  rw [pauliMatrix_mul, pauliMatrix_mul, pauliProd_comm R P, sub_smul]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliPhase_comm_of_disjoint (P R : Pauli n) (h : Disjoint (support P) (support R)) :
    pauliPhase P R = pauliPhase R P := by
  unfold pauliPhase
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hP : P i = 0
  · rw [hP, letterPhase_zero_left, letterPhase_zero_right]
  · have hR : R i = 0 := by
      by_contra hR
      exact Finset.disjoint_left.1 h ((mem_support_iff _ _).2 hP) ((mem_support_iff _ _).2 hR)
    rw [hR, letterPhase_zero_left, letterPhase_zero_right]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma norm_phase_diff_le (P R : Pauli n) : ‖pauliPhase P R - pauliPhase R P‖ ≤ 2 := by
  calc ‖pauliPhase P R - pauliPhase R P‖ ≤ ‖pauliPhase P R‖ + ‖pauliPhase R P‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pauliPhase, norm_pauliPhase]; norm_num

/-! The Hamiltonian operator without the factor `i`: `A(x) = Σ_Q x_Q Q`, so `hamOp x = i • A(x)`. -/
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma hamOp_eq (x : HIdx n k → ℂ) : hamOp x = Complex.I • hamA x := rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
/-- per-site weight bound from the local one-norm -/
lemma site_sum_le (x : HIdx n k → ℂ) (i : Fin n) :
    ∑ Q ∈ Finset.univ.filter (fun Q : HIdx n k => i ∈ support Q.1), ‖x Q‖ ≤ b1Norm (hamVec x) := by
  classical
  let e : HIdx n k → Pauli n × Pauli n := fun Q => (Q.1, 0)
  have he : Set.InjOn e ↑(Finset.univ.filter (fun Q : HIdx n k => i ∈ support Q.1)) := by
    intro a _ b _ hab
    exact Subtype.ext (congrArg Prod.fst hab)
  have h1 : ∑ Q ∈ Finset.univ.filter (fun Q : HIdx n k => i ∈ support Q.1), ‖x Q‖ =
      ∑ P ∈ (Finset.univ.filter (fun Q : HIdx n k => i ∈ support Q.1)).image e, ‖hamVec x P‖ := by
    rw [Finset.sum_image he]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp [e, hamVec, Q.2.1, Q.2.2]
  have h2 : ∑ P ∈ (Finset.univ.filter (fun Q : HIdx n k => i ∈ support Q.1)).image e, ‖hamVec x P‖ ≤
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖hamVec x P‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      obtain ⟨Q, hQ, rfl⟩ := hP
      refine ⟨Q.2.1, ?_⟩
      simp [e, pairSupport, hQ]
    · intro _ _ _; exact norm_nonneg _
  have h3 : (∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
      ‖hamVec x P‖) = ((∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
      ‖hamVec x P‖₊ : ℝ≥0) : ℝ) := by push_cast; rfl
  have hle : (∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
      ‖hamVec x P‖₊ : ℝ≥0) ≤ Finset.univ.sup fun i : Fin n =>
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖hamVec x P‖₊ :=
    Finset.le_sup (f := fun i : Fin n =>
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖hamVec x P‖₊) (Finset.mem_univ i)
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  unfold b1Norm
  exact NNReal.coe_le_coe.2 hle
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma touch_sum_le (x : HIdx n k → ℂ) (S : Finset (Fin n)) :
    ∑ Q ∈ Finset.univ.filter (fun Q : HIdx n k => ¬ Disjoint (support Q.1) S), ‖x Q‖ ≤
      S.card * b1Norm (hamVec x) := by
  classical
  calc ∑ Q ∈ Finset.univ.filter (fun Q : HIdx n k => ¬ Disjoint (support Q.1) S), ‖x Q‖
      ≤ ∑ Q ∈ Finset.univ.filter (fun Q : HIdx n k => ¬ Disjoint (support Q.1) S),
          ∑ i ∈ S, (if i ∈ support Q.1 then ‖x Q‖ else 0) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hQ
        obtain ⟨i, hi1, hi2⟩ := hQ
        have := Finset.single_le_sum (f := fun i => if i ∈ support Q.1 then ‖x Q‖ else 0)
          (fun j _ => by split_ifs <;> simp) hi2
        simpa [hi1] using this
    _ ≤ ∑ Q : HIdx n k, ∑ i ∈ S, (if i ∈ support Q.1 then ‖x Q‖ else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro Q _ _; exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ S, ∑ Q : HIdx n k, (if i ∈ support Q.1 then ‖x Q‖ else 0) := Finset.sum_comm
    _ = ∑ i ∈ S, ∑ Q ∈ Finset.univ.filter (fun Q : HIdx n k => i ∈ support Q.1), ‖x Q‖ := by
        simp [Finset.sum_filter]
    _ ≤ ∑ _i ∈ S, b1Norm (hamVec x) := Finset.sum_le_sum fun i _ => site_sum_le x i
    _ = _ := by simp

/-! The commutator step -/
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma adA_expand (x : HIdx n k → ℂ) (c : Pauli n → ℂ) :
    adA x (∑ R, c R • pauliMatrix R) = ∑ R, ∑ Q : HIdx n k,
      (x Q * c R * (pauliPhase Q.1 R - pauliPhase R Q.1)) • pauliMatrix (pauliProd Q.1 R) := by
  unfold adA hamA
  have e1 : (∑ Q : HIdx n k, x Q • pauliMatrix Q.1) * (∑ R, c R • pauliMatrix R) =
      ∑ R, ∑ Q : HIdx n k, (x Q * c R) • (pauliMatrix Q.1 * pauliMatrix R) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e2 : (∑ R, c R • pauliMatrix R) * (∑ Q : HIdx n k, x Q • pauliMatrix Q.1) =
      ∑ R, ∑ Q : HIdx n k, (x Q * c R) • (pauliMatrix R * pauliMatrix Q.1) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← smul_sub, comm_pauli, smul_smul]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB_ad (x : HIdx n k → ℂ) {X : Op (Qubits n)} {m : ℕ} {B : ℝ} (h : PB X m B) (G : ℝ)
    (hG : b1Norm (hamVec x) ≤ G) : PB (adA x X) (m + k) (2 * m * G * B) := by
  classical
  obtain ⟨c, rfl, hb, hs⟩ := h
  have hG0 : 0 ≤ G := le_trans (by unfold b1Norm; exact NNReal.coe_nonneg _) hG
  rw [adA_expand]
  let bd : Pauli n → HIdx n k → ℝ := fun R Q =>
    if Disjoint (support Q.1) (support R) ∨ c R = 0 then 0 else 2 * ‖x Q‖ * ‖c R‖
  have hterm : ∀ R Q, PB ((x Q * c R * (pauliPhase Q.1 R - pauliPhase R Q.1)) •
      pauliMatrix (pauliProd Q.1 R)) (m + k) (bd R Q) := by
    intro R Q
    by_cases hd : Disjoint (support Q.1) (support R) ∨ c R = 0
    · have h0 : x Q * c R * (pauliPhase Q.1 R - pauliPhase R Q.1) = 0 := by
        rcases hd with hd | hd
        · rw [pauliPhase_comm_of_disjoint _ _ hd, sub_self, mul_zero]
        · rw [hd, mul_zero, zero_mul]
      rw [h0, zero_smul]; simp only [bd, if_pos hd]; exact PB_zero _
    · simp only [bd, if_neg hd]
      push Not at hd
      refine ((PB_pauli (pauliProd Q.1 R)).smul _).mono ?_ ?_
      · calc (support (pauliProd Q.1 R)).card ≤ (support Q.1 ∪ support R).card :=
              Finset.card_le_card (support_pauliProd _ _)
          _ ≤ (support Q.1).card + (support R).card := Finset.card_union_le _ _
          _ ≤ k + m := add_le_add Q.2.2 (hs R hd.2)
          _ = m + k := add_comm _ _
      · rw [mul_one, norm_mul, norm_mul]
        have := norm_phase_diff_le Q.1 R
        have h1 : 0 ≤ ‖x Q‖ * ‖c R‖ := by positivity
        nlinarith
  refine (PB_sum _ _ _ _ fun R _ => PB_sum _ _ _ _ fun Q _ => hterm R Q).mono le_rfl ?_
  have hR : ∀ R, ∑ Q : HIdx n k, bd R Q ≤ 2 * m * G * ‖c R‖ := by
    intro R
    by_cases hc : c R = 0
    · simp [bd, hc]
    · calc ∑ Q : HIdx n k, bd R Q
          ≤ ∑ Q ∈ Finset.univ.filter (fun Q : HIdx n k => ¬ Disjoint (support Q.1) (support R)),
              2 * ‖x Q‖ * ‖c R‖ := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun Q _ => ?_
            simp only [bd]
            split_ifs with h1 h2 <;> first | positivity | (exfalso; tauto) | (simp_all) | rfl
        _ = 2 * ‖c R‖ * ∑ Q ∈ Finset.univ.filter
              (fun Q : HIdx n k => ¬ Disjoint (support Q.1) (support R)), ‖x Q‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ => by ring
        _ ≤ 2 * ‖c R‖ * ((support R).card * b1Norm (hamVec x)) :=
            mul_le_mul_of_nonneg_left (touch_sum_le x _) (by positivity)
        _ ≤ 2 * ‖c R‖ * (m * G) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hb0 : 0 ≤ b1Norm (hamVec x) := by unfold b1Norm; exact NNReal.coe_nonneg _
            have hcard : ((support R).card : ℝ) ≤ m := by exact_mod_cast hs R hc
            exact mul_le_mul hcard hG hb0 (by positivity)
        _ = 2 * m * G * ‖c R‖ := by ring
  calc ∑ R, ∑ Q : HIdx n k, bd R Q ≤ ∑ R, 2 * m * G * ‖c R‖ := Finset.sum_le_sum fun R _ => hR R
    _ = 2 * m * G * ∑ R, ‖c R‖ := by rw [Finset.mul_sum]
    _ ≤ 2 * m * G * B := mul_le_mul_of_nonneg_left hb (by positivity)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB_ad_iter (x : HIdx n k → ℂ) (G : ℝ) (hG : b1Norm (hamVec x) ≤ G) :
    ∀ (j : ℕ) {X : Op (Qubits n)} {m : ℕ} {B : ℝ}, PB X m B →
      PB ((adA x)^[j] X) (m + j * k) (B * ∏ i ∈ Finset.range j, (2 * (m + i * k : ℕ) * G)) := by
  intro j
  induction j with
  | zero => intro X m B h; simpa using h
  | succ j ih =>
    intro X m B h
    rw [Function.iterate_succ_apply']
    have h1 := PB_ad x (ih h) G hG
    refine h1.mono (by ring_nf; omega) (le_of_eq ?_)
    rw [Finset.prod_range_succ]; push_cast; ring
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma prod_fact (k : ℕ) (G : ℝ) (j : ℕ) :
    ∏ i ∈ Finset.range j, (2 * ((k + i * k : ℕ) : ℝ) * G) = (j.factorial : ℝ) * (2 * k * G) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

/-! Claim exp-sum -/
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_sum' {ι : Type*} (s : Finset ι) (f : ι → Op (Qubits n)) : ntr (∑ i ∈ s, f i) = ∑ i ∈ s, ntr (f i) := by
  unfold ntr; rw [Matrix.trace_sum, Finset.sum_div]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_smul' (a : ℂ) (X : Op (Qubits n)) : ntr (a • X) = a * ntr X := by
  unfold ntr; rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma card_prod_eq_le (S R : Pauli n) :
    (Finset.univ.filter (fun Q : HIdx n k => pauliProd Q.1 S = R)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  apply Subtype.ext
  rw [← pauliProd_right_cancel a.1 S, ← pauliProd_right_cancel b.1 S, ha, hb]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma exp_sum_claim {X Y : Op (Qubits n)} {mx my : ℕ} {Bx By : ℝ} (hX : PB X mx Bx) (hY : PB Y my By) :
    ∑ Q : HIdx n k, ‖ntr (X * (pauliMatrix Q.1 * Y - Y * pauliMatrix Q.1))‖ ≤ 2 * Bx * By := by
  classical
  obtain ⟨a, rfl, ha, -⟩ := hX
  obtain ⟨b, rfl, hb, -⟩ := hY
  have hexp : ∀ Q : HIdx n k, ntr ((∑ R, a R • pauliMatrix R) * (pauliMatrix Q.1 * (∑ S, b S • pauliMatrix S) -
      (∑ S, b S • pauliMatrix S) * pauliMatrix Q.1)) = ∑ R, ∑ S, a R * b S *
        (pauliPhase Q.1 S - pauliPhase S Q.1) * (if R = pauliProd Q.1 S then 1 else 0) := by
    intro Q
    have e1 : pauliMatrix Q.1 * (∑ S, b S • pauliMatrix S) - (∑ S, b S • pauliMatrix S) * pauliMatrix Q.1 =
        ∑ S, (b S * (pauliPhase Q.1 S - pauliPhase S Q.1)) • pauliMatrix (pauliProd Q.1 S) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, comm_pauli, smul_smul]
    rw [e1, Finset.sum_mul, ntr_sum']
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Matrix.smul_mul, Finset.mul_sum, ntr_smul', ntr_sum', Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.mul_smul, ntr_smul', ntr_pauli_eq']
    ring
  have hQ : ∀ Q : HIdx n k, ‖ntr ((∑ R, a R • pauliMatrix R) * (pauliMatrix Q.1 * (∑ S, b S • pauliMatrix S) -
      (∑ S, b S • pauliMatrix S) * pauliMatrix Q.1))‖ ≤
        ∑ R, ∑ S, 2 * ‖a R‖ * ‖b S‖ * (if R = pauliProd Q.1 S then 1 else 0) := by
    intro Q
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun R _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun S _ => ?_))
    rw [norm_mul, norm_mul, norm_mul]
    have := norm_phase_diff_le Q.1 S
    split_ifs
    · simp only [norm_one, mul_one]
      have h0 : 0 ≤ ‖a R‖ * ‖b S‖ := by positivity
      nlinarith
    · simp
  calc ∑ Q : HIdx n k, _ ≤ ∑ Q : HIdx n k, ∑ R, ∑ S, 2 * ‖a R‖ * ‖b S‖ * (if R = pauliProd Q.1 S then 1 else 0) :=
        Finset.sum_le_sum fun Q _ => hQ Q
    _ = ∑ R, ∑ S, 2 * ‖a R‖ * ‖b S‖ *
          ((Finset.univ.filter (fun Q : HIdx n k => pauliProd Q.1 S = R)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.mul_sum, Finset.card_filter]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun Q _ => ?_
        by_cases h : R = pauliProd Q.1 S
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
    _ ≤ ∑ R, ∑ S, 2 * ‖a R‖ * ‖b S‖ * 1 := by
        refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun S _ => ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast card_prod_eq_le S R
    _ = 2 * (∑ R, ‖a R‖) * (∑ S, ‖b S‖) := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
    _ ≤ 2 * Bx * By := by
        have h1 : 0 ≤ ∑ R, ‖a R‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h2 : 0 ≤ ∑ S, ‖b S‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have := mul_le_mul ha hb h2 (h1.trans ha)
        nlinarith
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliMatrix_mul_self' (Q : Pauli n) : pauliMatrix Q * pauliMatrix Q = 1 := by
  rw [pauliMatrix_mul]
  have h1 : pauliPhase Q Q = 1 := by simp [pauliPhase, letterPhase_self]
  have h2 : pauliProd Q Q = 0 := by funext i; simp [pauliProd, letterMul_self]
  rw [h1, h2, pauliMatrix_zero, one_smul]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma adA_add (x : HIdx n k → ℂ) (X Y : Op (Qubits n)) : adA x (X + Y) = adA x X + adA x Y := by
  unfold adA; rw [Matrix.mul_add, Matrix.add_mul]; abel
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma adA_sub (x : HIdx n k → ℂ) (X Y : Op (Qubits n)) : adA x (X - Y) = adA x X - adA x Y := by
  unfold adA; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma hamA_sub (x y : HIdx n k → ℂ) : hamA x - hamA y = hamA (x - y) := by
  unfold hamA; rw [← Finset.sum_sub_distrib]; simp [sub_smul]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma adA_vec_sub (x y : HIdx n k → ℂ) (X : Op (Qubits n)) : adA x X - adA y X = adA (x - y) X := by
  unfold adA; rw [← hamA_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
/-- telescoping identity `f^ℓ − g^ℓ = Σ_j f^j (f − g) g^(ℓ−1−j)` -/
lemma iter_sub (x y : HIdx n k → ℂ) (ℓ : ℕ) (X : Op (Qubits n)) :
    (adA x)^[ℓ] X - (adA y)^[ℓ] X =
      ∑ j ∈ Finset.range ℓ, (adA x)^[j] (adA (x - y) ((adA y)^[ℓ - 1 - j] X)) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : adA x ((adA x)^[ℓ] X) - adA y ((adA y)^[ℓ] X) =
        adA x ((adA x)^[ℓ] X - (adA y)^[ℓ] X) + adA (x - y) ((adA y)^[ℓ] X) := by
      rw [adA_sub, ← adA_vec_sub]; abel
    rw [h1, ih]
    congr 1
    · have hm := map_sum (AddMonoidHom.mk' (adA x) (adA_add x))
        (fun j => (adA x)^[j] (adA (x - y) ((adA y)^[ℓ - 1 - j] X))) (Finset.range ℓ)
      simp only [AddMonoidHom.mk'_apply] at hm
      rw [hm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.iterate_succ_apply']
      have := Finset.mem_range.1 hj
      have e : ℓ + 1 - 1 - (j + 1) = ℓ - 1 - j := by omega
      rw [e]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_adA (x : HIdx n k → ℂ) (W Z : Op (Qubits n)) :
    ntr (adA x W * Z) = -ntr (W * adA x Z) := by
  unfold adA ntr
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm (hamA x) (W * Z), Matrix.mul_assoc]
  ring
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_adA_iter (x : HIdx n k → ℂ) (j : ℕ) (W Z : Op (Qubits n)) :
    ntr ((adA x)^[j] W * Z) = (-1) ^ j * ntr (W * (adA x)^[j] Z) := by
  induction j generalizing Z with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ntr_adA, ih, Function.iterate_succ_apply]
    ring
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma adA_expand' (x : HIdx n k → ℂ) (V : Op (Qubits n)) :
    adA x V = ∑ Q : HIdx n k, x Q • (pauliMatrix Q.1 * V - V * pauliMatrix Q.1) := by
  unfold adA hamA
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_comm' (M Z : Op (Qubits n)) : ntr (M * Z) = ntr (Z * M) := by
  unfold ntr; rw [Matrix.trace_mul_comm]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma bound_adA_pair (Δ : HIdx n k → ℂ) {V Z : Op (Qubits n)} {mv mz : ℕ} {Bv Bz : ℝ}
    (hV : PB V mv Bv) (hZ : PB Z mz Bz) :
    ‖ntr (adA Δ V * Z)‖ ≤ ‖Δ‖ * (2 * Bz * Bv) := by
  rw [adA_expand', Finset.sum_mul, ntr_sum']
  calc ‖∑ Q : HIdx n k, ntr ((Δ Q • (pauliMatrix Q.1 * V - V * pauliMatrix Q.1)) * Z)‖
      ≤ ∑ Q : HIdx n k, ‖Δ‖ * ‖ntr (Z * (pauliMatrix Q.1 * V - V * pauliMatrix Q.1))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ => ?_)
        rw [Matrix.smul_mul, ntr_smul', norm_mul, ntr_comm']
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm Δ Q) (norm_nonneg _)
    _ = ‖Δ‖ * ∑ Q : HIdx n k, ‖ntr (Z * (pauliMatrix Q.1 * V - V * pauliMatrix Q.1))‖ := by
        rw [Finset.mul_sum]
    _ ≤ ‖Δ‖ * (2 * Bz * Bv) := mul_le_mul_of_nonneg_left (exp_sum_claim hZ hV) (norm_nonneg _)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB_RP (P : HIdx n k) (R : Pauli n) (hR : support R ⊆ support P.1) :
    PB (pauliMatrix R * pauliMatrix P.1) k 1 := by
  rw [pauliMatrix_mul]
  have h := (PB_pauli (pauliProd R P.1)).smul (pauliPhase R P.1)
  rw [norm_pauliPhase, one_mul] at h
  refine h.mono ?_ le_rfl
  calc (support (pauliProd R P.1)).card ≤ (support R ∪ support P.1).card :=
        Finset.card_le_card (support_pauliProd _ _)
    _ = (support P.1).card := by rw [Finset.union_eq_right.2 hR]
    _ ≤ k := P.2.2
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB_R (P : HIdx n k) (R : Pauli n) (hR : support R ⊆ support P.1) : PB (pauliMatrix R) k 1 :=
  (PB_pauli R).mono ((Finset.card_le_card hR).trans P.2.2) le_rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma fact_sum_le (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, ((j.factorial : ℝ) * ((ℓ - 1 - j).factorial : ℝ)) ≤ (ℓ.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h; simp
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    calc ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ) * ((m + 1 - 1 - j).factorial : ℝ))
        ≤ ∑ _j ∈ Finset.range (m + 1), (m.factorial : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          have h1 : j.factorial * (m - j).factorial ≤ m.factorial := by
            have := Nat.factorial_mul_factorial_dvd_factorial (Nat.le_of_lt_succ hj')
            exact Nat.le_of_dvd (Nat.factorial_pos _) this
          have e : m + 1 - 1 - j = m - j := by omega
          rw [e]; exact_mod_cast h1
      _ = ((m + 1).factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]; push_cast; ring
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
/-- the bound on the order-`ℓ` term of `E(x) − E(λ)` for a fixed twirl Pauli `R` -/
lemma term_bound (P : HIdx n k) (R : Pauli n) (hR : support R ⊆ support P.1) (x y : HIdx n k → ℂ) (G : ℝ)
    (hx : b1Norm (hamVec x) ≤ G) (hy : b1Norm (hamVec y) ≤ G) (ℓ : ℕ) :
    ‖ntr (((adA x)^[ℓ] (pauliMatrix R) - (adA y)^[ℓ] (pauliMatrix R)) *
        (pauliMatrix R * pauliMatrix P.1))‖ ≤
      2 * ‖x - y‖ * (ℓ.factorial : ℝ) * (2 * k * G) ^ (ℓ - 1) := by
  have hG : 0 ≤ G := le_trans (by unfold b1Norm; exact NNReal.coe_nonneg _) hx
  rw [iter_sub, Finset.sum_mul, ntr_sum']
  have hterm : ∀ j ∈ Finset.range ℓ,
      ‖ntr ((adA x)^[j] (adA (x - y) ((adA y)^[ℓ - 1 - j] (pauliMatrix R))) *
        (pauliMatrix R * pauliMatrix P.1))‖ ≤
        2 * ‖x - y‖ * ((j.factorial : ℝ) * ((ℓ - 1 - j).factorial : ℝ)) * (2 * k * G) ^ (ℓ - 1) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [ntr_adA_iter, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hV := PB_ad_iter y G hy (ℓ - 1 - j) (PB_R P R hR)
    have hZ := PB_ad_iter x G hx j (PB_RP P R hR)
    rw [one_mul, prod_fact] at hV hZ
    refine (bound_adA_pair (x - y) hV hZ).trans (le_of_eq ?_)
    have e : (2 * k * G) ^ (ℓ - 1) = (2 * k * G) ^ j * (2 * k * G) ^ (ℓ - 1 - j) := by
      rw [← pow_add]; congr 1; omega
    rw [e]; ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h0 : 0 ≤ 2 * ‖x - y‖ := by positivity
  have h1 : 0 ≤ (2 * k * G) ^ (ℓ - 1) := by positivity
  have := fact_sum_le ℓ
  calc 2 * ‖x - y‖ * (∑ j ∈ Finset.range ℓ, ((j.factorial : ℝ) * ((ℓ - 1 - j).factorial : ℝ))) *
        (2 * k * G) ^ (ℓ - 1) ≤ 2 * ‖x - y‖ * (ℓ.factorial : ℝ) * (2 * k * G) ^ (ℓ - 1) := by
        apply mul_le_mul_of_nonneg_right _ h1
        exact mul_le_mul_of_nonneg_left this h0

/-! averages -/
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma mem_paulisOn_iff (S : Finset (Fin n)) (R : Pauli n) : R ∈ paulisOn S ↔ support R ⊆ S := by
  rw [paulisOn, Finset.mem_filter]; simp
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma norm_pauliAvg_le (S : Finset (Fin n)) (f : Pauli n → ℂ) (B : ℝ) (hf : ∀ R, support R ⊆ S → ‖f R‖ ≤ B) :
    ‖pauliAvg S f‖ ≤ B := by
  unfold pauliAvg
  have hc : ((paulisOn S).card : ℝ) = 4 ^ S.card := by rw [card_paulisOn]; push_cast; rfl
  rw [norm_div, norm_pow]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4, div_le_iff₀ (by positivity)]
  calc ‖∑ R ∈ paulisOn S, f R‖ ≤ ∑ R ∈ paulisOn S, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun R hR => hf R ((mem_paulisOn_iff S R).1 hR))
    _ = B * 4 ^ S.card := by rw [Finset.sum_const, nsmul_eq_mul, hc, mul_comm]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliAvg_sub (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R - g R) = pauliAvg S f - pauliAvg S g := by
  unfold pauliAvg; rw [Finset.sum_sub_distrib, sub_div]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliAvg_sum {ι : Type*} (s : Finset ι) (S : Finset (Fin n)) (f : ι → Pauli n → ℂ) :
    pauliAvg S (fun R => ∑ i ∈ s, f i R) = ∑ i ∈ s, pauliAvg S (f i) := by
  unfold pauliAvg; rw [Finset.sum_comm, Finset.sum_div]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliAvg_const (S : Finset (Fin n)) (c : ℂ) : pauliAvg S (fun _ => c) = c := by
  unfold pauliAvg; rw [Finset.sum_const, card_paulisOn, nsmul_eq_mul]; push_cast; field_simp
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliAvg_mul_left (S : Finset (Fin n)) (c : ℂ) (f : Pauli n → ℂ) :
    pauliAvg S (fun R => c * f R) = c * pauliAvg S f := by
  unfold pauliAvg; rw [← Finset.mul_sum, mul_div_assoc]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma trace_onePauli (a : Fin 4) (h : a ≠ 0) : (onePauli a).trace = 0 := by
  fin_cases a <;> simp_all [onePauli, Matrix.trace] <;> norm_num
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
/-- the twirl kills `R Q R P` on the support of `P` -/
lemma twirl_zero (P : HIdx n k) (Q : Pauli n) :
    pauliAvg (support P.1) (fun R => ntr (pauliMatrix R * pauliMatrix Q * pauliMatrix R * pauliMatrix P.1)) = 0 := by
  have hne : (support P.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply P.2.1
    funext i
    by_contra hi
    have : i ∈ support P.1 := (mem_support_iff _ _).2 hi
    rw [h] at this; simp at this
  obtain ⟨i0, hi0⟩ := hne
  have e : ∀ R : Pauli n, ntr (pauliMatrix R * pauliMatrix Q * pauliMatrix R * pauliMatrix P.1) =
      ∏ i, (onePauli (R i) * onePauli (Q i) * onePauli (R i) * onePauli (P.1 i)).trace / 2 := by
    intro R
    rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, tens_mul, tens_mul, ntr_tens]
  simp_rw [e]
  rw [pauliAvg_prod (support P.1) (fun i r => (onePauli r * onePauli (Q i) * onePauli r * onePauli (P.1 i)).trace / 2)]
  refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
  rw [if_pos hi0]
  have hP : P.1 i0 ≠ 0 := (mem_support_iff _ _).1 hi0
  have : ∑ r : Fin 4, (onePauli r * onePauli (Q i0) * onePauli r * onePauli (P.1 i0)).trace / 2 = 0 := by
    rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.sum_mul, twirl, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, trace_onePauli _ hP, smul_zero, zero_div]
  rw [this, zero_div]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
/-- first-order identity: the linear term of `E(x)` is `x_P` -/
lemma first_order (P : HIdx n k) (Δ : HIdx n k → ℂ) :
    pauliAvg (support P.1) (fun R => ntr (adA Δ (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1))) = Δ P := by
  classical
  have e : ∀ R : Pauli n, ntr (adA Δ (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1)) =
      ∑ Q : HIdx n k, (Δ Q * ntr (pauliMatrix Q.1 * pauliMatrix P.1) -
        Δ Q * ntr (pauliMatrix R * pauliMatrix Q.1 * pauliMatrix R * pauliMatrix P.1)) := by
    intro R
    rw [adA_expand', Finset.sum_mul, ntr_sum']
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.smul_mul, ntr_smul', Matrix.sub_mul, ← mul_sub]
    congr 1
    unfold ntr
    rw [← sub_div, ← Matrix.trace_sub]
    congr 2
    have hRR := pauliMatrix_mul_self' R
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliMatrix R) (pauliMatrix R), hRR, Matrix.one_mul,
      Matrix.mul_assoc (pauliMatrix R) (pauliMatrix Q.1), Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  rw [pauliAvg_sum]
  simp_rw [pauliAvg_sub, pauliAvg_const, pauliAvg_mul_left, twirl_zero, mul_zero, sub_zero, ntr_pauli_eq']
  rw [Finset.sum_eq_single P (fun Q _ hQ => by rw [if_neg (fun h => hQ (Subtype.ext h)), mul_zero])
    (by simp)]
  simp
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma applySuper_add' (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper (g + h) X = applySuper g X + applySuper h X := by
  ext i j; simp [applySuper, add_mul, Finset.sum_add_distrib]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma applySuper_lr (a b X : Op (Qubits n)) : applySuper (leftRight a b) X = a * X * b := by
  ext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma applySuper_adS (x : HIdx n k → ℂ) (X : Op (Qubits n)) : applySuper (adS x) X = adA x X := by
  unfold adS adA
  rw [applySuper_add', applySuper_lr, applySuper_lr, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg]
  abel
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma applySuper_adS_pow (x : HIdx n k → ℂ) (ℓ : ℕ) (X : Op (Qubits n)) :
    applySuper (adS x ^ ℓ) X = (adA x)^[ℓ] X := by
  induction ℓ with
  | zero =>
    ext i j; simp [applySuper, Matrix.one_apply, Prod.ext_iff]
    rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
    simp
  | succ ℓ ih =>
    rw [pow_succ', applySuper_mul, ih, Function.iterate_succ_apply']
    exact applySuper_adS x _
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma exp_adS (x : HIdx n k → ℂ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • adS x) =
      leftRight (NormedSpace.exp ((t : ℂ) • hamA x)) (NormedSpace.exp ((t : ℂ) • (-hamA x))) := by
  have hc : Commute (leftRight ((t : ℂ) • hamA x) 1) (leftRight 1 ((t : ℂ) • (-hamA x))) := by
    show leftRight _ 1 * leftRight 1 _ = leftRight 1 _ * leftRight _ 1
    rw [leftRight_mul, leftRight_mul, mul_one, one_mul, mul_one, one_mul]
  have e0 : (t : ℂ) • adS x = leftRight ((t : ℂ) • hamA x) 1 + leftRight 1 ((t : ℂ) • (-hamA x)) := by
    unfold adS; rw [smul_add, leftRight_smul_left, leftRight_smul_right]
  rw [e0, Matrix.exp_add_of_commute _ _ hc]
  obtain ⟨e1, -⟩ := exp_drift_aux (hamA x) t
  obtain ⟨-, e2⟩ := exp_drift_aux ((-hamA x)ᴴ) t
  rw [Matrix.conjTranspose_conjTranspose] at e2
  rw [e1, e2, leftRight_mul, mul_one, mul_one]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
/-- `e^(tA) X e^(−tA) = Σ_ℓ t^ℓ/ℓ! ad_A^ℓ(X)` -/
lemma conj_hasSum (x : HIdx n k → ℂ) (t : ℝ) (X : Op (Qubits n)) :
    HasSum (fun ℓ : ℕ => ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) • (adA x)^[ℓ] X)
      (NormedSpace.exp ((t : ℂ) • hamA x) * X * NormedSpace.exp ((t : ℂ) • (-hamA x))) := by
  let _ : NormedRing (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedAlgebra
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • adS x)
  let Φl : Super (Qubits n) (Qubits n) →ₗ[ℂ] Op (Qubits n) :=
    { toFun := fun g => applySuper g X
      map_add' := fun g h => applySuper_add' g h X
      map_smul' := fun c g => by ext i j; simp [applySuper, Finset.mul_sum, mul_assoc] }
  let Φ : Super (Qubits n) (Qubits n) →L[ℂ] Op (Qubits n) :=
    ⟨Φl, by
      show Continuous fun g : Super (Qubits n) (Qubits n) => applySuper g X
      unfold applySuper; fun_prop⟩
  have h2 := h1.mapL Φ
  have e : ∀ ℓ : ℕ, Φ (((ℓ.factorial : ℂ)⁻¹) • ((t : ℂ) • adS x) ^ ℓ) =
      ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) • (adA x)^[ℓ] X := by
    intro ℓ
    show applySuper _ X = _
    rw [smul_pow, smul_smul, ← applySuper_adS_pow]
    ext i j; simp [applySuper, Finset.mul_sum, mul_assoc]
  have e2 : Φ (NormedSpace.exp ((t : ℂ) • adS x)) =
      NormedSpace.exp ((t : ℂ) • hamA x) * X * NormedSpace.exp ((t : ℂ) • (-hamA x)) := by
    show applySuper _ X = _
    rw [exp_adS, applySuper_lr]
  simp only [e] at h2
  convert h2 using 1
  exact e2.symm
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma rtExpVec_eq (t : ℝ) (x : HIdx n k → ℂ) (P : HIdx n k) :
    rtExpVec t x P = pauliAvg (support P.1) (fun R =>
      ntr (NormedSpace.exp ((t : ℂ) • hamA x) * pauliMatrix R * NormedSpace.exp ((t : ℂ) • (-hamA x)) *
        (pauliMatrix R * pauliMatrix P.1))) := by
  unfold rtExpVec
  have hs1 : (-((t : ℂ) * Complex.I)) * Complex.I = (t : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hs2 : ((t : ℂ) * Complex.I) * Complex.I = -(t : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have h1 : (-((t : ℂ) * Complex.I)) • hamOp x = (t : ℂ) • hamA x := by
    rw [hamOp_eq, smul_smul, hs1]
  have h2 : ((t : ℂ) * Complex.I) • hamOp x = (t : ℂ) • (-hamA x) := by
    rw [hamOp_eq, smul_smul, hs2, neg_smul, smul_neg]
  rw [h1, h2]
  refine congrArg _ (funext fun R => ?_)
  rw [← Matrix.mul_assoc]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma ntr_continuous (Z : Op (Qubits n)) : Continuous fun Y : Op (Qubits n) => ntr (Y * Z) := by
  unfold ntr Matrix.trace Matrix.diag; fun_prop
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma rtExpVec_hasSum (t : ℝ) (x : HIdx n k → ℂ) (P : HIdx n k) :
    HasSum (fun ℓ : ℕ => ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) * aTerm x P ℓ) (rtExpVec t x P) := by
  rw [rtExpVec_eq]
  unfold aTerm pauliAvg
  have hc : ∀ ℓ : ℕ, ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) * ((∑ R ∈ paulisOn (support P.1),
      ntr ((adA x)^[ℓ] (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1))) / (4 : ℂ) ^ (support P.1).card) =
      (∑ R ∈ paulisOn (support P.1), ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) *
        ntr ((adA x)^[ℓ] (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1))) / (4 : ℂ) ^ (support P.1).card := by
    intro ℓ; rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [hc]
  apply HasSum.div_const
  apply hasSum_sum
  intro R _
  let ψl : Op (Qubits n) →ₗ[ℂ] ℂ :=
    { toFun := fun Y => ntr (Y * (pauliMatrix R * pauliMatrix P.1))
      map_add' := fun Y Z => by rw [Matrix.add_mul, ntr_add]
      map_smul' := fun c Y => by rw [Matrix.smul_mul, ntr_smul']; rfl }
  let ψ : Op (Qubits n) →L[ℂ] ℂ := ⟨ψl, ntr_continuous _⟩
  have h := (conj_hasSum x t (pauliMatrix R)).mapL ψ
  have e : ∀ ℓ : ℕ, ψ (((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) • (adA x)^[ℓ] (pauliMatrix R)) =
      ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) * ntr ((adA x)^[ℓ] (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1)) := by
    intro ℓ; show ntr (_ * _) = _; rw [Matrix.smul_mul, ntr_smul']
  simp only [e] at h
  exact h
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma aTerm_zero (x y : HIdx n k → ℂ) (P : HIdx n k) : aTerm x P 0 = aTerm y P 0 := by
  simp [aTerm]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma aTerm_one (x y : HIdx n k → ℂ) (P : HIdx n k) : aTerm x P 1 - aTerm y P 1 = x P - y P := by
  unfold aTerm
  rw [← pauliAvg_sub]
  simp only [Function.iterate_one]
  have : ∀ R : Pauli n, ntr (adA x (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1)) -
      ntr (adA y (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1)) =
      ntr (adA (x - y) (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1)) := by
    intro R; rw [← adA_vec_sub, Matrix.sub_mul]; unfold ntr; rw [Matrix.trace_sub, sub_div]
  simp_rw [this]
  rw [first_order]; rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma aTerm_diff_bound (x y : HIdx n k → ℂ) (P : HIdx n k) (G : ℝ)
    (hx : b1Norm (hamVec x) ≤ G) (hy : b1Norm (hamVec y) ≤ G) (ℓ : ℕ) :
    ‖aTerm x P ℓ - aTerm y P ℓ‖ ≤ 2 * ‖x - y‖ * (ℓ.factorial : ℝ) * (2 * k * G) ^ (ℓ - 1) := by
  unfold aTerm
  rw [← pauliAvg_sub]
  apply norm_pauliAvg_le
  intro R hR
  have := term_bound P R hR x y G hx hy ℓ
  rw [Matrix.sub_mul] at this
  unfold ntr at this ⊢
  rw [Matrix.trace_sub, sub_div] at this
  exact this
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
/-- Lemma 5.12 in linearized form: `‖F(x) − (x − λ)‖_∞ ≤ 8kG t ‖x − λ‖_∞`. -/
theorem rtF_lin (t : ℝ) (ht : 0 < t) (x lam : HIdx n k → ℂ) (G : ℝ)
    (hx : b1Norm (hamVec x) ≤ G) (hl : b1Norm (hamVec lam) ≤ G) (hq : 2 * k * G * t ≤ 1 / 2)
    (P : HIdx n k) :
    ‖rtF t lam x P - (x P - lam P)‖ ≤ 8 * k * G * t * ‖x - lam‖ := by
  have hG : 0 ≤ G := le_trans (by unfold b1Norm; exact NNReal.coe_nonneg _) hx
  set q : ℝ := 2 * k * G * t with hqdef
  have hq0 : 0 ≤ q := by positivity
  set d : ℕ → ℂ := fun ℓ => ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) * (aTerm x P ℓ - aTerm lam P ℓ) with hd
  have hS : HasSum d (rtExpVec t x P - rtExpVec t lam P) := by
    have := (rtExpVec_hasSum t x P).sub (rtExpVec_hasSum t lam P)
    simpa [hd, mul_sub] using this
  have hS2 := (hasSum_nat_add_iff' 2).2 hS
  have hd0 : d 0 = 0 := by simp [hd, aTerm_zero x lam]
  have hd1 : d 1 = (t : ℂ) * (x P - lam P) := by simp [hd, aTerm_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hd0, hd1] at hS2
  -- bound the tail
  have hbound : ∀ ℓ : ℕ, ‖d (ℓ + 2)‖ ≤ (2 * ‖x - lam‖ * t * q) * q ^ ℓ := by
    intro ℓ
    simp only [hd]
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have hb := aTerm_diff_bound x lam P G hx hl (ℓ + 2)
    have hf : (0 : ℝ) < ((ℓ + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have e1 : ℓ + 2 - 1 = ℓ + 1 := by omega
    rw [e1] at hb
    calc ((ℓ + 2).factorial : ℝ)⁻¹ * t ^ (ℓ + 2) * ‖aTerm x P (ℓ + 2) - aTerm lam P (ℓ + 2)‖
        ≤ ((ℓ + 2).factorial : ℝ)⁻¹ * t ^ (ℓ + 2) *
            (2 * ‖x - lam‖ * ((ℓ + 2).factorial : ℝ) * (2 * k * G) ^ (ℓ + 1)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 * ‖x - lam‖ * t * q) * q ^ ℓ := by
          rw [hqdef]; field_simp; ring
  have hgeo : HasSum (fun ℓ : ℕ => (2 * ‖x - lam‖ * t * q) * q ^ ℓ) ((2 * ‖x - lam‖ * t * q) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hnorm := hS2.norm_le_of_bounded hgeo hbound
  have h1q : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  unfold rtF
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (rtExpVec t x P - rtExpVec t lam P) / (t : ℂ) - (x P - lam P) =
      (rtExpVec t x P - rtExpVec t lam P - (t : ℂ) * (x P - lam P)) / (t : ℂ) := by
    field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
  have hxl : 0 ≤ 2 * ‖x - lam‖ * t * q := by positivity
  calc ‖rtExpVec t x P - rtExpVec t lam P - (t : ℂ) * (x P - lam P)‖
      ≤ (2 * ‖x - lam‖ * t * q) * (1 - q)⁻¹ := hnorm
    _ ≤ (2 * ‖x - lam‖ * t * q) * 2 := mul_le_mul_of_nonneg_left h1q hxl
    _ = 8 * k * G * t * ‖x - lam‖ * t := by rw [hqdef]; ring
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (t : ℝ) (ht : 0 < t) (x lam : HIdx n k → ℂ) (G : ℝ)
    (hx : b1Norm (hamVec x) ≤ G) (hl : b1Norm (hamVec lam) ≤ G) (hq : 2 * k * G * t ≤ 1 / 2)
    (P : HIdx n k),
    ‖rtF t lam x P - (x P - lam P)‖ ≤ 8 * k * G * t * ‖x - lam‖ :=
  @LindbladStructLearn.Supplement.H513.rtF_lin
end LindbladStructLearn.Supplement.H513
