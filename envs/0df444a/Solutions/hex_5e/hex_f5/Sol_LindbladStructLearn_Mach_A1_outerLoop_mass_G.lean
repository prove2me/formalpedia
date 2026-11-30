-- Prove2me | solution 1 for LindbladStructLearn.Mach.A1.outerLoop_mass_G
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:21.004135+00:00
-- url     : https://prove2.me/submissions/b81b4bdc-4397-4649-b3e0-5cbeec671515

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
lemma mass_succ (N : ℕ) (s : MState) (E : MState → Prop) :
    mass P n evo (N + 1) s E = ((branches P n evo s).map fun b => b.1 * mass P n evo N b.2 E).sum :=
  rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- a deterministic step: a single branch of weight one -/
lemma mass_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) s E = mass P n evo N s' E := by
  rw [mass_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- iterate deterministic steps -/
lemma mass_det_run (f : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (f^[i] s) = [(1, f^[i+1] s)]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N (f^[m] s) E := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact mass_det (h m (by omega)) N E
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
lemma DetRun.mass {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N s' E := by
  rw [← h.2]
  apply mass_det_run (dstep P) m s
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
lemma branches_coin {s : MState} {d : ℕ} (h : P[s.core.pc]? = some (.coin d)) (hout : s.output = none) :
    branches P n evo s = [(1 / 2, coinSt s d 0), (1 / 2, coinSt s d 1)] := by
  unfold branches; simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]; rw [h]
  simp only [coinSt, hout]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma mass_coin {s : MState} {d : ℕ} (h : P[s.core.pc]? = some (.coin d)) (hout : s.output = none)
    (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) s E =
      1 / 2 * mass P n evo N (coinSt s d 0) E + 1 / 2 * mass P n evo N (coinSt s d 1) E := by
  rw [mass_succ, branches_coin h hout]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_exp {s : MState} {addr tm : ℕ} (h : P[s.core.pc]? = some (.experiment addr tm))
    (hout : s.output = none) (hv : ExpValid n s addr tm) :
    branches P n evo s = (Finset.univ : Finset (Qubits n)).toList.map fun w =>
      (ENNReal.ofReal (bornAmp (evo (s.core.regs tm)) (expA n s addr) (expV n s addr)
        (expB n s addr) w).re, expSt n s addr tm w) := by
  unfold branches
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [h]
  simp only
  rw [if_neg]
  · simp only [expSt, hout]; rfl
  · push Not
    refine ⟨hv.1, fun i => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv.2 i
    have e2 : ((2 : ℤ) * n + i) = 2 * n + i := rfl
    refine ⟨h1, ?_, ?_⟩
    · simpa [add_comm, add_left_comm, add_assoc] using h2
    · simpa [add_assoc] using h3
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
lemma prog_eq (k : ℕ) : prog k = (S0 k).comp 0 ++ (S1 71 ++ ((S2 k).comp 96 ++ ((S3 k).comp 191 ++
    [.halt 12]))) := by
  simp [prog, a1, a2, a3, S0_len, S2_len, List.append_assoc]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_S1 (k : ℕ) : Placed (prog k) 71 (S1 71) := by
  intro i hi
  rw [prog_eq, List.getElem?_append_right (by rw [Stmt.comp_length, S0_len]; omega),
    Stmt.comp_length, S0_len, show 71 + i - 71 = i by omega, List.getElem?_append_left hi]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma fetch_S1 (k i : ℕ) (hi : i < 25) : (prog k)[71 + i]? = (S1 71)[i]? := placed_S1 k i hi
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f71 (k : ℕ) : (prog k)[71]? = some (.core (.pjle 1 3 95)) := fetch_S1 k 0 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f72 (k : ℕ) : (prog k)[72]? = some (.core (.pset 5 0)) := fetch_S1 k 1 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f73 (k : ℕ) : (prog k)[73]? = some (.core (.pjle 0 5 91)) := fetch_S1 k 2 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f74 (k : ℕ) : (prog k)[74]? = some (.coin 7) := fetch_S1 k 3 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f75 (k : ℕ) : (prog k)[75]? = some (.coin 8) := fetch_S1 k 4 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f76 (k : ℕ) : (prog k)[76]? = some (.pointerAdd 9 7 7) := fetch_S1 k 5 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f77 (k : ℕ) : (prog k)[77]? = some (.pointerAdd 9 9 8) := fetch_S1 k 6 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f78 (k : ℕ) : (prog k)[78]? = some (.pointerAdd 6 4 5) := fetch_S1 k 7 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f79 (k : ℕ) : (prog k)[79]? = some (.integerStore 6 9) := fetch_S1 k 8 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f80 (k : ℕ) : (prog k)[80]? = some (.coin 9) := fetch_S1 k 9 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f81 (k : ℕ) : (prog k)[81]? = some (.pointerAdd 6 6 0) := fetch_S1 k 10 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f82 (k : ℕ) : (prog k)[82]? = some (.integerStore 6 9) := fetch_S1 k 11 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f83 (k : ℕ) : (prog k)[83]? = some (.coin 7) := fetch_S1 k 12 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f84 (k : ℕ) : (prog k)[84]? = some (.coin 8) := fetch_S1 k 13 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f85 (k : ℕ) : (prog k)[85]? = some (.pointerAdd 9 7 7) := fetch_S1 k 14 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f86 (k : ℕ) : (prog k)[86]? = some (.pointerAdd 9 9 8) := fetch_S1 k 15 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f87 (k : ℕ) : (prog k)[87]? = some (.pointerAdd 6 6 0) := fetch_S1 k 16 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f88 (k : ℕ) : (prog k)[88]? = some (.integerStore 6 9) := fetch_S1 k 17 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f89 (k : ℕ) : (prog k)[89]? = some (.core (.pinc 5)) := fetch_S1 k 18 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f90 (k : ℕ) : (prog k)[90]? = some (.core (.pjle 0 0 73)) := fetch_S1 k 19 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f91 (k : ℕ) : (prog k)[91]? = some (.experiment 4 0) := fetch_S1 k 20 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f92 (k : ℕ) : (prog k)[92]? = some (.pointerAdd 4 4 2) := fetch_S1 k 21 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f93 (k : ℕ) : (prog k)[93]? = some (.core (.pinc 3)) := fetch_S1 k 22 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma f94 (k : ℕ) : (prog k)[94]? = some (.core (.pjle 0 0 71)) := fetch_S1 k 23 (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma m_coin {t : MState} {a d : ℕ} (hf : P[a]? = some (.coin d)) (hout : t.output = none)
    (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) (setpc t a) E =
      ∑ c : Fin 2, 1 / 2 * mass P n evo N (setpc (cset t d c) (a + 1)) E := by
  rw [mass_coin (s := setpc t a) hf hout, Fin.sum_univ_two]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma m_plain {t : MState} {a : ℕ} {i : Instr} (hf : P[a]? = some i) (hp : Plain i)
    (hout : t.output = none) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) (setpc t a) E = mass P n evo N (setpc (ains i t) (a + 1)) E := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) i hf (Plain.isDet hp) hout
  rw [mass_det h, dstep_plain hf hp, ains_setpc, setpc_setpc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma m_jt {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) (setpc t a) E = mass P n evo N (setpc (tick t) tg) E := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) _ hf trivial hout
  rw [mass_det h, pjle_t' hf hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma m_jf {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : ¬ t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) (setpc t a) E = mass P n evo N (setpc (tick t) (a + 1)) E := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) _ hf trivial hout
  rw [mass_det h, pjle_f' hf hc]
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
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma innerPost_ptrs (s : MState) (c1 c2 c3 c4 c5 : Fin 2) (q : ℕ) (h5 : q ≠ 5) (h6 : q ≠ 6)
    (h7 : q ≠ 7) (h8 : q ≠ 8) (h9 : q ≠ 9) :
    (innerPost s c1 c2 c3 c4 c5).core.ptrs q = s.core.ptrs q := by
  simp only [innerPost, ains, cset, tick, Function.update_of_ne h5, Function.update_of_ne h6,
    Function.update_of_ne h7, Function.update_of_ne h8, Function.update_of_ne h9]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma innerPost_p5 (s : MState) (c1 c2 c3 c4 c5 : Fin 2) :
    (innerPost s c1 c2 c3 c4 c5).core.ptrs 5 = s.core.ptrs 5 + 1 := by
  simp only [innerPost, ains, cset, tick, Function.update_self]
  simp [Function.update_apply]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma innerPost_misc (s : MState) (c1 c2 c3 c4 c5 : Fin 2) :
    let t := innerPost s c1 c2 c3 c4 c5
    t.output = s.output ∧ t.durations = s.durations ∧ t.work = s.work + 18 ∧
    t.core.regs = s.core.regs ∧ t.core.mem = s.core.mem := by
  simp only [innerPost, ains, cset, tick]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma innerPost_mem (s : MState) (c1 c2 c3 c4 c5 : Fin 2) :
    (innerPost s c1 c2 c3 c4 c5).intMem = Function.update (Function.update (Function.update s.intMem
      (s.core.ptrs 4 + s.core.ptrs 5) ((c1 : ℤ) + c1 + c2))
      (s.core.ptrs 4 + s.core.ptrs 5 + s.core.ptrs 0) c3)
      (s.core.ptrs 4 + s.core.ptrs 5 + s.core.ptrs 0 + s.core.ptrs 0) ((c4 : ℤ) + c4 + c5) := by
  simp only [innerPost, ains, cset, tick]
  simp only [Function.update_self, Function.update_apply]
  simp
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma iterInner_frame (r : ℕ) (g : Fin r → C5) (s : MState) :
    let t := iterInner r g s
    t.output = s.output ∧ t.durations = s.durations ∧ t.work = s.work + 18 * r ∧
    t.core.regs = s.core.regs ∧ t.core.mem = s.core.mem ∧
    (∀ q, q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 8 → q ≠ 9 → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs 5 = s.core.ptrs 5 + r := by
  induction r generalizing s with
  | zero => simp [iterInner]
  | succ r ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (fun j => g j.succ) (innerC s (g 0))
    obtain ⟨m1, m2, m3, m4, m5⟩ := innerPost_misc s (g 0).1 (g 0).2.1 (g 0).2.2.1 (g 0).2.2.2.1
      (g 0).2.2.2.2
    simp only [iterInner]
    refine ⟨h1.trans m1, h2.trans m2, by rw [h3]; simp only [innerC] at m3 ⊢; rw [m3]; ring,
      h4.trans m4, h5.trans m5, fun q a b c d e => (h6 q a b c d e).trans
        (innerPost_ptrs s _ _ _ _ _ q a b c d e), ?_⟩
    rw [h7]; simp only [innerC]; rw [innerPost_p5]; push_cast; ring
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma innerC_mem (s : MState) (c : C5) : (innerC s c).intMem =
    Function.update (Function.update (Function.update s.intMem
      (s.core.ptrs 4 + s.core.ptrs 5) (cA c))
      (s.core.ptrs 4 + s.core.ptrs 5 + s.core.ptrs 0) (cV c))
      (s.core.ptrs 4 + s.core.ptrs 5 + s.core.ptrs 0 + s.core.ptrs 0) (cB c) := by
  simp only [innerC]; rw [innerPost_mem]; rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma iterInner_mem (r : ℕ) (g : Fin r → C5) (s : MState) (hr : s.core.ptrs 0 = s.core.ptrs 5 + r)
    (h5 : 0 ≤ s.core.ptrs 5) :
    let base := s.core.ptrs 4; let q := s.core.ptrs 5; let nn := s.core.ptrs 0
    let t := iterInner r g s
    (∀ j : Fin r, t.intMem (base + q + j) = cA (g j) ∧ t.intMem (base + q + j + nn) = cV (g j) ∧
      t.intMem (base + q + j + nn + nn) = cB (g j)) ∧
    (∀ z, (∀ j : Fin r, z ≠ base + q + j ∧ z ≠ base + q + j + nn ∧ z ≠ base + q + j + nn + nn) →
      t.intMem z = s.intMem z) := by
  induction r generalizing s with
  | zero => simp [iterInner]
  | succ r ih =>
    intro base q nn t
    have hp0 : (innerC s (g 0)).core.ptrs 0 = nn := innerPost_ptrs _ _ _ _ _ _ 0 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp4 : (innerC s (g 0)).core.ptrs 4 = base := innerPost_ptrs _ _ _ _ _ _ 4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp5 : (innerC s (g 0)).core.ptrs 5 = q + 1 := innerPost_p5 _ _ _ _ _ _
    obtain ⟨A1, A2⟩ := ih (fun j => g j.succ) (innerC s (g 0)) (by rw [hp0, hp5]; simp only [nn, q, hr]; push_cast; ring)
      (by rw [hp5]; omega)
    simp only [hp0, hp4, hp5] at A1 A2
    have hm := innerC_mem s (g 0)
    have hnn : nn = q + (r + 1 : ℕ) := hr
    constructor
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [t, iterInner, Fin.val_zero, Nat.cast_zero, add_zero]
        rw [A2, A2, A2]
        · rw [hm]; simp [Function.update_apply, base, q, nn]; push_cast at hnn ⊢; omega
        all_goals intro j'; push_cast at hnn ⊢; refine ⟨?_, ?_, ?_⟩ <;> omega
      · obtain ⟨e1, e2, e3⟩ := A1 j
        simp only [t, iterInner, Fin.val_succ]
        push_cast
        refine ⟨?_, ?_, ?_⟩
        · rw [show base + q + ((j : ℤ) + 1) = base + (q + 1) + j by ring]; exact e1
        · rw [show base + q + ((j : ℤ) + 1) + nn = base + (q + 1) + j + nn by ring]; exact e2
        · rw [show base + q + ((j : ℤ) + 1) + nn + nn = base + (q + 1) + j + nn + nn by ring]; exact e3
    · intro z hz
      simp only [t, iterInner]
      rw [A2 z (fun j => by
        have := hz j.succ; simp only [Fin.val_succ] at this; push_cast at this
        refine ⟨?_, ?_, ?_⟩
        · intro h; apply this.1; rw [h]; ring
        · intro h; apply this.2.1; rw [h]; ring
        · intro h; apply this.2.2; rw [h]; ring), hm]
      have h0 := hz 0
      simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h0
      simp [Function.update_apply, h0.1, h0.2.1, h0.2.2, base, q, nn]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma cA_range (c : C5) : 0 ≤ cA c ∧ cA c ≤ 3 := by
  unfold cA; have := c.1.isLt; have := c.2.2.1.isLt; omega
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma cB_range (c : C5) : 0 ≤ cB c ∧ cB c ≤ 3 := by
  unfold cB; have := c.2.2.2.1.isLt; have := c.2.2.2.2.isLt; omega
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma cV_range (c : C5) : cV c = 0 ∨ cV c = 1 := by
  unfold cV; have := c.2.2.1.isLt; omega
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma pre1_ptrs (s : MState) (q : ℕ) (hq : q ≠ 5) : (pre1 s).core.ptrs q = s.core.ptrs q := by
  simp [pre1, ains, tick, Function.update_of_ne hq]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma pre1_p5 (s : MState) : (pre1 s).core.ptrs 5 = 0 := by simp [pre1, ains, tick]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma pre2_facts (s : MState) (g : Fin n → C5) (h0 : s.core.ptrs 0 = n) :
    let t := pre2 n s g
    t.output = s.output ∧ t.durations = s.durations ∧ t.work = s.work + 18 * n + 3 ∧
    t.core.regs = s.core.regs ∧ t.core.mem = s.core.mem ∧
    (∀ q, q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 8 → q ≠ 9 → t.core.ptrs q = s.core.ptrs q) ∧
    (∀ j : Fin n, t.intMem (s.core.ptrs 4 + j) = cA (g j) ∧
      t.intMem (s.core.ptrs 4 + (n + j)) = cV (g j) ∧
      t.intMem (s.core.ptrs 4 + (2 * n + j)) = cB (g j)) ∧
    (∀ z, (z < s.core.ptrs 4 ∨ s.core.ptrs 4 + 3 * n ≤ z) → t.intMem z = s.intMem z) := by
  intro t
  have hr : (pre1 s).core.ptrs 0 = (pre1 s).core.ptrs 5 + n := by
    rw [pre1_ptrs s 0 (by norm_num), pre1_p5, h0]; ring
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := iterInner_frame n g (pre1 s)
  obtain ⟨m1, m2⟩ := iterInner_mem n g (pre1 s) hr (by rw [pre1_p5])
  simp only [pre1_ptrs s 0 (by norm_num), pre1_ptrs s 4 (by norm_num), pre1_p5, h0, add_zero] at m1 m2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, pre2, tick_output]; rw [f1]; simp [pre1]
  · simp only [t, pre2, tick]; rw [f2]; simp [pre1, ains, tick]
  · simp only [t, pre2, tick]; rw [f3]; simp [pre1, ains, tick]; ring
  · simp only [t, pre2, tick]; rw [f4]; simp [pre1, ains, tick]
  · simp only [t, pre2, tick]; rw [f5]; simp [pre1, ains, tick]
  · intro q a b c d e; simp only [t, pre2, tick]; rw [f6 q a b c d e, pre1_ptrs s q a]
  · intro j; obtain ⟨e1, e2, e3⟩ := m1 j
    simp only [t, pre2, tick]
    refine ⟨e1, ?_, ?_⟩
    · rw [show s.core.ptrs 4 + ((n : ℤ) + j) = s.core.ptrs 4 + j + n by ring]; exact e2
    · rw [show s.core.ptrs 4 + (2 * (n : ℤ) + j) = s.core.ptrs 4 + j + n + n by ring]; exact e3
  · intro z hz
    simp only [t, pre2, tick]
    rw [m2 z (fun j => by have := j.isLt; refine ⟨?_, ?_, ?_⟩ <;> omega)]
    simp [pre1, ains, tick]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma pre2_exp (s : MState) (g : Fin n → C5) (h0 : s.core.ptrs 0 = n) :
    expA n (setpc (pre2 n s g) 91) 4 = (fun j => letA (g j)) ∧
    expV n (setpc (pre2 n s g) 91) 4 = (fun j => bitV (g j)) ∧
    expB n (setpc (pre2 n s g) 91) 4 = (fun j => letB (g j)) := by
  obtain ⟨-, -, -, -, -, f6, f7, -⟩ := pre2_facts s g h0
  have h4 := f6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · simp only [expA, setpc, h4, (f7 j).1, letA]
  · simp only [expV, setpc, h4, (f7 j).2.1, bitV]
  · simp only [expB, setpc, h4, (f7 j).2.2, letB]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma outerPost_eq (s : MState) (g : Fin n → C5) (w : Qubits n) :
    outerPost n s g w = tick (ains (.core (.pinc 3)) (ains (.pointerAdd 4 4 2) (expSt0 n (pre2 n s g) w))) :=
  rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma outerPost_facts (s : MState) (g : Fin n → C5) (w : Qubits n) (h0 : s.core.ptrs 0 = n) :
    let t := outerPost n s g w
    t.output = s.output ∧ t.durations = s.durations ++ [s.core.regs 0] ∧
    t.work = s.work + (19 * n + 7) ∧ t.core.regs = s.core.regs ∧ t.core.mem = s.core.mem ∧
    (∀ q, q ≠ 3 → q ≠ 4 → q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 8 → q ≠ 9 → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs 3 = s.core.ptrs 3 + 1 ∧ t.core.ptrs 4 = s.core.ptrs 4 + s.core.ptrs 2 ∧
    (∀ j : Fin n, t.intMem (s.core.ptrs 4 + j) = cA (g j) ∧
      t.intMem (s.core.ptrs 4 + (n + j)) = cV (g j) ∧
      t.intMem (s.core.ptrs 4 + (2 * n + j)) = cB (g j) ∧
      t.intMem (s.core.ptrs 4 + (3 * n + j)) = if w j then 1 else 0) ∧
    (∀ z, (z < s.core.ptrs 4 ∨ s.core.ptrs 4 + 4 * n ≤ z) → t.intMem z = s.intMem z) := by
  intro t
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := pre2_facts s g h0
  have h4 := f6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := f6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := f6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm : t.intMem = (expSt0 n (pre2 n s g) w).intMem := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, outerPost_eq, tick_output, ains_output']; simp [expSt0, f1]
  · simp [t, outerPost_eq, tick, ains, expSt0, f2, f4]
  · simp only [t, outerPost_eq, tick, ains, expSt0, f3]; ring
  · simp [t, outerPost_eq, tick, ains, expSt0, f4]
  · simp [t, outerPost_eq, tick, ains, expSt0, f5]
  · intro q a b c d e f g'
    simp [t, outerPost_eq, tick, ains, expSt0, Function.update_of_ne a, Function.update_of_ne b,
      f6 q c d e f g']
  · simp [t, outerPost_eq, tick, ains, expSt0, h3]
  · simp [t, outerPost_eq, tick, ains, expSt0, h4, h2]
  · intro j
    obtain ⟨e1, e2, e3⟩ := f7 j
    have hj := j.isLt
    rw [hm]; simp only [expSt0, h4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dif_neg (by omega), e1]
    · rw [dif_neg (by omega), e2]
    · rw [dif_neg (by omega), e3]
    · rw [dif_pos (by omega)]
      have e : (⟨(s.core.ptrs 4 + (3 * n + j) - (s.core.ptrs 4 + 3 * n)).toNat, by omega⟩ : Fin n) = j :=
        Fin.ext (by simp)
      rw [e]
  · intro z hz
    rw [hm]; simp only [expSt0, h4]
    rw [dif_neg (by omega), f8 z (by omega)]
end LindbladStructLearn.Mach.A1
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
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g71 {k : ℕ} {P : Program} (hP : Agrees P k) : P[71]? = (prog k)[71]? := hP 71 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g72 {k : ℕ} {P : Program} (hP : Agrees P k) : P[72]? = (prog k)[72]? := hP 72 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g73 {k : ℕ} {P : Program} (hP : Agrees P k) : P[73]? = (prog k)[73]? := hP 73 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g74 {k : ℕ} {P : Program} (hP : Agrees P k) : P[74]? = (prog k)[74]? := hP 74 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g75 {k : ℕ} {P : Program} (hP : Agrees P k) : P[75]? = (prog k)[75]? := hP 75 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g76 {k : ℕ} {P : Program} (hP : Agrees P k) : P[76]? = (prog k)[76]? := hP 76 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g77 {k : ℕ} {P : Program} (hP : Agrees P k) : P[77]? = (prog k)[77]? := hP 77 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g78 {k : ℕ} {P : Program} (hP : Agrees P k) : P[78]? = (prog k)[78]? := hP 78 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g79 {k : ℕ} {P : Program} (hP : Agrees P k) : P[79]? = (prog k)[79]? := hP 79 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g80 {k : ℕ} {P : Program} (hP : Agrees P k) : P[80]? = (prog k)[80]? := hP 80 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g81 {k : ℕ} {P : Program} (hP : Agrees P k) : P[81]? = (prog k)[81]? := hP 81 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g82 {k : ℕ} {P : Program} (hP : Agrees P k) : P[82]? = (prog k)[82]? := hP 82 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g83 {k : ℕ} {P : Program} (hP : Agrees P k) : P[83]? = (prog k)[83]? := hP 83 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g84 {k : ℕ} {P : Program} (hP : Agrees P k) : P[84]? = (prog k)[84]? := hP 84 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g85 {k : ℕ} {P : Program} (hP : Agrees P k) : P[85]? = (prog k)[85]? := hP 85 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g86 {k : ℕ} {P : Program} (hP : Agrees P k) : P[86]? = (prog k)[86]? := hP 86 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g87 {k : ℕ} {P : Program} (hP : Agrees P k) : P[87]? = (prog k)[87]? := hP 87 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g88 {k : ℕ} {P : Program} (hP : Agrees P k) : P[88]? = (prog k)[88]? := hP 88 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g89 {k : ℕ} {P : Program} (hP : Agrees P k) : P[89]? = (prog k)[89]? := hP 89 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g90 {k : ℕ} {P : Program} (hP : Agrees P k) : P[90]? = (prog k)[90]? := hP 90 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g91 {k : ℕ} {P : Program} (hP : Agrees P k) : P[91]? = (prog k)[91]? := hP 91 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g92 {k : ℕ} {P : Program} (hP : Agrees P k) : P[92]? = (prog k)[92]? := hP 92 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g93 {k : ℕ} {P : Program} (hP : Agrees P k) : P[93]? = (prog k)[93]? := hP 93 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma g94 {k : ℕ} {P : Program} (hP : Agrees P k) : P[94]? = (prog k)[94]? := hP 94 (by norm_num) (by norm_num)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ}
lemma pre2_validG (s : MState) (g : Fin n → C5) (h0 : s.core.ptrs 0 = n) (hr0 : 0 ≤ s.core.regs 0) :
    ExpValid n (setpc (pre2 n s g) 91) 4 0 := by
  obtain ⟨-, -, -, f4, -, f6, f7, -⟩ := pre2_facts s g h0
  refine ⟨by simp [setpc, f4, hr0], fun i => ?_⟩
  simp only [setpc, f6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨e1, e2, e3⟩ := f7 i
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact cA_range _
  · rw [e2]; exact cV_range _
  · rw [e3]; exact cB_range _
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ}
lemma inner_mass_G (k : ℕ) {P : Program} (hP : Agrees P k) (s : MState) (hout : s.output = none)
    (hc : ¬ s.core.ptrs 0 ≤ s.core.ptrs 5) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 18) (setpc s 73) E =
      ∑ c1 : Fin 2, ∑ c2 : Fin 2, ∑ c3 : Fin 2, ∑ c4 : Fin 2, ∑ c5 : Fin 2,
        1 / 2 * (1 / 2 * (1 / 2 * (1 / 2 * (1 / 2 *
          mass P n evo N (setpc (innerPost s c1 c2 c3 c4 c5) 73) E)))) := by
  rw [m_jf ((g73 hP).trans (f73 k)) hc hout]
  simp (disch := simp [hout]) only [m_coin ((g74 hP).trans (f74 k)), m_coin ((g75 hP).trans (f75 k)), m_coin ((g80 hP).trans (f80 k)), m_coin ((g83 hP).trans (f83 k)),
    m_coin ((g84 hP).trans (f84 k)), m_plain ((g76 hP).trans (f76 k)) trivial, m_plain ((g77 hP).trans (f77 k)) trivial, m_plain ((g78 hP).trans (f78 k)) trivial,
    m_plain ((g79 hP).trans (f79 k)) trivial, m_plain ((g81 hP).trans (f81 k)) trivial, m_plain ((g82 hP).trans (f82 k)) trivial,
    m_plain ((g85 hP).trans (f85 k)) trivial, m_plain ((g86 hP).trans (f86 k)) trivial, m_plain ((g87 hP).trans (f87 k)) trivial,
    m_plain ((g88 hP).trans (f88 k)) trivial, m_plain ((g89 hP).trans (f89 k)) trivial, m_jt ((g90 hP).trans (f90 k))]
  simp only [Finset.mul_sum]
  rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ}
lemma inner_mass_p_G (k : ℕ) {P : Program} (hP : Agrees P k) (s : MState) (hout : s.output = none)
    (hc : ¬ s.core.ptrs 0 ≤ s.core.ptrs 5) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 18) (setpc s 73) E =
      ∑ c : C5, 1 / 32 * mass P n evo N (setpc (innerC s c) 73) E := by
  rw [inner_mass_G k hP s hout hc]
  simp only [Fintype.sum_prod_type, innerC]
  congr 1; funext c1; congr 1; funext c2; congr 1; funext c3; congr 1; funext c4; congr 1; funext c5
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  norm_num [ENNReal.div_eq_inv_mul]
  have : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ * 2⁻¹ * 2⁻¹ * 2⁻¹ = 2⁻¹ ^ 5 := by ring
  rw [this, ← ENNReal.inv_pow]; norm_num
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ}
lemma loop_mass_G (k : ℕ) {P : Program} (hP : Agrees P k) (N : ℕ) (E : MState → Prop) : ∀ (r : ℕ) (s : MState),
    s.output = none → s.core.ptrs 0 = s.core.ptrs 5 + r →
    mass P n evo (N + 18 * r + 1) (setpc s 73) E =
      ∑ g : Fin r → C5, (1 / 32) ^ r * mass P n evo N (setpc (tick (iterInner r g s)) 91) E := by
  intro r
  induction r with
  | zero =>
    intro s hout h0
    rw [m_jt ((g73 hP).trans (f73 k)) (by simp at h0; rw [h0]) hout]
    simp [iterInner]
  | succ r ih =>
    intro s hout h0
    have hc : ¬ s.core.ptrs 0 ≤ s.core.ptrs 5 := by push_cast at h0; omega
    rw [show N + 18 * (r + 1) + 1 = (N + 18 * r + 1) + 18 by ring, inner_mass_p_G k hP s hout hc]
    have key : ∀ c : C5, mass P n evo (N + 18 * r + 1) (setpc (innerC s c) 73) E =
        ∑ g : Fin r → C5, (1 / 32) ^ r *
          mass P n evo N (setpc (tick (iterInner r g (innerC s c))) 91) E := by
      intro c
      apply ih
      · obtain ⟨m1, -⟩ := innerPost_misc s c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
        exact m1.trans hout
      · simp only [innerC]
        rw [innerPost_ptrs _ _ _ _ _ _ 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), innerPost_p5, h0]; push_cast; ring
    simp_rw [key, Finset.mul_sum]
    have hcomp := (Fin.consEquiv (fun _ : Fin (r + 1) => C5)).sum_comp (fun G =>
      (1 / 32 : ℝ≥0∞) ^ (r + 1) * mass P n evo N (setpc (tick (iterInner (r + 1) G s)) 91) E)
    rw [← hcomp]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun g _ => ?_))
    simp only [Fin.consEquiv_apply, iterInner, Fin.cons_zero, Fin.cons_succ]
    rw [← mul_assoc, pow_succ']
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ}
lemma m_exp_G (k : ℕ) {P : Program} (hP : Agrees P k) (t : MState) (hout : t.output = none) (hv : ExpValid n (setpc t 91) 4 0)
    (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) (setpc t 91) E = ∑ w : Qubits n,
      ENNReal.ofReal (bornAmp (evo (t.core.regs 0)) (expA n (setpc t 91) 4) (expV n (setpc t 91) 4)
        (expB n (setpc t 91) 4) w).re * mass P n evo N (setpc (expSt0 n t w) 92) E := by
  rw [mass_succ, branches_exp (s := setpc t 91) ((g91 hP).trans (f91 k)) hout hv, List.map_map]
  rw [Finset.sum_map_toList]
  rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ}
/-- one sampling round, from pc 71 back to pc 71 -/
lemma outer_mass_G (k : ℕ) {P : Program} (hP : Agrees P k) (s : MState) (hout : s.output = none) (h0 : s.core.ptrs 0 = n)
    (hr0 : s.core.regs 0 = τ0) (hτ : 0 ≤ τ0) (hlt : ¬ s.core.ptrs 1 ≤ s.core.ptrs 3) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + (18 * n + 7)) (setpc s 71) E =
      ∑ g : Fin n → C5, ∑ w : Qubits n, wtt evo τ0 g w *
        mass P n evo N (setpc (outerPost n s g w) 71) E := by
  rw [show N + (18 * n + 7) = ((N + 3 + 1) + 18 * n + 1) + 1 + 1 by ring]
  rw [m_jf ((g71 hP).trans (f71 k)) hlt hout, m_plain ((g72 hP).trans (f72 k)) trivial (by simp [hout])]
  have hr : (pre1 s).core.ptrs 0 = (pre1 s).core.ptrs 5 + n := by
    rw [pre1_ptrs s 0 (by norm_num), pre1_p5, h0]; ring
  rw [show ains (.core (.pset 5 0)) (tick s) = pre1 s from rfl,
    loop_mass_G k hP (N + 3 + 1) E n (pre1 s) (by simp [pre1, hout]) hr]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨f1, -, -, f4, -, f6, -, -⟩ := pre2_facts s g h0
  have ho2 : (pre2 n s g).output = none := f1.trans hout
  rw [show tick (iterInner n g (pre1 s)) = pre2 n s g from rfl,
    m_exp_G k hP (pre2 n s g) ho2 (pre2_validG s g h0 (hr0 ▸ hτ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_assoc]
  obtain ⟨eA, eV, eB⟩ := pre2_exp s g h0
  have hreg : (setpc (pre2 n s g) 91).core.regs 0 = τ0 := by simp [setpc, f4, hr0]
  rw [m_plain ((g92 hP).trans (f92 k)) trivial (by simp [expSt0, ho2]), m_plain ((g93 hP).trans (f93 k)) trivial (by simp [expSt0, ho2]),
    m_jt ((g94 hP).trans (f94 k)) le_rfl (by simp [expSt0, ho2])]
  have hr2 : (pre2 n s g).core.regs 0 = τ0 := by rw [f4, hr0]
  simp only [wtt, eA, eV, eB, hr2]
  rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ}
lemma outerLoop_mass_G (k N : ℕ) {P : Program} (hP : Agrees P k) (hτ : 0 ≤ τ0) (E : MState → Prop) : ∀ (r : ℕ) (s : MState),
    s.output = none → s.core.ptrs 0 = n → s.core.regs 0 = τ0 → s.core.ptrs 3 + r ≤ s.core.ptrs 1 →
    mass P n evo (N + r * (18 * n + 7)) (setpc s 71) E =
      ∑ G : Fin r → Rd n, (∏ i, wtt evo τ0 (G i).1 (G i).2) *
        mass P n evo N (setpc (iterOuter r G s) 71) E := by
  intro r
  induction r with
  | zero => intro s _ _ _ _; simp [iterOuter]
  | succ r ih =>
    intro s hout h0 hr0 hle
    rw [show N + (r + 1) * (18 * n + 7) = (N + r * (18 * n + 7)) + (18 * n + 7) by ring,
      outer_mass_G k hP s hout h0 hr0 hτ (by push_cast at hle; omega)]
    have key : ∀ g w, mass P n evo (N + r * (18 * n + 7)) (setpc (outerPost n s g w) 71) E =
        ∑ G : Fin r → Rd n, (∏ i, wtt evo τ0 (G i).1 (G i).2) *
          mass P n evo N (setpc (iterOuter r G (outerPost n s g w)) 71) E := by
      intro g w
      obtain ⟨o1, -, -, o4, -, o6, o7, -⟩ := outerPost_facts s g w h0
      apply ih
      · rw [o1, hout]
      · rw [o6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num), h0]
      · rw [o4, hr0]
      · rw [o7, o6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)]; push_cast at hle; omega
    simp_rw [key, Finset.mul_sum]
    have hcomp := (Fin.consEquiv (fun _ : Fin (r + 1) => Rd n)).sum_comp (fun G =>
      (∏ i, wtt evo τ0 (G i).1 (G i).2) * mass P n evo N (setpc (iterOuter (r + 1) G s) 71) E)
    rw [← hcomp]
    conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun w _ =>
      Finset.sum_congr rfl (fun G _ => ?_)))
    simp only [Fin.consEquiv_apply, iterOuter, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
    ring
end LindbladStructLearn.Mach.A1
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

namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
theorem _root_.solution :
    ∀ {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} {τ0 : ℝ} (k N : ℕ) {P : Program} (hP : Agrees P k) (hτ : 0 ≤ τ0) (E : MState → Prop),
    ∀ (r : ℕ) (s : MState),
    s.output = none → s.core.ptrs 0 = n → s.core.regs 0 = τ0 → s.core.ptrs 3 + r ≤ s.core.ptrs 1 →
    mass P n evo (N + r * (18 * n + 7)) (setpc s 71) E =
      ∑ G : Fin r → Rd n, (∏ i, wtt evo τ0 (G i).1 (G i).2) *
        mass P n evo N (setpc (iterOuter r G s) 71) E :=
  @LindbladStructLearn.Mach.A1.outerLoop_mass_G
end LindbladStructLearn.Mach.A1
