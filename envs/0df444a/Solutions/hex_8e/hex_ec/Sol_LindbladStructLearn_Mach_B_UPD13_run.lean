-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.UPD13_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:52:38.266352+00:00
-- url     : https://prove2.me/submissions/0e706a8b-d619-4b2a-9bb1-3bb31262174e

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
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_regs (s : MState) : (tick s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.last {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma updBody_steps (y : MState) : updBody13.steps y ≤ 41 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [updBody13, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma updBody_noloop : updBody13.NoLoop := by simp [updBody13, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma updBody_fin (k : ℕ) (y : MState) (h18 : y.core.ptrs 18 = 3 * k + 3) :
    let u := updBody13.fin y
    let b := y.core.ptrs 300
    let B := y.core.ptrs 301
    let τ := y.core.regs 306
    let a := y.core.mem (B - 1) - y.core.mem (b + 3 * k + 1)
    let c := y.core.mem (B - 2) - y.core.mem (b + 3 * k + 2)
    let f := if y.core.ptrs 310 ≤ y.core.ptrs 309 then 1 else y.core.mem B
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 300 → q ≠ 301 → q ≠ 302 → q ≠ 305 → q ≠ 312 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 300 = b + (3 * k + 3) ∧ u.core.ptrs 301 = B - 3 ∧ u.core.ptrs 302 = y.core.ptrs 302 + 1 ∧
    u.core.regs 306 = τ ∧
    u.core.mem = Function.update (Function.update (Function.update (Function.update y.core.mem
      (B - 1) (thrRe τ a c)) (B - 2) (thrIm τ a c)) (b + 3 * k + 1) (thrRe τ a c * f))
      (b + 3 * k + 2) (thrIm τ a c * f) := by
  intro u b B τ a c f
  have e1 : y.core.ptrs 300 + (3 * (k : ℤ) + 3) - 1 - 1 = y.core.ptrs 300 + 3 * k + 1 := by ring
  have e2 : y.core.ptrs 300 + (3 * (k : ℤ) + 3) - 1 = y.core.ptrs 300 + 3 * k + 2 := by ring
  have e3 : y.core.ptrs 301 - 1 - 1 = y.core.ptrs 301 - 2 := by ring
  have e4 : y.core.ptrs 300 + 3 * (k : ℤ) + 2 - 1 = y.core.ptrs 300 + 3 * k + 1 := by ring
  have e5 : y.core.ptrs 300 + 3 * (k : ℤ) + 1 + 1 = y.core.ptrs 300 + 3 * k + 2 := by ring
  have n1 : y.core.ptrs 301 ≠ y.core.ptrs 301 - 1 := by omega
  have n2 : y.core.ptrs 301 ≠ y.core.ptrs 301 - 2 := by omega
  have n3 : y.core.ptrs 301 - 1 ≠ y.core.ptrs 301 - 2 := by omega
  simp only [u, updBody13, sq, Stmt2.fin]
  by_cases h1 : (y.core.mem (y.core.ptrs 301 - 1) - y.core.mem (y.core.ptrs 300 + 3 * k + 1)) *
      (y.core.mem (y.core.ptrs 301 - 1) - y.core.mem (y.core.ptrs 300 + 3 * k + 1)) +
      (y.core.mem (y.core.ptrs 301 - 2) - y.core.mem (y.core.ptrs 300 + 3 * k + 2)) *
      (y.core.mem (y.core.ptrs 301 - 2) - y.core.mem (y.core.ptrs 300 + 3 * k + 2)) ≤
      y.core.regs 306 * y.core.regs 306 <;>
  by_cases h2 : y.core.ptrs 310 ≤ y.core.ptrs 309 <;>
  simp [Stmt2.fin, Function.update_apply, h18, e1, e2, e3, e4, e5, n1, n2, n3, h1, h2, thrRe, thrIm, a, c, τ, b, B, f]
  all_goals exact ⟨fun q q1 q2 q3 q4 q5 => by
    simp only [q1, q2, q3, q4, q5, if_false]; (try split_ifs with h0 <;> (try subst h0) <;> rfl), by ring⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma bkA_def (j : ℕ) : bkA j = -2 - 3 * (j : ℤ) := rfl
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rec_ne (k : ℕ) (p : ℤ) (j j' : ℕ) (h : j ≠ j') (c c' : ℤ) (h1 : 1 ≤ c) (h2 : c ≤ 2) (h1' : 1 ≤ c')
    (h2' : c' ≤ 2) : recA k p j + 3 * k + c ≠ recA k p j' + 3 * k + c' := fun e =>
  h (recA_inj (k := k) p j j' (3 * k + c) (3 * k + c') (by omega) (by omega) (by omega) (by omega)
    (by linarith)).1
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option hygiene false in

set_option maxHeartbeats 400000 in
theorem UPD13_run (k K : ℕ) (x : MState) (p : ℤ) (h12 : x.core.ptrs 12 = p) (hp : 36 ≤ p)
    (h14 : x.core.ptrs 14 = K) (h18 : x.core.ptrs 18 = 3 * k + 3) (j T : ℤ) (τ : ℝ)
    (hj : x.intMem (-1) = j) (hT : x.intMem 1 = T) (hτ : x.core.mem (-1) = τ) :
    Runs UPD13 x (fun u =>
      u.intMem = Function.update x.intMem (-1) (j + 1) ∧ u.output = x.output ∧ u.durations = x.durations ∧
      (∀ q, q < 300 → u.core.ptrs q = x.core.ptrs q) ∧
      u.core.ptrs 309 = j + 1 ∧ u.core.ptrs 310 = T ∧
      u.core.mem (-1) = τ * (1 / 2) ∧
      (∀ jr < K,
        let a := x.core.mem (bkA jr - 1) - x.core.mem (recA k p jr + 3 * k + 1)
        let b := x.core.mem (bkA jr - 2) - x.core.mem (recA k p jr + 3 * k + 2)
        let f := if T ≤ j + 1 then 1 else x.core.mem (bkA jr)
        u.core.mem (bkA jr) = x.core.mem (bkA jr) ∧
        u.core.mem (bkA jr - 1) = thrRe τ a b ∧ u.core.mem (bkA jr - 2) = thrIm τ a b ∧
        u.core.mem (recA k p jr + 3 * k + 1) = thrRe τ a b * f ∧
        u.core.mem (recA k p jr + 3 * k + 2) = thrIm τ a b * f) ∧
      (∀ z, z ≠ -1 → (∀ jr < K, z ≠ bkA jr ∧ z ≠ bkA jr - 1 ∧ z ≠ bkA jr - 2 ∧
          z ≠ recA k p jr + 3 * k + 1 ∧ z ≠ recA k p jr + 3 * k + 2) → u.core.mem z = x.core.mem z))
      (updCost K) := by
  classical
  set A : ℕ → ℝ := fun jr => x.core.mem (bkA jr - 1) - x.core.mem (recA k p jr + 3 * k + 1) with hA
  set Bv : ℕ → ℝ := fun jr => x.core.mem (bkA jr - 2) - x.core.mem (recA k p jr + 3 * k + 2) with hBv
  set F : ℕ → ℝ := fun jr => if T ≤ j + 1 then 1 else x.core.mem (bkA jr) with hF
  set I1 := Function.update x.intMem (-1) (j + 1) with hI1
  let Inv : ℕ → MState → Prop := fun jr s =>
    s.intMem = I1 ∧ s.output = x.output ∧ s.durations = x.durations ∧
    (∀ q, q < 300 → s.core.ptrs q = x.core.ptrs q) ∧ s.core.ptrs 309 = j + 1 ∧ s.core.ptrs 310 = T ∧
    s.core.ptrs 300 = recA k p jr ∧ s.core.ptrs 301 = bkA jr ∧ s.core.ptrs 302 = jr ∧ s.core.regs 306 = τ ∧
    (∀ j' < jr, s.core.mem (bkA j' - 1) = thrRe τ (A j') (Bv j') ∧ s.core.mem (bkA j' - 2) = thrIm τ (A j') (Bv j') ∧
      s.core.mem (recA k p j' + 3 * k + 1) = thrRe τ (A j') (Bv j') * F j' ∧
      s.core.mem (recA k p j' + 3 * k + 2) = thrIm τ (A j') (Bv j') * F j') ∧
    (∀ z, (∀ j' < jr, z ≠ bkA j' - 1 ∧ z ≠ bkA j' - 2 ∧ z ≠ recA k p j' + 3 * k + 1 ∧
      z ≠ recA k p j' + 3 * k + 2) → s.core.mem z = x.core.mem z)
  simp only [UPD13, sq, ps, rld, ild, pin, ist, pcp, rcn, rmu, rst]
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
  refine Runs.seq_pred (Runs.forLoop (x := 14) (y := 302) Inv K 41 (fun jr s hs => ⟨?_, hs.2.2.2.2.2.2.2.2.1⟩)
    (fun jr hjr s hs => ?_) _ ?_) (fun u hu => ?_) (by unfold updCost; ring_nf; omega)
  · rw [hs.2.2.2.1 14 (by norm_num), h14]
  · -- one record
    obtain ⟨si, so, sd, sp, s309, s310, s300, s301, s302, s306, sdone, sfr⟩ := hs
    refine Runs.of_fin updBody_noloop ?_ (updBody_steps _)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := updBody_fin k (tick s)
      (by rw [tick_ptrs, sp 18 (by norm_num), h18])
    simp only [tick_ptrs, tick_regs, tick_mem, s300, s301, s306, s309, s310] at c4 c5 c6 c7 c8 c9
    have hb1 : s.core.mem (bkA jr - 1) = x.core.mem (bkA jr - 1) := sfr _ fun j' hj' =>
      ⟨by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)⟩
    have hb2 : s.core.mem (bkA jr - 2) = x.core.mem (bkA jr - 2) := sfr _ fun j' hj' =>
      ⟨by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)⟩
    have hb0 : s.core.mem (bkA jr) = x.core.mem (bkA jr) := sfr _ fun j' hj' =>
      ⟨by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)⟩
    have hv1 : s.core.mem (recA k p jr + 3 * k + 1) = x.core.mem (recA k p jr + 3 * k + 1) := sfr _ fun j' hj' =>
      ⟨by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), rec_ne k p jr j' (by omega) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        rec_ne k p jr j' (by omega) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    have hv2 : s.core.mem (recA k p jr + 3 * k + 2) = x.core.mem (recA k p jr + 3 * k + 2) := sfr _ fun j' hj' =>
      ⟨by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), rec_ne k p jr j' (by omega) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        rec_ne k p jr j' (by omega) 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    rw [hb1, hb2, hb0, hv1, hv2] at c9
    set u := updBody13.fin (tick s) with hu
    have d12 : bkA jr - 1 ≠ bkA jr - 2 := by omega
    have d13 : bkA jr - 1 ≠ recA k p jr + 3 * k + 1 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
    have d14 : bkA jr - 1 ≠ recA k p jr + 3 * k + 2 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
    have d23 : bkA jr - 2 ≠ recA k p jr + 3 * k + 1 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
    have d24 : bkA jr - 2 ≠ recA k p jr + 3 * k + 2 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
    have d34 : recA k p jr + 3 * k + 1 ≠ recA k p jr + 3 * k + 2 := by omega
    have hupd : ∀ z, z ≠ bkA jr - 1 → z ≠ bkA jr - 2 → z ≠ recA k p jr + 3 * k + 1 →
        z ≠ recA k p jr + 3 * k + 2 → u.core.mem z = s.core.mem z := by
      intro z h1 h2 h3 h4
      rw [c9, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
        Function.update_of_ne h1]
    refine ⟨by rw [tick_intMem, c1, tick_intMem, si], by rw [tick_output, c2, tick_output, so],
      by rw [tick_durations, c3, tick_durations, sd], fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tick_ptrs, c4 q (by omega) (by omega) (by omega) (by omega) (by omega), sp q hq]
    · rw [tick_ptrs, c4 309 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), s309]
    · rw [tick_ptrs, c4 310 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), s310]
    · rw [tick_ptrs, c5]; unfold recA; push_cast; ring
    · rw [tick_ptrs, c6]; unfold bkA; push_cast; ring
    · rw [tick_ptrs, c7, s302]; push_cast; ring
    · rw [tick_regs, c8]
    · intro j' hj'
      rw [tick_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | rfl
      · obtain ⟨e1, e2, e3, e4⟩ := sdone j' hlt
        have hne : j' ≠ jr := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hupd _ (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)), e1]
        · rw [hupd _ (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)), e2]
        · rw [hupd _ (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega))
            (rec_ne k p j' jr hne 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (rec_ne k p j' jr hne 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)), e3]
        · rw [hupd _ (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)) (by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega))
            (rec_ne k p j' jr hne 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (rec_ne k p j' jr hne 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)), e4]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [c9, Function.update_of_ne d14, Function.update_of_ne d13, Function.update_of_ne d12,
            Function.update_self]
        · rw [c9, Function.update_of_ne d24, Function.update_of_ne d23, Function.update_self]
        · rw [c9, Function.update_of_ne d34, Function.update_self]
        · rw [c9, Function.update_self]
    · intro z hz
      rw [tick_mem]
      obtain ⟨z1, z2, z3, z4⟩ := hz jr (Nat.lt_succ_self _)
      rw [hupd z z1 z2 z3 z4]
      exact sfr z fun j' hj' => hz j' (by omega)
  · -- initial state
    refine ⟨?_, rfl, rfl, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j' hj' => absurd hj' (by omega),
      fun z _ => ?_⟩
    all_goals simp [Function.update_apply, hj, hT, hτ, h12, hI1, recA, bkA]
    split_ifs <;> first | rfl | omega
  · -- after the loop
    obtain ⟨sT, ⟨si, so, sd, sp, s309, s310, s300, s301, s302, s306, sdone, sfr⟩, rfl⟩ := hu
    refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
    refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
    refine Runs.ins_pred (by trivial) ?_ (by unfold updCost; omega)
    refine Runs.last (by trivial) ?_ (by unfold updCost; omega)
    simp only [ains_const, ains_mul, ains_pset, ains_store, tick_eq]
    refine ⟨si, so, sd, fun q hq => ?_, ?_, ?_, ?_, fun jr hjr => ?_, fun z hz1 hz => ?_⟩
    · simp [Function.update_apply, show q ≠ 305 by omega, sp q hq]
    · simp [Function.update_apply, s309]
    · simp [Function.update_apply, s310]
    · simp [Function.update_apply, s306]
    · obtain ⟨e1, e2, e3, e4⟩ := sdone jr hjr
      have n0 : bkA jr ≠ -1 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
      have n1 : bkA jr - 1 ≠ -1 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
      have n2 : bkA jr - 2 ≠ -1 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
      have n3 : recA k p jr + 3 * k + 1 ≠ -1 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
      have n4 : recA k p jr + 3 * k + 2 ≠ -1 := by (have := bkA_def jr; have := bkA_def jr; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp jr; omega)
      simp only [Function.update_self, Function.update_of_ne n0, Function.update_of_ne n1,
        Function.update_of_ne n2, Function.update_of_ne n3, Function.update_of_ne n4]
      exact ⟨sfr _ fun j' hj' => ⟨by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega), by (have := bkA_def jr; have := bkA_def j'; have := recA_gt36 k p hp jr; have := recA_gt36 k p hp j'; omega)⟩, e1, e2, e3, e4⟩
    · simp only [Function.update_self, Function.update_of_ne hz1]
      exact sfr z fun j' hj' => ⟨(hz j' hj').2.1, (hz j' hj').2.2.1, (hz j' hj').2.2.2.1, (hz j' hj').2.2.2.2⟩
end LindbladStructLearn.Mach.B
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

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (k K : ℕ) (x : MState) (p : ℤ) (h12 : x.core.ptrs 12 = p) (hp : 36 ≤ p)
    (h14 : x.core.ptrs 14 = K) (h18 : x.core.ptrs 18 = 3 * k + 3) (j T : ℤ) (τ : ℝ)
    (hj : x.intMem (-1) = j) (hT : x.intMem 1 = T) (hτ : x.core.mem (-1) = τ),
    Runs UPD13 x (fun u =>
      u.intMem = Function.update x.intMem (-1) (j + 1) ∧ u.output = x.output ∧ u.durations = x.durations ∧
      (∀ q, q < 300 → u.core.ptrs q = x.core.ptrs q) ∧
      u.core.ptrs 309 = j + 1 ∧ u.core.ptrs 310 = T ∧
      u.core.mem (-1) = τ * (1 / 2) ∧
      (∀ jr < K,
        let a := x.core.mem (bkA jr - 1) - x.core.mem (recA k p jr + 3 * k + 1)
        let b := x.core.mem (bkA jr - 2) - x.core.mem (recA k p jr + 3 * k + 2)
        let f := if T ≤ j + 1 then 1 else x.core.mem (bkA jr)
        u.core.mem (bkA jr) = x.core.mem (bkA jr) ∧
        u.core.mem (bkA jr - 1) = thrRe τ a b ∧ u.core.mem (bkA jr - 2) = thrIm τ a b ∧
        u.core.mem (recA k p jr + 3 * k + 1) = thrRe τ a b * f ∧
        u.core.mem (recA k p jr + 3 * k + 2) = thrIm τ a b * f) ∧
      (∀ z, z ≠ -1 → (∀ jr < K, z ≠ bkA jr ∧ z ≠ bkA jr - 1 ∧ z ≠ bkA jr - 2 ∧
          z ≠ recA k p jr + 3 * k + 1 ∧ z ≠ recA k p jr + 3 * k + 2) → u.core.mem z = x.core.mem z))
      (updCost K) :=
  @LindbladStructLearn.Mach.B.UPD13_run
end LindbladStructLearn.Mach.B
