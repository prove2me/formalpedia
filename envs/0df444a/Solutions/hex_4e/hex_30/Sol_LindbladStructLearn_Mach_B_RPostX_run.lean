-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RPostX_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:04.645572+00:00
-- url     : https://prove2.me/submissions/119767e5-7a44-43cc-9854-cb69a53cbb5a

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
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail
import Theorems.hex_63.hex_b6.Thm_LindbladStructLearn_Mach_B_RF_run
import Theorems.hex_73.hex_ea.Thm_LindbladStructLearn_Mach_B_RD3_post
import Theorems.hex_06.hex_84.Thm_LindbladStructLearn_Mach_B_RE_after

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
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma memUpd_eq_of (rm0 : ℤ → ℝ) (fl : ℕ → ℤ) (recA : ℕ → ℤ) (V : ℕ → ℂ) (j : ℕ) (z : ℤ)
    (hz : ∀ j' < j, z ≠ recA j' ∧ z ≠ recA j' + 3) : memUpd rm0 fl recA V j z = rm0 z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [memUpd]
    have h1 := hz j (by omega)
    split_ifs
    · rw [Function.update_apply, if_neg h1.2, Function.update_apply, if_neg h1.1, ih (fun j' hj' => hz j' (by omega))]
    · exact ih (fun j' hj' => hz j' (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma rfUpd_read (m0 : ℤ → ℝ) (pb : ℤ) (k : ℕ) (hk : 1 ≤ k) (tt : ℝ) (j : ℕ) (z : ℤ)
    (hz : ∀ j' < j, z ≠ pb + 1 + j' * (3 * k + 3) + 3 * k + 1 ∧ z ≠ pb + 1 + j' * (3 * k + 3) + 3 * k + 2) :
    rfUpd m0 (fun j => pb + 1 + j * (3 * k + 3)) k tt j z = m0 z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [rfUpd]
    have h := hz j (by omega)
    rw [Function.update_apply, if_neg h.2, Function.update_apply, if_neg h.1, ih (fun j' hj' => hz j' (by omega))]
end LindbladStructLearn.Mach.B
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
open LindbladStructLearn.Mach.CW
lemma szL_eq_bbits (n k BG BG' ℓ : ℕ) : szL n k (BG + BG' + 3) ℓ = bbits n k BG BG' ℓ := by
  unfold szL bbits bitOff
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
lemma GLs_eq (n k BG BG' : ℕ) (ml : ℕ → ℕ) (Γ : ℕ) :
    GLs n k (BG + BG' + 3) ml Γ = ∑ l ∈ Finset.range Γ, ml (l + 1) * bbits n k BG BG' (l + 1) := by
  unfold GLs; simp_rw [szL_eq_bbits]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
lemma lay_G {n k K : ℕ} {P : RParams} {h : 0 < P.teta} {s y v0 : MState} (L : Lay n k K P h s y v0) :
    y.core.ptrs 113 = Gbits n k P h v0 := by
  rw [L.q113, show 2 * maxbp v0 n + 6 = (maxbp v0 n + 3) + maxbp v0 n + 3 by ring, GLs_eq]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma memUpd_at (rm0 : ℤ → ℝ) (fl : ℕ → ℤ) (pb : ℤ) (k : ℕ) (hk : 1 ≤ k) (V : ℕ → ℂ) (K j : ℕ) (hj : j < K) (hf : 0 < fl j) :
    memUpd rm0 fl (fun j => pb + 1 + j * (3 * k + 3)) V K (pb + 1 + j * (3 * k + 3)) = (V j).re ∧
    memUpd rm0 fl (fun j => pb + 1 + j * (3 * k + 3)) V K (pb + 1 + j * (3 * k + 3) + 3) = (V j).im := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · obtain ⟨i1, i2⟩ := ih h
      simp only [memUpd]
      have hne : (j : ℤ) ≠ K := by exact_mod_cast (show j ≠ K by omega)
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hk3 : (6 : ℤ) ≤ 3 * k + 3 := by nlinarith
      split_ifs
      · refine ⟨?_, ?_⟩
        · rw [Function.update_apply, if_neg, Function.update_apply, if_neg, i1]
          · intro e; apply hne; nlinarith
          · intro e
            have : ((j : ℤ) - K) * (3 * k + 3) = 3 := by nlinarith
            rcases lt_or_gt_of_ne hne with hl | hl
            · nlinarith
            · nlinarith
        · rw [Function.update_apply, if_neg, Function.update_apply, if_neg, i2]
          · intro e
            have : ((j : ℤ) - K) * (3 * k + 3) = -3 := by nlinarith
            rcases lt_or_gt_of_ne hne with hl | hl
            · nlinarith
            · nlinarith
          · intro e; apply hne; nlinarith
      · exact ⟨i1, i2⟩
    · simp only [memUpd, if_pos hf]
      refine ⟨?_, ?_⟩
      · rw [Function.update_apply, if_neg (by omega), Function.update_self]
      · rw [Function.update_self]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma fix133_fin (s : MState) :
    let t := fix133.fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ≠ 133 → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs 133 = s.core.ptrs 76 + 3 * s.core.ptrs 101 + 2 ∧ fix133.steps s = 5 := by
  intro t
  simp only [t, fix133]
  simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
  refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, fun q hq => ?_, ?_, by trivial⟩
  · simp [Function.update_apply, hq]
  · ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
lemma RPostX_eq : RPostX = .seq RD3 (.seq fix133 (.seq RE RF)) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
lemma rfUpd_at (m0 : ℤ → ℝ) (pb : ℤ) (k : ℕ) (hk : 1 ≤ k) (tt : ℝ) (K j : ℕ) (hj : j < K) :
    rfUpd m0 (fun j => pb + 1 + j * (3 * k + 3)) k tt K (pb + 1 + j * (3 * k + 3) + 3 * k + 1) =
      (m0 (pb + 1 + j * (3 * k + 3)) - m0 (pb + 1 + j * (3 * k + 3) + 1)) / tt ∧
    rfUpd m0 (fun j => pb + 1 + j * (3 * k + 3)) k tt K (pb + 1 + j * (3 * k + 3) + 3 * k + 2) =
      (m0 (pb + 1 + j * (3 * k + 3) + 3) - m0 (pb + 1 + j * (3 * k + 3) + 2)) / tt := by
  induction K with
  | zero => omega
  | succ K ih =>
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · obtain ⟨i1, i2⟩ := ih h
      simp only [rfUpd]
      have hne : (j : ℤ) ≠ K := by exact_mod_cast (show j ≠ K by omega)
      refine ⟨?_, ?_⟩
      · rw [Function.update_apply, if_neg, Function.update_apply, if_neg, i1]
        · intro e; apply hne; nlinarith
        · intro e
          have : ((j : ℤ) - K) * (3 * k + 3) = 1 := by linarith
          rcases lt_or_gt_of_ne hne with hl | hl <;> nlinarith
      · rw [Function.update_apply, if_neg, Function.update_apply, if_neg, i2]
        · intro e
          have : ((j : ℤ) - K) * (3 * k + 3) = -1 := by linarith
          rcases lt_or_gt_of_ne hne with hl | hl <;> nlinarith
        · intro e; apply hne; nlinarith
    · simp only [rfUpd]
      refine ⟨?_, ?_⟩
      · rw [Function.update_apply, if_neg (by omega), Function.update_self]
      · rw [Function.update_self]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
/-- `rfUpd` leaves all cells other than the value cells unchanged -/
lemma rfUpd_off (m0 : ℤ → ℝ) (pb : ℤ) (k : ℕ) (hk : 1 ≤ k) (tt : ℝ) (K : ℕ) (w : ℤ)
    (hw : ∀ j < K, w ≠ pb + 1 + j * (3 * k + 3) + 3 * k + 1 ∧ w ≠ pb + 1 + j * (3 * k + 3) + 3 * k + 2) :
    rfUpd m0 (fun j => pb + 1 + j * (3 * k + 3)) k tt K w = m0 w :=
  rfUpd_read m0 pb k hk tt K w hw
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
lemma rec_off_ne (p : ℤ) (k : ℕ) (j j' : ℕ) (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 3 * k + 2) (hb : 0 ≤ b)
    (hb' : b ≤ 3 * k + 2) (hne : j ≠ j' ∨ a ≠ b) : recA k p j + a ≠ recA k p j' + b := by
  unfold recA
  intro e
  rcases hne with h | h
  · have hne : (j : ℤ) ≠ j' := by exact_mod_cast h
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : ((j : ℤ) + 1) * (3 * k + 3) ≤ j' * (3 * k + 3) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    · have : ((j' : ℤ) + 1) * (3 * k + 3) ≤ j * (3 * k + 3) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
  · by_cases hj : j = j'
    · subst hj; omega
    · have hne : (j : ℤ) ≠ j' := by exact_mod_cast hj
      rcases lt_or_gt_of_ne hne with hl | hl
      · have : ((j : ℤ) + 1) * (3 * k + 3) ≤ j' * (3 * k + 3) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        nlinarith
      · have : ((j' : ℤ) + 1) * (3 * k + 3) ≤ j * (3 * k + 3) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 64000000 in
theorem RPostX_run (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (x : Idx n k → ℂ) {P : RParams} {h : 0 < P.teta}
    (hm : 0 < P.m) {s y v0 : MState} (L : Lay n k (Kc k n) P h s y v0)
    (hR : RecMem n k s.intMem (s.core.ptrs 12)) (hTab : Tab s.intMem) (hp36 : 36 ≤ s.core.ptrs 12)
    (hX : ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).1 ≠ 0 →
      (s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) : ℂ) +
        s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 2) * Complex.I = x (recIdx hn d0 jr))
    (b : Fin (Gbits n k P h v0) → Fin 2) :
    Runs RPostX (afterCoins y (Gbits n k P h v0) b)
      (RPostOut hn d0 x P h s v0 (afterCoins y (Gbits n k P h v0) b).intMem) (postCost n k P h v0) := by
  rw [RPostX_eq]; unfold postCost
  refine Runs.seq_pred (RD3_post L b) (fun y3 hy3 => ?_) (by omega)
  obtain ⟨sT, hsT, rfl⟩ := hy3
  have f133NL : fix133.NoLoop := by simp [fix133, Stmt2.NoLoop, sq, Plain, pad, pin]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fix133_fin (tick sT)
  refine Runs.seq_pred (Runs.fin f133NL (tick sT)) (fun y4 hy4 => ?_) (by omega)
  subst hy4
  refine Runs.seq_pred (RE_after hn hk d0 x hm L hR hTab hp36 hX b sT hsT) (fun t ht => ?_) (by omega)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ht
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := coinRun_facts (Gbits n k P h v0) y b
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hsT
  set z := afterCoins y (Gbits n k P h v0) b with hz
  set x3 := rd3Start z with hx3
  have zp : ∀ q, q ≠ 130 → q ≠ 132 → q ≠ 138 → z.core.ptrs q = y.core.ptrs q := fun q a1 a2 a3 => c6 q a1 a2 a3
  have x3p : ∀ q, q ≠ 132 → q ≠ 121 → q ≠ 159 → q ≠ 156 → q ≠ 122 → x3.core.ptrs q = z.core.ptrs q := by
    intro q a1 a2 a3 a4 a5; simp [x3, rd3Start, Function.update_apply, a1, a2, a3, a4, a5]
  have tp : ∀ q, q < 48 → t.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [e4 q (by omega) (by omega), r4 q (by omega), x3p q (by omega) (by omega) (by omega) (by omega) (by omega),
      zp q (by omega) (by omega) (by omega)]
  have y132 := L.q132
  have x3_121 : x3.core.ptrs 121 = y.core.ptrs 132 + Gbits n k P h v0 := by
    simp [x3, rd3Start, Function.update_apply]
    rw [zp 137 (by omega) (by omega) (by omega), zp 113 (by omega) (by omega) (by omega), L.q137, lay_G L, L.q132]
  have sTm : ∀ w, w < y.core.ptrs 132 → sT.core.mem w = y.core.mem w := fun w hw => by
    rw [r10 w (by rw [x3_121]; omega)]; simp [x3, rd3Start, z, afterCoins]; exact congrFun c2 w
  have zi : ∀ w, w < y.core.ptrs 132 → z.intMem w = y.intMem w := fun w hw => by
    show (coinRun (Gbits n k P h v0) y b).intMem w = _; rw [c1 w, if_neg (by omega)]
  have sTi : ∀ w, w < y.core.ptrs 132 → sT.intMem w = y.intMem w := fun w hw => by
    rw [r9 w (Or.inl (by rw [x3_121]; omega))]; simp [x3, rd3Start]; exact zi w hw
  have t50 : t.core.regs 50 = P.t := by
    rw [e5 50 (by omega)]; show sT.core.regs 50 = _
    rw [r3 50 (by omega)]; simp [x3, rd3Start, z, afterCoins]; rw [c3]; exact L.r50
  have v52 := L.v52
  have hE0 : recA k (s.core.ptrs 12) (Kc k n) = (s.core.ptrs 12) + 1 + (Kc k n : ℤ) * (3 * k + 3) := by unfold recA; ring
  have hFge : v0.core.ptrs 52 < y.core.ptrs 132 := by
    have v54 := L.v54; have v76 := L.v76
    have hF0 : v0.core.ptrs 76 ≤ celj v0 n := by
      have := celj_mono v0 (Nat.zero_le n); rw [show celj v0 0 = v0.core.ptrs 76 by simp [celj]] at this
      exact this
    have : (0 : ℤ) ≤ n * Kc k n := by positivity
    have : (0 : ℤ) ≤ k * ((P.Gam h : ℤ) + 1) := by positivity
    rw [y132]; omega
  refine (RF_run k hk t (Kc k n) (s.core.ptrs 12) (by rw [tp 12 (by omega), L.q12]) (by rw [tp 14 (by omega), L.q14])
    (by rw [tp 43 (by omega), L.q43]) (by rw [tp 18 (by omega), L.q18])).mono (fun u hu => ?_) (by omega)
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hu
  have hA72 : recA k (s.core.ptrs 12) (Kc k n) < v0.core.ptrs 72 := by rw [L.v72, v52]; omega
  have hrec : ∀ j < Kc k n, ∀ a : ℤ, 0 ≤ a → a ≤ 3 * k + 2 → recA k (s.core.ptrs 12) j + a < recA k (s.core.ptrs 12) (Kc k n) := by
    intro j hj a h0 h1
    have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (Kc k n : ℤ) * (3 * k + 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    unfold recA; push_cast; nlinarith
  -- reading memory cells that are neither accumulators nor value cells
  have hsafe : ∀ w, w < recA k (s.core.ptrs 12) (Kc k n) →
      (∀ j < Kc k n, w ≠ recA k (s.core.ptrs 12) j ∧ w ≠ recA k (s.core.ptrs 12) j + 3 ∧ w ≠ recA k (s.core.ptrs 12) j + 3 * k + 1 ∧
        w ≠ recA k (s.core.ptrs 12) j + 3 * k + 2) → u.core.mem w = s.core.mem w := by
    intro w hw hne
    have h1 : ∀ j < Kc k n, w ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) + 3 * k + 1 ∧
        w ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) + 3 * k + 2 := fun j hj => by
      have := hne j hj; unfold recA at this; exact ⟨this.2.2.1, this.2.2.2⟩
    have h2 : ∀ j < Kc k n, w ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) ∧
        w ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) + 3 := fun j hj => by
      have := hne j hj; unfold recA at this; exact ⟨this.1, this.2.1⟩
    rw [u1, rfUpd_off _ (s.core.ptrs 12) k hk _ _ w h1, e1, memUpd_eq_of _ _ _ _ _ w h2, sTm w (by omega),
      L.mlow w (by omega)]
  refine ⟨by rw [u3, e2, r1]; simp [x3, rd3Start, z, afterCoins]; rw [c4]; exact L.out,
    by rw [u4, e3, r2]; simp [x3, rd3Start, z, afterCoins]; rw [c5]; exact L.dur,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun w hw => ?_, fun w hw => ?_, fun jr hjr => ⟨?_, ?_⟩,
    fun jr hjr hidx => ⟨?_, ?_⟩⟩
  · rw [u5 0 (by omega) (by omega) (by omega), tp 0 (by omega), L.q0]
  · rw [u5 10 (by omega) (by omega) (by omega), tp 10 (by omega), L.q10]
  · rw [u5 11 (by omega) (by omega) (by omega), tp 11 (by omega), L.q11]
  · rw [u5 12 (by omega) (by omega) (by omega), tp 12 (by omega), L.q12]
  · rw [u5 14 (by omega) (by omega) (by omega), tp 14 (by omega), L.q14]
  · rw [u5 18 (by omega) (by omega) (by omega), tp 18 (by omega), L.q18]
  · rw [u5 43 (by omega) (by omega) (by omega), tp 43 (by omega), L.q43]
  · rw [u5 45 (by omega) (by omega) (by omega), tp 45 (by omega), L.q45]
  · rw [u5 46 (by omega) (by omega) (by omega), tp 46 (by omega), L.q46]
  · rw [u5 47 (by omega) (by omega) (by omega), tp 47 (by omega), L.q47]
  · rw [u2, e6 w (Or.inl (by omega)), sTi w (by omega), L.low w hw]
  · refine hsafe w (by unfold recA; have : (0 : ℤ) ≤ (Kc k n : ℤ) * (3 * k + 3) := by positivity
                       omega) (fun j hj => ?_)
    have : (0 : ℤ) ≤ (j : ℤ) * (3 * k + 3) := by positivity
    unfold recA; refine ⟨by omega, by omega, by omega, by omega⟩
  · exact hsafe _ (hrec jr hjr 1 (by omega) (by omega)) (fun j hj =>
      ⟨by simpa using rec_off_ne (s.core.ptrs 12) k jr j 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
       rec_off_ne (s.core.ptrs 12) k jr j 1 3 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
       by rw [show recA k (s.core.ptrs 12) j + 3 * k + 1 = recA k (s.core.ptrs 12) j + (3 * k + 1 : ℤ) by ring]
          exact rec_off_ne (s.core.ptrs 12) k jr j 1 _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
       by rw [show recA k (s.core.ptrs 12) j + 3 * k + 2 = recA k (s.core.ptrs 12) j + (3 * k + 2 : ℤ) by ring]
          exact rec_off_ne (s.core.ptrs 12) k jr j 1 _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))⟩)
  · exact hsafe _ (hrec jr hjr 2 (by omega) (by omega)) (fun j hj =>
      ⟨by simpa using rec_off_ne (s.core.ptrs 12) k jr j 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
       rec_off_ne (s.core.ptrs 12) k jr j 2 3 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
       by rw [show recA k (s.core.ptrs 12) j + 3 * k + 1 = recA k (s.core.ptrs 12) j + (3 * k + 1 : ℤ) by ring]
          exact rec_off_ne (s.core.ptrs 12) k jr j 2 _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
       by rw [show recA k (s.core.ptrs 12) j + 3 * k + 2 = recA k (s.core.ptrs 12) j + (3 * k + 2 : ℤ) by ring]
          exact rec_off_ne (s.core.ptrs 12) k jr j 2 _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))⟩)
  · have hf : (0 : ℤ) < (if idxR k s.intMem (s.core.ptrs 12) jr then 1 else 0) := by rw [if_pos hidx]; omega
    obtain ⟨m1, -⟩ := memUpd_at sT.core.mem (fun j => if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0) (s.core.ptrs 12) k hk (roundV hn d0 x P h s v0 z.intMem) (Kc k n) jr hjr hf
    have hne1 : ∀ j < Kc k n, s.core.ptrs 12 + 1 + jr * (3 * k + 3) + 1 ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) ∧
        s.core.ptrs 12 + 1 + jr * (3 * k + 3) + 1 ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) + 3 := by
      intro j hj
      have q1 := rec_off_ne (s.core.ptrs 12) k jr j 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      have q2 := rec_off_ne (s.core.ptrs 12) k jr j 1 3 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      unfold recA at q1 q2; simp only [add_zero] at q1; exact ⟨q1, q2⟩
    have hl1 := hrec jr hjr 1 (by omega) (by omega)
    have hm1 : t.core.mem (recA k (s.core.ptrs 12) jr + 1) = s.core.mem (recA k (s.core.ptrs 12) jr + 1) := by
      rw [e1]; unfold recA at hl1 ⊢
      rw [memUpd_eq_of _ _ _ _ _ _ hne1, sTm _ (by omega), L.mlow _ (by omega)]
    rw [u1]
    have := (rfUpd_at t.core.mem (s.core.ptrs 12) k hk (t.core.regs 50) (Kc k n) jr hjr).1
    unfold recA; rw [this, t50, e1, m1]
    rw [e1] at hm1; unfold recA at hm1; rw [hm1]
  · have hf : (0 : ℤ) < (if idxR k s.intMem (s.core.ptrs 12) jr then 1 else 0) := by rw [if_pos hidx]; omega
    obtain ⟨-, m2⟩ := memUpd_at sT.core.mem (fun j => if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0) (s.core.ptrs 12) k hk (roundV hn d0 x P h s v0 z.intMem) (Kc k n) jr hjr hf
    have hne2 : ∀ j < Kc k n, s.core.ptrs 12 + 1 + jr * (3 * k + 3) + 2 ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) ∧
        s.core.ptrs 12 + 1 + jr * (3 * k + 3) + 2 ≠ s.core.ptrs 12 + 1 + j * (3 * k + 3) + 3 := by
      intro j hj
      have q1 := rec_off_ne (s.core.ptrs 12) k jr j 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      have q2 := rec_off_ne (s.core.ptrs 12) k jr j 2 3 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      unfold recA at q1 q2; simp only [add_zero] at q1; exact ⟨q1, q2⟩
    have hl2 := hrec jr hjr 2 (by omega) (by omega)
    have hm2 : t.core.mem (recA k (s.core.ptrs 12) jr + 2) = s.core.mem (recA k (s.core.ptrs 12) jr + 2) := by
      rw [e1]; unfold recA at hl2 ⊢
      rw [memUpd_eq_of _ _ _ _ _ _ hne2, sTm _ (by omega), L.mlow _ (by omega)]
    rw [u1]
    have := (rfUpd_at t.core.mem (s.core.ptrs 12) k hk (t.core.regs 50) (Kc k n) jr hjr).2
    unfold recA; rw [this, t50, e1, m2]
    rw [e1] at hm2; unfold recA at hm2; rw [hm2]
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
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open Classical in
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (x : Idx n k → ℂ) {P : RParams} {h : 0 < P.teta}
    (hm : 0 < P.m) {s y v0 : MState} (L : Lay n k (Kc k n) P h s y v0)
    (hR : RecMem n k s.intMem (s.core.ptrs 12)) (hTab : Tab s.intMem) (hp36 : 36 ≤ s.core.ptrs 12)
    (hX : ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).1 ≠ 0 →
      (s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) : ℂ) +
        s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 2) * Complex.I = x (recIdx hn d0 jr))
    (b : Fin (Gbits n k P h v0) → Fin 2),
    Runs RPostX (afterCoins y (Gbits n k P h v0) b)
      (RPostOut hn d0 x P h s v0 (afterCoins y (Gbits n k P h v0) b).intMem) (postCost n k P h v0) :=
  @LindbladStructLearn.Mach.B.RPostX_run
end LindbladStructLearn.Mach.B
