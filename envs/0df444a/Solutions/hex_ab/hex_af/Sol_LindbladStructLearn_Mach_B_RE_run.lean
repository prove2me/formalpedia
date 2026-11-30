-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RE_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:09.22582+00:00
-- url     : https://prove2.me/submissions/f33e7ff4-ba36-48b6-9b37-bba6e420d68d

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
import Theorems.hex_7c.hex_2a.Thm_LindbladStructLearn_Mach_B_recE_run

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
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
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
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma TabsAt_congr_rm {D : U.Tables n k} {x : Idx n k → ℂ} {M0 : ℤ → ℤ} {rm rm' : ℤ → ℝ} {NC LB BPJ CB : ℤ}
    {RO : ℤ → Prop} (h : TabsAt D x M0 rm NC LB BPJ CB RO)
    (hr : ∀ j : Fin n, ∀ u : ℕ, u < D.N j → rm' (M0 (LB + (j : ℕ)) + u) = rm (M0 (LB + (j : ℕ)) + u) ∧
      rm' (M0 (M0 (LB + (j : ℕ)) + u) + 3 * k + 1) = rm (M0 (M0 (LB + (j : ℕ)) + u) + 3 * k + 1) ∧
      rm' (M0 (M0 (LB + (j : ℕ)) + u) + 3 * k + 2) = rm (M0 (M0 (LB + (j : ℕ)) + u) + 3 * k + 2)) :
    TabsAt D x M0 rm' NC LB BPJ CB RO where
  N := h.N
  Bp := h.Bp
  cb := h.cb
  cell := h.cell
  lb := h.lb
  pt := fun j u hu => by rw [(hr j u hu).1]; exact h.pt j u hu
  recs := fun j u hu => by
    obtain ⟨⟨site, h1, h2, h3, h4, h5⟩, h6⟩ := h.recs j u hu
    refine ⟨⟨site, h1, h2, h3, h4, ?_⟩, h6⟩
    rw [(hr j u hu).2.1, (hr j u hu).2.2]; exact h5
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma BlkOK_congr_rm {M0 : ℤ → ℤ} {rm rm' : ℤ → ℝ} {cap : ℕ} {A72 A133 : ℤ} {BG BG' : ℕ} {st0' : ℤ}
    {bits : ℤ → ℤ} {a : ℤ} {ℓ : ℕ} {f : ℝ} {ρ : Pauli n} {bp0 : ℤ}
    (h : BlkOK n k M0 rm cap A72 A133 BG BG' st0' bits a ℓ f ρ bp0) (hr : rm' a = rm a) :
    BlkOK n k M0 rm' cap A72 A133 BG BG' st0' bits a ℓ f ρ bp0 :=
  ⟨h.hℓ, by rw [hr]; exact h.hf, h.hρ, h.hbRO, h.hsteps, h.hST, h.hcap⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (Tab)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma SCtx_of3 {NC LB BPJ CB A72 A133 : ℤ} {BG BG' : ℕ} {y t : MState} (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y)
    (hp : ∀ p, p < 160 ∨ p = 170 ∨ p = 171 ∨ p = 201 ∨ p = 205 ∨ p = 224 → t.core.ptrs p = y.core.ptrs p)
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
open LindbladStructLearn.Mach.A1 (Tab)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma RE_eq : RE = .seq (ps 170 4) (.seq (ps 171 20) (.seq (ps 201 7) (.seq (ps 205 (-1)) (.seq (pad 224 43 43)
    (.seq (pad 224 224 45) (.seq (pcp 160 12) (.seq (pin 160) (.seq (pcp 161 50) (.seq (ps 162 0)
    (.loop 14 162 recE)))))))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (Tab)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
set_option maxHeartbeats 16000000 in
lemma RE_run (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (y : MState) (st0' : ℤ) (bits : ℤ → ℤ)
    (T : ℕ) (addr : ℕ → ℤ) (ℓs : ℕ → ℕ) (fs : ℕ → ℝ) (ρs : ℕ → Pauli n) (bps : ℕ → ℤ)
    (K : ℕ) (Pj : ℕ → Pauli n × Pauli n) (siteJ : ℕ → ℕ → Fin n) (FLb pb : ℤ) (fl : ℕ → ℤ)
    (hS : SCtx0 n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (h12 : y.core.ptrs 12 = pb) (h50 : y.core.ptrs 50 = FLb) (h14 : y.core.ptrs 14 = K) (h0 : y.core.ptrs 0 = n)
    (h156 : y.core.ptrs 156 = st0') (h159 : y.core.ptrs 159 = addr 0) (h121 : y.core.ptrs 121 = addr T)
    (hfl : ∀ j < K, M0 (FLb + j) = fl j ∧ ROr A72 A133 n cap (FLb + j))
    (hP : ∀ j < K, 0 < fl j → (Pj j).1 ≠ 0 ∧ (pairSupport (Pj j)).card ≤ k ∧
      RecSites k M0 (pb + 1 + j * (3 * k + 3)) (Pj j) (siteJ j))
    (hrecRO : ∀ j < K, ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (pb + 1 + j * (3 * k + 3) + i))
    (hblk : ∀ g < T, BlkOK n k M0 y.core.mem cap A72 A133 BG BG' st0' bits (addr g) (ℓs g) (fs g) (ρs g) (bps g))
    (haddr : ∀ g < T, addr (g + 1) = addr g + bsz n k BG BG' (ℓs g))
    (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s)
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133)
    (havoid : ∀ j < K, ∀ z, (z = pb + 1 + j * (3 * k + 3) ∨ z = pb + 1 + j * (3 * k + 3) + 3) →
      (∀ j' : Fin n, ∀ u : ℕ, u < D.N j' → z ≠ M0 (LB + (j' : ℕ)) + u ∧ z ≠ M0 (M0 (LB + (j' : ℕ)) + u) + 3 * k + 1 ∧
        z ≠ M0 (M0 (LB + (j' : ℕ)) + u) + 3 * k + 2) ∧ (∀ g < T, z ≠ addr g)) :
    Runs RE y (fun t => t.core.mem = memUpd y.core.mem fl (fun j => pb + 1 + j * (3 * k + 3))
        (fun j => ∑ g ∈ Finset.range T, blkVal x D BG BG' bits (Pj j) (ℓs g) (fs g) (ρs g) (bps g)) K ∧
      (∀ z, ROr A72 A133 n cap z → t.intMem z = M0 z) ∧
      (∀ i : Fin n, t.intMem (A72 + (i : ℕ)) = 0 ∧ t.intMem (A72 + n + (i : ℕ)) = 0) ∧
      t.output = y.output ∧ t.durations = y.durations ∧
      (∀ p, p < 160 → t.core.ptrs p = y.core.ptrs p) ∧
      (∀ q, q < 30 ∨ (36 < q ∧ q < 80) ∨ 99 < q → t.core.regs q = y.core.regs q))
      (RECost k T K ℓs) := by
  set recA : ℕ → ℤ := fun j => pb + 1 + j * (3 * k + 3) with hrecA
  set V : ℕ → ℂ := fun j => ∑ g ∈ Finset.range T, blkVal x D BG BG' bits (Pj j) (ℓs g) (fs g) (ρs g) (bps g) with hVd
  rw [RE_eq]; unfold RECost
  refine Runs.ins_pred (i := .core (.pset 170 4)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 171 20)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 201 7)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 205 (-1))) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 224 43 43) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 224 224 45) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 160 12)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 160)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 161 50)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 162 0)) trivial ?_ (by omega)
  obtain ⟨x10, hx10⟩ : ∃ x, x = ains (.core (.pset 162 0)) (ains (.core (.pcopy 161 50)) (ains (.core (.pinc 160))
      (ains (.core (.pcopy 160 12)) (ains (.pointerAdd 224 224 45) (ains (.pointerAdd 224 43 43)
      (ains (.core (.pset 205 (-1))) (ains (.core (.pset 201 7)) (ains (.core (.pset 171 20))
      (ains (.core (.pset 170 4)) y))))))))) := ⟨_, rfl⟩
  rw [← hx10]
  have x10i : x10.intMem = y.intMem := by rw [hx10]; simp
  have x10m : x10.core.mem = y.core.mem := by rw [hx10]; simp
  have x10r : x10.core.regs = y.core.regs := by rw [hx10]; simp
  have x10o : x10.output = y.output := by rw [hx10]; simp
  have x10d : x10.durations = y.durations := by rw [hx10]; simp
  have x10p : ∀ p, p ≠ 170 → p ≠ 171 → p ≠ 201 → p ≠ 205 → p ≠ 224 → p ≠ 160 → p ≠ 161 → p ≠ 162 →
      x10.core.ptrs p = y.core.ptrs p := by
    intro p a1 a2 a3 a4 a5 a6 a7 a8; rw [hx10]; simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8]
  have xq : ∀ p, p < 160 → x10.core.ptrs p = y.core.ptrs p := fun p hp =>
    x10p p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hS10 : SCtx n k NC LB BPJ CB A72 A133 BG BG' x10 := {
    tab := ⟨by rw [x10i]; exact hS.tab, by rw [xq 46 (by norm_num)]; exact hS.p46, by rw [hx10]; simp [Function.update_apply],
      by rw [hx10]; simp [Function.update_apply],
      by rw [xq 47 (by norm_num)]; exact hS.p47,
      by rw [xq 11 (by norm_num)]; exact hS.p11,
      by rw [xq 10 (by norm_num)]; exact hS.p10,
      by rw [xq 45 (by norm_num)]; exact hS.p45⟩
    p52 := by rw [xq 52 (by norm_num)]; exact hS.p52
    p53 := by rw [xq 53 (by norm_num)]; exact hS.p53
    p70 := by rw [xq 70 (by norm_num)]; exact hS.p70
    p71 := by rw [xq 71 (by norm_num)]; exact hS.p71
    p72 := by rw [xq 72 (by norm_num)]; exact hS.p72
    p73 := by rw [xq 73 (by norm_num)]; exact hS.p73
    p133 := by rw [xq 133 (by norm_num)]; exact hS.p133
    p79 := by rw [xq 79 (by norm_num)]; exact hS.p79
    p78 := by rw [xq 78 (by norm_num)]; exact hS.p78
    p43 := by rw [xq 43 (by norm_num)]; exact hS.p43
    p201 := by rw [hx10]; simp [Function.update_apply]
    p205 := by rw [hx10]; simp [Function.update_apply]
    p18 := by rw [xq 18 (by norm_num)]; exact hS.p18
    p224 := by rw [hx10]; simp [Function.update_apply, hS.p43, hS.p45] }
  have x10_160 : x10.core.ptrs 160 = pb + 1 := by rw [hx10]; simp [Function.update_apply, h12]
  have x10_161 : x10.core.ptrs 161 = FLb := by rw [hx10]; simp [Function.update_apply, h50]
  have x10_162 : x10.core.ptrs 162 = 0 := by rw [hx10]; simp [Function.update_apply]
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.mem = memUpd y.core.mem fl recA V j ∧ (∀ z, ROr A72 A133 n cap z → t.intMem z = M0 z) ∧
    (∀ i : Fin n, t.intMem (A72 + (i : ℕ)) = 0 ∧ t.intMem (A72 + n + (i : ℕ)) = 0) ∧
    t.output = y.output ∧ t.durations = y.durations ∧
    (∀ p, p < 160 ∨ p = 170 ∨ p = 171 ∨ p = 201 ∨ p = 205 ∨ p = 224 ∨ 231 < p → t.core.ptrs p = x10.core.ptrs p) ∧
    t.core.ptrs 160 = recA j ∧ t.core.ptrs 161 = FLb + j ∧ t.core.ptrs 162 = j ∧
    (∀ q, q < 30 ∨ (36 < q ∧ q < 80) ∨ 99 < q → t.core.regs q = y.core.regs q)
  have hmem : ∀ j ≤ K, ∀ z, (∀ j' < K, z ≠ recA j' ∧ z ≠ recA j' + 3) → memUpd y.core.mem fl recA V j z = y.core.mem z :=
    fun j hj z hz => memUpd_eq_of _ _ _ _ j z (fun j' hj' => hz j' (by omega))
  refine (Runs.forLoop (x := 14) (y := 162) Inv K (recCost k T ℓs) (fun j t ht => ⟨?_, ht.2.2.2.2.2.2.2.2.1⟩)
    (fun j hj t ht => ?_) x10 ⟨by rw [x10m]; rfl, by rw [x10i]; exact hfr, by rw [x10i]; exact hclean, x10o, x10d,
      fun p _ => rfl, by rw [x10_160]; simp [recA], by rw [x10_161]; simp, by rw [x10_162]; simp,
      fun q _ => by rw [x10r]⟩).mono (fun t ⟨sT, hT', e⟩ => ?_) (by omega)
  · rw [ht.2.2.2.2.2.1 14 (by omega), xq 14 (by norm_num), h14]
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ht
    have hS' : SCtx n k NC LB BPJ CB A72 A133 BG BG' (tick t) := SCtx_of3 hS10 (fun p hp => i6 p (by omega))
      (fun z h0 h36 => by
        show t.intMem z = _; rw [i2 z (by unfold ROr; left; omega), x10i, hfr z (by unfold ROr; left; omega)])
    have hT' : TabsAt D x M0 (tick t).core.mem NC LB BPJ CB (ROr A72 A133 n cap) := by
      show TabsAt D x M0 t.core.mem NC LB BPJ CB _
      rw [i1]
      refine TabsAt_congr_rm hT (fun j' u hu => ⟨?_, ?_, ?_⟩)
      all_goals refine hmem j (by omega) _ (fun j'' hj'' => ⟨fun e => ?_, fun e => ?_⟩)
      all_goals first
        | exact ((havoid j'' hj'' _ (Or.inl rfl)).1 j' u hu).1 e.symm
        | exact ((havoid j'' hj'' _ (Or.inr rfl)).1 j' u hu).1 e.symm
        | exact ((havoid j'' hj'' _ (Or.inl rfl)).1 j' u hu).2.1 e.symm
        | exact ((havoid j'' hj'' _ (Or.inr rfl)).1 j' u hu).2.1 e.symm
        | exact ((havoid j'' hj'' _ (Or.inl rfl)).1 j' u hu).2.2 e.symm
        | exact ((havoid j'' hj'' _ (Or.inr rfl)).1 j' u hu).2.2 e.symm
    have hblk' : ∀ g < T, BlkOK n k M0 (tick t).core.mem cap A72 A133 BG BG' st0' bits (addr g) (ℓs g) (fs g) (ρs g)
        (bps g) := fun g hg => by
      show BlkOK n k M0 t.core.mem cap A72 A133 BG BG' st0' bits (addr g) (ℓs g) (fs g) (ρs g) (bps g)
      rw [i1]
      refine BlkOK_congr_rm (hblk g hg) (hmem j (by omega) _ (fun j'' hj'' => ⟨fun e => ?_, fun e => ?_⟩))
      · exact (havoid j'' hj'' _ (Or.inl rfl)).2 g hg e.symm
      · exact (havoid j'' hj'' _ (Or.inr rfl)).2 g hg e.symm
    have hrun := recE_run D x M0 cap NC LB BPJ CB A72 A133 BG BG' (Pj j) (tick t) (recA j) st0' (siteJ j) bits T addr ℓs
      fs ρs bps (fl j) hS' i2 hT' i3
      (by show t.intMem (t.core.ptrs 161) = fl j
          rw [i8, i2 _ (hfl j hj).2]; exact (hfl j hj).1)
      (hP j hj) (hrecRO j hj)
      (by show t.core.ptrs 0 = n; rw [i6 0 (by omega), xq 0 (by norm_num), h0]) i7
      (by show t.core.ptrs 159 = _; rw [i6 159 (by omega), xq 159 (by norm_num), h159])
      (by show t.core.ptrs 156 = _; rw [i6 156 (by omega), xq 156 (by norm_num), h156])
      (by show t.core.ptrs 121 = _; rw [i6 121 (by omega), xq 121 (by norm_num), h121])
      hblk' haddr hOK hBG hBG' hbs hA72 hA
    refine hrun.mono (fun t' ht' => ?_) le_rfl
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := ht'
    refine ⟨?_, r1, r2, r3.trans i4, r4.trans i5, fun p hp => ?_, ?_, ?_, ?_, fun q hq => (r10 q hq).trans (i10 q hq)⟩
    · show t'.core.mem = _
      rw [r5]; show (if 0 < fl j then _ else (tick t).core.mem) = _
      simp only [memUpd]; show _ = if 0 < fl j then _ else _
      rw [show (tick t).core.mem = t.core.mem from rfl, i1]
    · show t'.core.ptrs p = _; rw [r6 p (by omega)]; exact i6 p hp
    · show t'.core.ptrs 160 = _; rw [r7]; show t.core.ptrs 160 + _ = _; rw [i7]; simp only [recA]; push_cast; ring
    · show t'.core.ptrs 161 = _; rw [r8]; show t.core.ptrs 161 + _ = _; rw [i8]; push_cast; ring
    · show t'.core.ptrs 162 = _; rw [r9]; show t.core.ptrs 162 + _ = _; rw [i9]; push_cast; ring
  · subst e
    obtain ⟨i1, i2, i3, i4, i5, i6, -, -, -, i10⟩ := hT'
    exact ⟨i1, i2, i3, i4, i5, fun p hp => (i6 p (by omega)).trans (xq p hp), i10⟩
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
open LindbladStructLearn.Mach.A1 (Tab)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (y : MState) (st0' : ℤ) (bits : ℤ → ℤ)
    (T : ℕ) (addr : ℕ → ℤ) (ℓs : ℕ → ℕ) (fs : ℕ → ℝ) (ρs : ℕ → Pauli n) (bps : ℕ → ℤ)
    (K : ℕ) (Pj : ℕ → Pauli n × Pauli n) (siteJ : ℕ → ℕ → Fin n) (FLb pb : ℤ) (fl : ℕ → ℤ)
    (hS : SCtx0 n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (h12 : y.core.ptrs 12 = pb) (h50 : y.core.ptrs 50 = FLb) (h14 : y.core.ptrs 14 = K) (h0 : y.core.ptrs 0 = n)
    (h156 : y.core.ptrs 156 = st0') (h159 : y.core.ptrs 159 = addr 0) (h121 : y.core.ptrs 121 = addr T)
    (hfl : ∀ j < K, M0 (FLb + j) = fl j ∧ ROr A72 A133 n cap (FLb + j))
    (hP : ∀ j < K, 0 < fl j → (Pj j).1 ≠ 0 ∧ (pairSupport (Pj j)).card ≤ k ∧
      RecSites k M0 (pb + 1 + j * (3 * k + 3)) (Pj j) (siteJ j))
    (hrecRO : ∀ j < K, ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (pb + 1 + j * (3 * k + 3) + i))
    (hblk : ∀ g < T, BlkOK n k M0 y.core.mem cap A72 A133 BG BG' st0' bits (addr g) (ℓs g) (fs g) (ρs g) (bps g))
    (haddr : ∀ g < T, addr (g + 1) = addr g + bsz n k BG BG' (ℓs g))
    (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s)
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133)
    (havoid : ∀ j < K, ∀ z, (z = pb + 1 + j * (3 * k + 3) ∨ z = pb + 1 + j * (3 * k + 3) + 3) →
      (∀ j' : Fin n, ∀ u : ℕ, u < D.N j' → z ≠ M0 (LB + (j' : ℕ)) + u ∧ z ≠ M0 (M0 (LB + (j' : ℕ)) + u) + 3 * k + 1 ∧
        z ≠ M0 (M0 (LB + (j' : ℕ)) + u) + 3 * k + 2) ∧ (∀ g < T, z ≠ addr g)),
    Runs RE y (fun t => t.core.mem = memUpd y.core.mem fl (fun j => pb + 1 + j * (3 * k + 3))
        (fun j => ∑ g ∈ Finset.range T, blkVal x D BG BG' bits (Pj j) (ℓs g) (fs g) (ρs g) (bps g)) K ∧
      (∀ z, ROr A72 A133 n cap z → t.intMem z = M0 z) ∧
      (∀ i : Fin n, t.intMem (A72 + (i : ℕ)) = 0 ∧ t.intMem (A72 + n + (i : ℕ)) = 0) ∧
      t.output = y.output ∧ t.durations = y.durations ∧
      (∀ p, p < 160 → t.core.ptrs p = y.core.ptrs p) ∧
      (∀ q, q < 30 ∨ (36 < q ∧ q < 80) ∨ 99 < q → t.core.regs q = y.core.regs q))
      (RECost k T K ℓs) :=
  @LindbladStructLearn.Mach.B.RE_run
end LindbladStructLearn.Mach.B
