-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.cost13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:52:43.640336+00:00
-- url     : https://prove2.me/submissions/9d6fe15f-1bb3-41cc-a915-fdd363b3188c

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
import Theorems.hex_33.hex_a1.Thm_LindbladStructLearn_Mach_B_cost_main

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
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_eq (k n : ℕ) : Kc k n = (k + 1) * n ^ k * 16 ^ k := by
  unfold Kc
  rw [Finset.prod_range_succ', show 3 * k = k + 2 * k by ring, Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range k, rad k n (x + 1) = n ^ k := by
    have : ∀ x ∈ Finset.range k, rad k n (x + 1) = n := by
      intro x hx
      simp only [Finset.mem_range] at hx
      unfold rad; rw [if_neg (by omega), if_pos (by omega)]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
  have h2 : ∏ x ∈ Finset.range (2 * k), rad k n (k + x + 1) = 16 ^ k := by
    have : ∀ x ∈ Finset.range (2 * k), rad k n (k + x + 1) = 4 := by
      intro x _
      unfold rad; rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range, pow_mul]
    norm_num
  rw [h1, h2]
  simp [rad]; ring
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
lemma Kc_real (k n : ℕ) : (Kc k n : ℝ) = ((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k := by
  rw [Kc_eq]; push_cast; ring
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma Kc_real' (k n : ℕ) : (Kc k n : ℝ) = ((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k := by
  rw [Kc_real]; ring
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
open LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1 LindbladStructLearn.Rec
/-- the number of rounds in real terms -/
lemma T13_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : (T13 ε : ℝ) ≤ 2 * Real.log (1 / ε) + 1 := by
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hb : 0 ≤ Real.logb 2 (1 / ε) := by unfold Real.logb; positivity
  have h1 : (T13 ε : ℝ) < Real.logb 2 (1 / ε) + 1 := Nat.ceil_lt_add_one hb
  have h2 : Real.logb 2 (1 / ε) ≤ 2 * Real.log (1 / ε) := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1 LindbladStructLearn.Rec
lemma T13_pos (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : 1 ≤ T13 ε := by
  by_contra hc
  have hT0 : T13 ε = 0 := by omega
  have := (T13_spec hε).2
  rw [hT0] at this; simp at this; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1 LindbladStructLearn.Rec
/-- the final comparison, in pure real arithmetic -/
lemma c13_arith (X P T A G L Λ Ck c16 κ : ℝ) (hX : X ≤ P + 58 + 40 * T + c16 * (55 + 15 * κ) * A + 60 * c16 * T * A)
    (hP : P ≤ Ck * A * T * ((8000 * κ) ^ 2 * G) * (5 * Λ) + 1) (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * (1 + L))
    (hA : 1 ≤ A) (hG : 1 ≤ G) (hL : 0 ≤ L) (hΛ : 1 / 2 ≤ Λ) (hCk : 0 ≤ Ck) (hc : 0 < c16) (hκ : 1 ≤ κ) :
    X ≤ (300 + 10 * Ck * (8000 * κ) ^ 2 + 2 * c16 * (55 + 15 * κ) + 240 * c16) * ((1 + A * G) * (1 + L) * Λ) := by
  set Z := (1 + A * G) * (1 + L) * Λ with hZ
  have hAG : A ≤ A * G := by nlinarith
  have hU : 1 ≤ (1 + A * G) * (1 + L) := by nlinarith
  have hZ1 : 1 / 2 ≤ Z := by rw [hZ]; nlinarith
  have hK : 0 ≤ Ck * (8000 * κ) ^ 2 := by positivity
  have b1 : Ck * A * T * ((8000 * κ) ^ 2 * G) * (5 * Λ) ≤ 10 * Ck * (8000 * κ) ^ 2 * Z := by
    have h1 : (A * G) * T * Λ ≤ (1 + A * G) * (2 * (1 + L)) * Λ := by
      have : (A * G) * T ≤ (1 + A * G) * (2 * (1 + L)) := by nlinarith
      nlinarith
    have e : Ck * A * T * ((8000 * κ) ^ 2 * G) * (5 * Λ) = 5 * (Ck * (8000 * κ) ^ 2) * ((A * G) * T * Λ) := by ring
    rw [e, hZ]; nlinarith
  have b2 : 40 * T ≤ 160 * Z := by
    have : (1 + L) * Λ ≤ Z := by rw [hZ]; nlinarith
    nlinarith
  have b3 : c16 * (55 + 15 * κ) * A ≤ 2 * c16 * (55 + 15 * κ) * Z := by
    have hc' : 0 ≤ c16 * (55 + 15 * κ) := by positivity
    have : A ≤ 2 * Z := by
      have : A ≤ (1 + A * G) * (1 + L) := by nlinarith
      rw [hZ]; nlinarith
    nlinarith
  have b4 : 60 * c16 * T * A ≤ 240 * c16 * Z := by
    have : T * A ≤ 4 * Z := by
      have h1 : T * A ≤ 2 * (1 + L) * (A * G) := by nlinarith
      have h2 : 2 * (1 + L) * (A * G) ≤ 2 * ((1 + A * G) * (1 + L)) := by nlinarith
      rw [hZ]; nlinarith
    nlinarith
  have hc0 : 0 ≤ c16 := hc.le
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1 LindbladStructLearn.Rec
set_option maxHeartbeats 4000000 in
theorem cost13 (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 24 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g ε δ : ℝ, 0 < ε → ε < g → ε < 1 →
    0 < δ → δ < 1 → ∀ h : 0 < (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ).teta,
    ∃ Cr : ℕ, (∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ) h v0 ≤ Cr) ∧
      Ntot13 k n g ε δ Cr ≤ ⌈C * (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) *
        Real.log (2 * n / (δ * min ε 1))⌉₊ := by
  obtain ⟨Ck, hCk, hcost⟩ := cost_main k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set c16 : ℝ := ((k : ℝ) + 1) * 16 ^ k with hc16
  have hc16p : 0 < c16 := by positivity
  set C : ℝ := 300 + 10 * Ck * (8000 * k) ^ 2 + 2 * c16 * (55 + 15 * k) + 240 * c16 with hC
  refine ⟨C, by rw [hC]; nlinarith [sq_nonneg ((8000 : ℝ) * k)], ?_⟩
  intro n hn g ε δ hε hεg hε1 hδ hδ1 h
  have hg : 0 < g := by linarith
  set t : ℝ := 1 / (400 * k) / g with htdef
  set η : ℝ := ε * (1 / 20) with hηdef
  set T := T13 ε with hTdef
  have ht : 0 < t := by rw [htdef]; positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have htη : 0 < t * η := by positivity
  have hkt : (k : ℝ) * g * t = 1 / 400 := by rw [htdef]; field_simp
  have htη1 : t * η ≤ 1 := by
    have h1 : t * g ≤ 1 / 400 := by nlinarith
    have h2 : η ≤ g := by rw [hηdef]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 ht.le]
  obtain ⟨Cr, hCr, -, hP⟩ := hcost n hn t η δ htη htη1 hδ hδ1 T h
  refine ⟨Cr, hCr, ?_⟩
  -- real-valued facts
  have hT1 : 1 ≤ T := T13_pos ε hε hε1
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hTle := T13_le ε hε hε1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L : ℝ := Real.log (1 / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hmax : max 0 L = L := max_eq_right hL0
  have hmin : min ε 1 = ε := min_eq_left hε1.le
  set Λ : ℝ := Real.log (2 * n / (δ * ε)) with hΛ
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hΛ2 : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    have : δ * ε < 1 := by nlinarith
    nlinarith
  have hΛL : L ≤ Λ := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hε (by positivity)]
    nlinarith
  have hΛδ : Real.log (2 * n / δ) ≤ Λ := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hδ (by positivity)]
    have h1 : δ * ε ≤ δ := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * n := by positivity
    exact mul_le_mul_of_nonneg_left h1 h2
  -- `log (2 n T / δ) ≤ 5 Λ`
  have hTε : (T : ℝ) ≤ 4 / ε := by
    have h1 : L ≤ 1 / ε - 1 := by rw [hL]; exact Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 : 4 / ε = 4 * (1 / ε) := by ring
    linarith
  have hlogT : Real.log (2 * n * max (T : ℝ) 1 / δ) ≤ 5 * Λ := by
    rw [max_eq_left hT1', show 2 * (n : ℝ) * T / δ = (2 * n / δ) * T by ring,
      Real.log_mul (by positivity) (by positivity)]
    have h4 : Real.log T ≤ Real.log 4 + L := by
      rw [hL, ← Real.log_mul (by norm_num) (by positivity)]
      apply Real.log_le_log (by positivity)
      calc (T : ℝ) ≤ 4 / ε := hTε
        _ = 4 * (1 / ε) := by ring
    have h44 : Real.log 4 ≤ 7 / 5 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    have := Real.log_two_gt_d9
    linarith
  -- the 5.5 budget
  have hB55 : (⌈Ck * (n : ℝ) ^ k * max (T : ℝ) 1 / (t * η) ^ 2 * Real.log (2 * n * max (T : ℝ) 1 / δ)⌉₊ : ℝ) ≤
      Ck * (n : ℝ) ^ k * T * ((8000 * k) ^ 2 * g ^ 2 / ε ^ 2) * (5 * Λ) + 1 := by
    have e : 1 / (t * η) ^ 2 = (8000 * k) ^ 2 * g ^ 2 / ε ^ 2 := by
      rw [htdef, hηdef]; field_simp; ring
    have hlogn : 0 ≤ Real.log (2 * n * max (T : ℝ) 1 / δ) := by
      apply Real.log_nonneg; rw [max_eq_left hT1', le_div_iff₀ hδ]; nlinarith
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [max_eq_left hT1', show Ck * (n : ℝ) ^ k * T / (t * η) ^ 2 = Ck * (n : ℝ) ^ k * T * (1 / (t * η) ^ 2) by ring,
      e]
    gcongr
    rw [← max_eq_left hT1']; exact hlogT
  -- the total in reals
  have hKc : (Kc k n : ℝ) = c16 * (n : ℝ) ^ k := by rw [Kc_real']
  have hNt : (Ntot13 k n g ε δ Cr : ℝ) ≤ (phase1Cost k n t η δ + T * Cr : ℕ) + 58 + 40 * T +
      c16 * (55 + 15 * k) * (n : ℝ) ^ k + 60 * c16 * T * (n : ℝ) ^ k := by
    unfold Ntot13 pre13bCost initCost Br13 updCost
    push_cast
    rw [hKc]
    nlinarith
  have hP' : ((phase1Cost k n t η δ + T * Cr : ℕ) : ℝ) ≤
      Ck * (n : ℝ) ^ k * T * ((8000 * k) ^ 2 * g ^ 2 / ε ^ 2) * (5 * Λ) + 1 :=
    (by exact_mod_cast hP : ((phase1Cost k n t η δ + T * Cr : ℕ) : ℝ) ≤ _).trans hB55
  -- comparison with the target
  have hge : 1 ≤ g ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hfin : (Ntot13 k n g ε δ Cr : ℝ) ≤ C * ((1 + (n : ℝ) ^ k * (g ^ 2 / ε ^ 2)) * (1 + L) * Λ) := by
    rw [hC]
    refine c13_arith _ _ _ _ _ _ _ _ _ _ hNt ?_ hT1' (by linarith) (one_le_pow₀ hn') hge hL0 (by linarith)
      hCk.le hc16p hk'
    refine hP'.trans (le_of_eq ?_); ring
  rw [hmax, hmin]
  have hZe : C * (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + L) * Real.log (2 * n / (δ * ε)) =
      C * ((1 + (n : ℝ) ^ k * (g ^ 2 / ε ^ 2)) * (1 + L) * Λ) := by
    rw [hΛ]; ring
  rw [hZe]
  exact_mod_cast hfin.trans (Nat.le_ceil _)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1 LindbladStructLearn.Rec
theorem _root_.solution :
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∃ C : ℝ, 24 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g ε δ : ℝ, 0 < ε → ε < g → ε < 1 →
    0 < δ → δ < 1 → ∀ h : 0 < (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ).teta,
    ∃ Cr : ℕ, (∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T13 ε) (1 / (400 * k) / g) (ε * (1 / 20)) δ) h v0 ≤ Cr) ∧
      Ntot13 k n g ε δ Cr ≤ ⌈C * (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) *
        Real.log (2 * n / (δ * min ε 1))⌉₊ :=
  @LindbladStructLearn.Mach.B.cost13
end LindbladStructLearn.Mach.B
