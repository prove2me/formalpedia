-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.rounds_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:22:37.236171+00:00
-- url     : https://prove2.me/submissions/f33fa076-9569-4639-8cd2-1ff5295fc11b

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
import Theorems.hex_74.hex_4a.Thm_LindbladStructLearn_Mach_B_round_step13
import Theorems.hex_53.hex_fc.Thm_LindbladStructLearn_Supplement_H513_rtF_lin
import Theorems.hex_12.hex_12.Thm_LindbladStructLearn_Mach_B_post_round

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halted {s : MState} (h : Halted s) : branches P n evo s = [(1, s)] := by
  unfold branches Halted at *
  simp [h]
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
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halt {s : MState} {a : ℕ} (h : P[s.core.pc]? = some (.halt a)) (hout : s.output = none) :
    branches P n evo s = [(1, haltSt s a)] := by
  unfold branches; simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]; rw [h]
  simp only [haltSt]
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
variable {P : Program}
lemma pjle_t' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) t := by
  rw [ds_pjle_t hf hc]; rfl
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
lemma S3_len (k : ℕ) : (S3 k).len = 106 := by
  simp [S3, body3, core3, sampBody, siteBody, caseE, seqs, Stmt.len, iload, pset, padd, psub, istore, pinc,
    rconst, rmul, radd, rsub, rstore, skip]
end LindbladStructLearn.Mach.A1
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
lemma rad_pos (k n : ℕ) (hn : 1 ≤ n) (i : ℕ) : 0 < rad k n i := by
  unfold rad; split_ifs <;> omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_high (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ) (i : ℕ), q < i → (incAt k n q D).1 i = D i
  | 0, D, i, hi => by
      simp only [incAt]
      split_ifs <;> simp [Function.update_of_ne (show i ≠ 0 by omega)]
  | q + 1, D, i, hi => by
      simp only [incAt]
      split_ifs
      · simp [Function.update_of_ne (show i ≠ q + 1 by omega)]
      · rw [incAt_high k n q _ i (by omega)]
        simp [Function.update_of_ne (show i ≠ q + 1 by omega)]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_inRange (k n : ℕ) (hn : 1 ≤ n) : ∀ (q : ℕ) (D : ℕ → ℕ),
    (∀ i ≤ q, D i < rad k n i) → ∀ i ≤ q, (incAt k n q D).1 i < rad k n i
  | 0, D, hD, i, hi => by
      obtain rfl : i = 0 := by omega
      simp only [incAt]
      split_ifs with h1
      · simpa using h1
      · simpa using rad_pos k n hn 0
  | q + 1, D, hD, i, hi => by
      simp only [incAt]
      split_ifs with h1
      · by_cases hiq : i = q + 1
        · subst hiq; simpa using h1
        · show Function.update D (q + 1) (D (q + 1) + 1) i < rad k n i
          rw [Function.update_of_ne hiq]; exact hD i hi
      · have hD' : ∀ j ≤ q, Function.update D (q + 1) 0 j < rad k n j := by
          intro j hj
          rw [Function.update_of_ne (show j ≠ q + 1 by omega)]; exact hD j (by omega)
        rcases Nat.lt_or_ge i (q + 1) with hi' | hi'
        · exact incAt_inRange k n hn q _ hD' i (by omega)
        · obtain rfl : i = q + 1 := by omega
          rw [incAt_high k n q _ (q + 1) (by omega)]
          simpa using rad_pos k n hn (q + 1)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma Dseq_succ (k n j : ℕ) : Dseq k n (j + 1) = succD k n (Dseq k n j) :=
  Function.iterate_succ_apply' _ _ _
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_inRange (k n : ℕ) (hn : 1 ≤ n) (j : ℕ) : InRange k n (Dseq k n j) := by
  unfold InRange
  induction j with
  | zero => intro i _; simpa [Dseq] using rad_pos k n hn i
  | succ j ih =>
      rw [Dseq_succ, succD]
      exact incAt_inRange k n hn _ _ ih
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_pos (k n : ℕ) (hn : 1 ≤ n) : 0 < Kc k n :=
  Finset.prod_pos (fun i _ => rad_pos k n hn i)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma s_le (hD : InRange k n D) : D 0 ≤ k := by
  have := hD 0 (by omega); simp [rad] at this; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma l1_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + k + r) < 4 := by
  have := hD (1 + k + r) (by omega)
  rwa [rad, if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma l2_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + 2 * k + r) < 4 := by
  have := hD (1 + 2 * k + r) (by omega)
  rwa [rad, if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma L1_val (hD : InRange k n D) (r : ℕ) (hr : r < k) : ((L1 k D r : Fin 4) : ℕ) = D (1 + k + r) :=
  Nat.mod_eq_of_lt (l1_lt hD r hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma L2_val (hD : InRange k n D) (r : ℕ) (hr : r < k) : ((L2 k D r : Fin 4) : ℕ) = D (1 + 2 * k + r) :=
  Nat.mod_eq_of_lt (l2_lt hD r hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_strict (hv : validD k D) (hs : D 0 ≤ k) {r r' : ℕ} (h : r < r') (h' : r' < D 0) :
    D (1 + r) < D (1 + r') := by
  induction r' with
  | zero => omega
  | succ m ih =>
    have step : D (1 + m) < D (1 + (m + 1)) := ((hv m (by omega)).2 (by omega)).2 (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
    · exact lt_trans (ih h1 (by omega)) step
    · subst h1; exact step
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_inj (hv : validD k D) (hs : D 0 ≤ k) {r r' : ℕ} (h : r < D 0) (h' : r' < D 0)
    (he : D (1 + r) = D (1 + r')) : r = r' := by
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · have := site_strict hv hs h1 h'; omega
  · exact h1
  · have := site_strict hv hs h1 h; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma pairOf_site (hD : InRange k n D) (hv : validD k D) (r : ℕ) (hr : r < D 0) (i : Fin n)
    (hi : (i : ℕ) = D (1 + r)) :
    (pairOf n k D).1 i = L1 k D r ∧ (pairOf n k D).2 i = L2 k D r := by
  have hs := s_le hD
  have key : ∀ h : ∃ r', r' < D 0 ∧ D (1 + r') = (i : ℕ), Nat.find h = r := fun h =>
    site_inj hv hs (Nat.find_spec h).1 hr ((Nat.find_spec h).2.trans hi)
  unfold pairOf
  dsimp only
  constructor
  · split_ifs with h
    · apply Fin.ext; simp only [L1]; rw [key h]
    · exact absurd ⟨r, hr, hi.symm⟩ h
  · split_ifs with h
    · apply Fin.ext; simp only [L2]; rw [key h]
    · exact absurd ⟨r, hr, hi.symm⟩ h
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma pairOf_off (i : Fin n) (hi : ∀ r < D 0, D (1 + r) ≠ i) :
    (pairOf n k D).1 i = 0 ∧ (pairOf n k D).2 i = 0 := by
  unfold pairOf
  dsimp only
  have : ¬ ∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ) := fun ⟨r, hr, he⟩ => hi r hr he
  simp only [dif_neg this, and_self]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
/-- the sites of a record -/
def sig (hD : InRange k n D) (r : Fin (D 0)) : Fin n :=
  ⟨D (1 + r), site_lt hD r (lt_of_lt_of_le r.2 (s_le hD))⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma sig_inj (hD : InRange k n D) (hv : validD k D) : Function.Injective (sig hD) := by
  intro r r' h
  have := congrArg Fin.val h
  exact Fin.ext (site_inj hv (s_le hD) r.2 r'.2 this)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
def sigE (hD : InRange k n D) (hv : validD k D) : Fin (D 0) ↪ Fin n := ⟨sig hD, sig_inj hD hv⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma mem_pairSupport {P : Pauli n × Pauli n} (i : Fin n) :
    i ∈ pairSupport P ↔ P.1 i ≠ 0 ∨ P.2 i ≠ 0 := by
  simp [pairSupport, support]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma supp_eq (hD : InRange k n D) (hv : validD k D) :
    pairSupport (pairOf n k D) = Finset.univ.map (sigE hD hv) := by
  have hs := s_le hD
  ext i
  rw [mem_pairSupport]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  by_cases hex : ∃ r < D 0, D (1 + r) = i
  · obtain ⟨r, hr, he⟩ := hex
    have h := pairOf_site hD hv r hr i he.symm
    rw [h.1, h.2]
    refine ⟨fun _ => ⟨⟨r, hr⟩, Fin.ext he⟩, fun _ => ?_⟩
    have hnz := ((hv r (by omega)).2 hr).1
    by_contra hc
    push Not at hc
    apply hnz
    have a := congrArg Fin.val hc.1
    have b := congrArg Fin.val hc.2
    rw [L1_val hD r (by omega)] at a
    rw [L2_val hD r (by omega)] at b
    exact ⟨a, b⟩
  · push Not at hex
    have h := pairOf_off (k := k) i hex
    rw [h.1, h.2]
    simp only [ne_eq, not_true_eq_false, or_self, false_iff, not_exists]
    intro r hr
    exact hex r r.2 (congrArg Fin.val hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem card_pairOf (hD : InRange k n D) (hv : validD k D) :
    (pairSupport (pairOf n k D)).card = D 0 := by
  rw [supp_eq hD hv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_conjTranspose {n : ℕ} (a : Fin n → Op Bool) :
    (tens a)ᴴ = tens (fun i => (a i)ᴴ) := by
  ext x y
  simp [tens, Matrix.conjTranspose_apply]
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
lemma onePauli_conjTranspose (a : Fin 4) : (onePauli a)ᴴ = onePauli a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Matrix.conjTranspose_apply]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_zero : onePauli 0 = 1 := by
  ext x y; cases x <;> cases y <;> simp [onePauli]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_conjTranspose (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  rw [pauliMatrix_eq_tens, tens_conjTranspose]
  simp_rw [onePauli_conjTranspose]
end LindbladStructLearn.AAux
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
lemma Runs.last {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_succ (N : ℕ) (s : MState) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = ((branches P n evo s).map fun b => b.1 * wexp P n evo N b.2 f).sum := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = wexp P n evo N s' f := by
  rw [wexp_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_halted {s : MState} (h : Halted s) (N : ℕ) (f : MState → ℝ≥0∞) : wexp P n evo N s f = f s := by
  induction N with
  | zero => rfl
  | succ N ih => rw [wexp_det (branches_halted h), ih]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det_run (g : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (g^[i] s) = [(1, g^[i+1] s)]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N (g^[m] s) f := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact wexp_det (h m (by omega)) N f
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.wexp {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N s' f := by
  rw [← h.2]
  apply wexp_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma w_jt {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) (setpc t a) f = wexp P n evo N (setpc (tick t) tg) f := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) _ hf trivial hout
  rw [wexp_det h, pjle_t' hf hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
lemma recIdx_val (hn : 1 ≤ n) (d0 : Idx n k) (jr : ℕ) (h : validD k (Dseq k n jr) ∧ (pairOf n k (Dseq k n jr)).1 ≠ 0) :
    (recIdx hn d0 jr).1 = pairOf n k (Dseq k n jr) := by
  unfold recIdx
  rw [dif_pos ⟨h.2, by rw [card_pairOf (Dseq_inRange k n hn jr) h.1]; exact s_le (Dseq_inRange k n hn jr)⟩]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
variable {n k : ℕ}
lemma roundPlaced_of (P : Program) (k : ℕ) (hpl : Placed P aR (roundCode k)) (hh : P[aH]? = some (.halt 12)) :
    RoundPlaced P k := by
  unfold roundCode at hpl
  have h1 := hpl.left.left.left
  have h2 := hpl.left.left.right
  have h3 := hpl.left.right
  have h4 := hpl.right
  rw [Stmt2.comp_length] at h2
  rw [List.length_append, Stmt2.comp_length] at h3
  rw [List.length_append, List.length_append, Stmt2.comp_length, Stmt2.comp_length] at h4
  have hcl : (coinCode (aCoin k)).length = 6 := rfl
  rw [hcl] at h3 h4
  have e2 : aR + (RPre k).len = aCoin k := rfl
  have e3 : aR + ((RPre k).len + 6) = aPost k := by unfold aPost aCoin; ring
  rw [e2] at h2; rw [e3] at h3
  refine ⟨h1, h2, h3, ?_, hh⟩
  have := h4 0 Nat.zero_lt_one
  rw [add_zero] at this
  rw [show aJ k = aR + ((RPre k).len + 6 + RPostX.len) by unfold aJ aPost aCoin; ring, this]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma sum_half (G : ℕ) : ∑ _b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma ennreal_half_pow (G : ℕ) : ((1 : ℝ≥0∞) / 2) ^ G = ENNReal.ofReal (((1 : ℝ) / 2) ^ G) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog_length (k : ℕ) : (A1.prog k).length = 298 := by
  simp [A1.prog, Stmt.comp_length, A1.S0_len, A1.S2_len, A1.S3_len, A1.S1, A1.a1, A1.a2, A1.a3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma len_A (k : ℕ) (ins : Instr) : (((A1.prog k).take 297).set 0 ins).length = 297 := by
  rw [List.length_set, List.length_take, prog_length]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundCode_length (k : ℕ) : (roundCode k).length = (RPre k).len + 6 + RPostX.len + 1 := by
  simp [roundCode, Stmt2.comp_length, coinCode]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_mid {P : Program} (A code B : List Instr) (hP : P = A ++ code ++ B) (base : ℕ) (hb : base = A.length) :
    Placed P base code := by
  intro i hi; subst hP hb
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_halt (k : ℕ) : (prog55 k)[aH]? = some (.halt 12) := by
  have := placed_mid (P := prog55 k) (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297)
    [.halt 12] (roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) (by simp [prog55]) aH
    (by simp only [List.length_append, len_A, Stmt2.comp_length, aH])
  have h0 := this 0 (by simp)
  simpa using h0
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_round (k : ℕ) : Placed (prog55 k) aR (roundCode k) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++ [.halt 12])
    (roundCode k) ((PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) (by simp [prog55]) aR
    (by simp only [List.length_append, len_A, Stmt2.comp_length, aR, aH, List.length_singleton])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundPlaced55 (k : ℕ) : RoundPlaced (prog55 k) k := roundPlaced_of _ k (placed_round k) (prog55_halt k)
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
open scoped ComplexOrder BigOperators Matrix MatrixOrder
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma leftRight_sum_left {ι : Type} (s : Finset ι) (f : ι → Op (Qubits n)) (b : Op (Qubits n)) :
    leftRight (∑ i ∈ s, f i) b = ∑ i ∈ s, leftRight (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => funext ij rs; simp [leftRight]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftRight_add_left, ih]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix MatrixOrder
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma leftRight_sum_right {ι : Type} (s : Finset ι) (a : Op (Qubits n)) (f : ι → Op (Qubits n)) :
    leftRight a (∑ i ∈ s, f i) = ∑ i ∈ s, leftRight a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext ij rs; simp [leftRight]
  | insert c s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftRight_add_right, ih]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_spec (X : ℝ) : X ≤ 2 ^ jN X := Nat.find_spec (j_exists X)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_pos (X : ℝ) (hX : 1 < X) : 1 ≤ jN X := by
  by_contra h; push_neg at h
  have h0 : jN X = 0 := by omega
  have := jN_spec X; rw [h0] at this; norm_num at this; linarith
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
lemma X_gt (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : 1 < (prmOf k n T t η δ).X := by
  unfold RParams.X prmOf
  simp only
  have hK : (1 : ℝ) ≤ (Kc k n : ℝ) := by exact_mod_cast Kc_pos k n hn
  have hT : (1 : ℝ) ≤ ((max (T : ℤ) 1 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [lt_div_iff₀ hδ]; nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma m_pos (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < (prmOf k n T t η δ).m := by
  unfold RParams.m RParams.J
  have := jN_pos _ (X_gt k n T hn t η δ hδ hδ1)
  have : (1 : ℝ) ≤ (jN (prmOf k n T t η δ).X : ℝ) := by exact_mod_cast this
  rw [prm_teta]; positivity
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
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma getElem?_set_ne' {α : Type} (l : List α) (z i : ℕ) (a : α) (h : i ≠ z) : (l.set z a)[i]? = l[i]? := by
  rw [List.getElem?_set]; simp [Ne.symm h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma coreProgram_set (Q : Program) (z : ℕ) (a : Instr) (i : ℕ) (h : i ≠ z) :
    (coreProgram (Q.set z a))[i]? = (coreProgram Q)[i]? := by
  unfold coreProgram
  rw [List.getElem?_map, List.getElem?_map, getElem?_set_ne' _ _ _ _ h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma ramStep_eq (R R' : RAMProgram) (c : RAMConfig) (h : R[c.pc]? = R'[c.pc]?) : RAMStep R c = RAMStep R' c := by
  unfold RAMStep; rw [h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_set_ne (Q : Program) (z : ℕ) (a : Instr) (s : MState) (h : s.core.pc ≠ z) :
    branches (Q.set z a) n evo s = branches Q n evo s := by
  have h1 := getElem?_set_ne' Q z s.core.pc a h
  have h2 := ramStep_eq (coreProgram (Q.set z a)) (coreProgram Q) s.core (coreProgram_set Q z a _ h)
  unfold branches
  simp only [h1, h2]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- a halted successor of an unhalted state comes from a halt instruction at its pc -/
lemma branches_halted_succ (P : Program) (s : MState) (hout : s.output = none) :
    ∀ b ∈ branches P n evo s, Halted b.2 → b.2.core.pc = s.core.pc + 1 := by
  intro b hb hH
  unfold branches at hb
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false] at hb
  unfold Halted at hH
  revert hb
  rcases hP : P[s.core.pc]? with _ | ins
  · simp; intro hb; rw [hb] at hH; simp [hout] at hH
  · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hP]
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rcases hb with hb | hb <;> (rw [hb] at hH; simp [hout] at hH)
    · split_ifs
      · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
      · intro hb; simp only [List.mem_map] at hb
        obtain ⟨w, _, rfl⟩ := hb
        simp [hout] at hH
    · intro hb; simp at hb; rw [hb]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- for an expectation vanishing off halted states, `wexp` grows with the horizon -/
lemma wexp_mono1 (Q : Program) (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0) :
    ∀ N (s : MState), wexp Q n evo N s f ≤ wexp Q n evo (N + 1) s f := by
  intro N
  induction N with
  | zero =>
    intro s
    by_cases hs : Halted s
    · rw [wexp_halted hs, wexp_halted hs]
    · have : s.output = none := by unfold Halted at hs; simpa using hs
      show f s ≤ _; rw [hf s this]; exact bot_le
  | succ N ih =>
    intro s
    rw [wexp_succ, wexp_succ]
    apply List.sum_le_sum
    intro b _
    exact mul_le_mul_right (ih b.2) _
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_mono (Q : Program) (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0)
    (s : MState) {N M : ℕ} (h : N ≤ M) : wexp Q n evo N s f ≤ wexp Q n evo M s f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (wexp_mono1 Q f hf _ s)
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma setpc_self (s : MState) : setpc s s.core.pc = s := by
  cases s; rename_i c i o d w; cases c; rfl
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma resume_halt (s : MState) (a tg : ℕ) (hout : s.output = none) :
    resume tg (haltSt s a) = setpc (tick s) tg := by
  cases s; rename_i c i o d w; cases c; simp_all [resume, haltSt, setpc, tick]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
theorem sim_wexp (Q : Program) (z a tg : ℕ) (hz : Q[z]? = some (.core (.pjle 0 0 tg)))
    (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0) (m : ℕ) :
    ∀ W (s : MState), s.output = none →
      wexp (Q.set z (.halt a)) n evo W s (simG (n := n) (evo := evo) Q z tg m f) ≤ wexp Q n evo (W + m) s f := by
  classical
  have hzl : z < Q.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hz; cases hz
  have hPz : (Q.set z (.halt a))[z]? = some (.halt a) := by
    rw [List.getElem?_set_self hzl]
  intro W
  induction W with
  | zero =>
    intro s hs
    show simG Q z tg m f s ≤ _
    simp [simG, hs]
  | succ W ih =>
    intro s hs
    by_cases hpc : s.core.pc = z
    · have hb := branches_halt (n := n) (evo := evo) (P := Q.set z (.halt a)) (s := s) (a := a)
        (by rw [hpc]; exact hPz) hs
      rw [wexp_det hb, wexp_halted (by simp [Halted, haltSt])]
      have hG : simG (n := n) (evo := evo) Q z tg m f (haltSt s a) = wexp Q n evo m (setpc (tick s) tg) f := by
        simp only [simG, haltSt, Option.isSome_some, true_and, hpc, if_true]
        rw [← resume_halt s a tg hs]; rfl
      rw [hG, show W + 1 + m = (W + m) + 1 by ring, ← setpc_self s, hpc,
        w_jt hz le_rfl hs]
      have : tick (setpc s z) = setpc (tick s) z := rfl
      rw [show setpc (tick (setpc s z)) tg = setpc (tick s) tg by
        cases s; rename_i c i o d w; cases c; rfl]
      exact wexp_mono Q f hf _ (by omega)
    · rw [show W + 1 + m = (W + m) + 1 by ring, wexp_succ, wexp_succ, branches_set_ne Q z _ s hpc]
      apply List.sum_le_sum
      intro b hb
      apply mul_le_mul_right
      by_cases hb2 : b.2.output = none
      · exact ih b.2 hb2
      · have hH : Halted b.2 := by unfold Halted; cases h : b.2.output <;> simp_all
        have hpc2 := branches_halted_succ Q s hs b hb hH
        rw [wexp_halted hH]
        have : simG (n := n) (evo := evo) Q z tg m f b.2 = 0 := by
          simp only [simG]; rw [if_neg]; rintro ⟨-, h2⟩; omega
        rw [this]; exact bot_le
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_eq (k : ℕ) : prog13 k = M13 k ++ tail13 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma len55 (k : ℕ) : (prog55 k).length = aPRE k + (PRE k).len + 1 := by
  simp only [prog55, List.length_append, len_A, Stmt2.comp_length, roundCode_length, List.length_singleton,
    aPRE, aJ, aPost, aCoin, aR, aH]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma M13_len (k : ℕ) : (M13 k).length = aT13 k := by simp [M13, aT13]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_lt_aJ (k : ℕ) : aH < aJ k := by unfold aJ aPost aCoin aR; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aJ_lt_aT (k : ℕ) : aJ k < aT13 k := by rw [aT13, len55]; unfold aPRE; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_gt (k : ℕ) : 297 < aH := by
  unfold aH; have : 0 < COPY.len := by simp [COPY, sq, Stmt2.len]
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma get13 (k i : ℕ) (hi : i < aT13 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (prog13 k)[i]? = (prog55 k)[i]? := by
  rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; exact hi)]
  unfold M13
  rw [List.getElem?_set_ne (Ne.symm hJ), List.getElem?_set_ne (Ne.symm hH), List.getElem?_set_ne (Ne.symm h0)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma getA2 (k i : ℕ) (hi : i < aT13 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (paux2 k)[i]? = (prog55 k)[i]? := by
  unfold paux2; rw [List.getElem?_set_ne (Ne.symm hJ), get13 k i hi h0 hH hJ]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma placed_transfer {P P' : Program} {base : ℕ} {code : List Instr} (h : Placed P' base code)
    (he : ∀ i < code.length, P[base + i]? = P'[base + i]?) : Placed P base code := by
  intro i hi; rw [he i hi]; exact h i hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_len (k : ℕ) : aT13 k ≤ (prog13 k).length := by
  rw [prog13_eq, List.length_append, M13_len]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_get_mod (k : ℕ) :
    (prog13 k)[0]? = some (.core (.pjle 0 0 (aT13 k))) ∧
    (prog13 k)[aH]? = some (.core (.pjle 0 0 (aI13 k))) ∧
    (prog13 k)[aJ k]? = some (.core (.pjle 0 0 (aU13 k))) := by
  have hl : (prog55 k).length = aT13 k := rfl
  have h1 : 0 < aT13 k := by have := aJ_lt_aT k; omega
  have h2 := aJ_lt_aT k
  have h3 := aH_lt_aJ k
  refine ⟨?_, ?_, ?_⟩
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; exact h1)]
    unfold M13
    rw [List.getElem?_set_ne (by have := aH_gt k; omega), List.getElem?_set_ne (by have := aH_gt k; omega),
      List.getElem?_set_self (by rw [hl]; exact h1)]
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; omega)]
    unfold M13
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hl]; omega)]
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; omega)]
    unfold M13
    rw [List.getElem?_set_self (by simp [hl]; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux2_halt (k : ℕ) : (paux2 k)[aJ k]? = some (.halt 12) := by
  unfold paux2; rw [List.getElem?_set_self (by have := prog13_len k; have := aJ_lt_aT k; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux2_round (k : ℕ) : RoundPlaced13 (paux2 k) k := by
  have RP := roundPlaced55 k
  have h1 := aJ_lt_aT k; have h2 := aH_lt_aJ k
  have hR : aR + (RPre k).len = aCoin k := rfl
  have hC : aCoin k + 6 = aPost k := rfl
  have hP : aPost k + RPostX.len = aJ k := rfl
  refine ⟨placed_transfer RP.pre fun i hi => ?_, placed_transfer RP.coin fun i hi => ?_,
    placed_transfer RP.post fun i hi => ?_, paux2_halt k⟩
  · rw [Stmt2.comp_length] at hi
    rw [getA2 k _ (by omega) (by unfold aR; omega) (by unfold aR; omega) (by omega)]
  · have hl : (coinCode (aCoin k)).length = 6 := rfl
    rw [hl] at hi
    rw [getA2 k _ (by omega) (by unfold aCoin aR at *; omega) (by unfold aCoin aR at *; omega) (by omega)]
  · rw [Stmt2.comp_length] at hi
    rw [getA2 k _ (by omega) (by unfold aPost aCoin aR at *; omega) (by unfold aPost aCoin aR at *; omega)
      (by omega)]

/-! placements of the appended code -/
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail13_eq (k : ℕ) : tail13 k = s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ s9 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail_placed (k : ℕ) (pre code post : List Instr) (h : tail13 k = pre ++ code ++ post) :
    Placed (prog13 k) (aT13 k + pre.length) code :=
  placed_mid (M13 k ++ pre) code post (by rw [prog13_eq, h]; simp) _ (by simp [M13_len])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail_get (k : ℕ) (pre post : List Instr) (c : Instr) (h : tail13 k = pre ++ [c] ++ post) :
    (prog13 k)[aT13 k + pre.length]? = some c := by
  have := tail_placed k pre [c] post h 0 (by simp)
  simpa using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l3 (k : ℕ) : (s3 k).length = (PRE13b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l6 (k : ℕ) : (s6 k).length = INIT13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l8 (k : ℕ) : (s8 k).length = UPD13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_UPDj (k : ℕ) : (prog13 k)[aU13 k + UPD13.len]? = some (.core (.pjle 310 309 (aF13 k))) ∧
    (prog13 k)[aU13 k + UPD13.len + 1]? = some (.core (.pjle 0 0 aR)) ∧
    (prog13 k)[aF13 k]? = some (.halt 12) := by
  have e : ∀ L : List Instr, aT13 k + (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ L).length =
      aU13 k + UPD13.len + L.length := by
    intro L
    simp only [List.length_append, l1, l3, l6, l8]
    simp [s2, s4, s5, s7, aU13, aI13, aZ13]; omega
  refine ⟨?_, ?_, ?_⟩
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ [])
      [.core (.pjle 0 0 aR), .halt 12] (.core (.pjle 310 309 (aF13 k)))
      (by simp only [tail13_eq, s9, List.append_assoc, List.append_nil]; rfl)
    rw [e] at this; simpa using this
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ [.core (.pjle 310 309 (aF13 k))])
      [.halt 12] (.core (.pjle 0 0 aR))
      (by simp only [tail13_eq, s9, List.append_assoc]; rfl)
    rw [e] at this; simpa using this
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++
      [.core (.pjle 310 309 (aF13 k)), .core (.pjle 0 0 aR)]) [] (.halt 12)
      (by simp only [tail13_eq, s9, List.append_assoc]; rfl)
    rw [e] at this; simpa [aF13] using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H511
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma b1Norm_nonneg' (y : Pauli n × Pauli n → ℂ) : 0 ≤ b1Norm y := by
  unfold b1Norm; exact NNReal.coe_nonneg _
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H511
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma b1Norm_le_comb (y u w : Pauli n × Pauli n → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ P, ‖y P‖ ≤ a * ‖u P‖ + b * ‖w P‖) : b1Norm y ≤ a * b1Norm u + b * b1Norm w := by
  have hbu := b1Norm_nonneg' u
  have hbw := b1Norm_nonneg' w
  have key : ∀ (v : Pauli n × Pauli n → ℂ) (i : Fin n),
      (∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖v P‖) ≤ b1Norm v := by
    intro v i
    unfold b1Norm
    have := Finset.le_sup (f := fun i : Fin n =>
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖v P‖₊) (Finset.mem_univ i)
    have h2 : ((∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖v P‖₊ : ℝ≥0) : ℝ) = ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n =>
          P.1 ≠ 0 ∧ i ∈ pairSupport P), ‖v P‖ := by
      rw [NNReal.coe_sum]; rfl
    rw [← h2]
    exact_mod_cast this
  unfold b1Norm
  have : (Finset.univ.sup fun i : Fin n =>
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖y P‖₊) ≤ ⟨a * b1Norm u + b * b1Norm w, by positivity⟩ := by
    apply Finset.sup_le
    intro i _
    show ((∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖y P‖₊ : ℝ≥0) : ℝ) ≤ a * b1Norm u + b * b1Norm w
    rw [NNReal.coe_sum]
    simp only [coe_nnnorm]
    calc ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P), ‖y P‖
        ≤ ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
            (a * ‖u P‖ + b * ‖w P‖) := Finset.sum_le_sum (fun P _ => h P)
      _ = a * (∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
            ‖u P‖) + b * (∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n =>
              P.1 ≠ 0 ∧ i ∈ pairSupport P), ‖w P‖) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * b1Norm u + b * b1Norm w := by
            gcongr
            · exact key u i
            · exact key w i
  exact this
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H511
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma norm_hamVec_le (y u w : HIdx n k → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ P, ‖y P‖ ≤ a * ‖u P‖ + b * ‖w P‖) (P : Pauli n × Pauli n) :
    ‖hamVec y P‖ ≤ a * ‖hamVec u P‖ + b * ‖hamVec w P‖ := by
  unfold hamVec
  split_ifs with hP
  · exact h _
  · simp
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H511
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma b1_hamVec_comb (y u w : HIdx n k → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ P, ‖y P‖ ≤ a * ‖u P‖ + b * ‖w P‖) :
    b1Norm (hamVec y) ≤ a * b1Norm (hamVec u) + b * b1Norm (hamVec w) :=
  b1Norm_le_comb _ _ _ a b ha hb (norm_hamVec_le y u w a b ha hb h)
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H511
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement
variable {n k : ℕ}
open Classical in
theorem alg5_conv_lin (F : (HIdx n k → ℂ) → (HIdx n k → ℂ)) (lam : HIdx n k → ℂ) (g C ε : ℝ)
    (hε : 0 < ε) (hC0 : 0 ≤ C) (hC : C < 1 / 20) (hB1 : b1Norm (hamVec lam) ≤ g)
    (hinf : ∀ P, ‖lam P‖ ≤ 1) (hF0 : F lam = 0)
    (hlin : ∀ x : HIdx n k → ℂ, (∀ Q, lam Q = 0 → x Q = 0) → b1Norm (hamVec x) ≤ 2 * g → ∀ P,
      ‖F x P - (x P - lam P)‖ ≤ C * ‖x - lam‖)
    (Fhat : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ))
    (hFhat : ∀ j < ⌈Real.logb 2 (1 / ε)⌉₊,
      ‖F (alg5Iter Fhat j) - Fhat j (alg5Iter Fhat j)‖ ≤ ε / 20) :
    ‖alg5Iter Fhat ⌈Real.logb 2 (1 / ε)⌉₊ - lam‖ ≤ ε := by
  set T := ⌈Real.logb 2 (1 / ε)⌉₊ with hT
  have hg : 0 ≤ g := le_trans (b1Norm_nonneg' _) hB1
  have hεj : ∀ j < T, ε ≤ 1 / 2 ^ j := by
    intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (1 / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (1 / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    rw [le_div_iff₀ (by positivity)]
    have := (lt_div_iff₀ hε).1 h2
    linarith
  have inv : ∀ j ≤ T, ‖alg5Iter Fhat j - lam‖ ≤ 1 / 2 ^ j ∧
      ∀ P, ‖alg5Iter Fhat j P‖ ≤ 2 * ‖lam P‖ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [alg5Iter, zero_sub, norm_neg, pow_zero, div_one, Pi.zero_apply, norm_zero]
      refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 hinf, fun P => by positivity⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      set x := alg5Iter Fhat j with hx
      have hxB : b1Norm (hamVec x) ≤ 2 * g := by
        have := b1_hamVec_comb x lam lam 2 0 (by norm_num) le_rfl
          (fun P => by have := h2 P; linarith)
        linarith
      have hsupp : ∀ Q, lam Q = 0 → x Q = 0 := by
        intro Q hQ
        have := h2 Q
        rw [hQ, norm_zero, mul_zero] at this
        exact norm_le_zero_iff.1 this
      have hlin := hlin x hsupp hxB
      have hest := hFhat j (by omega)
      have hεj' := hεj j (by omega)
      set e : ℝ := 1 / 2 ^ j with he
      have hepos : 0 < e := by positivity
      have hy : ∀ P, ‖(x - Fhat j x) P - lam P‖ ≤ e / 10 := by
        intro P
        have hP1 := hlin P
        have hP2 : ‖F x P - Fhat j x P‖ ≤ ε / 20 := (norm_le_pi_norm (F x - Fhat j x) P).trans hest
        have : (x - Fhat j x) P - lam P = -(F x P - (x P - lam P)) + (F x P - Fhat j x P) := by
          simp only [Pi.sub_apply]; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        have : C * ‖x - lam‖ ≤ C * e := mul_le_mul_of_nonneg_left h1 hC0
        nlinarith
      have hy' : ∀ P, ‖x P - Fhat j x P - lam P‖ ≤ e / 10 := fun P => by simpa using hy P
      have hstep : alg5Iter Fhat (j + 1) = roundVec (e / 4) (x - Fhat j x) := by
        simp only [alg5Iter, hx, he]
      have he2 : 1 / (2 : ℝ) ^ (j + 1) = e / 2 := by rw [he, pow_succ]; field_simp
      rw [hstep, he2]
      constructor
      · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
        intro P
        simp only [Pi.sub_apply, roundVec]
        split_ifs with hr
        · rw [zero_sub, norm_neg]
          have := norm_sub_norm_le (lam P) (x P - Fhat j x P)
          have h3 := hy' P
          rw [norm_sub_rev] at h3
          linarith
        · have := hy' P; linarith
      · intro P
        simp only [roundVec]
        split_ifs with hr
        · simp
        · push Not at hr
          have h3 := hy' P
          have hr' : e / 4 < ‖x P - Fhat j x P‖ := by simpa using hr
          have h4 := norm_sub_norm_le (x P - Fhat j x P) (lam P)
          show ‖x P - Fhat j x P‖ ≤ 2 * ‖lam P‖
          linarith
  have hfin := (inv T le_rfl).1
  refine hfin.trans ?_
  have h1 : Real.logb 2 (1 / ε) ≤ (T : ℝ) := Nat.le_ceil _
  have h2 : (2 : ℝ) ^ Real.logb 2 (1 / ε) ≤ 2 ^ (T : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 hε.le
  rw [mul_one_div_cancel hε.ne'] at this
  linarith
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H511
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement
variable {n k : ℕ}
open Classical in
theorem alg5_inv_pre (F : (HIdx n k → ℂ) → (HIdx n k → ℂ)) (lam : HIdx n k → ℂ) (g C ε : ℝ)
    (hε : 0 < ε) (hC0 : 0 ≤ C) (hC : C < 1 / 20) (hB1 : b1Norm (hamVec lam) ≤ g)
    (hinf : ∀ P, ‖lam P‖ ≤ 1) (hF0 : F lam = 0)
    (hlin : ∀ x : HIdx n k → ℂ, (∀ Q, lam Q = 0 → x Q = 0) → b1Norm (hamVec x) ≤ 2 * g → ∀ P,
      ‖F x P - (x P - lam P)‖ ≤ C * ‖x - lam‖)
    (Fhat : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ))
    : ∀ j ≤ ⌈Real.logb 2 (1 / ε)⌉₊, (∀ i < j,
      ‖F (alg5Iter Fhat i) - Fhat i (alg5Iter Fhat i)‖ ≤ ε / 20) →
      ‖alg5Iter Fhat j - lam‖ ≤ 1 / 2 ^ j ∧ ∀ P, ‖alg5Iter Fhat j P‖ ≤ 2 * ‖lam P‖ := by
  set T := ⌈Real.logb 2 (1 / ε)⌉₊ with hT
  have hg : 0 ≤ g := le_trans (b1Norm_nonneg' _) hB1
  have hεj : ∀ j < T, ε ≤ 1 / 2 ^ j := by
    intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (1 / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (1 / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    rw [le_div_iff₀ (by positivity)]
    have := (lt_div_iff₀ hε).1 h2
    linarith
  intro j
  induction j with
    | zero =>
      intro _ _
      simp only [alg5Iter, zero_sub, norm_neg, pow_zero, div_one, Pi.zero_apply, norm_zero]
      refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 hinf, fun P => by positivity⟩
    | succ j ih =>
      intro hj hacc
      obtain ⟨h1, h2⟩ := ih (by omega) (fun i hi => hacc i (by omega))
      set x := alg5Iter Fhat j with hx
      have hxB : b1Norm (hamVec x) ≤ 2 * g := by
        have := b1_hamVec_comb x lam lam 2 0 (by norm_num) le_rfl
          (fun P => by have := h2 P; linarith)
        linarith
      have hsupp : ∀ Q, lam Q = 0 → x Q = 0 := by
        intro Q hQ
        have := h2 Q
        rw [hQ, norm_zero, mul_zero] at this
        exact norm_le_zero_iff.1 this
      have hlin := hlin x hsupp hxB
      have hest := hacc j (by omega)
      have hεj' := hεj j (by omega)
      set e : ℝ := 1 / 2 ^ j with he
      have hepos : 0 < e := by positivity
      have hy : ∀ P, ‖(x - Fhat j x) P - lam P‖ ≤ e / 10 := by
        intro P
        have hP1 := hlin P
        have hP2 : ‖F x P - Fhat j x P‖ ≤ ε / 20 := (norm_le_pi_norm (F x - Fhat j x) P).trans hest
        have : (x - Fhat j x) P - lam P = -(F x P - (x P - lam P)) + (F x P - Fhat j x P) := by
          simp only [Pi.sub_apply]; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        have : C * ‖x - lam‖ ≤ C * e := mul_le_mul_of_nonneg_left h1 hC0
        nlinarith
      have hy' : ∀ P, ‖x P - Fhat j x P - lam P‖ ≤ e / 10 := fun P => by simpa using hy P
      have hstep : alg5Iter Fhat (j + 1) = roundVec (e / 4) (x - Fhat j x) := by
        simp only [alg5Iter, hx, he]
      have he2 : 1 / (2 : ℝ) ^ (j + 1) = e / 2 := by rw [he, pow_succ]; field_simp
      rw [hstep, he2]
      constructor
      · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
        intro P
        simp only [Pi.sub_apply, roundVec]
        split_ifs with hr
        · rw [zero_sub, norm_neg]
          have := norm_sub_norm_le (lam P) (x P - Fhat j x P)
          have h3 := hy' P
          rw [norm_sub_rev] at h3
          linarith
        · have := hy' P; linarith
      · intro P
        simp only [roundVec]
        split_ifs with hr
        · simp
        · push Not at hr
          have h3 := hy' P
          have hr' : e / 4 < ‖x P - Fhat j x P‖ := by simpa using hr
          have h4 := norm_sub_norm_le (x P - Fhat j x P) (lam P)
          show ‖x P - Fhat j x P‖ ≤ 2 * ‖lam P‖
          linarith
end LindbladStructLearn.Supplement.H511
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
lemma ntr_comm' (M Z : Op (Qubits n)) : ntr (M * Z) = ntr (Z * M) := by
  unfold ntr; rw [Matrix.trace_mul_comm]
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
lemma hamVec_eq_zero_of {x : HIdx n k → ℂ} {P : Pauli n × Pauli n}
    (h : ¬ (P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k)) : hamVec x P = 0 := by
  unfold hamVec; rw [dif_neg h]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma lindbladSuper_hv2 (x : HIdx n k → ℂ) : lindbladSuper (hv2 x) = adS x := by
  classical
  unfold lindbladSuper adS
  -- reduce to a sum over HIdx
  have hsum : ∀ (T : Pauli n × Pauli n → Super (Qubits n) (Qubits n)),
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0), hv2 x P • T P =
        ∑ Q : HIdx n k, (2 * x Q) • T (Q.1, 0) := by
    intro T
    have hsub : Finset.univ.filter (fun P : Pauli n × Pauli n => P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k) ⊆
        Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0) := by
      intro P hP; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.2.1
    rw [← Finset.sum_subset hsub (fun P _ hn => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      simp [hv2, hamVec_eq_zero_of hn])]
    refine Finset.sum_bij' (fun P hP => (⟨P.1, by simp at hP; exact ⟨hP.2.1, hP.2.2⟩⟩ : HIdx n k))
      (fun Q _ => (Q.1, 0)) ?_ ?_ ?_ ?_ ?_
    · intro P hP; simp
    · intro Q _; simp [Q.2.1, Q.2.2]
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      ext <;> simp [hP.1]
    · intro Q _; rfl
    · rintro ⟨P1, P2⟩ hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨rfl, h1, h2⟩ := hP
      simp [hv2, hamVec, h1, h2]
  rw [hsum]
  have hterm : ∀ Q : HIdx n k, (2 * x Q) • (leftRight (pauliMatrix Q.1) (pauliMatrix (0 : Pauli n)) -
      (1 / 2 : ℂ) • (leftRight (pauliMatrix (0 : Pauli n) * pauliMatrix Q.1) 1 +
        leftRight 1 (pauliMatrix (0 : Pauli n) * pauliMatrix Q.1))) =
      leftRight (x Q • pauliMatrix Q.1) 1 + leftRight 1 (-(x Q • pauliMatrix Q.1)) := by
    intro Q
    rw [pauliMatrix_zero, Matrix.one_mul, leftRight_smul_left, ← neg_smul, leftRight_smul_right]
    module
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← leftRight_sum_left, ← leftRight_sum_right, Finset.sum_neg_distrib]
  rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hv2_local (x : HIdx n k → ℂ) : ext (toIdx (k := k) (hv2 x)) = hv2 x := by
  classical
  funext P
  unfold ext toIdx
  by_cases h : P.1 ≠ 0 ∧ (pairSupport P).card ≤ k
  · rw [dif_pos h]
  · rw [dif_neg h]
    by_cases h2 : P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k
    · exfalso; apply h
      refine ⟨h2.2.1, ?_⟩
      have : pairSupport P = support P.1 := by
        unfold pairSupport; rw [h2.1]
        have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
        rw [this, Finset.union_empty]
      rw [this]; exact h2.2.2
    · simp [hv2, hamVec_eq_zero_of h2]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
/-- the `(P, I)` Fourier coefficient of `e^(t L_(2x))` is the real-time expectation `E_P(x)` -/
theorem rtExpVec_eq_expVec (t : ℝ) (x : HIdx n k → ℂ) (P : HIdx n k)
    (a : Idx n k) (ha : a.1 = (P.1, 0)) :
    rtExpVec t x P = expVec t (toIdx (hv2 x)) a := by
  rw [rtExpVec_eq]
  unfold expVec
  rw [hv2_local, lindbladSuper_hv2, ha]
  unfold evolution locFourier
  rw [exp_adS]
  have hps : pairSupport ((P.1, 0) : Pauli n × Pauli n) = support P.1 := by
    unfold pairSupport
    have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
    simp [this]
  rw [hps]
  refine congrArg _ (funext fun R => ?_)
  rw [applySuper_lr]
  unfold chi
  rw [pauliMatrix_zero, Matrix.mul_one, Matrix.conjTranspose_mul, pauliMatrix_conjTranspose,
    pauliMatrix_conjTranspose, ntr_comm']
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
theorem rtF_eq_Fvec (t : ℝ) (lam x : HIdx n k → ℂ) (P : HIdx n k)
    (a : Idx n k) (ha : a.1 = (P.1, 0)) :
    rtF t lam x P = Fvec t (toIdx (hv2 lam)) (toIdx (hv2 x)) a := by
  unfold rtF Fvec
  rw [rtExpVec_eq_expVec t x P a ha, rtExpVec_eq_expVec t lam P a ha]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma b1Norm_hv2 (lam : HIdx n k → ℂ) : b1Norm (hv2 lam) ≤ 2 * b1Norm (hamVec lam) := by
  have := H511.b1Norm_le_comb (hv2 lam) (hamVec lam) (hamVec lam) 2 0 (by norm_num) le_rfl
    (fun P => by simp [hv2])
  simpa using this
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
/-- the iterates of Algorithm 5 only depend on the estimates of earlier rounds -/
lemma alg5Iter_congr (F F' : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ)) :
    ∀ m, (∀ i < m, F i = F' i) → alg5Iter F m = alg5Iter F' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    simp only [alg5Iter]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma ffin13_zero (lam : HIdx n k → ℂ) (ε : ℝ) (s : MState) (h : s.output = none) : ffin13 n k lam ε s = 0 := by
  unfold ffin13; rw [if_neg]; rintro ⟨h1, -⟩; unfold Halted at h1; rw [h] at h1; simp at h1
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
/-- the linearization constant -/
lemma hlin13 (hk : 1 ≤ k) (g : ℝ) (hg : 0 < g) (t : ℝ) (htdef : t = 1 / (400 * k) / g) (lam : HIdx n k → ℂ)
    (hB1 : b1Norm (hamVec lam) ≤ g) :
    ∀ x : HIdx n k → ℂ, (∀ Q, lam Q = 0 → x Q = 0) → b1Norm (hamVec x) ≤ 2 * g → ∀ P,
      ‖rtF t lam x P - (x P - lam P)‖ ≤ 1 / 25 * ‖x - lam‖ := by
  intro x _ hx P
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < t := by rw [htdef]; positivity
  have hkt : (k : ℝ) * g * t = 1 / 400 := by rw [htdef]; field_simp
  have := rtF_lin t ht x lam (2 * g) hx (by linarith) (by nlinarith) P
  have e : 8 * (k : ℝ) * (2 * g) * t = 1 / 25 := by nlinarith
  rwa [e] at this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma hF013 (t : ℝ) (lam : HIdx n k → ℂ) : rtF t lam lam = 0 := by
  funext P; simp [rtF]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
/-- the smallness condition of the 5.5 rounds along accurate histories -/
lemma small13 (hk : 1 ≤ k) (g : ℝ) (hg : 0 < g) (t : ℝ) (htdef : t = 1 / (400 * k) / g)
    (lam x : HIdx n k → ℂ) (hB1 : b1Norm (hamVec lam) ≤ g) (hx : ∀ P, ‖x P‖ ≤ 2 * ‖lam P‖) :
    8 / 3 * (8 / 7 * (2 * b1Norm (ext (toIdx (k := k) (hv2 x))))) * k * t ≤ 3 / 4 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkt : (k : ℝ) * g * t = 1 / 400 := by rw [htdef]; field_simp
  have h1 : b1Norm (hamVec x) ≤ 2 * b1Norm (hamVec lam) + 0 * b1Norm (hamVec lam) :=
    b1_hamVec_comb x lam lam 2 0 (by norm_num) le_rfl (fun P => by simpa using hx P)
  have h2 := b1Norm_hv2 x
  rw [hv2_local]
  have h0 : 0 ≤ b1Norm (hv2 x) := b1Norm_nonneg' _
  have ht : 0 < t := by rw [htdef]; positivity
  have hb : b1Norm (hv2 x) ≤ 4 * g := by linarith
  calc 8 / 3 * (8 / 7 * (2 * b1Norm (hv2 x))) * k * t ≤ 8 / 3 * (8 / 7 * (2 * (4 * g))) * k * t := by gcongr
    _ = 512 / 21 * (k * g * t) := by ring
    _ ≤ 3 / 4 := by rw [hkt]; norm_num
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
/-- the accuracy of a round's estimate of `F`, from the 5.5 round guarantee -/
lemma round_acc (hn : 1 ≤ n) (d0 : Idx n k) (t η θ e : ℝ) (ht : 0 < t) (hη : 0 ≤ η) (lam x : HIdx n k → ℂ)
    (V U : MState) (hE : EAcc hn d0 (expVec t (toIdx (hv2 lam))) θ V) (B : ℝ) (hbud : B + θ ≤ t * η)
    (hdec : ∀ a : Idx n k, ∃ jr < Kc k n, validD k (Dseq k n jr) ∧ pairOf n k (Dseq k n jr) = a.1 ∧
      ‖decode n k U a.1 * t - (expVec t (toIdx (hv2 x)) a - Ehat k V jr)‖ ≤ B) :
    ‖rtF t lam x - fun P => decode n k U (P.1, 0)‖ ≤ η := by
  rw [pi_norm_le_iff_of_nonneg hη]
  intro P
  have hPc : (pairSupport ((P.1, 0) : Pauli n × Pauli n)).card ≤ k := by
    have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
    unfold pairSupport; rw [this, Finset.union_empty]; exact P.2.2
  set a : Idx n k := ⟨(P.1, 0), P.2.1, hPc⟩
  obtain ⟨jr, hjr, hv, hQ, hd⟩ := hdec a
  have hp1 : (pairOf n k (Dseq k n jr)).1 ≠ 0 := by rw [hQ]; exact a.2.1
  have hrec : recIdx hn d0 jr = a := Subtype.ext (by rw [recIdx_val hn d0 jr ⟨hv, hp1⟩, hQ])
  have he := hE jr hjr hv hp1
  rw [hrec] at he
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Pi.sub_apply, rtF_eq_Fvec t lam x P a rfl]
  have e : Fvec t (toIdx (hv2 lam)) (toIdx (hv2 x)) a - decode n k U (P.1, 0) =
      (-(decode n k U a.1 * t - (expVec t (toIdx (hv2 x)) a - Ehat k V jr)) +
        (Ehat k V jr - expVec t (toIdx (hv2 lam)) a)) / (t : ℂ) := by
    unfold Fvec; field_simp; ring
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 16000000 in
theorem rounds_prob (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : HIdx n k → ℂ) (hB1 : b1Norm (hamVec lam) ≤ g)
    (hinf : ∀ P, ‖lam P‖ ≤ 1) (t η : ℝ) (htdef : t = 1 / (400 * k) / g) (hηdef : η = ε * (1 / 20))
    (h : 0 < (prmOf k n (T13 ε) t η δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k (prmOf k n (T13 ε) t η δ) h v0 ≤ Cr)
    (D0 : List ℝ) (evo : ℝ → Super (Qubits n) (Qubits n)) :
    ∀ r j, j + r = T13 ε → 1 ≤ r → ∀ (Fh : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ)),
      (∀ i < j, ‖rtF t lam (alg5Iter Fh i) - Fh i (alg5Iter Fh i)‖ ≤ ε / 20) →
      ∀ V, DInv hn d0 (prmOf k n (T13 ε) t η δ) (t * η / 8) (expVec t (toIdx (hv2 lam))) D0 j
        (alg5Iter Fh j) V →
      ENNReal.ofReal (1 - r * (Kc k n * (4 * Real.exp (-((3 * (t * η) / 8) ^ 2 *
          (prmOf k n (T13 ε) t η δ).m / 48))))) ≤
        wexp (prog13 k) n evo (r * Br13 k n Cr) V (ffin13 n k lam ε) := by
  set T := T13 ε with hTdef
  set Prm := prmOf k n T t η δ with hPrm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < t := by rw [htdef]; positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have htη : 0 < t * η := by positivity
  have hkt : (k : ℝ) * g * t = 1 / 400 := by rw [htdef]; field_simp
  have htη1 : t * η ≤ 1 := by
    have : t ≤ 1 / 400 / g := by rw [htdef]; gcongr; nlinarith
    have : t * g ≤ 1 / 400 := by nlinarith
    have : η ≤ g := by rw [hηdef]; linarith
    nlinarith
  have hm := m_pos k n T hn t η δ htη hδ hδ1
  have hd : 0 < Prm.delta := hδ
  have ht' : 0 < Prm.t := ht
  set θ : ℝ := t * η / 8
  set e : ℝ := 3 * (t * η) / 8
  set q : ℝ := Kc k n * (4 * Real.exp (-(e ^ 2 * Prm.m / 48))) with hq
  have hq0 : 0 ≤ q := by positivity
  have hbud : 2 * e + 4 * (3 / 4 : ℝ) ^ (Prm.Gam h + 1) + θ ≤ Prm.t * η := budget k n T t η δ htη
  set f := ffin13 n k lam ε with hf
  have hfz : ∀ s, s.output = none → f s = 0 := ffin13_zero lam ε
  have hlin := hlin13 hk g hg t htdef lam hB1
  have hF0 := hF013 t lam
  have hinv := alg5_inv_pre (rtF t lam) lam g (1 / 25) ε hε (by norm_num) (by norm_num) hB1 hinf hF0 hlin
  have hT : Prm.T = (T : ℤ) := rfl
  intro r
  induction r with
  | zero => intro j _ h1; omega
  | succ r ih =>
    intro j hjr _ Fh hacc V hD
    set x := alg5Iter Fh j with hx
    set x5 : Idx n k → ℂ := toIdx (hv2 x) with hx5
    have fval : ∀ jr < Kc k n, validD k (Dseq k n jr) →
        V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 1) = (ext x5 (pairOf n k (Dseq k n jr))).re ∧
        V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 2) = (ext x5 (pairOf n k (Dseq k n jr))).im := by
      intro jr hjr hv; rw [hx5, hv2_local]; exact hD.val jr hjr hv
    set m := updCost (Kc k n) + 3 + r * Br13 k n Cr with hmdef
    obtain ⟨G, U, C, hw, -, hUf, hacc5⟩ := round_step13 (paux2_round k) (evo := evo) hn hk d0 x5 Prm h hd hm ht'
      V hD.pc hD.out hD.C fval Cr Cr hN le_rfl (simG (n := n) (evo := evo) (prog13 k) (aJ k) (aU13 k) m f)
    have hsim := sim_wexp (n := n) (evo := evo) (prog13 k) (aJ k) 12 (aU13 k) (prog13_get_mod k).2.2 f hfz m Cr V
      hD.out
    have hsplit : (r + 1) * Br13 k n Cr = Cr + m := by rw [hmdef]; unfold Br13; ring
    have hjT : j < T := by omega
    -- the history is accurate so far: smallness
    have hxb := (hinv Fh j hjT.le hacc).2
    have hsm := small13 hk g hg t htdef lam x hB1 hxb
    obtain ⟨Bad, hbad, hgood⟩ := hacc5 e (by positivity) (by show 3 * (t * η) / 8 ≤ 12; linarith) hsm
    -- pointwise bound
    have hpt : ∀ b, ENNReal.ofReal (((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q)) ≤
        (1 / 2) ^ G * simG (n := n) (evo := evo) (prog13 k) (aJ k) (aU13 k) m f (U b) := by
      intro b
      obtain ⟨u1, u2, u3, u4, u5, -, u7, u8, u9⟩ := hUf b
      have hRF : RFacts (n := n) (k := k) Prm V (U b) := ⟨u1, u2, u3, u4, u5, u7, u8, u9⟩
      by_cases hB : Bad b
      · simp [hB]
      rw [if_neg hB, ENNReal.ofReal_mul (by positivity), ← ennreal_half_pow]
      gcongr
      have hS : simG (n := n) (evo := evo) (prog13 k) (aJ k) (aU13 k) m f (U b) =
          wexp (prog13 k) n evo m (resume (aU13 k) (U b)) f := by
        unfold simG; rw [if_pos ⟨by rw [u2]; rfl, u3⟩]
      rw [hS]
      set Fb : HIdx n k → ℂ := fun P => decode n k (U b) (P.1, 0) with hFb
      set Fh' := Function.update Fh j (fun _ => Fb) with hFh'
      have hcon : ∀ i ≤ j, alg5Iter Fh' i = alg5Iter Fh i := by
        intro i hi
        refine alg5Iter_congr Fh' Fh i (fun i' hi' => ?_)
        rw [hFh', Function.update_of_ne (by omega)]
      have hnext : alg5Iter Fh' (j + 1) = roundVec ((1 / 2 ^ j : ℝ) / 4) (x - Fb) := by
        simp only [alg5Iter]; rw [hcon j le_rfl, hFh', Function.update_self]
      have hacc' : ∀ i < j + 1, ‖rtF t lam (alg5Iter Fh' i) - Fh' i (alg5Iter Fh' i)‖ ≤ ε / 20 := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · rw [hcon i hi.le, hFh', Function.update_of_ne (by omega)]; exact hacc i hi
        · subst hi
          rw [hcon i le_rfl, hFh', Function.update_self]
          have := round_acc hn d0 t η θ (2 * e + 4 * (3 / 4 : ℝ) ^ (Prm.Gam h + 1)) ht hη.le lam x V (U b)
            hD.E _ hbud (hgood b hB)
          rw [hηdef] at this; convert this using 1; ring
      obtain ⟨mb, ub, db, hmb, hcase⟩ := post_round hn hk d0 Prm θ _ D0 T hT j hjT x V hD (U b) hRF Fb rfl
        _ hnext
      obtain ⟨M', hM'⟩ : ∃ M', m = M' + mb := ⟨m - mb, by omega⟩
      rw [hM', db.wexp]
      rcases hcase with ⟨hlt, hD'⟩ | ⟨heq, hpc, hout, -, hdec⟩
      · -- the next round
        have hr1 : 1 ≤ r := by omega
        have := ih (j + 1) (by omega) hr1 Fh' hacc' ub hD'
        refine this.trans (wexp_mono (prog13 k) f hfz ub (by omega))
      · -- the last round
        have hr0 : r = 0 := by omega
        subst hr0
        obtain ⟨M'', rfl⟩ : ∃ M'', M' = M'' + 1 := ⟨M' - 1, by omega⟩
        have hb := branches_halt (P := prog13 k) (n := n) (evo := evo) (s := ub) (a := 12)
          (by rw [hpc]; exact (pl_UPDj k).2.2) hout
        rw [wexp_det hb, wexp_halted (by unfold Halted haltSt; rfl)]
        have hconv := alg5_conv_lin (rtF t lam) lam g (1 / 25) ε hε (by norm_num) (by norm_num) hB1 hinf hF0
          hlin Fh' (fun i hi => hacc' i (by rw [heq]; exact hi))
        have hfin : ∀ Q : HIdx n k, ‖decode n k (haltSt ub 12) (Q.1, 0) - lam Q‖ ≤ ε := by
          intro Q
          rw [hdec Q, show j + 1 = ⌈Real.logb 2 (1 / ε)⌉₊ from heq]
          exact (norm_le_pi_norm (alg5Iter Fh' _ - lam) Q).trans hconv
        rw [hf, ffin13, if_pos ⟨by unfold Halted haltSt; rfl, hfin⟩]
        simp
    -- summing up
    have hmain : ENNReal.ofReal (1 - ((r + 1 : ℕ) : ℝ) * q) ≤ ∑ b : Fin G → Fin 2,
        ENNReal.ofReal (((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q)) := by
      by_cases hc : 1 - ((r + 1 : ℕ) : ℝ) * q ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hc]; exact bot_le
      push Not at hc
      have hc' : 0 ≤ 1 - (r : ℝ) * q := by push_cast at hc; nlinarith
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by split_ifs <;> positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e1 : ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q) =
          (1 - r * q) * (1 - ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then (1 : ℝ) else 0)) := by
        have hs := sum_half G
        have e2 : ∀ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q) =
            (1 - r * q) * ((1 : ℝ) / 2) ^ G - (1 - r * q) * (((1 : ℝ) / 2) ^ G * (if Bad b then (1 : ℝ) else 0)) := by
          intro b; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun b _ => e2 b), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
        ring
      rw [e1]
      have : (1 - r * q) * (1 - q) ≤ (1 - r * q) * (1 - ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G *
          (if Bad b then (1 : ℝ) else 0)) := mul_le_mul_of_nonneg_left (sub_le_sub_left (by convert hbad) 1) hc'
      push_cast
      have h3 : 0 ≤ (r : ℝ) * q * q := by positivity
      nlinarith
    rw [hsplit]
    refine le_trans ?_ hsim
    show _ ≤ wexp (paux2 k) n evo Cr V _
    rw [hw]
    exact hmain.trans (Finset.sum_le_sum (fun b _ => hpt b))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
open Classical in
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : HIdx n k → ℂ) (hB1 : b1Norm (hamVec lam) ≤ g)
    (hinf : ∀ P, ‖lam P‖ ≤ 1) (t η : ℝ) (htdef : t = 1 / (400 * k) / g) (hηdef : η = ε * (1 / 20))
    (h : 0 < (prmOf k n (T13 ε) t η δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k (prmOf k n (T13 ε) t η δ) h v0 ≤ Cr)
    (D0 : List ℝ) (evo : ℝ → Super (Qubits n) (Qubits n)),
    ∀ r j, j + r = T13 ε → 1 ≤ r → ∀ (Fh : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ)),
      (∀ i < j, ‖rtF t lam (alg5Iter Fh i) - Fh i (alg5Iter Fh i)‖ ≤ ε / 20) →
      ∀ V, DInv hn d0 (prmOf k n (T13 ε) t η δ) (t * η / 8) (expVec t (toIdx (hv2 lam))) D0 j
        (alg5Iter Fh j) V →
      ENNReal.ofReal (1 - r * (Kc k n * (4 * Real.exp (-((3 * (t * η) / 8) ^ 2 *
          (prmOf k n (T13 ε) t η δ).m / 48))))) ≤
        wexp (prog13 k) n evo (r * Br13 k n Cr) V (ffin13 n k lam ε) :=
  @LindbladStructLearn.Mach.B.rounds_prob
end LindbladStructLearn.Mach.B
