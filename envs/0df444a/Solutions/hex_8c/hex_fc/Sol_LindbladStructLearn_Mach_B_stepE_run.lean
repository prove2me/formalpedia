-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.stepE_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:01.589591+00:00
-- url     : https://prove2.me/submissions/b3580d20-b78d-4f22-860c-56fb16ba907a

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
lemma DetRun.refl (s : MState) : DetRun P 0 s s := ⟨fun i hi => absurd hi (by omega), rfl⟩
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
/-- loop rule with an indexed invariant -/
lemma loop_rule {x y : ℕ} {b : Stmt} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec.loopStep hc hb he, ?_⟩
    nlinarith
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
lemma Same.refl (s : MState) : Same s s := ⟨rfl, rfl, rfl, rfl⟩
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
lemma mod_loop (t : MState) (e : ℕ) (h31 : t.core.ptrs 31 = e) (h43 : t.core.ptrs 43 = 3)
    (h47 : t.core.ptrs 47 = 4) :
    ∃ t' m, Exec (.loop 31 43 (psub 31 31 47)) t t' m ∧ m ≤ e + 1 ∧ Same t t' ∧ t'.intMem = t.intMem ∧
      (∀ q, q ≠ 31 → t'.core.ptrs q = t.core.ptrs q) ∧ t'.core.ptrs 31 = (e % 4 : ℕ) := by
  let Inv : ℕ → MState → Prop := fun j u => Same t u ∧ u.intMem = t.intMem ∧
    (∀ q, q ≠ 31 → u.core.ptrs q = t.core.ptrs q) ∧ u.core.ptrs 31 = (e : ℤ) - 4 * j
  have hstep : ∀ j < e / 4, ∀ u, Inv j u → ¬ u.core.ptrs 31 ≤ u.core.ptrs 43 ∧
      ∃ s1 m, Exec (psub 31 31 47) (tick u) s1 m ∧ m ≤ 1 ∧ Inv (j + 1) (tick s1) := by
    intro j hj u ⟨isame, imem, iptr, i31⟩
    refine ⟨by rw [i31, iptr 43 (by norm_num), h43]; omega, _, _, Exec.ins _ _ trivial, le_rfl, ?_⟩
    refine ⟨isame.trans ⟨rfl, rfl, rfl, rfl⟩, imem, ?_, ?_⟩
    · intro q hq; simp [ains, Function.update_of_ne hq, iptr q hq]
    · simp [ains, i31, iptr 47 (by norm_num), h47]; push_cast; ring
  have hend : ∀ u, Inv (e / 4) u → u.core.ptrs 31 ≤ u.core.ptrs 43 := by
    rintro u ⟨-, -, iptr, i31⟩
    rw [i31, iptr 43 (by norm_num), h43]; omega
  obtain ⟨sT, m, ⟨isame, imem, iptr, i31⟩, hex, hm⟩ := loop_rule Inv (e / 4) 1 hstep hend t
    ⟨Same.refl t, rfl, fun q _ => rfl, by simp [h31]⟩
  refine ⟨tick sT, m, hex, by omega, isame.tick, imem, iptr, ?_⟩
  simp only [tick_core, i31]; omega
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.trans {s t u : MState} {S : Finset ℕ} (h1 : RegFix s t S) (h2 : RegFix t u S) : RegFix s u S :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun q hq => (h2.2.2.2 q hq).trans (h1.2.2.2 q hq)⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.refl (s : MState) (S : Finset ℕ) : RegFix s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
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
lemma Runs.ite_t {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : s.core.ptrs x ≤ s.core.ptrs y) (ha : Runs a (tick s) Q c) : Runs (.ite x y a b) s Q (c + 1) := by
  obtain ⟨s1, m, he, hm, hq⟩ := ha
  exact ⟨s1, m + 1, Exec2.iteT hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_f {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) (hb : Runs b (tick s) (fun s' => Q (tick s')) c) :
    Runs (.ite x y a b) s Q (c + 2) := by
  obtain ⟨s1, m, he, hm, hq⟩ := hb
  exact ⟨tick s1, m + 2, Exec2.iteF hc he, by omega, hq⟩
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
lemma FrP.refl (s : MState) (S : Set ℕ) : FrP s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma mod_loop (r L : ℕ) (hL : 0 < L) (x : MState) (h167 : x.core.ptrs 167 = L) (h192 : x.core.ptrs 192 = r)
    (h193 : x.core.ptrs 193 = r + 1) :
    Runs (.loop 193 167 modBody) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
      y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 192 → q ≠ 193 → y.core.ptrs q = x.core.ptrs q) ∧ y.core.ptrs 192 = (r % L : ℕ))
      ((r / L) * 4 + 1) := by
  let Inv : ℕ → MState → Prop := fun i y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
      y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 192 → q ≠ 193 → y.core.ptrs q = x.core.ptrs q) ∧ y.core.ptrs 192 = (r : ℤ) - i * L ∧
      y.core.ptrs 193 = (r : ℤ) - i * L + 1
  refine (Runs.loop (x := 193) (y := 167) Inv (r / L) 2 (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, by simp [h192], by simp [h193]⟩).mono
    (fun w ⟨sT, hT, e⟩ => ?_) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, -, yp, -, y193⟩ := hy
    rw [y193, yp 167 (by decide) (by decide), h167]
    have : (i + 1) * L ≤ r := by
      have := Nat.lt_div_iff_mul_lt (Nat.succ_le_of_lt hL) |>.mp hi
      calc (i + 1) * L ≤ (r / L) * L := Nat.mul_le_mul_right L hi
        _ ≤ r := Nat.div_mul_le_self r L
    push Not; push_cast at this ⊢; nlinarith
  · obtain ⟨yi, ym, yr, yo, yd, yp, y192, y193⟩ := hy
    refine Runs.of_fin (by simp [modBody, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [modBody, sq, Stmt2.steps])
    simp only [modBody, sq, Stmt2.fin, psb, ains_psub, tick_eq]
    refine ⟨yi, ym, yr, yo, yd, fun q a1 a2 => ?_, ?_, ?_⟩
    · simp [Function.update_apply, a1, a2, yp q a1 a2]
    · simp [Function.update_apply, y192, yp 167 (by decide) (by decide), h167]; ring
    · simp [Function.update_apply, y193, yp 167 (by decide) (by decide), h167]; ring
  · obtain ⟨-, -, -, -, -, yp, -, y193⟩ := hy
    rw [y193, yp 167 (by decide) (by decide), h167]
    have h2 := Nat.mod_lt r hL
    have e2 : ((r % L : ℕ) : ℤ) + ((r / L : ℕ) : ℤ) * L = r := by exact_mod_cast Nat.mod_add_div' r L
    have h2' : ((r % L : ℕ) : ℤ) < L := by exact_mod_cast h2
    linarith

  · subst e
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, -⟩ := hT
    refine ⟨t1, t2, t3, t4, t5, t6, ?_⟩
    show sT.core.ptrs 192 = _
    rw [t7]
    have e2 : ((r % L : ℕ) : ℤ) + ((r / L : ℕ) : ℤ) * L = r := by exact_mod_cast Nat.mod_add_div' r L
    linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma div_loop (r L : ℕ) (hL : 0 < L) (x : MState) (h167 : x.core.ptrs 167 = L) (h196 : x.core.ptrs 196 = r) (h195 : x.core.ptrs 195 = 0)
    (h197 : x.core.ptrs 197 = r + 1) :
    Runs (.loop 197 167 divBody) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
      y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 195 → q ≠ 196 → q ≠ 197 → y.core.ptrs q = x.core.ptrs q) ∧ y.core.ptrs 196 = (r % L : ℕ) ∧
      y.core.ptrs 195 = (r / L : ℕ)) ((r / L) * 5 + 1) := by
  let Inv : ℕ → MState → Prop := fun i y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
      y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 195 → q ≠ 196 → q ≠ 197 → y.core.ptrs q = x.core.ptrs q) ∧ y.core.ptrs 196 = (r : ℤ) - i * L ∧
      y.core.ptrs 197 = (r : ℤ) - i * L + 1 ∧ y.core.ptrs 195 = i
  refine (Runs.loop (x := 197) (y := 167) Inv (r / L) 3 (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, by simp [h196], by simp [h197], by simp [h195]⟩).mono
    (fun w ⟨sT, hT, e⟩ => ?_) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, -, yp, -, y197, -⟩ := hy
    rw [y197, yp 167 (by decide) (by decide) (by decide), h167]
    have : (i + 1) * L ≤ r := by
      have := Nat.lt_div_iff_mul_lt (Nat.succ_le_of_lt hL) |>.mp hi
      calc (i + 1) * L ≤ (r / L) * L := Nat.mul_le_mul_right L hi
        _ ≤ r := Nat.div_mul_le_self r L
    push Not; push_cast at this ⊢; nlinarith
  · obtain ⟨yi, ym, yr, yo, yd, yp, y196, y197, y195⟩ := hy
    refine Runs.of_fin (by simp [divBody, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [divBody, sq, Stmt2.steps])
    simp only [divBody, sq, Stmt2.fin, psb, pin, ains_psub, ains_pinc, tick_eq]
    refine ⟨yi, ym, yr, yo, yd, fun q a0 a1 a2 => ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, a0, a1, a2, yp q a0 a1 a2]
    · simp [Function.update_apply, y196, yp 167 (by decide) (by decide) (by decide), h167]; ring
    · simp [Function.update_apply, y197, yp 167 (by decide) (by decide) (by decide), h167]; ring
    · simp [Function.update_apply, y195]
  · obtain ⟨-, -, -, -, -, yp, -, y197, -⟩ := hy
    rw [y197, yp 167 (by decide) (by decide) (by decide), h167]
    have h2 := Nat.mod_lt r hL
    have e2 : ((r % L : ℕ) : ℤ) + ((r / L : ℕ) : ℤ) * L = r := by exact_mod_cast Nat.mod_add_div' r L
    have h2' : ((r % L : ℕ) : ℤ) < L := by exact_mod_cast h2
    linarith

  · subst e
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, -, t9⟩ := hT
    refine ⟨t1, t2, t3, t4, t5, t6, ?_, t9⟩
    show sT.core.ptrs 196 = _
    rw [t7]
    have e2 : ((r % L : ℕ) : ℤ) + ((r / L : ℕ) : ℤ) * L = r := by exact_mod_cast Nat.mod_add_div' r L
    linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma stepE_eq : stepE = (.seq (ild 186 185) (.seq (pad 174 166 186) (.seq (ild 187 174) (.seq (pin 174) (.seq (ild 188 174) (.seq (pad 174 174 43) (.seq (pin 174) (.seq (ild 189 174) (.seq (pin 174) (.seq (pcp 190 174) (.seq (pad 191 190 79) (.seq (pin 191) (.seq (pcp 192 187) (.seq (pcp 193 187) (.seq (pin 193) (.seq (.loop 193 167 modBody) (.seq (pad 174 133 192) (.seq (ild 194 174) (.seq (ps 195 0) (.seq (pcp 196 188) (.seq (pcp 197 188) (.seq (pin 197) (.seq (.loop 197 167 divBody) (.seq (.ite 196 192 (pcp 198 195) (sq [pcp 198 195, pin 198])) (.seq (p2r 85 198) (.seq (p2r 99 188) (.seq (rdi 85 85 99) (.seq (pad 174 52 194) (.seq (ild 199 174) (.seq (pad 174 70 194) (.seq (ild 200 174) (.seq (selE) (.seq (.ite 203 10 (sq [rcn 83 0, rcn 84 0]) termE) (.seq (pad 166 166 186) (.seq (pad 166 166 79) (.seq (pad 166 166 78) (.seq (pad 166 166 224) (.seq (pin 185) (.seq (pin 185) (pin 225)))))))))))))))))))))))))))))))))))))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma selE_fin (w : MState) (h201 : w.core.ptrs 201 = 7) (h43 : w.core.ptrs 43 = 3) (h205 : w.core.ptrs 205 = -1) :
    let t := selE.fin w
    t.intMem = w.intMem ∧ t.core.mem = w.core.mem ∧ t.core.regs = w.core.regs ∧ t.output = w.output ∧
    t.durations = w.durations ∧
    (∀ p, p ≠ 174 → p ≠ 202 → p ≠ 203 → p ≠ 204 → t.core.ptrs p = w.core.ptrs p) ∧
    t.core.ptrs 202 = (selVal w).1 ∧ t.core.ptrs 203 = (selVal w).2 ∧ selE.steps w ≤ 13 := by
  intro t
  have hs : selE.steps w ≤ 13 := (Stmt2.steps_le_msteps _ _).trans (by decide)
  by_cases hm : 7 ≤ w.core.ptrs 189
  · have c : w.core.ptrs 201 ≤ w.core.ptrs 189 := by rw [h201]; exact hm
    by_cases hN : w.core.ptrs 199 ≤ w.intMem (w.core.ptrs 191 + w.core.ptrs 200)
    · have e : t = ains (.core (.pset 203 0)) (tick (ains (.integerLoad 202 174) (ains (.pointerAdd 174 191 200)
          (tick w)))) := by
        simp only [t, selE, Stmt2.fin, if_pos c, sq]
        rw [if_pos (by simpa [Stmt2.fin, Function.update_apply] using hN)]; rfl
      rw [e]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun p a1 a2 a3 a4 => ?_, ?_, ?_, hs⟩
      · simp [Function.update_apply, a1, a2, a3]
      · simp [Function.update_apply, selVal, hm]
      · simp [Function.update_apply, selVal, hm, hN]
    · have e : t = tick (ains (.core (.pset 203 1)) (tick (ains (.integerLoad 202 174)
          (ains (.pointerAdd 174 191 200) (tick w))))) := by
        simp only [t, selE, Stmt2.fin, if_pos c, sq]
        rw [if_neg (by simpa [Stmt2.fin, Function.update_apply] using hN)]; rfl
      rw [e]
      refine ⟨by simp, by simp, by simp, by simp, by simp, fun p a1 a2 a3 a4 => ?_, ?_, ?_, hs⟩
      · simp [Function.update_apply, a1, a2, a3]
      · simp [Function.update_apply, selVal, hm]
      · simp [Function.update_apply, selVal, hm, hN]
  · have c : ¬ w.core.ptrs 201 ≤ w.core.ptrs 189 := by rw [h201]; exact hm
    have hu : (tick (ains (.integerLoad 202 174) (ains (.pointerAdd 174 174 204) (ains (.integerLoad 174 174)
        (ains (.pointerAdd 174 71 194) (ains (.integerLoad 204 174) (ains (.pointerAdd 174 174 43)
        (ains (.pointerAdd 174 190 200) (tick w))))))))).core.ptrs 202 = (selVal w).1 := by
      simp [Function.update_apply, selVal, hm, h43]
    by_cases hN : (selVal w).1 ≤ -1
    · have e : t = tick (ains (.core (.pset 203 0)) (tick (ains (.integerLoad 202 174) (ains (.pointerAdd 174 174 204)
          (ains (.integerLoad 174 174) (ains (.pointerAdd 174 71 194) (ains (.integerLoad 204 174)
          (ains (.pointerAdd 174 174 43) (ains (.pointerAdd 174 190 200) (tick w)))))))))) := by
        simp only [t, selE, Stmt2.fin, if_neg c, sq]
        rw [if_pos (by simpa [Stmt2.fin, Function.update_apply, selVal, hm, h43, h205] using hN)]
        rfl
      rw [e]
      refine ⟨by simp, by simp, by simp, by simp, by simp, fun p a1 a2 a3 a4 => ?_, ?_, ?_, hs⟩
      · simp [Function.update_apply, a1, a2, a3, a4]
      · simpa using hu
      · simp [Function.update_apply]; simp [selVal, hm] at hN ⊢; exact hN
    · have e : t = tick (tick (ains (.core (.pset 203 1)) (tick (ains (.integerLoad 202 174)
          (ains (.pointerAdd 174 174 204)
          (ains (.integerLoad 174 174) (ains (.pointerAdd 174 71 194) (ains (.integerLoad 204 174)
          (ains (.pointerAdd 174 174 43) (ains (.pointerAdd 174 190 200) (tick w))))))))))) := by
        simp only [t, selE, Stmt2.fin, if_neg c, sq]
        rw [if_neg (by simpa [Stmt2.fin, Function.update_apply, selVal, hm, h43, h205] using hN)]
        rfl
      rw [e]
      refine ⟨by simp, by simp, by simp, by simp, by simp, fun p a1 a2 a3 a4 => ?_, ?_, ?_, hs⟩
      · simp [Function.update_apply, a1, a2, a3, a4]
      · simpa using hu
      · simp [Function.update_apply]; simp [selVal, hm] at hN ⊢; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma iteSc_fin (s : MState) :
    let t := (Stmt2.ite 196 192 (pcp 198 195) (sq [pcp 198 195, pin 198])).fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ p, p ≠ 198 → t.core.ptrs p = s.core.ptrs p) ∧
    t.core.ptrs 198 = s.core.ptrs 195 + (if s.core.ptrs 192 < s.core.ptrs 196 then 1 else 0) ∧
    (Stmt2.ite 196 192 (pcp 198 195) (sq [pcp 198 195, pin 198])).steps s ≤ 4 := by
  intro t
  have hs : (Stmt2.ite 196 192 (pcp 198 195) (sq [pcp 198 195, pin 198])).steps s ≤ 4 :=
    (Stmt2.steps_le_msteps _ _).trans (by decide)
  by_cases h : s.core.ptrs 196 ≤ s.core.ptrs 192
  · have e : t = ains (.core (.pcopy 198 195)) (tick s) := by simp only [t, Stmt2.fin, if_pos h]; rfl
    rw [e]
    refine ⟨by simp, by simp, by simp, by simp, by simp, fun p hp => by simp [Function.update_apply, hp], ?_, hs⟩
    simp [Function.update_apply, not_lt.2 h]
  · have e : t = tick (ains (.core (.pinc 198)) (ains (.core (.pcopy 198 195)) (tick s))) := by
      simp only [t, Stmt2.fin, if_neg h]; rfl
    rw [e]
    refine ⟨by simp, by simp, by simp, by simp, by simp, fun p hp => by simp [Function.update_apply, hp], ?_, hs⟩
    simp [Function.update_apply, not_le.1 h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 16000000 in
lemma stepE_run (y : MState) (b rn pwn L : ℕ) (hL : 0 < L) (hpw : 0 < pwn)
    (h185 : y.intMem (y.core.ptrs 185) = b) (hr : y.intMem (y.core.ptrs 166 + b) = rn)
    (hp : y.intMem (y.core.ptrs 166 + b + 1) = pwn) (h167 : y.core.ptrs 167 = L) (h43 : y.core.ptrs 43 = 3)
    (h201 : y.core.ptrs 201 = 7) (h205 : y.core.ptrs 205 = -1) (h10 : y.core.ptrs 10 = 0)
    (TP : MState → MState → Prop) (cT : ℕ)
    (hterm : ∀ W, StepFacts y W b rn pwn L → ¬ W.core.ptrs 203 ≤ 0 → Runs termE (tick W) (TP W) cT) :
    Runs stepE y (fun t => ∃ W, StepFacts y W b rn pwn L ∧
      ((W.core.ptrs 203 ≤ 0 ∧ t = advS.fin (zeroS.fin (tick W))) ∨
       (¬ W.core.ptrs 203 ≤ 0 ∧ ∃ Z, TP W Z ∧ t = advS.fin (tick Z)))) (stepCostE rn pwn L cT) := by
  rw [stepE_eq]
  refine Runs.ins_pred (i := .integerLoad 186 185) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .pointerAdd 174 166 186) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .integerLoad 187 174) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pinc 174)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .integerLoad 188 174) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .pointerAdd 174 174 43) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pinc 174)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .integerLoad 189 174) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pinc 174)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pcopy 190 174)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .pointerAdd 191 190 79) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pinc 191)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pcopy 192 187)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pcopy 193 187)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pinc 193)) trivial ?_ (by unfold stepCostE; omega)
  obtain ⟨x15, hx15⟩ : ∃ x, x = (ains (.core (.pinc 193)) (ains (.core (.pcopy 193 187)) (ains (.core (.pcopy 192 187)) (ains (.core (.pinc 191)) (ains (.pointerAdd 191 190 79) (ains (.core (.pcopy 190 174)) (ains (.core (.pinc 174)) (ains (.integerLoad 189 174) (ains (.core (.pinc 174)) (ains (.pointerAdd 174 174 43) (ains (.integerLoad 188 174) (ains (.core (.pinc 174)) (ains (.integerLoad 187 174) (ains (.pointerAdd 174 166 186) (ains (.integerLoad 186 185) y))))))))))))))) := ⟨_, rfl⟩
  rw [← hx15]
  have x15i : x15.intMem = y.intMem := by rw [hx15]; simp
  have x15m : x15.core.mem = y.core.mem := by rw [hx15]; simp
  have x15r : x15.core.regs = y.core.regs := by rw [hx15]; simp
  have x15o : x15.output = y.output := by rw [hx15]; simp
  have x15d : x15.durations = y.durations := by rw [hx15]; simp
  have x15p : ∀ p, p < 174 ∨ (174 < p ∧ p < 186) ∨ 193 < p → x15.core.ptrs p = y.core.ptrs p := by
    intro p hp; rw [hx15]; simp only [ains_iload, ains_padd, ains_pinc, ains_pcopy, Function.update_apply]
    repeat rw [if_neg (by omega)]
  have x15_186 : x15.core.ptrs 186 = b := by rw [hx15]; simp [Function.update_apply, h185]
  have x15_192 : x15.core.ptrs 192 = rn := by rw [hx15]; simp [Function.update_apply, h185, hr]
  have x15_193 : x15.core.ptrs 193 = rn + 1 := by rw [hx15]; simp [Function.update_apply, h185, hr]
  have x15_188 : x15.core.ptrs 188 = pwn := by rw [hx15]; simp [Function.update_apply, h185, hp]
  have x15_189 : x15.core.ptrs 189 = y.intMem (y.core.ptrs 166 + b + 5) := by
    rw [hx15]; simp [Function.update_apply, h185, h43]; congr 1; ring
  have x15_190 : x15.core.ptrs 190 = y.core.ptrs 166 + b + 6 := by
    rw [hx15]; simp [Function.update_apply, h185, h43]; ring
  have x15_191 : x15.core.ptrs 191 = y.core.ptrs 166 + b + 6 + y.core.ptrs 79 + 1 := by
    rw [hx15]; simp [Function.update_apply, h185, h43]; ring
  have hm := mod_loop rn L hL x15 (by rw [x15p 167 (by omega), h167]) x15_192 x15_193
  refine Runs.seq_pred hm (fun x16 hx16 => ?_) (by unfold stepCostE; omega)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hx16
  have x16p : ∀ p, p ≠ 192 → p ≠ 193 → x16.core.ptrs p = x15.core.ptrs p := m6
  refine Runs.ins_pred (i := .pointerAdd 174 133 192) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .integerLoad 194 174) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pset 195 0)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pcopy 196 188)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pcopy 197 188)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.pinc 197)) trivial ?_ (by unfold stepCostE; omega)
  obtain ⟨x22, hx22⟩ : ∃ x, x = (ains (.core (.pinc 197)) (ains (.core (.pcopy 197 188)) (ains (.core (.pcopy 196 188)) (ains (.core (.pset 195 0)) (ains (.integerLoad 194 174) (ains (.pointerAdd 174 133 192) x16)))))) := ⟨_, rfl⟩
  rw [← hx22]
  have x22p : ∀ p, p ≠ 174 → p ≠ 192 → p ≠ 193 → p ≠ 194 → p ≠ 195 → p ≠ 196 → p ≠ 197 →
      x22.core.ptrs p = x15.core.ptrs p := by
    intro p a1 a2 a3 a4 a5 a6 a7; rw [hx22]; simp [Function.update_apply, a1, a4, a5, a6, a7, x16p p a2 a3]
  have x22_194 : x22.core.ptrs 194 = y.intMem (y.core.ptrs 133 + (rn % L : ℕ)) := by
    rw [hx22]; simp [Function.update_apply, m7, x16p 133 (by decide) (by decide), x15p 133 (by omega), m1, x15i]
  have x22_192 : x22.core.ptrs 192 = (rn % L : ℕ) := by rw [hx22]; simp [Function.update_apply, m7]
  have x22_196 : x22.core.ptrs 196 = pwn := by
    rw [hx22]; simp [Function.update_apply, x16p 188 (by decide) (by decide), x15_188]
  have x22_197 : x22.core.ptrs 197 = pwn + 1 := by
    rw [hx22]; simp [Function.update_apply, x16p 188 (by decide) (by decide), x15_188]
  have hd := div_loop pwn L hL x22 (by rw [x22p 167 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x15p 167 (by omega), h167]) x22_196 (by rw [hx22]; simp [Function.update_apply])
    x22_197
  refine Runs.seq_pred hd (fun x23 hx23 => ?_) (by unfold stepCostE; omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hx23
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := iteSc_fin x23
  refine Runs.seq_pred (Runs.fin (st := Stmt2.ite 196 192 (pcp 198 195) (sq [pcp 198 195, pin 198]))
    (by simp [Stmt2.NoLoop, sq, Plain]) x23) (fun x24 hx24 => ?_) (by unfold stepCostE; omega)
  subst hx24
  obtain ⟨x24, hx24⟩ : ∃ x, x = (Stmt2.ite 196 192 (pcp 198 195) (sq [pcp 198 195, pin 198])).fin x23 := ⟨_, rfl⟩
  rw [← hx24] at i1 i2 i3 i4 i5 i6 i7 ⊢
  -- consolidate facts about x24 relative to y
  have e22 : x22.intMem = y.intMem ∧ x22.core.mem = y.core.mem ∧ x22.core.regs = y.core.regs ∧
      x22.output = y.output ∧ x22.durations = y.durations := by
    rw [hx22]; simp [m1, m2, m3, m4, m5, x15i, x15m, x15r, x15o, x15d]
  have x24i : x24.intMem = y.intMem := by rw [i1, d1, e22.1]
  have x24m : x24.core.mem = y.core.mem := by rw [i2, d2, e22.2.1]
  have x24r : x24.core.regs = y.core.regs := by rw [i3, d3, e22.2.2.1]
  have x24o : x24.output = y.output := by rw [i4, d4, e22.2.2.2.1]
  have x24d : x24.durations = y.durations := by rw [i5, d5, e22.2.2.2.2]
  have x24q : ∀ p, p ≠ 174 → p ≠ 192 → p ≠ 193 → p ≠ 194 → p ≠ 195 → p ≠ 196 → p ≠ 197 → p ≠ 198 →
      x24.core.ptrs p = x15.core.ptrs p := by
    intro p a1 a2 a3 a4 a5 a6 a7 a8; rw [i6 p a8, d6 p a5 a6 a7, x22p p a1 a2 a3 a4 a5 a6 a7]
  have x24p : ∀ p, p < 174 ∨ (174 < p ∧ p < 186) ∨ p = 201 ∨ 205 ≤ p → x24.core.ptrs p = y.core.ptrs p := by
    intro p hp; rw [x24q p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      x15p p (by omega)]
  have x24_194 : x24.core.ptrs 194 = y.intMem (y.core.ptrs 133 + (rn % L : ℕ)) := by
    rw [i6 194 (by decide), d6 194 (by decide) (by decide) (by decide), x22_194]
  have x24_192 : x24.core.ptrs 192 = (rn % L : ℕ) := by
    rw [i6 192 (by decide), d6 192 (by decide) (by decide) (by decide), hx22]; simp [Function.update_apply, m7]
  have x24_188 : x24.core.ptrs 188 = pwn := by
    rw [x24q 188 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x15_188]
  have x24_198 : x24.core.ptrs 198 = ((pwn / L + (if rn % L < pwn % L then 1 else 0) : ℕ) : ℤ) := by
    rw [i7, d8, d7, d6 192 (by decide) (by decide) (by decide), x22_192]
    split_ifs with h1 h2 h2 <;> push_cast at * <;> omega
  refine Runs.ins_pred (i := .pointerReal 85 198) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .pointerReal 99 188) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .core (.div 85 85 99)) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .pointerAdd 174 52 194) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .integerLoad 199 174) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .pointerAdd 174 70 194) trivial ?_ (by unfold stepCostE; omega)
  refine Runs.ins_pred (i := .integerLoad 200 174) trivial ?_ (by unfold stepCostE; omega)
  obtain ⟨x31, hx31⟩ : ∃ x, x = (ains (.integerLoad 200 174) (ains (.pointerAdd 174 70 194) (ains (.integerLoad 199 174) (ains (.pointerAdd 174 52 194) (ains (.core (.div 85 85 99)) (ains (.pointerReal 99 188) (ains (.pointerReal 85 198) x24))))))) := ⟨_, rfl⟩
  rw [← hx31]
  have x31i : x31.intMem = y.intMem := by rw [hx31]; simp [x24i]
  have x31m : x31.core.mem = y.core.mem := by rw [hx31]; simp [x24m]
  have x31o : x31.output = y.output := by rw [hx31]; simp [x24o]
  have x31d : x31.durations = y.durations := by rw [hx31]; simp [x24d]
  have x31r : ∀ q, q ≠ 85 → q ≠ 99 → x31.core.regs q = y.core.regs q := by
    intro q a1 a2; rw [hx31]; simp [Function.update_apply, a1, a2, x24r]
  have x31_85 : x31.core.regs 85 = ((pwn / L + (if rn % L < pwn % L then 1 else 0) : ℕ) : ℝ) / (pwn : ℝ) := by
    rw [hx31]; simp [Function.update_apply, x24_198, x24_188]; rw [← Int.natCast_div, Int.cast_natCast]
  have x31q : ∀ p, p ≠ 174 → p ≠ 199 → p ≠ 200 → x31.core.ptrs p = x24.core.ptrs p := by
    intro p a1 a2 a3; rw [hx31]; simp [Function.update_apply, a1, a2, a3]
  have x31_199 : x31.core.ptrs 199 = y.intMem (y.core.ptrs 52 + y.intMem (y.core.ptrs 133 + (rn % L : ℕ))) := by
    rw [hx31]; simp [Function.update_apply, x24i, x24_194, x24p 52 (by omega)]
  have x31_200 : x31.core.ptrs 200 = y.intMem (y.core.ptrs 70 + y.intMem (y.core.ptrs 133 + (rn % L : ℕ))) := by
    rw [hx31]; simp [Function.update_apply, x24i, x24_194, x24p 70 (by omega)]
  have x31_201 : x31.core.ptrs 201 = 7 := by
    rw [x31q 201 (by decide) (by decide) (by decide), x24q 201 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), x15p 201 (by omega), h201]
  have x31_43 : x31.core.ptrs 43 = 3 := by
    rw [x31q 43 (by decide) (by decide) (by decide), x24p 43 (by omega), h43]
  have x31_205 : x31.core.ptrs 205 = -1 := by
    rw [x31q 205 (by decide) (by decide) (by decide), x24p 205 (by omega), h205]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := selE_fin x31 x31_201 x31_43 x31_205
  refine Runs.seq_pred (Runs.fin (st := selE) (by simp [selE, Stmt2.NoLoop, sq, Plain]) x31) (fun W hW => ?_)
    (by unfold stepCostE; omega)
  subst hW
  obtain ⟨W, hWe⟩ : ∃ x, x = selE.fin x31 := ⟨_, rfl⟩
  rw [← hWe] at s1 s2 s3 s4 s5 s6 s7 s8 ⊢
  have Wx : ∀ p, p ≠ 174 → p ≠ 199 → p ≠ 200 → p ≠ 202 → p ≠ 203 → p ≠ 204 → W.core.ptrs p = x24.core.ptrs p := by
    intro p a1 a2 a3 a4 a5 a6; rw [s6 p a1 a4 a5 a6, x31q p a1 a2 a3]
  have Wy : ∀ p, p ≠ 174 → p ≠ 192 → p ≠ 193 → p ≠ 194 → p ≠ 195 → p ≠ 196 → p ≠ 197 → p ≠ 198 → p ≠ 199 →
      p ≠ 200 → p ≠ 202 → p ≠ 203 → p ≠ 204 → W.core.ptrs p = x15.core.ptrs p := by
    intro p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    rw [Wx p a1 a9 a10 a11 a12 a13, x24q p a1 a2 a3 a4 a5 a6 a7 a8]
  have hsel : selVal W = selVal x31 := by
    have e1 : ∀ p, p ≠ 174 → p ≠ 202 → p ≠ 203 → p ≠ 204 → W.core.ptrs p = x31.core.ptrs p := s6
    unfold selVal
    rw [s1, e1 189 (by decide) (by decide) (by decide) (by decide), e1 191 (by decide) (by decide) (by decide) (by decide),
      e1 200 (by decide) (by decide) (by decide) (by decide), e1 199 (by decide) (by decide) (by decide) (by decide),
      e1 190 (by decide) (by decide) (by decide) (by decide), e1 71 (by decide) (by decide) (by decide) (by decide),
      e1 194 (by decide) (by decide) (by decide) (by decide)]
  have hSF : StepFacts y W b rn pwn L := {
    intMem := by rw [s1, x31i]
    mem := by rw [s2, x31m]
    output := by rw [s4, x31o]
    durations := by rw [s5, x31d]
    regs := fun q a1 a2 => by rw [s3, x31r q a1 a2]
    r85 := by rw [s3, x31_85]
    ptrs := fun p hp => by
      rw [s6 p (by omega) (by omega) (by omega) (by omega), x31q p (by omega) (by omega) (by omega), x24p p hp]
    p186 := by rw [Wy 186 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x15_186]
    p189 := by rw [Wy 189 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x15_189]
    p190 := by rw [Wy 190 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x15_190]
    p191 := by rw [Wy 191 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x15_191]
    p192 := by rw [Wx 192 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x24_192]
    p194 := by rw [Wx 194 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x24_194]
    p199 := by rw [s6 199 (by decide) (by decide) (by decide) (by decide), x31_199]
    p200 := by rw [s6 200 (by decide) (by decide) (by decide) (by decide), x31_200]
    p202 := by rw [s7, hsel]
    p203 := by rw [s8, hsel] }
  have W10 : W.core.ptrs 10 = 0 := by rw [hSF.ptrs 10 (by omega), h10]
  have hadv : ∀ z, advS.steps z ≤ 7 := fun z => (Stmt2.steps_le_msteps _ _).trans (by decide)
  have hzs : ∀ z, zeroS.steps z ≤ 2 := fun z => (Stmt2.steps_le_msteps _ _).trans (by decide)
  have advNL : advS.NoLoop := by simp [advS, Stmt2.NoLoop, sq, Plain]
  have zNL : zeroS.NoLoop := by simp [zeroS, Stmt2.NoLoop, sq, Plain]
  change Runs (.seq (.ite 203 10 zeroS termE) advS) W _ _
  by_cases hc : W.core.ptrs 203 ≤ 0
  · refine Runs.seq_pred (Runs.ite_t (by rw [W10]; exact hc) (Runs.fin zNL (tick W))) (fun Z hZ => ?_)
      (by have := hzs (tick W); clear * - this i8 s9; unfold stepCostE; omega)
    exact Runs.of_fin advNL ⟨W, hSF, Or.inl ⟨hc, by rw [hZ]⟩⟩ (by have h1 := hadv Z; have h2 := hzs (tick W); clear * - h1 h2 i8 s9; unfold stepCostE; omega)
  · refine Runs.seq_pred (Runs.ite_f (c := cT) (Q := fun Z => ∃ Z', TP W Z' ∧ Z = tick Z') (by rw [W10]; exact hc) ((hterm W hSF hc).mono
      (Q' := fun s' => (fun Z => ∃ Z', TP W Z' ∧ Z = tick Z') (tick s')) (fun s' h => ⟨s', h, rfl⟩) le_rfl))
      (fun Z hZ => ?_) (by clear * - i8 s9; unfold stepCostE; omega)
    obtain ⟨Z', hZ', rfl⟩ := hZ
    exact Runs.of_fin advNL ⟨W, hSF, Or.inr ⟨hc, Z', hZ', rfl⟩⟩ (by have := hadv (tick Z'); clear * - this i8 s9; unfold stepCostE; omega)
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
theorem _root_.solution :
    ∀ (y : MState) (b rn pwn L : ℕ) (hL : 0 < L) (hpw : 0 < pwn)
    (h185 : y.intMem (y.core.ptrs 185) = b) (hr : y.intMem (y.core.ptrs 166 + b) = rn)
    (hp : y.intMem (y.core.ptrs 166 + b + 1) = pwn) (h167 : y.core.ptrs 167 = L) (h43 : y.core.ptrs 43 = 3)
    (h201 : y.core.ptrs 201 = 7) (h205 : y.core.ptrs 205 = -1) (h10 : y.core.ptrs 10 = 0)
    (TP : MState → MState → Prop) (cT : ℕ)
    (hterm : ∀ W, StepFacts y W b rn pwn L → ¬ W.core.ptrs 203 ≤ 0 → Runs termE (tick W) (TP W) cT),
    Runs stepE y (fun t => ∃ W, StepFacts y W b rn pwn L ∧
      ((W.core.ptrs 203 ≤ 0 ∧ t = advS.fin (zeroS.fin (tick W))) ∨
       (¬ W.core.ptrs 203 ≤ 0 ∧ ∃ Z, TP W Z ∧ t = advS.fin (tick Z)))) (stepCostE rn pwn L cT) :=
  @LindbladStructLearn.Mach.B.stepE_run
end LindbladStructLearn.Mach.B
