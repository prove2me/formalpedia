-- Prove2me | solution 1 for DetANN.Thm11.outer_qry_head
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T14:46:26.457201+00:00
-- url     : https://prove2.me/submissions/71f15f59-b15f-4ebc-83f5-e10f34bfeda2

import Mathlib
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Theorems.hex_21.hex_58.Thm_PNormRegLib_step_eq_exec
import Theorems.hex_6c.hex_bb.Thm_PNormRegLib_bounded_run
import Theorems.hex_d8.hex_a0.Thm_PNormRegLib_sim_exec
import Theorems.hex_e9.hex_b1.Thm_PNormRegLib_sim_halt
import Theorems.hex_6c.hex_0e.Thm_DetANN_Supplement_Thm32_ev_signed_frame
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy

namespace DetANN.HPIM.QP
end DetANN.HPIM.QP
namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.Thm11
end DetANN.Thm11

-- ===== QP_Work =====
open PNormReg PNormRegLib SmaleNinth

namespace DetANN.HPIM.QP

lemma RAMStep_eq {R : RAMProgram} {s : RAMConfig} {i : RAMInstr} (h : R[s.pc]? = some i) :
    RAMStep R s = coreExec i s := by
  simp only [RAMStep, h]
  cases i <;> rfl

lemma core_get {P : Program} {pc : ℕ} {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, List.getElem?_map, h]

lemma step_eq_exec (P : Program) (ω : ℕ → Bool) (s : State) (ins : Instr)
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) : step P ω s = exec ω ins s := by
  cases ins with
  | core i => simp [step, exec, hh, h, RAMStep_eq (core_get h)]
  | _ => simp [step, exec, hh, h]

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (n : ℕ) :
    run P s ω (n + 1) = run P (step P ω s) ω n := by
  simp [run, Function.iterate_succ_apply]

lemma run_zero (P : Program) (s : State) (ω : ℕ → Bool) : run P s ω 0 = s := rfl

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (a b : ℕ) :
    run P s ω (a + b) = run P (run P s ω a) ω b := by
  simp only [run]; rw [add_comm, Function.iterate_add_apply]

lemma run_exec {P : Program} {s : State} {ω : ℕ → Bool} {n : ℕ} {ins : Instr}
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) :
    run P s ω (n + 1) = run P (exec ω ins s) ω n := by
  rw [run_succ, step_eq_exec P ω s ins hh h]

end DetANN.HPIM.QP

-- ===== PP_Ladder =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP

/-- One step of a host `Q` through instruction `i` of an embedded block. -/
lemma run_exec_at {Q B : Program} {off i : ℕ} {ins : Instr} (hE : Embeds Q B off) {s : State}
    {ω : ℕ → Bool} {n : ℕ} (hh : s.halted = false) (hpc : s.core.pc = off + i)
    (hB : B[i]? = some ins) : run Q s ω (n + 1) = run Q (exec ω ins s) ω n :=
  run_exec hh (by rw [hpc]; exact hE i ins hB)

end DetANN.HPIM.PP

namespace DetANN.HPIM.PP

open PNormReg PNormRegLib DetANN.HPIM.QP

end DetANN.HPIM.PP

-- ===== PP_Basic =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN

lemma run_succ' (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = step P ω (run P s ω t) := by
  rw [run_add, run_succ, run_zero]

/-- `cellsWritten` over consecutive run segments. -/
lemma cellsWritten_add (P : Program) (s : State) (a b : ℕ) :
    cellsWritten P s (a + b) = cellsWritten P s a ∪ cellsWritten P (run P s detTape a) b := by
  ext c
  simp only [cellsWritten, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, hc⟩
    by_cases hia : i < a
    · exact Or.inl ⟨i, hia, hc⟩
    · refine Or.inr ⟨i - a, by omega, ?_⟩
      rw [← run_add, Nat.add_sub_cancel' (by omega)]; exact hc
  · rintro (⟨i, hi, hc⟩ | ⟨i, hi, hc⟩)
    · exact ⟨i, by omega, hc⟩
    · exact ⟨a + i, by omega, by rw [run_add]; exact hc⟩

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

end DetANN.HPIM.PP

-- ===== PP_Step =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN DetANN.HPIM

/-- The cell stored to by instruction `ins` in state `s`. -/
def wcell (ins : Instr) (s : State) : Option (Bool × ℤ) :=
  match ins with
  | .core (.store q _) => some (true, s.core.ptrs q)
  | .integerStore a _ => some (false, s.core.ptrs a)
  | _ => none

lemma cw_exec_at {Q B : Program} {off i : ℕ} {ins : Instr} (hE : Embeds Q B off) {s : State}
    {n : ℕ} (hh : s.halted = false) (hpc : s.core.pc = off + i) (hB : B[i]? = some ins) :
    cellsWritten Q s (n + 1) = (wcell ins s).toFinset ∪ cellsWritten Q (exec detTape ins s) n := by
  have hQ : Q[s.core.pc]? = some ins := by rw [hpc]; exact hE i ins hB
  rw [show n + 1 = 1 + n by omega, cellsWritten_add]
  congr 1
  · simp only [cellsWritten, Finset.range_one, Finset.singleton_biUnion, run_zero, writtenCell, hh,
      Bool.false_eq_true, if_false, hQ]
    cases ins with
    | core i => cases i <;> rfl
    | _ => rfl
  · rw [run_succ, run_zero, DetANN.HPIM.QP.step_eq_exec Q detTape s ins hh hQ]

lemma cw_zero (Q : Program) (s : State) : cellsWritten Q s 0 = ∅ := cellsWritten_zero Q s

end DetANN.HPIM.PP

-- ===== SegStep =====
namespace DetANN.HPIM.SegStep

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.PP

lemma embeds_app_right {Q A B : Program} {o : ℕ} (h : Embeds Q (A ++ B) o) :
    Embeds Q B (o + A.length) := by
  intro i x hx
  have := h (A.length + i) x (by rw [List.getElem?_append_right (by omega)]; simpa using hx)
  rwa [← Nat.add_assoc] at this

lemma embeds_app_left {Q A B : Program} {o : ℕ} (h : Embeds Q (A ++ B) o) : Embeds Q A o := by
  intro i x hx
  exact h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx)

end DetANN.HPIM.SegStep

-- ===== T32_EvProg =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP

lemma len_evA (off : ℕ) : (evA off).length = 43 := rfl

lemma len_fw (off : ℕ) : (fw off).length = 23 := rfl

lemma len_evB (off : ℕ) : (evB off).length = 14 := rfl

lemma ev_len (off : ℕ) : (ev off).length = 80 := by
  simp only [ev, List.length_append, len_evA, len_fw, len_evB]

end DetANN.Supplement.Thm32

-- ===== T11_Emb =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN.Supplement.Thm32 DetANN.HPIM.SegStep

lemma emb_of_eq {Q B : Program} (h : Q = B) : Embeds Q B 0 := fun i x hx => by subst h; simpa using hx

lemma emb_trans {Q M B : Program} {o : ℕ} (h1 : Embeds Q M 0) (h2 : Embeds M B o) : Embeds Q B o :=
  fun i x hx => by simpa using h1 (o + i) x (h2 i x hx)

lemma len_reloc (p : RelocParams) (P : Program) : (reloc p P).length = 2 * P.length := by
  unfold reloc
  induction P with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; ring

lemma len_reloc_ev {p : RelocParams} : (reloc p (ev 0)).length = 160 := by
  rw [len_reloc, ev_len]

lemma len_oqry0 (c0 Cb K Cp X3 : ℕ) : (oqry0 c0 Cb K Cp X3).length = 37 := rfl

lemma emb_oqry0 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerQryMain c0 Cb K Cp X3) (oqry0 c0 Cb K Cp X3) 0 := by
  have h : Embeds (outerQryMain c0 Cb K Cp X3) (oqry0 c0 Cb K Cp X3 ++ reloc ⟨37, 200, 200, 46, 50, 197⟩ (ev 0) ++ oqry1 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_left (embeds_app_left (h))
  simpa only [List.length_append, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_ev_q (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerQryMain c0 Cb K Cp X3) (reloc ⟨37, 200, 200, 46, 50, 197⟩ (ev 0)) 37 := by
  have h : Embeds (outerQryMain c0 Cb K Cp X3) (oqry0 c0 Cb K Cp X3 ++ reloc ⟨37, 200, 200, 46, 50, 197⟩ (ev 0) ++ oqry1 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (h))
  simpa only [List.length_append, len_oqry0, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_oqry1 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerQryMain c0 Cb K Cp X3) (oqry1 c0 Cb K Cp X3) 197 := by
  have h : Embeds (outerQryMain c0 Cb K Cp X3) (oqry0 c0 Cb K Cp X3 ++ reloc ⟨37, 200, 200, 46, 50, 197⟩ (ev 0) ++ oqry1 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (h)
  simpa only [List.length_append, len_oqry0, len_reloc_ev, Nat.zero_add, Nat.reduceAdd] using h2

end DetANN.Thm11

-- ===== T11_QrySeg =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- Read `n` (and `n > 1`) and the parameter cells `3 … 14`. -/
lemma q_init (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (nv i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 : ℤ) (s : State)
    (hpc : s.core.pc = 0) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (fi0 : s.integerMemory (0) = nv)
    (fi1 : s.integerMemory (3) = i3)
    (fi2 : s.integerMemory (4) = i4)
    (fi3 : s.integerMemory (5) = i5)
    (fi4 : s.integerMemory (6) = i6)
    (fi5 : s.integerMemory (7) = i7)
    (fi6 : s.integerMemory (8) = i8)
    (fi7 : s.integerMemory (9) = i9)
    (fi8 : s.integerMemory (10) = i10)
    (fi9 : s.integerMemory (11) = i11)
    (fi10 : s.integerMemory (12) = i12)
    (fi11 : s.integerMemory (13) = i13)
    (fi12 : s.integerMemory (14) = i14)
    (hb0 : 1 < nv) :
    (run Q s detTape 28).core.pc = 28 ∧
      (run Q s detTape 28).halted = false ∧
      (run Q s detTape 28).core.ptrs 1 = 1 ∧
      (run Q s detTape 28).core.ptrs 3 = nv ∧
      (run Q s detTape 28).core.ptrs 4 = i3 ∧
      (run Q s detTape 28).core.ptrs 5 = i4 ∧
      (run Q s detTape 28).core.ptrs 7 = i8 ∧
      (run Q s detTape 28).core.ptrs 8 = i7 ∧
      (run Q s detTape 28).core.ptrs 15 = i14 ∧
      (run Q s detTape 28).core.ptrs 20 = 14 ∧
      (run Q s detTape 28).core.ptrs 36 = i12 ∧
      (run Q s detTape 28).core.ptrs 38 = 0 ∧
      (run Q s detTape 28).core.ptrs 40 = i13 ∧
      (run Q s detTape 28).core.ptrs 46 = i9 ∧
      (run Q s detTape 28).core.ptrs 51 = i5 ∧
      (run Q s detTape 28).core.ptrs 52 = i6 ∧
      (run Q s detTape 28).core.ptrs 57 = i10 ∧
      (run Q s detTape 28).core.ptrs 58 = i11 ∧
      (∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 15 → x ≠ 20 → x ≠ 36 → x ≠ 38 → x ≠ 40 → x ≠ 46 → x ≠ 51 → x ≠ 52 → x ≠ 57 → x ≠ 58 → (run Q s detTape 28).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 28).core.regs = s.core.regs ∧
      (run Q s detTape 28).core.mem = s.core.mem ∧
      (run Q s detTape 28).integerMemory = s.integerMemory ∧
      (run Q s detTape 28).work = s.work + 28 ∧
      cellsWritten Q s 28 = ∅ := by
  have hS0 := emb_trans hE (emb_oqry0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 fi0 fi1 fi2 fi3 fi4 fi5 fi6 fi7 fi8 fi9 fi10 fi11 fi12 ⊢
  subst hh
  have ei0 : ∀ z, z = 0 → im z = nv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = 3 → im z = i3 := fun z hz => hz ▸ fi1
  have ei2 : ∀ z, z = 4 → im z = i4 := fun z hz => hz ▸ fi2
  have ei3 : ∀ z, z = 5 → im z = i5 := fun z hz => hz ▸ fi3
  have ei4 : ∀ z, z = 6 → im z = i6 := fun z hz => hz ▸ fi4
  have ei5 : ∀ z, z = 7 → im z = i7 := fun z hz => hz ▸ fi5
  have ei6 : ∀ z, z = 8 → im z = i8 := fun z hz => hz ▸ fi6
  have ei7 : ∀ z, z = 9 → im z = i9 := fun z hz => hz ▸ fi7
  have ei8 : ∀ z, z = 10 → im z = i10 := fun z hz => hz ▸ fi8
  have ei9 : ∀ z, z = 11 → im z = i11 := fun z hz => hz ▸ fi9
  have ei10 : ∀ z, z = 12 → im z = i12 := fun z hz => hz ▸ fi10
  have ei11 : ∀ z, z = 13 → im z = i13 := fun z hz => hz ▸ fi11
  have ei12 : ∀ z, z = 14 → im z = i14 := fun z hz => hz ▸ fi12
  rw [hpc]
  rw [run_exec_at (i := 0) hS0 rfl rfl rfl, cw_exec_at (i := 0) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS0 rfl rfl rfl, cw_exec_at (i := 1) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 2) hS0 rfl rfl rfl, cw_exec_at (i := 2) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS0 rfl rfl rfl, cw_exec_at (i := 3) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS0 rfl rfl rfl, cw_exec_at (i := 4) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 5) hS0 rfl rfl rfl, cw_exec_at (i := 5) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS0 rfl rfl rfl, cw_exec_at (i := 6) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 7) hS0 rfl rfl rfl, cw_exec_at (i := 7) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS0 rfl rfl rfl, cw_exec_at (i := 8) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 9) hS0 rfl rfl rfl, cw_exec_at (i := 9) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS0 rfl rfl rfl, cw_exec_at (i := 10) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 11) hS0 rfl rfl rfl, cw_exec_at (i := 11) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS0 rfl rfl rfl, cw_exec_at (i := 12) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 13) hS0 rfl rfl rfl, cw_exec_at (i := 13) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS0 rfl rfl rfl, cw_exec_at (i := 14) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 15) hS0 rfl rfl rfl, cw_exec_at (i := 15) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS0 rfl rfl rfl, cw_exec_at (i := 16) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 17) hS0 rfl rfl rfl, cw_exec_at (i := 17) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS0 rfl rfl rfl, cw_exec_at (i := 18) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 19) hS0 rfl rfl rfl, cw_exec_at (i := 19) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS0 rfl rfl rfl, cw_exec_at (i := 20) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 21) hS0 rfl rfl rfl, cw_exec_at (i := 21) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS0 rfl rfl rfl, cw_exec_at (i := 22) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 23) hS0 rfl rfl rfl, cw_exec_at (i := 23) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS0 rfl rfl rfl, cw_exec_at (i := 24) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 25) hS0 rfl rfl rfl, cw_exec_at (i := 25) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS0 rfl rfl rfl, cw_exec_at (i := 26) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2, ei3, ei4, ei5, ei6, ei7, ei8, ei9, ei10, ei11, ei12]
  rw [run_exec_at (i := 27) hS0 rfl rfl rfl, cw_exec_at (i := 27) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Copy query coordinate `c` into the query cells of `W_T`. -/
lemma qq_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (xq : ℝ) (s : State)
    (hpc : s.core.pc = 28) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (fr0 : s.core.mem (-s.core.ptrs 38 - 1) = xq)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 4) :
    (run Q s detTape 8).core.pc = 28 ∧
      (run Q s detTape 8).halted = false ∧
      (run Q s detTape 8).core.ptrs 20 = -s.core.ptrs 38 + s.core.ptrs 46 - 1 ∧
      (run Q s detTape 8).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 38 → (run Q s detTape 8).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 8).core.regs 12 = xq ∧
      (∀ x, x ≠ 12 → (run Q s detTape 8).core.regs x = s.core.regs x) ∧
      (run Q s detTape 8).core.mem (-s.core.ptrs 38 + s.core.ptrs 46 - 1) = xq ∧
      (∀ z, z ≠ -s.core.ptrs 38 + s.core.ptrs 46 - 1 → (run Q s detTape 8).core.mem z = s.core.mem z) ∧
      (run Q s detTape 8).integerMemory = s.integerMemory ∧
      (run Q s detTape 8).work = s.work + 8 ∧
      ∀ c ∈ cellsWritten Q s 8, c = (true, -s.core.ptrs 38 + s.core.ptrs 46 - 1) := by
  have hS0 := emb_trans hE (emb_oqry0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 fr0 hb0 ⊢
  subst hh
  have er0 : ∀ z, z = -ptrs 38 - 1 → mem z = xq := fun z hz => hz ▸ fr0
  rw [hpc]
  rw [run_exec_at (i := 28) hS0 rfl rfl rfl, cw_exec_at (i := 28) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 29) hS0 rfl rfl rfl, cw_exec_at (i := 29) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS0 rfl rfl rfl, cw_exec_at (i := 30) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS0 rfl rfl rfl, cw_exec_at (i := 31) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [er0]
  rw [run_exec_at (i := 32) hS0 rfl rfl rfl, cw_exec_at (i := 32) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS0 rfl rfl rfl, cw_exec_at (i := 33) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS0 rfl rfl rfl, cw_exec_at (i := 34) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 35) hS0 rfl rfl rfl, cw_exec_at (i := 35) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

/-- Query copied: enter the relocated `ev`. -/
lemma qq_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 28) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 4 ≤ s.core.ptrs 38) :
    (run Q s detTape 2).core.pc = 37 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 200 = 0 ∧
      (∀ x, x ≠ 200 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS0 := emb_trans hE (emb_oqry0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 28) hS0 rfl rfl rfl, cw_exec_at (i := 28) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 36) hS0 rfl rfl rfl, cw_exec_at (i := 36) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Back from `ev`: start the loop over the windows. -/
lemma q_post_ev (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 197) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1) :
    (run Q s detTape 5).core.pc = 202 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 23 = 0 ∧
      (run Q s detTape 5).core.ptrs 37 = s.core.ptrs 36 ∧
      (run Q s detTape 5).core.ptrs 59 = s.core.ptrs 57 ∧
      (run Q s detTape 5).core.ptrs 63 = 1 ∧
      (run Q s detTape 5).core.ptrs 64 = 0 ∧
      (∀ x, x ≠ 23 → x ≠ 37 → x ≠ 59 → x ≠ 63 → x ≠ 64 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs = s.core.regs ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 0) hS197 rfl rfl rfl, cw_exec_at (i := 0) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS197 rfl rfl rfl, cw_exec_at (i := 1) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS197 rfl rfl rfl, cw_exec_at (i := 2) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS197 rfl rfl rfl, cw_exec_at (i := 3) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS197 rfl rfl rfl, cw_exec_at (i := 4) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

end DetANN.Thm11

-- ===== T11_Loop =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- The generic counted loop at head `H`: `n - t` rounds of at most `B` steps each. -/
lemma loop11 {Q : Program} {H : ℕ} (Inv : ℕ → State → Prop) (n B : ℕ)
    (hstep : ∀ t s, t < n → Inv t s → s.core.pc = H → s.halted = false →
      ∃ u, u ≤ B ∧ (run Q s detTape u).core.pc = H ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ Inv (t + 1) (run Q s detTape u)) :
    ∀ k t s, t + k = n → Inv t s → s.core.pc = H → s.halted = false →
      ∃ u, u ≤ k * B ∧ (run Q s detTape u).core.pc = H ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ Inv n (run Q s detTape u) := by
  intro k
  induction k with
  | zero =>
    intro t s h hI hpc hh
    have : t = n := by omega
    subst this
    exact ⟨0, by simp, by rw [run_zero]; exact hpc, by rw [run_zero]; exact hh, by rw [run_zero]; rfl,
      by rw [run_zero]; exact hI⟩
  | succ k ih =>
    intro t s h hI hpc hh
    obtain ⟨u, hu, a1, a2, a3, a4⟩ := hstep t s (by omega) hI hpc hh
    obtain ⟨u', hu', b1, b2, b3, b4⟩ := ih (t + 1) _ (by omega) a4 a1 a2
    refine ⟨u + u', by rw [Nat.succ_mul]; omega, ?_⟩
    rw [run_add]
    exact ⟨b1, b2, by rw [b3, a3]; ring, b4⟩

end DetANN.Thm11

-- ===== T11_QryLoops =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)

include hE

/-- **QQ**: copy the query `x c` (cells `−1 − c`, `c < d`) to `b_T − 1 − c`, then enter `ev`. -/
lemma qq_loop (d : ℕ) (bT : ℤ) (x : ℕ → ℝ) (hbT : (d : ℤ) < bT) (s : State) (hpc : s.core.pc = 28)
    (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h4 : s.core.ptrs 4 = d)
    (h38 : s.core.ptrs 38 = 0) (h46 : s.core.ptrs 46 = bT) (hx : ∀ c : ℕ, c < d → s.core.mem (-1 - c) = x c) :
    ∃ u, u ≤ 8 * d + 2 ∧ (run Q s detTape u).core.pc = 37 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (∀ c : ℕ, c < d → (run Q s detTape u).core.mem (bT - 1 - c) = x c) ∧
      (∀ z, (∀ c : ℕ, c < d → z ≠ bT - 1 - c) → (run Q s detTape u).core.mem z = s.core.mem z) ∧
      (run Q s detTape u).integerMemory = s.integerMemory ∧ (run Q s detTape u).core.ptrs 200 = 0 ∧
      (run Q s detTape u).core.ptrs 38 = d ∧
      (∀ y, y ≠ 20 → y ≠ 38 → y ≠ 200 → (run Q s detTape u).core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y ≠ 12 → (run Q s detTape u).core.regs y = s.core.regs y) := by
  let Inv : ℕ → State → Prop := fun t st =>
    st.core.ptrs 38 = t ∧ (∀ y, y ≠ 20 → y ≠ 38 → st.core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y ≠ 12 → st.core.regs y = s.core.regs y) ∧
      (∀ c : ℕ, c < t → st.core.mem (bT - 1 - c) = x c) ∧
      (∀ z, (∀ c : ℕ, c < t → z ≠ bT - 1 - c) → st.core.mem z = s.core.mem z) ∧
      st.integerMemory = s.integerMemory
  have hI0 : Inv 0 s := ⟨by rw [h38]; rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun c hc => absurd hc (by omega),
    fun _ _ => rfl, rfl⟩
  have hstep : ∀ t st, t < d → Inv t st → st.core.pc = 28 → st.halted = false →
      ∃ u, u ≤ 8 ∧ (run Q st detTape u).core.pc = 28 ∧ (run Q st detTape u).halted = false ∧
        (run Q st detTape u).work = st.work + u ∧ Inv (t + 1) (run Q st detTape u) := by
    intro t st ht ⟨i38, iP, iR, iM, iO, iI⟩ hpc' hh'
    have p0 : st.core.ptrs 0 = 0 := (iP 0 (by norm_num) (by norm_num)).trans h0
    have p1 : st.core.ptrs 1 = 1 := (iP 1 (by norm_num) (by norm_num)).trans h1
    have p4 : st.core.ptrs 4 = d := (iP 4 (by norm_num) (by norm_num)).trans h4
    have p46 : st.core.ptrs 46 = bT := (iP 46 (by norm_num) (by norm_num)).trans h46
    have hsrc : st.core.mem (-st.core.ptrs 38 - 1) = x t := by
      rw [i38, iO _ (fun c hc => by omega), show -((t : ℕ) : ℤ) - 1 = -1 - (t : ℤ) by ring]
      exact hx t ht
    obtain ⟨a1, a2, -, a38, aP, -, aR, aM, aMo, aI, aW, -⟩ :=
      qq_step Q c0 Cb K Cp X3 hE (x t) st hpc' hh' p0 p1 hsrc (by rw [i38, p4]; exact_mod_cast ht)
    rw [i38, p46] at aM aMo
    refine ⟨8, le_rfl, a1, a2, aW, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a38, i38]; push_cast; ring
    · intro y h20 h38'; rw [aP y h20 h38']; exact iP y h20 h38'
    · intro y h12; rw [aR y h12]; exact iR y h12
    · intro c hc
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
      · rw [aMo _ (by omega)]; exact iM c hc
      · rw [show bT - 1 - ((c : ℕ) : ℤ) = -((c : ℕ) : ℤ) + bT - 1 by ring]; exact aM
    · intro z hz
      rw [aMo z (by have := hz t (by omega); intro h; exact this (by rw [h]; ring))]
      exact iO z (fun c hc => hz c (by omega))
    · rw [aI]; exact iI
  obtain ⟨u, hu, b1, b2, b3, b4⟩ := loop11 Inv d 8 hstep d 0 s (by omega) hI0 hpc hh
  obtain ⟨i38, iP, iR, iM, iO, iI⟩ := b4
  set s1 := run Q s detTape u with hs1
  obtain ⟨c1, c2, c200, cP, cR, cM, cI, cW, -⟩ := qq_exit Q c0 Cb K Cp X3 hE s1 b1 b2
    ((iP 0 (by norm_num) (by norm_num)).trans h0) ((iP 1 (by norm_num) (by norm_num)).trans h1)
    (by rw [i38, iP 4 (by norm_num) (by norm_num), h4])
  refine ⟨u + 2, by omega, ?_⟩
  rw [run_add, ← hs1]
  refine ⟨c1, c2, by rw [cW, b3]; ring, fun c hc => by rw [cM]; exact iM c hc,
    fun z hz => by rw [cM]; exact iO z hz, by rw [cI, iI], c200, by rw [cP 38 (by norm_num), i38],
    fun y h20 h38' h200 => by rw [cP y h200]; exact iP y h20 h38', fun y h12 => by rw [cR]; exact iR y h12⟩

end DetANN.Thm11

-- ===== T32_Assembly =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

end Input

lemma emb_self (Q : Program) : Embeds Q Q 0 := fun i x h => by simpa using h

end DetANN.Supplement.Thm32

-- ===== T11_PairFrame =====
namespace DetANN.Thm11

open PNormReg PNormRegLib SmaleNinth

lemma pair_frame (p : RelocParams) (ω : ℕ → Bool) (nR nQ : ℕ) (ins : Instr) (hok : InstrOK nR nQ ins)
    (r : State) :
    (∀ x, (∀ q < nQ, x ≠ p.qoff + q) → x ≠ p.tmp →
      (exec ω (p.pair ins).2 (exec ω (p.pair ins).1 r)).core.ptrs x = r.core.ptrs x) ∧
    (∀ x, (∀ i < nR, x ≠ p.roff + i) →
      (exec ω (p.pair ins).2 (exec ω (p.pair ins).1 r)).core.regs x = r.core.regs x) := by
  constructor
  · intro x hx ht
    have hx' : ∀ q, q < nQ → (x = p.qoff + q) = False := fun q hq => eq_false (hx q hq)
    cases ins with
    | core i =>
      cases i <;> simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx', ht] <;> split_ifs <;> rfl
    | _ => simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx', ht]
  · intro x hx
    have hx' : ∀ i, i < nR → (x = p.roff + i) = False := fun i hi => eq_false (hx i hi)
    cases ins with
    | core i =>
      cases i <;> simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx'] <;> split_ifs <;> rfl
    | _ => simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx']

end DetANN.Thm11

-- ===== T11_RelocF =====
open PNormReg PNormRegLib SmaleNinth DetANN

namespace T11RelocFAux

lemma stepE {P : Program} {ω : ℕ → Bool} {s : State} {ins : Instr}
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) : step P ω s = exec ω ins s :=
  step_eq_exec P ω s ins hh h

lemma bounded_step {P : Program} {ω : ℕ → Bool} {X : ℤ} {s : State} (hs : PBounded X s)
    (hlit : LitBound P X) (hX : 1 ≤ X) : PBounded (2 * X) (step P ω s) := by
  have := bounded_run P ω X s hs hlit hX 1
  rwa [pow_one, mul_comm] at this

lemma LitBound.mono' {P : Program} {L L' : ℤ} (h : LitBound P L) (hL : L ≤ L') : LitBound P L' :=
  fun q c hc => (h q c hc).trans hL

/-- At a missing or `accept`/`reject` instruction the machine is stuck: only `work` changes. -/
def Stuck (P : Program) (pc : ℕ) : Prop :=
  P[pc]? = none ∨ P[pc]? = some (.core .accept) ∨ P[pc]? = some (.core .reject)

lemma run_stuck {P : Program} {ω : ℕ → Bool} {s : State} (hh : s.halted = false)
    (hs : Stuck P s.core.pc) : ∀ t, (run P s ω t).halted = false ∧ (run P s ω t).core.pc = s.core.pc
  | 0 => ⟨hh, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := run_stuck (ω := ω) hh hs t
    have key : ∀ u : State, u.halted = false → u.core.pc = s.core.pc →
        (step P ω u).halted = false ∧ (step P ω u).core.pc = s.core.pc := by
      intro u hu hp
      rcases hs with h | h | h
      · rw [← hp] at h; simp [step, hu, h]; exact hp
      · rw [← hp] at h; rw [stepE hu h]; simp [exec, coreExec, hu, hp]
      · rw [← hp] at h; rw [stepE hu h]; simp [exec, coreExec, hu, hp]
    have : run P s ω (t + 1) = step P ω (run P s ω t) := by
      simp only [run, Function.iterate_succ_apply']
    rw [this]
    exact key _ h1 h2

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = run P (step P ω s) ω t := by
  simp only [run, Function.iterate_succ_apply]

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (t u : ℕ) :
    run P s ω (t + u) = run P (run P s ω u) ω t := by
  simp only [run, Function.iterate_add_apply]

/-- A halted state stutters forever. -/
lemma run_of_halted {P : Program} {ω : ℕ → Bool} {s : State} (h : s.halted = true) :
    ∀ t, run P s ω t = s
  | 0 => rfl
  | t + 1 => by rw [run_succ, show step P ω s = s by simp [step, h]]; exact run_of_halted h t

lemma getElem?_pairs {α β : Type*} (f g : α → β) :
    ∀ (L : List α) (i : ℕ), (L.flatMap fun x => [f x, g x])[2 * i]? = L[i]?.map f ∧
      (L.flatMap fun x => [f x, g x])[2 * i + 1]? = L[i]?.map g
  | [], i => by simp
  | a :: L, 0 => by simp
  | a :: L, i + 1 => by
    obtain ⟨h1, h2⟩ := getElem?_pairs f g L i
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (i + 1) = 2 * i + 1 + 1 by ring, show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 1 + 1 from rfl,
      List.getElem?_cons_succ, List.length_cons]
    exact ⟨h1, h2⟩

lemma reloc_fetch {p : RelocParams} {P Q : Program} {pc : ℕ} {ins : Instr}
    (hE : Embeds Q (reloc p P) p.cOff) (h : P[pc]? = some ins) :
    Q[p.cOff + 2 * pc]? = some (p.pair ins).1 ∧ Q[p.cOff + 2 * pc + 1]? = some (p.pair ins).2 := by
  obtain ⟨h1, h2⟩ := getElem?_pairs (fun ins => (p.pair ins).1) (fun ins => (p.pair ins).2) P pc
  rw [h] at h1 h2
  exact ⟨hE _ _ h1, by rw [add_assoc]; exact hE _ _ h2⟩

/-- The preparation instruction only advances the program counter (and may set `tmp`). -/
lemma prep_exec (p : RelocParams) (ω : ℕ → Bool) (ins : Instr) (r : State) :
    (exec ω (p.pair ins).1 r).halted = r.halted ∧
      (exec ω (p.pair ins).1 r).core.pc = r.core.pc + 1 := by
  cases ins with
  | core i => cases i <;> simp [RelocParams.pair, RelocParams.noop, exec, coreExec]
  | _ => simp [RelocParams.pair, RelocParams.noop, exec, coreExec]

lemma cellsWritten_succ (P : Program) (s : State) (t : ℕ) :
    cellsWritten P s (t + 1) =
      (writtenCell P s).toFinset ∪ cellsWritten P (step P detTape s) t := by
  ext x
  simp only [cellsWritten, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    cases i with
    | zero => exact Or.inl hx
    | succ j => exact Or.inr ⟨j, by omega, by rwa [run_succ] at hx⟩
  · rintro (hx | ⟨j, hj, hx⟩)
    · exact ⟨0, by omega, hx⟩
    · exact ⟨j + 1, by omega, by rwa [run_succ]⟩

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

lemma cellsWritten_halted {P : Program} {s : State} (h : s.halted = true) (t : ℕ) :
    cellsWritten P s t = ∅ := by
  ext x; simp [cellsWritten, run_of_halted h, writtenCell, h]

/-- The two real steps of one relocated instruction write exactly the shifted virtual cell. -/
lemma cells_pair {p : RelocParams} {F : Frame} {P Q : Program} {ins : Instr} {r v : State}
    (hE : Embeds Q (reloc p P) p.cOff) (hV : Valid p F) (hok : InstrOK F.nR F.nQ ins)
    (hA : Agree p F r v) (hrh : r.halted = false) (hvh : v.halted = false)
    (hpc : r.core.pc = p.cOff + 2 * v.core.pc) (hins : P[v.core.pc]? = some ins) :
    (writtenCell Q r).toFinset ∪ (writtenCell Q (step Q detTape r)).toFinset =
      (writtenCell P v).toFinset.image (fun c => (c.1, F.b + c.2)) := by
  obtain ⟨hf1, hf2⟩ := reloc_fetch hE hins
  obtain ⟨hp1, hp2⟩ := prep_exec p detTape ins r
  rw [stepE hrh (by rw [hpc]; exact hf1)]
  have e1 : writtenCell Q r = writtenCell [(p.pair ins).1] { r with core := { r.core with pc := 0 } } := by
    simp [writtenCell, hrh, hpc, hf1]
  have e2 : writtenCell Q (exec detTape (p.pair ins).1 r) =
      writtenCell [(p.pair ins).2]
        { exec detTape (p.pair ins).1 r with core := { (exec detTape (p.pair ins).1 r).core with pc := 0 } } := by
    simp [writtenCell, hp1, hrh, hp2, hpc, hf2]
  have e3 : writtenCell P v = writtenCell [ins] { v with core := { v.core with pc := 0 } } := by
    simp [writtenCell, hvh, hins]
  rw [e1, e2, e3]
  obtain ⟨⟨rpc, rr, rp, rm⟩, ri, rc, rh, rw⟩ := r
  obtain ⟨⟨vpc, vr, vp, vm⟩, vi, vc, vh, vw⟩ := v
  obtain ⟨hR, hQ, hB0, -, -, -, -, -, -⟩ := hA
  obtain ⟨hbt, hqv⟩ := hV
  simp only at hR hQ hB0 hrh hvh
  subst hrh hvh
  cases ins with
  | core i =>
    cases i with
    | store q i =>
      simp only [InstrOK] at hok
      simp [writtenCell, RelocParams.pair, exec, hQ q hok.1, hB0, add_comm F.b]
    | _ => simp [writtenCell, RelocParams.pair, RelocParams.noop, exec, coreExec]
  | integerStore a b =>
    simp only [InstrOK] at hok
    simp [writtenCell, RelocParams.pair, exec, hQ a hok.1, hB0, add_comm F.b]
  | _ => simp [writtenCell, RelocParams.pair, RelocParams.noop, exec, coreExec]

end T11RelocFAux

open T11RelocFAux DetANN.Thm11 in
/-- `reloc_sim_cells`, plus: the relocated run changes no pointer outside the renamed range and `tmp`, and
no real register outside the renamed range. -/
theorem DetANN.Thm11.reloc_sim_cellsF (p : RelocParams) (F : Frame) (P Q : Program) (X : ℤ)
    (hE : Embeds Q (reloc p P) p.cOff) (hV : Valid p F) (hU : UsesBelow P F.nR F.nQ)
    (hlit : LitBound P X) (hX : 1 ≤ X) (t : ℕ) (Y : ℤ) (r v : State) (hS : Sim p F r v)
    (hB : PBounded Y v) (hXY : X ≤ Y) (hR : Y * 2 ^ t ≤ F.R)
    (hh : (run P v detTape t).halted = true) :
    ∃ t', Agree p F (run Q r detTape t') (run P v detTape t) ∧
      (run Q r detTape t').core.pc = p.exit ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten P v t).image (fun c => (c.1, F.b + c.2)) ∧
      (∀ x, (∀ q < F.nQ, x ≠ p.qoff + q) → x ≠ p.tmp → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < F.nR, x ≠ p.roff + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have htape : (fun i => detTape (i + F.k)) = detTape := rfl
  induction t generalizing Y r v with
  | zero =>
    simp [run, hS.2.2.1] at hh
  | succ t ih =>
    obtain ⟨hA, hrh, hvh, hpc⟩ := hS
    have hY1 : (1 : ℤ) ≤ Y := hX.trans hXY
    have hYR : Y ≤ F.R := by
      have : Y ≤ Y * 2 ^ (t + 1) := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
      linarith
    have hlive : ¬ Stuck P v.core.pc := by
      intro hst
      have := (run_stuck (ω := detTape) hvh hst (t + 1)).1
      rw [hh] at this; exact Bool.noConfusion this
    obtain ⟨ins, hins⟩ : ∃ ins, P[v.core.pc]? = some ins := by
      cases h : P[v.core.pc]? with
      | none => exact absurd (Or.inl h) hlive
      | some ins => exact ⟨ins, rfl⟩
    have hna : ins ≠ .core .accept := fun e => hlive (Or.inr (Or.inl (e ▸ hins)))
    have hnr : ins ≠ .core .reject := fun e => hlive (Or.inr (Or.inr (e ▸ hins)))
    have hok := hU ins (List.mem_of_getElem? hins)
    obtain ⟨hf1, hf2⟩ := reloc_fetch hE hins
    obtain ⟨hp1, hp2⟩ := prep_exec p detTape ins r
    have hr2 : run Q r detTape 2 = exec detTape (p.pair ins).2 (exec detTape (p.pair ins).1 r) := by
      show step Q detTape (step Q detTape r) = _
      rw [stepE hrh (by rw [hpc]; exact hf1)]
      exact stepE (by rw [hp1, hrh]) (by rw [hp2, hpc]; exact hf2)
    have hv1 : step P detTape v = exec detTape ins v := stepE hvh hins
    have hcells := cells_pair hE hV hok hA hrh hvh hpc hins
    -- real cells over `t' + 2` steps: the pair, then the rest
    have hsplit : ∀ t', cellsWritten Q r (t' + 2) =
        ((writtenCell Q r).toFinset ∪ (writtenCell Q (step Q detTape r)).toFinset) ∪
          cellsWritten Q (run Q r detTape 2) t' := by
      intro t'
      rw [show t' + 2 = (t' + 1) + 1 from rfl, cellsWritten_succ, cellsWritten_succ,
        Finset.union_assoc]
      rfl
    rw [cellsWritten_succ, hv1, Finset.image_union, ← hcells]
    rw [run_succ, hv1] at hh ⊢
    by_cases hhalt : ins = .halt
    · subst hhalt
      obtain ⟨hA', hpc', hrh', hvh'⟩ := sim_halt p F detTape r v hA
      rw [htape] at hA' hvh'
      refine ⟨2, ?_⟩
      rw [hr2, run_of_halted hvh', cellsWritten_halted hvh']
      refine ⟨hA', hpc', hrh'.trans hrh, ?_, (pair_frame p detTape F.nR F.nQ _ hok r).1,
        (pair_frame p detTape F.nR F.nQ _ hok r).2⟩
      rw [Finset.image_empty, Finset.union_empty]
      simpa [cellsWritten_zero] using hsplit 0
    · obtain ⟨hA', hpc', hrh', hvh'⟩ :=
        sim_exec p F detTape ins Y r v hV hok hA hpc hB hYR ⟨hna, hnr, hhalt⟩
      rw [htape] at hA' hpc' hvh'
      have hB' : PBounded (2 * Y) (exec detTape ins v) := by
        rw [← hv1]; exact bounded_step hB (LitBound.mono' hlit hXY) hY1
      obtain ⟨t', ht'A, ht'pc, ht'h, ht'c, ht'P, ht'R⟩ := ih (2 * Y) _ _
        ⟨hA', hrh'.trans hrh, hvh'.trans hvh, hpc'⟩ hB' (by linarith)
        (by rw [pow_succ] at hR; linarith) hh
      refine ⟨t' + 2, ?_⟩
      rw [run_add, hsplit, hr2, ht'c]
      exact ⟨ht'A, ht'pc, ht'h, rfl, fun x hx ht => by
        rw [ht'P x hx ht]; exact (pair_frame p detTape F.nR F.nQ _ hok r).1 x hx ht, fun x hx => by
        rw [ht'R x hx]; exact (pair_frame p detTape F.nR F.nQ _ hok r).2 x hx⟩

-- ===== T11_Reloc =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

/-- The virtual state of the window `b + [-R, R]` of `r`, at instruction `pc`. -/
noncomputable def virt (r : State) (roff qoff nQ : ℕ) (b R : ℤ) : State :=
  ⟨⟨0, fun i => r.core.regs (roff + i), fun q => if q < nQ then r.core.ptrs (qoff + q) else 0,
      fun z => r.core.mem (b + z)⟩,
    fun z => if |z| ≤ R then r.integerMemory (b + z) else 0, 0, false, 0⟩

/-- The frame of a relocated run started from `r` with base `b` and radius `R`. -/
def virtFrame (nR nQ : ℕ) (b R : ℤ) (r : State) : Frame :=
  ⟨nR, nQ, b, R, r.cursor, r.work, r.core.mem, r.integerMemory⟩

lemma virt_work (r : State) (roff qoff nQ : ℕ) (b R : ℤ) : (virt r roff qoff nQ b R).work = 0 := rfl

lemma virt_mem (r : State) (roff qoff nQ : ℕ) (b R z : ℤ) :
    (virt r roff qoff nQ b R).core.mem z = r.core.mem (b + z) := rfl

lemma virt_im (r : State) (roff qoff nQ : ℕ) (b R z : ℤ) (hz : |z| ≤ R) :
    (virt r roff qoff nQ b R).integerMemory z = r.integerMemory (b + z) := by
  simp [virt, hz]

lemma virt_ptr (r : State) (roff qoff nQ : ℕ) (b R : ℤ) (q : ℕ) (hq : q < nQ) :
    (virt r roff qoff nQ b R).core.ptrs q = r.core.ptrs (qoff + q) := by
  simp [virt, hq]

lemma virt_bounded (r : State) (roff qoff nQ : ℕ) (b R Y : ℤ) (hY : 0 ≤ Y)
    (hbP : ∀ q < nQ, |r.core.ptrs (qoff + q)| ≤ Y) (hbI : ∀ z, |z| ≤ R → |r.integerMemory (b + z)| ≤ Y) :
    PBounded Y (virt r roff qoff nQ b R) := by
  refine ⟨fun q => ?_, fun z => ?_⟩
  · simp only [virt]; split_ifs with h
    · exact hbP q h
    · simpa using hY
  · simp only [virt]; split_ifs with h
    · exact hbI z h
    · simpa using hY

/-- **A relocated run from the window of `r`.** -/
lemma reloc_virt (p : RelocParams) (P Q : Program) (nR nQ : ℕ) (X Y R : ℤ) (t : ℕ) (r : State)
    (hE : Embeds Q (reloc p P) p.cOff) (hb : p.base ≠ p.tmp)
    (hq : ∀ q < nQ, p.qoff + q ≠ p.base ∧ p.qoff + q ≠ p.tmp)
    (hU : UsesBelow P nR nQ) (hlit : LitBound P X) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hpc : r.core.pc = p.cOff) (hh : r.halted = false)
    (hbP : ∀ q < nQ, |r.core.ptrs (p.qoff + q)| ≤ Y)
    (hbI : ∀ z, |z| ≤ R → |r.integerMemory (r.core.ptrs p.base + z)| ≤ Y) (hR : Y * 2 ^ t ≤ R)
    (hht : (run P (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) detTape t).halted = true) :
    ∃ t', Agree p (virtFrame nR nQ (r.core.ptrs p.base) R r) (run Q r detTape t')
        (run P (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) detTape t) ∧
      (run Q r detTape t').core.pc = p.exit ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten P (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) t).image
        (fun c => (c.1, r.core.ptrs p.base + c.2)) ∧
      (∀ x, (∀ q < nQ, x ≠ p.qoff + q) → x ≠ p.tmp → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < nR, x ≠ p.roff + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have hY : 0 ≤ Y := by linarith
  have hS : Sim p (virtFrame nR nQ (r.core.ptrs p.base) R r) r (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) := by
    refine ⟨⟨fun i _ => rfl, fun q hq => (virt_ptr r _ _ _ _ _ q hq).symm, rfl, fun z _ => rfl,
      fun z hz => (virt_im r _ _ _ _ _ z hz).symm, fun y _ => rfl, fun y _ => rfl,
      by simp [virtFrame, virt], by simp [virtFrame, virt]⟩, hh, rfl, by rw [hpc]; rfl⟩
  exact reloc_sim_cellsF _ _ _ _ X hE ⟨hb, hq⟩ hU hlit hX t Y r _ hS
    (virt_bounded r _ _ _ _ _ Y hY hbP hbI) hXY hR hht

end DetANN.Thm11

-- ===== T11_Work =====
namespace DetANN.Thm11

open PNormReg

lemma step_work (P : Program) (ω : ℕ → Bool) (s : State) (h : s.halted = false) :
    (step P ω s).work = s.work + 1 := by
  unfold step
  rw [if_neg (by simp [h])]
  split <;> rfl

lemma step_halted_of (P : Program) (ω : ℕ → Bool) (s : State) (h : s.halted = true) : step P ω s = s := by
  unfold step; rw [if_pos h]

lemma run_succ' (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = step P ω (run P s ω t) := by
  simp only [run, Function.iterate_succ_apply']

lemma run_work (P : Program) (s : State) (ω : ℕ → Bool) :
    ∀ t, (run P s ω t).halted = false → (run P s ω t).work = s.work + t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [run_succ'] at h ⊢
    have ht : (run P s ω t).halted = false := by
      cases e : (run P s ω t).halted
      · rfl
      · rw [step_halted_of P ω _ e, e] at h; exact absurd h (by decide)
    rw [step_work P ω _ ht, ih ht]; ring

end DetANN.Thm11

-- ===== T11_PreEv =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma lt_two_pow_TE (L k : ℕ) : L * 2 ^ k < 2 ^ TE L k := by
  have h1 : L * 2 ^ k ≤ TE L k := by
    unfold TE
    have : L * 2 ^ k ≤ L * 2 ^ k * (1 + k) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact lt_of_le_of_lt h1 Nat.lt_two_pow_self

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_QryEv =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

variable (Q : Program)

lemma ev_run_at (st ex : ℕ) (hRel : Embeds Q (reloc ⟨st, 200, 200, 46, 50, ex⟩ (ev 0)) st) (k L : ℕ) (hL : 1 ≤ L) (ξ : Fin L → Fin (2 ^ k) → Bool) (z : EuclideanSpace ℝ (Fin (2 ^ k)))
    (nR nQ : ℕ) (hU : UsesBelow (ev 0) nR nQ) (Y RT bT : ℤ) (r : State) (hpc : r.core.pc = st)
    (hh : r.halted = false) (h46 : r.core.ptrs 46 = bT) (h200 : r.core.ptrs 200 = 0)
    (hL0 : r.integerMemory bT = L) (hd : r.integerMemory (bT + 1) = 2 ^ k)
    (hsg : ∀ (ℓ : Fin L) (r' : Fin (2 ^ k)),
      r.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r'))) = signOf (ξ ℓ r'))
    (hz : ∀ r' : Fin (2 ^ k), r.core.mem (bT + (-1 - (r' : ℤ))) = z r')
    (Xl : ℤ) (hlitX : LitBound (ev 0) Xl) (hX1 : 1 ≤ Xl) (hXY : Xl ≤ Y) (hbP : ∀ q < nQ, |r.core.ptrs (200 + q)| ≤ Y)
    (hbI : ∀ z, |z| ≤ RT → |r.integerMemory (bT + z)| ≤ Y) (hR : Y * 2 ^ TE L k ≤ RT) :
    ∃ t', (run Q r detTape t').core.pc = ex ∧ (run Q r detTape t').halted = false ∧
      (run Q r detTape t').work = r.work + t' ∧ t' ≤ 2 * TE L k ∧
      (∀ (j : Fin (2 ^ k)) (ℓ : Fin L),
        (run Q r detTape t').core.mem (bT + ((j : ℤ) * L + ℓ)) = signedBlocks (sylvester k) L ξ j z ℓ) ∧
      (∀ y, -RT ≤ y → y < 0 → (run Q r detTape t').core.mem (bT + y) = r.core.mem (bT + y)) ∧
      (run Q r detTape t').integerMemory bT = L ∧ (run Q r detTape t').integerMemory (bT + 1) = 2 ^ k ∧
      (∀ y, RT < |y - bT| → (run Q r detTape t').core.mem y = r.core.mem y ∧
        (run Q r detTape t').integerMemory y = r.integerMemory y) ∧
      (∀ q < nQ, |(run Q r detTape t').core.ptrs (200 + q)| ≤ Y * 2 ^ TE L k) ∧
      (∀ z, |z| ≤ RT → |(run Q r detTape t').integerMemory (bT + z)| ≤ Y * 2 ^ TE L k) ∧
      (∀ x, (∀ q < nQ, x ≠ 200 + q) → x ≠ 50 → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, x < 200 → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have hY1 : (1 : ℤ) ≤ Y := le_trans hX1 hXY
  have hTE : ((L * 2 ^ k : ℕ) : ℤ) < 2 ^ TE L k := by exact_mod_cast lt_two_pow_TE L k
  have hTR : (2 : ℤ) ^ TE L k ≤ RT := le_trans (by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (TE L k)]) hR
  have hR1 : (1 : ℤ) ≤ RT := le_trans (by have := pow_pos (by norm_num : (0 : ℤ) < 2) (TE L k); omega) hTR
  set v := virt r 200 200 nQ bT RT with hv
  have hb : r.core.ptrs (RelocParams.base ⟨st, 200, 200, 46, 50, ex⟩) = bT := h46
  -- the virtual run of `ev`
  obtain ⟨t, ht, e1, e2, e3, eN, eI⟩ := ev_signed_frame (ev 0) 0 (emb_self _) k L hL ξ z v rfl rfl
    (by simp only [hv, virt]; split_ifs <;> simp [h200])
    (by rw [hv, virt_im r _ _ _ _ _ 0 (by norm_num; linarith), add_zero, hL0])
    (by rw [hv, virt_im r _ _ _ _ _ 1 (by norm_num; linarith), hd])
    (fun ℓ r' => by rw [hv, virt_mem]; exact hsg ℓ r') (fun r' => by rw [hv, virt_mem]; exact hz r')
  have hRt : Y * 2 ^ t ≤ RT := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht)
    (by linarith)) hR
  -- the real run
  obtain ⟨t', hA, f1, f2, -, fP, fR⟩ := reloc_virt ⟨st, 200, 200, 46, 50, ex⟩ (ev 0) Q nR nQ Xl Y RT t r
    hRel (by show (46 : ℕ) ≠ 50; decide) (fun q _ => ⟨by show 200 + q ≠ 46; omega, by show 200 + q ≠ 50; omega⟩) hU
    hlitX hX1 hXY hpc hh hbP (by rw [hb]; exact hbI) hRt (by rw [hb]; exact e1)
  rw [hb] at hA
  obtain ⟨aR, aQ, aB, aM, aI, aMo, aIo, aC, aW⟩ := hA
  simp only [virtFrame] at aM aI aMo aIo aW
  have hB := bounded_run (ev 0) detTape Y v (virt_bounded r _ _ _ _ _ Y (by linarith) hbP hbI)
    (fun q c h => le_trans (hlitX q c h) hXY) hY1 t
  have hYt : Y * 2 ^ t ≤ Y * 2 ^ TE L k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht) (by linarith)
  have hw := run_work Q r detTape t' f2
  refine ⟨t', f1, f2, hw, ?_, fun j ℓ => ?_, fun y hy1 hy2 => ?_, ?_, ?_, fun y hy => ⟨aMo y hy, aIo y hy⟩,
    fun q hq => ?_, fun z hz => ?_, fun x hx h50 => fP x (fun q hq => hx q hq) h50,
    fun x hx => fR x (fun i _ => by show x ≠ 200 + i; omega)⟩
  · rw [hw, e2, virt_work] at aW; unfold TE; omega
  · have hj : (0 : ℤ) ≤ (j : ℤ) * L + ℓ := by positivity
    have hjl : (j : ℤ) * L + ℓ < ((L * 2 ^ k : ℕ) : ℤ) := by
      have : (j : ℕ) * L + ℓ < L * 2 ^ k := by
        have := j.isLt; have := ℓ.isLt
        calc (j : ℕ) * L + ℓ < (j : ℕ) * L + L := by omega
          _ = ((j : ℕ) + 1) * L := by ring
          _ ≤ 2 ^ k * L := Nat.mul_le_mul_right _ (by omega)
          _ = L * 2 ^ k := by ring
      exact_mod_cast this
    have := aM ((j : ℤ) * L + ℓ) (by rw [abs_of_nonneg hj]; linarith)
    rw [this, e3 j ℓ]
  · have := aM y (abs_le.2 ⟨hy1, by linarith⟩)
    rw [this, eN y hy2, hv, virt_mem]
  · have := aI 0 (by norm_num; linarith)
    rw [add_zero] at this
    rw [this, eI 0 (by norm_num), hv, virt_im r _ _ _ _ _ 0 (by norm_num; linarith), add_zero, hL0]
  · have := aI 1 (by norm_num; linarith)
    rw [this, eI 1 (by norm_num), hv, virt_im r _ _ _ _ _ 1 (by norm_num; linarith), hd]
  · rw [aQ q hq]; exact le_trans (hB.1 q) hYt
  · have := aI z hz
    rw [this]; exact le_trans (hB.2 z) hYt

end DetANN.Thm11

-- ===== T11_Uses =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma usesBelow_app {A B : Program} {nR nQ : ℕ} (hA : UsesBelow A nR nQ) (hB : UsesBelow B nR nQ) :
    UsesBelow (A ++ B) nR nQ :=
  fun ins h => (List.mem_append.1 h).elim (hA ins) (hB ins)

lemma ub_fw (off : ℕ) : UsesBelow (fw off) 5 22 := by
  intro ins hins; unfold fw at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_evA (off : ℕ) : UsesBelow (evA off) 5 22 := by
  intro ins hins; unfold evA at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_evB (off : ℕ) : UsesBelow (evB off) 5 22 := by
  intro ins hins; unfold evB at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_ev (off : ℕ) : UsesBelow (ev off) 5 22 := by
  unfold ev; exact usesBelow_app (usesBelow_app (ub_evA off) (ub_fw _)) (ub_evB off)

end DetANN.Thm11

-- ===== T11_QryHead =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP
  DetANN.Supplement.Thm32

lemma qs_mem_q {d : ℕ} (s : State) (q : EuclideanSpace ℝ (Fin d)) (c : ℕ) (hc : c < d) :
    (queryState d s q).core.mem (-1 - c) = q ⟨c, hc⟩ := by
  simp only [queryState]
  rw [dif_pos ⟨by omega, by rw [show (-1 : ℤ) - (-1 - (c : ℤ)) = c by ring]; simpa using hc⟩]
  exact congrArg (fun i : Fin d => q i) (Fin.ext (by simp [show (-1 : ℤ) - (-1 - (c : ℤ)) = c by ring]))

lemma qs_mem_far {d : ℕ} (s : State) (q : EuclideanSpace ℝ (Fin d)) (z : ℤ) (hz : 0 ≤ z) :
    (queryState d s q).core.mem z = s.core.mem z := by
  simp only [queryState]; rw [dif_neg (fun h => by omega)]

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)

include hE

lemma outer_qry_head (k L : ℕ) (hL : 1 ≤ L) (ξ : Fin L → Fin (2 ^ k) → Bool) (d n : ℕ) (hn : 2 ≤ n)
    (hd : d ≤ 2 ^ k) (s : State) (q : EuclideanSpace ℝ (Fin d)) (bT RT X i6 i7 i8 i10 i11 i12 i13 i14 : ℤ)
    (h15 : 15 ≤ bT - RT) (hRT : 0 ≤ RT)
    (f0 : s.integerMemory 0 = n) (f3 : s.integerMemory 3 = d) (f4 : s.integerMemory 4 = ((2 ^ k : ℕ) : ℤ))
    (f5 : s.integerMemory 5 = L) (f6 : s.integerMemory 6 = i6) (f7 : s.integerMemory 7 = i7)
    (f8 : s.integerMemory 8 = i8) (f9 : s.integerMemory 9 = bT) (f10 : s.integerMemory 10 = i10)
    (f11 : s.integerMemory 11 = i11) (f12 : s.integerMemory 12 = i12) (f13 : s.integerMemory 13 = i13)
    (f14 : s.integerMemory 14 = i14)
    (hL0 : s.integerMemory bT = L) (hd2 : s.integerMemory (bT + 1) = ((2 ^ k : ℕ) : ℤ))
    (hsg : ∀ (ℓ : Fin L) (r : Fin (2 ^ k)),
      s.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r))) = signOf (ξ ℓ r))
    (hz0 : ∀ r : ℕ, d ≤ r → r < 2 ^ k → s.core.mem (bT + (-1 - (r : ℤ))) = 0)
    (hlitX : LitBound (ev 0) X) (hX1 : 1 ≤ X) (hbI : ∀ z, |z| ≤ RT → |s.integerMemory (bT + z)| ≤ X)
    (hR : X * 2 ^ TE L k ≤ RT) :
    ∃ u, u ≤ 8 * d + 2 * TE L k + 35 ∧ (run Q (queryState d s q) detTape u).core.pc = 202 ∧
      (run Q (queryState d s q) detTape u).halted = false ∧ (run Q (queryState d s q) detTape u).work = u ∧
      (run Q (queryState d s q) detTape u).core.ptrs 0 = 0 ∧ (run Q (queryState d s q) detTape u).core.ptrs 1 = 1 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 4 = d ∧
      (run Q (queryState d s q) detTape u).core.ptrs 5 = ((2 ^ k : ℕ) : ℤ) ∧
      (run Q (queryState d s q) detTape u).core.ptrs 8 = i7 ∧ (run Q (queryState d s q) detTape u).core.ptrs 15 = i14 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 23 = 0 ∧ (run Q (queryState d s q) detTape u).core.ptrs 37 = i12 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 40 = i13 ∧ (run Q (queryState d s q) detTape u).core.ptrs 46 = bT ∧
      (run Q (queryState d s q) detTape u).core.ptrs 51 = L ∧ (run Q (queryState d s q) detTape u).core.ptrs 58 = i11 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 59 = i10 ∧ (run Q (queryState d s q) detTape u).core.ptrs 63 = 1 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 300 = 0 ∧ (run Q (queryState d s q) detTape u).core.regs 1 = 0 ∧
      (∀ (j : Fin (2 ^ k)) (l : Fin L), (run Q (queryState d s q) detTape u).core.mem (bT + ((j : ℤ) * L + l)) =
        signedBlocks (sylvester k) L ξ j (padVec (2 ^ k) q) l) ∧
      (∀ z, RT < |z - bT| → (run Q (queryState d s q) detTape u).core.mem z = (queryState d s q).core.mem z ∧
        (run Q (queryState d s q) detTape u).integerMemory z = s.integerMemory z) := by
  set S := queryState d s q with hS
  have hSpc : S.core.pc = 0 := rfl
  have hSh : S.halted = false := rfl
  have hSw : S.work = 0 := rfl
  have hSp : ∀ x, S.core.ptrs x = 0 := fun _ => rfl
  have hSr : ∀ x, S.core.regs x = 0 := fun _ => rfl
  have hSi : S.integerMemory = s.integerMemory := rfl
  have hbT : (d : ℤ) < bT := by
    have : (d : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hd
    have h2 : ((2 ^ k : ℕ) : ℤ) ≤ 2 ^ TE L k := by
      have := lt_two_pow_TE L k; push_cast at this ⊢
      have h1 : (2 : ℤ) ^ k ≤ (L : ℤ) * 2 ^ k := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hL)
      exact_mod_cast (show ((2 ^ k : ℕ) : ℤ) ≤ ((2 ^ TE L k : ℕ) : ℤ) by push_cast; linarith [this])
    have h3 : (2 : ℤ) ^ TE L k ≤ RT := le_trans (le_mul_of_one_le_left (by positivity) hX1) hR
    push_cast at this h2; linarith
  have hTEn : (L + 1) * 2 ^ k < 2 ^ TE L k := by
    have hP : 2 ^ k ≤ L * 2 ^ k := Nat.le_mul_of_pos_left _ hL
    have h1 : L * 2 ^ k ≤ L * 2 ^ k * (1 + k) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (L + 1) * 2 ^ k ≤ TE L k := by unfold TE; rw [Nat.add_mul, one_mul]; omega
    exact lt_of_le_of_lt h2 Nat.lt_two_pow_self
  have hbig : ((L : ℤ) + 1) * 2 ^ k ≤ RT := by
    have h2 : (2 : ℤ) ^ TE L k ≤ RT := le_trans (le_mul_of_one_le_left (by positivity) hX1) hR
    have h3 : (((L + 1) * 2 ^ k : ℕ) : ℤ) < ((2 ^ TE L k : ℕ) : ℤ) := by exact_mod_cast hTEn
    push_cast at h3; linarith
  have hk2 : (2 : ℤ) ^ k ≤ ((L : ℤ) + 1) * 2 ^ k :=
    le_mul_of_one_le_left (by positivity) (by linarith [(by positivity : (0 : ℤ) ≤ L)])
  have h2k : ∀ r : Fin (2 ^ k), ((r : ℕ) : ℤ) < 2 ^ k := fun r => by
    have : ((r : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast r.2
    push_cast at this; exact this
  -- init
  obtain ⟨a1, a2, a1', a3, a4, a5, a7, a8, a15, -, a36, a38, a40, a46, a51, a52, a57, a58, aP, aR, aM, aI, aW, -⟩ :=
    q_init Q c0 Cb K Cp X3 hE n d ((2 ^ k : ℕ) : ℤ) L i6 i7 i8 bT i10 i11 i12 i13 i14 S hSpc hSh (hSp 0)
      (by rw [hSi, f0]) (by rw [hSi, f3]) (by rw [hSi, f4]) (by rw [hSi, f5]) (by rw [hSi, f6]) (by rw [hSi, f7])
      (by rw [hSi, f8]) (by rw [hSi, f9]) (by rw [hSi, f10]) (by rw [hSi, f11]) (by rw [hSi, f12]) (by rw [hSi, f13])
      (by rw [hSi, f14]) (by exact_mod_cast hn)
  set s1 := run Q S detTape 28 with hs1
  have P1 : ∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 15 → x ≠ 20 → x ≠ 36 → x ≠ 38 → x ≠ 40 →
      x ≠ 46 → x ≠ 51 → x ≠ 52 → x ≠ 57 → x ≠ 58 → s1.core.ptrs x = 0 := fun x h1 h3 h4 h5 h7 h8 h15 h20 h36 h38 h40 h46 h51 h52 h57 h58 =>
    (aP x h1 h3 h4 h5 h7 h8 h15 h20 h36 h38 h40 h46 h51 h52 h57 h58).trans (hSp x)
  have p10 : s1.core.ptrs 0 = 0 := P1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- copy q
  let xq : ℕ → ℝ := fun c => if h : c < d then q ⟨c, h⟩ else 0
  obtain ⟨u2, hu2, b1, b2, b3, bM, bO, bI, b200, b38, bP, bR⟩ := qq_loop Q c0 Cb K Cp X3 hE d bT xq hbT s1 a1 a2 p10 a1' a4 a38 a46
    (fun c hc => by rw [aM, qs_mem_q s q c hc]; simp [xq, hc])
  set s2 := run Q s1 detTape u2 with hs2
  -- the walk window holds the signs and the padded query
  have hW2 : ∀ z, z < bT - (d : ℤ) - 1 + 1 - 1 → z < bT - d → s2.core.mem z = S.core.mem z := by
    intro z _ hz; rw [bO z (fun c hc h => by omega), aM]
  have ev := ev_run_at Q 37 197 (emb_trans hE (emb_ev_q c0 Cb K Cp X3)) k L hL ξ (padVec (2 ^ k) q) 5 22 (ub_ev 0)
    X RT bT s2 b1 b2 (by rw [bP 46 (by norm_num) (by norm_num) (by norm_num), a46]) b200
    (by rw [bI, aI, hSi, hL0]) (by rw [bI, aI, hSi, hd2]; push_cast; ring)
    (fun ℓ r => by
      have h1 : (0 : ℤ) ≤ (ℓ : ℤ) * 2 ^ k := by positivity
      have h2 : (d : ℤ) ≤ 2 ^ k := by exact_mod_cast hd
      have h3 : ((ℓ : ℕ) : ℤ) * 2 ^ k + 2 ^ k ≤ (L : ℤ) * 2 ^ k := by
        have := mul_le_mul_of_nonneg_right (show ((ℓ : ℕ) : ℤ) + 1 ≤ L by exact_mod_cast ℓ.2) (by positivity : (0 : ℤ) ≤ 2 ^ k)
        linarith
      have h4 : ((r : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast r.2
      rw [bO _ (fun c hc h => by
          have : (c : ℤ) < d := by exact_mod_cast hc
          have : (0 : ℤ) ≤ (r : ℕ) := by positivity
          linarith), aM, qs_mem_far s q _ (by linarith)]
      exact hsg ℓ r)
    (fun r => by
      by_cases hr : (r : ℕ) < d
      · rw [show bT + (-1 - ((r : ℕ) : ℤ)) = bT - 1 - ((r : ℕ) : ℤ) by ring, bM r hr]
        simp [xq, hr, padVec]
      · rw [bO _ (fun c hc h => by
            have : (c : ℤ) < d := by exact_mod_cast hc
            have : (d : ℤ) ≤ (r : ℕ) := by exact_mod_cast not_lt.1 hr
            linarith), aM, qs_mem_far s q _ (by linarith [h2k r, hk2])]
        rw [hz0 r (not_lt.1 hr) r.2]; simp [padVec, hr])
    X hlitX hX1 le_rfl
    (fun q' hq' => by
      rcases Nat.eq_zero_or_pos q' with rfl | hq0
      · rw [b200]; simp; linarith
      · rw [bP _ (by omega) (by omega) (by omega)]
        rw [P1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp; linarith)
    (fun z hz => by rw [bI, aI, hSi]; exact hbI z hz) hR
  obtain ⟨u3, c1, c2, c3, hu3, cB, -, -, -, cF, -, -, cP, cR⟩ := ev
  set s3 := run Q s2 detTape u3 with hs3
  obtain ⟨d1, d2, d23, d37, d59, d63, -, dP, dR, dM, dI, dW, -⟩ :=
    q_post_ev Q c0 Cb K Cp X3 hE s3 c1 c2
      (by rw [cP 0 (fun q _ => by omega) (by norm_num), bP 0 (by norm_num) (by norm_num) (by norm_num), p10])
      (by rw [cP 1 (fun q _ => by omega) (by norm_num), bP 1 (by norm_num) (by norm_num) (by norm_num), a1'])
  set s4 := run Q s3 detTape 5 with hs4
  have ch : ∀ x, (∀ q' < 22, x ≠ 200 + q') → x ≠ 50 → x ≠ 20 → x ≠ 38 → x ≠ 23 → x ≠ 37 → x ≠ 59 → x ≠ 63 →
      x ≠ 64 → s4.core.ptrs x = s1.core.ptrs x := by
    intro x h2 h50 h20 h38 h23 h37 h59 h63 h64
    rw [dP x h23 h37 h59 h63 h64, cP x h2 h50, bP x h20 h38 (h2 0 (by norm_num))]
  refine ⟨28 + u2 + u3 + 5, by omega, ?_⟩
  have hrun : run Q S detTape (28 + u2 + u3 + 5) = s4 := by rw [run_add, run_add, run_add]
  rw [hrun]
  refine ⟨d1, d2, by rw [dW, c3, b3, aW, hSw], ?_, ?_, ?_, ?_, ?_, ?_, d23, ?_, ?_, ?_, ?_, ?_, ?_, d63, ?_, ?_, ?_, ?_⟩
  · rw [ch 0 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), p10]
  · rw [ch 1 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1']
  · rw [ch 4 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a4]
  · rw [ch 5 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a5]
  · rw [ch 8 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a8]
  · rw [ch 15 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a15]
  · rw [d37, cP 36 (fun _ _ => by omega) (by norm_num), bP 36 (by norm_num) (by norm_num) (by norm_num), a36]
  · rw [ch 40 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a40]
  · rw [ch 46 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a46]
  · rw [ch 51 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a51]
  · rw [ch 58 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a58]
  · rw [d59, cP 57 (fun _ _ => by omega) (by norm_num), bP 57 (by norm_num) (by norm_num) (by norm_num), a57]
  · rw [ch 300 (fun _ _ => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact P1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [dR, cR 1 (by norm_num), bR 1 (by norm_num), aR, hSr]
  · intro j l; rw [dM]; exact cB j l
  · intro z hz
    obtain ⟨m1, m2⟩ := cF z hz
    have hne : ∀ c : ℕ, c < d → z ≠ bT - 1 - c := by
      intro c hc h
      have : (c : ℤ) < d := by exact_mod_cast hc
      rw [h, show bT - 1 - (c : ℤ) - bT = -(1 + c) by ring, abs_neg, abs_of_nonneg (by positivity)] at hz
      have h2 : (2 : ℤ) ^ TE L k ≤ RT := le_trans (le_mul_of_one_le_left (by positivity) hX1) hR
      have h3 : ((L * 2 ^ k : ℕ) : ℤ) < 2 ^ TE L k := by exact_mod_cast lt_two_pow_TE L k
      have h4 : (d : ℤ) ≤ ((L * 2 ^ k : ℕ) : ℤ) := by
        exact_mod_cast le_trans hd (Nat.le_mul_of_pos_left _ hL)
      linarith

    exact ⟨by rw [dM, m1, bO z hne, aM], by rw [dI, m2, bI, aI, hSi]⟩

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_qry_head := @DetANN.Thm11.outer_qry_head
