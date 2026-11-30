-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_phase_b
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T10:09:21.85267+00:00
-- url     : https://prove2.me/submissions/24e21dce-fd11-436f-b30d-eb75069e5615

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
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
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy
import Theorems.hex_21.hex_58.Thm_PNormRegLib_step_eq_exec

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

-- ===== PP_Prog =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth

/-- The child blocks and their lengths. -/
structure Blocks where
  med : ℕ → Program
  comps : ℕ → Program
  build : ℕ → Program
  bal : ℕ → Program
  Lm : ℕ
  Lc : ℕ
  Lb : ℕ
  Lbal : ℕ

namespace Blocks

/-- Offset of piece 1. -/
def o1 (B : Blocks) : ℕ := 39

/-- Offset of piece 2. -/
def o2 (B : Blocks) : ℕ := 39 + 14

/-- Offset of piece 3. -/
def o3 (B : Blocks) : ℕ := 39 + 14 + 58

end Blocks

end DetANN.HPIM.PP

-- ===== PP_Basic =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN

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

variable (B : Blocks)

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

lemma len_fw (off : ℕ) : (fw off).length = 23 := rfl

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

lemma len_pre (q : ℚ) : (pre q 0).length = 407 := by
  have a : (preA q 0).length = 41 := rfl
  have b0 : (preB0 q 0).length = 51 := rfl
  have b1 : (preB1 q 0).length = 73 := rfl
  have b2 : (preB2 q 0).length = 53 := rfl
  have b3 : (preB3 q 0).length = 41 := rfl
  have b4 : (preB4 q 0).length = 48 := rfl
  have b5 : (preB5 q 0).length = 67 := rfl
  have b6 : (preB6 q 0).length = 10 := rfl
  simp only [pre, List.length_append, a, b0, b1, b2, b3, b4, b5, b6, len_fw]

lemma len_reloc_pre {p : RelocParams} {q : ℚ} : (reloc p (pre q 0)).length = 814 := by
  rw [len_reloc, len_pre]

lemma len_opre0 (c0 Cb K Cp X3 : ℕ) : (opre0 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre1 (c0 Cb K Cp X3 : ℕ) : (opre1 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre2 (c0 Cb K Cp X3 : ℕ) : (opre2 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre3 (c0 Cb K Cp X3 : ℕ) : (opre3 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre4 (c0 Cb K Cp X3 : ℕ) : (opre4 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre5 (c0 Cb K Cp X3 : ℕ) : (opre5 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre6 (c0 Cb K Cp X3 : ℕ) : (opre6 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre7 (c0 Cb K Cp X3 : ℕ) : (opre7 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre8 (c0 Cb K Cp X3 : ℕ) : (opre8 c0 Cb K Cp X3).length = 5 := rfl

lemma len_opre9 (c0 Cb K Cp X3 : ℕ) : (opre9 c0 Cb K Cp X3).length = 60 := rfl

lemma emb_opre9 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre9 c0 Cb K Cp X3) 1299 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h)))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_reloc_pre, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre10 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre10 c0 Cb K Cp X3) 1359 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (h))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_opre9, len_reloc_pre, Nat.zero_add, Nat.reduceAdd] using h2

end DetANN.Thm11

-- ===== T11_Loop =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

lemma f11_refl (Wp Wr : Finset ℕ) (Wm Wi : ℤ → Prop) (s : State) : F11 Wp Wr Wm Wi s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma f11_trans {Wp Wr : Finset ℕ} {Wm Wi : ℤ → Prop} {s1 s2 s3 : State} (h1 : F11 Wp Wr Wm Wi s1 s2)
    (h2 : F11 Wp Wr Wm Wi s2 s3) : F11 Wp Wr Wm Wi s1 s3 :=
  ⟨fun y hy => (h2.1 y hy).trans (h1.1 y hy), fun y hy => (h2.2.1 y hy).trans (h1.2.1 y hy),
    fun z hz => (h2.2.2.1 z hz).trans (h1.2.2.1 z hz), fun z hz => (h2.2.2.2 z hz).trans (h1.2.2.2 z hz)⟩

lemma f11_mono {Wp Wr Wp' Wr' : Finset ℕ} {Wm Wi Wm' Wi' : ℤ → Prop} {s s' : State}
    (h : F11 Wp Wr Wm Wi s s') (hp : Wp ⊆ Wp') (hr : Wr ⊆ Wr') (hm : ∀ z, Wm z → Wm' z)
    (hi : ∀ z, Wi z → Wi' z) : F11 Wp' Wr' Wm' Wi' s s' :=
  ⟨fun y hy => h.1 y (fun e => hy (hp e)), fun y hy => h.2.1 y (fun e => hy (hr e)),
    fun z hz => h.2.2.1 z (fun e => hz (hm z e)), fun z hz => h.2.2.2 z (fun e => hz (hi z e))⟩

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

-- ===== T11_RelocF =====
open PNormReg PNormRegLib SmaleNinth DetANN

namespace T11RelocFAux

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = run P (step P ω s) ω t := by
  simp only [run, Function.iterate_succ_apply]

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (t u : ℕ) :
    run P s ω (t + u) = run P (run P s ω u) ω t := by
  simp only [run, Function.iterate_add_apply]

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

end T11RelocFAux

-- ===== T11_PreSegB =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- `L := I[b_T]`, the number of blocks. -/
lemma mm_init (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (Lv : ℤ) (s : State)
    (hpc : s.core.pc = 1299) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 46) = Lv) :
    (run Q s detTape 3).core.pc = 1302 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 9 = 0 ∧
      (run Q s detTape 3).core.ptrs 51 = Lv ∧
      (run Q s detTape 3).core.ptrs 52 = 0 ∧
      (∀ x, x ≠ 9 → x ≠ 51 → x ≠ 52 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 46 → im z = Lv := fun z hz => hz ▸ fi0
  rw [hpc]
  rw [run_exec_at (i := 0) hS1299 rfl rfl rfl, cw_exec_at (i := 0) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0]
  rw [run_exec_at (i := 1) hS1299 rfl rfl rfl, cw_exec_at (i := 1) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS1299 rfl rfl rfl, cw_exec_at (i := 2) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma mm_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1302) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 8) :
    (run Q s detTape 4).core.pc = 1302 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 4).core.ptrs 52 = s.core.ptrs 52 + s.core.ptrs 51 ∧
      (∀ x, x ≠ 9 → x ≠ 52 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 3) hS1299 rfl rfl rfl, cw_exec_at (i := 3) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS1299 rfl rfl rfl, cw_exec_at (i := 4) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 5) hS1299 rfl rfl rfl, cw_exec_at (i := 5) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS1299 rfl rfl rfl, cw_exec_at (i := 6) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `m = 16^ℓ L`; start the multiples table. -/
lemma mm_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1302) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 8 ≤ s.core.ptrs 9) :
    (run Q s detTape 3).core.pc = 1308 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 9 = 0 ∧
      (run Q s detTape 3).core.ptrs 16 = 0 ∧
      (∀ x, x ≠ 9 → x ≠ 16 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 3) hS1299 rfl rfl rfl, cw_exec_at (i := 3) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS1299 rfl rfl rfl, cw_exec_at (i := 7) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS1299 rfl rfl rfl, cw_exec_at (i := 8) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma wlt_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1308) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 5) :
    (run Q s detTape 6).core.pc = 1308 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 6).core.ptrs 16 = s.core.ptrs 16 + s.core.ptrs 51 ∧
      (run Q s detTape 6).core.ptrs 20 = s.core.ptrs 40 + s.core.ptrs 9 ∧
      (∀ x, x ≠ 9 → x ≠ 16 → x ≠ 20 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory (s.core.ptrs 40 + s.core.ptrs 9) = s.core.ptrs 16 ∧
      (∀ z, z ≠ s.core.ptrs 40 + s.core.ptrs 9 → (run Q s detTape 6).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      ∀ c ∈ cellsWritten Q s 6, c = (false, s.core.ptrs 40 + s.core.ptrs 9) := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 9) hS1299 rfl rfl rfl, cw_exec_at (i := 9) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS1299 rfl rfl rfl, cw_exec_at (i := 10) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 11) hS1299 rfl rfl rfl, cw_exec_at (i := 11) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS1299 rfl rfl rfl, cw_exec_at (i := 12) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS1299 rfl rfl rfl, cw_exec_at (i := 13) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS1299 rfl rfl rfl, cw_exec_at (i := 14) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

/-- `Y₃` and the reals of `B₃`. -/
lemma wlt_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1308) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 9) :
    (run Q s detTape 15).core.pc = 1328 ∧
      (run Q s detTape 15).halted = false ∧
      (run Q s detTape 15).core.ptrs 9 = 0 ∧
      (run Q s detTape 15).core.ptrs 12 = (X3 : ℤ) ∧
      (run Q s detTape 15).core.ptrs 53 = s.core.ptrs 3 + s.core.ptrs 52 + (X3 : ℤ) + 1 ∧
      (run Q s detTape 15).core.ptrs 54 = (K : ℤ) ∧
      (∀ x, x ≠ 9 → x ≠ 12 → x ≠ 53 → x ≠ 54 → (run Q s detTape 15).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 15).core.regs 3 = ((Cb : ℕ) : ℝ) ∧
      (run Q s detTape 15).core.regs 9 = (((s.core.ptrs 3 : ℤ)) : ℝ) ∧
      (run Q s detTape 15).core.regs 13 = (1 : ℝ) ∧
      (run Q s detTape 15).core.regs 17 = (((s.core.ptrs 52 : ℤ)) : ℝ) ∧
      (run Q s detTape 15).core.regs 18 = ((((s.core.ptrs 3 : ℤ)) : ℝ) + (((s.core.ptrs 52 : ℤ)) : ℝ)) ∧
      (run Q s detTape 15).core.regs 19 = (((Cb : ℕ) : ℝ) / s.core.regs 4) ∧
      (run Q s detTape 15).core.regs 20 = ((((s.core.ptrs 3 : ℤ)) : ℝ) / s.core.regs 4) ∧
      (run Q s detTape 15).core.regs 21 = (((((s.core.ptrs 3 : ℤ)) : ℝ) + (((s.core.ptrs 52 : ℤ)) : ℝ)) * ((((s.core.ptrs 3 : ℤ)) : ℝ) / s.core.regs 4)) ∧
      (∀ x, x ≠ 3 → x ≠ 9 → x ≠ 13 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → (run Q s detTape 15).core.regs x = s.core.regs x) ∧
      (run Q s detTape 15).core.mem = s.core.mem ∧
      (run Q s detTape 15).integerMemory = s.integerMemory ∧
      (run Q s detTape 15).work = s.work + 15 ∧
      cellsWritten Q s 15 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 9) hS1299 rfl rfl rfl, cw_exec_at (i := 9) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS1299 rfl rfl rfl, cw_exec_at (i := 15) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS1299 rfl rfl rfl, cw_exec_at (i := 16) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS1299 rfl rfl rfl, cw_exec_at (i := 17) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS1299 rfl rfl rfl, cw_exec_at (i := 18) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS1299 rfl rfl rfl, cw_exec_at (i := 19) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS1299 rfl rfl rfl, cw_exec_at (i := 20) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS1299 rfl rfl rfl, cw_exec_at (i := 21) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS1299 rfl rfl rfl, cw_exec_at (i := 22) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 23) hS1299 rfl rfl rfl, cw_exec_at (i := 23) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS1299 rfl rfl rfl, cw_exec_at (i := 24) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS1299 rfl rfl rfl, cw_exec_at (i := 25) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS1299 rfl rfl rfl, cw_exec_at (i := 26) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS1299 rfl rfl rfl, cw_exec_at (i := 27) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 28) hS1299 rfl rfl rfl, cw_exec_at (i := 28) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma b3k_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1328) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 54) :
    (run Q s detTape 3).core.pc = 1331 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 55 = 0 ∧
      (∀ x, x ≠ 55 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs 13 = (s.core.regs 13 * s.core.regs 21) ∧
      (∀ x, x ≠ 13 → (run Q s detTape 3).core.regs x = s.core.regs x) ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 29) hS1299 rfl rfl rfl, cw_exec_at (i := 29) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS1299 rfl rfl rfl, cw_exec_at (i := 30) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS1299 rfl rfl rfl, cw_exec_at (i := 31) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma b3m_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1331) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 55 < s.core.ptrs 52) :
    (run Q s detTape 4).core.pc = 1331 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 55 = s.core.ptrs 55 + 1 ∧
      (∀ x, x ≠ 55 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs 13 = (s.core.regs 13 * s.core.regs 19) ∧
      (∀ x, x ≠ 13 → (run Q s detTape 4).core.regs x = s.core.regs x) ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 32) hS1299 rfl rfl rfl, cw_exec_at (i := 32) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS1299 rfl rfl rfl, cw_exec_at (i := 33) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS1299 rfl rfl rfl, cw_exec_at (i := 34) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 35) hS1299 rfl rfl rfl, cw_exec_at (i := 35) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma b3m_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1331) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 52 ≤ s.core.ptrs 55) :
    (run Q s detTape 3).core.pc = 1328 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (∀ x, x ≠ 9 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 32) hS1299 rfl rfl rfl, cw_exec_at (i := 32) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 36) hS1299 rfl rfl rfl, cw_exec_at (i := 36) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS1299 rfl rfl rfl, cw_exec_at (i := 37) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `B₃`. -/
lemma b3k_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1328) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 54 ≤ s.core.ptrs 9) :
    (run Q s detTape 9).core.pc = 1345 ∧
      (run Q s detTape 9).halted = false ∧
      (run Q s detTape 9).core.ptrs 44 = 1 ∧
      (∀ x, x ≠ 44 → (run Q s detTape 9).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 9).core.regs 3 = ((Cp : ℕ) : ℝ) ∧
      (run Q s detTape 9).core.regs 14 = ((((Cp : ℕ) : ℝ) * s.core.regs 13) + ((((s.core.regs 17 * s.core.regs 17) * s.core.regs 20) * s.core.regs 20) * ((Cp : ℕ) : ℝ))) ∧
      (run Q s detTape 9).core.regs 15 = ((((s.core.regs 17 * s.core.regs 17) * s.core.regs 20) * s.core.regs 20) * ((Cp : ℕ) : ℝ)) ∧
      (∀ x, x ≠ 3 → x ≠ 14 → x ≠ 15 → (run Q s detTape 9).core.regs x = s.core.regs x) ∧
      (run Q s detTape 9).core.mem = s.core.mem ∧
      (run Q s detTape 9).integerMemory = s.integerMemory ∧
      (run Q s detTape 9).work = s.work + 9 ∧
      cellsWritten Q s 9 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 29) hS1299 rfl rfl rfl, cw_exec_at (i := 29) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS1299 rfl rfl rfl, cw_exec_at (i := 38) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 39) hS1299 rfl rfl rfl, cw_exec_at (i := 39) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS1299 rfl rfl rfl, cw_exec_at (i := 40) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 41) hS1299 rfl rfl rfl, cw_exec_at (i := 41) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS1299 rfl rfl rfl, cw_exec_at (i := 42) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS1299 rfl rfl rfl, cw_exec_at (i := 43) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS1299 rfl rfl rfl, cw_exec_at (i := 44) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS1299 rfl rfl rfl, cw_exec_at (i := 45) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma tb1_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1345) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : ¬ (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ≤ 0) :
    (run Q s detTape 5).core.pc = 1345 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 44 = 2 * s.core.ptrs 44 ∧
      (∀ x, x ≠ 44 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 8 = (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ∧
      (run Q s detTape 5).core.regs 12 = (((s.core.ptrs 44 : ℤ)) : ℝ) ∧
      (∀ x, x ≠ 8 → x ≠ 12 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 46) hS1299 rfl rfl rfl, cw_exec_at (i := 46) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS1299 rfl rfl rfl, cw_exec_at (i := 47) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS1299 rfl rfl rfl, cw_exec_at (i := 48) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS1299 rfl rfl rfl, cw_exec_at (i := 49) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS1299 rfl rfl rfl, cw_exec_at (i := 50) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma tb1_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1345) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ≤ 0) :
    (run Q s detTape 5).core.pc = 1352 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 9 = 0 ∧
      (run Q s detTape 5).core.ptrs 56 = s.core.ptrs 53 ∧
      (∀ x, x ≠ 9 → x ≠ 56 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 8 = (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ∧
      (run Q s detTape 5).core.regs 12 = (((s.core.ptrs 44 : ℤ)) : ℝ) ∧
      (∀ x, x ≠ 8 → x ≠ 12 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 46) hS1299 rfl rfl rfl, cw_exec_at (i := 46) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS1299 rfl rfl rfl, cw_exec_at (i := 47) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS1299 rfl rfl rfl, cw_exec_at (i := 48) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS1299 rfl rfl rfl, cw_exec_at (i := 51) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS1299 rfl rfl rfl, cw_exec_at (i := 52) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma rd1_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1352) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 44) :
    (run Q s detTape 4).core.pc = 1352 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 4).core.ptrs 56 = 2 * s.core.ptrs 56 ∧
      (∀ x, x ≠ 9 → x ≠ 56 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 53) hS1299 rfl rfl rfl, cw_exec_at (i := 53) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 54) hS1299 rfl rfl rfl, cw_exec_at (i := 54) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 55) hS1299 rfl rfl rfl, cw_exec_at (i := 55) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 56) hS1299 rfl rfl rfl, cw_exec_at (i := 56) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `b₀`, `2R₃ + 1`. -/
lemma rd1_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1352) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 44 ≤ s.core.ptrs 9) :
    (run Q s detTape 8).core.pc = 1363 ∧
      (run Q s detTape 8).halted = false ∧
      (run Q s detTape 8).core.ptrs 23 = 0 ∧
      (run Q s detTape 8).core.ptrs 57 = s.core.ptrs 46 + s.core.ptrs 45 + s.core.ptrs 56 + 1 ∧
      (run Q s detTape 8).core.ptrs 58 = 2 * s.core.ptrs 56 + 1 ∧
      (run Q s detTape 8).core.ptrs 59 = s.core.ptrs 46 + s.core.ptrs 45 + s.core.ptrs 56 + 1 ∧
      (∀ x, x ≠ 23 → x ≠ 57 → x ≠ 58 → x ≠ 59 → (run Q s detTape 8).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 8).core.regs = s.core.regs ∧
      (run Q s detTape 8).core.mem = s.core.mem ∧
      (run Q s detTape 8).integerMemory = s.integerMemory ∧
      (run Q s detTape 8).work = s.work + 8 ∧
      cellsWritten Q s 8 = ∅ := by
  have hS1299 := emb_trans hE (emb_opre9 c0 Cb K Cp X3)
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 53) hS1299 rfl rfl rfl, cw_exec_at (i := 53) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 57) hS1299 rfl rfl rfl, cw_exec_at (i := 57) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 58) hS1299 rfl rfl rfl, cw_exec_at (i := 58) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 59) hS1299 rfl rfl rfl, cw_exec_at (i := 59) hS1299 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 0) hS1359 rfl rfl rfl, cw_exec_at (i := 0) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS1359 rfl rfl rfl, cw_exec_at (i := 1) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS1359 rfl rfl rfl, cw_exec_at (i := 2) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS1359 rfl rfl rfl, cw_exec_at (i := 3) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- The header of `W_v`: `δ`, `n`, `m`. -/
lemma hd_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1363) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 23 < s.core.ptrs 5) :
    (run Q s detTape 8).core.pc = 1363 ∧
      (run Q s detTape 8).halted = false ∧
      (run Q s detTape 8).core.ptrs 20 = s.core.ptrs 59 + 1 ∧
      (run Q s detTape 8).core.ptrs 23 = s.core.ptrs 23 + 1 ∧
      (run Q s detTape 8).core.ptrs 59 = s.core.ptrs 59 + s.core.ptrs 58 ∧
      (∀ x, x ≠ 20 → x ≠ 23 → x ≠ 59 → (run Q s detTape 8).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 8).core.regs = s.core.regs ∧
      (run Q s detTape 8).core.mem (s.core.ptrs 59) = s.core.regs 4 ∧
      (∀ z, z ≠ s.core.ptrs 59 → (run Q s detTape 8).core.mem z = s.core.mem z) ∧
      (run Q s detTape 8).integerMemory (s.core.ptrs 59) = s.core.ptrs 3 ∧
      (run Q s detTape 8).integerMemory (s.core.ptrs 59 + 1) = s.core.ptrs 52 ∧
      (∀ z, z ≠ s.core.ptrs 59 → z ≠ s.core.ptrs 59 + 1 → (run Q s detTape 8).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 8).work = s.work + 8 ∧
      ∀ c ∈ cellsWritten Q s 8, c = (true, s.core.ptrs 59) ∨ c = (false, s.core.ptrs 59) ∨ c = (false, s.core.ptrs 59 + 1) := by
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 4) hS1359 rfl rfl rfl, cw_exec_at (i := 4) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 5) hS1359 rfl rfl rfl, cw_exec_at (i := 5) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS1359 rfl rfl rfl, cw_exec_at (i := 6) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS1359 rfl rfl rfl, cw_exec_at (i := 7) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS1359 rfl rfl rfl, cw_exec_at (i := 8) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 9) hS1359 rfl rfl rfl, cw_exec_at (i := 9) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS1359 rfl rfl rfl, cw_exec_at (i := 10) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 11) hS1359 rfl rfl rfl, cw_exec_at (i := 11) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h | h <;> subst h <;> simp <;> omega)⟩

lemma hd_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1363) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 23) :
    (run Q s detTape 3).core.pc = 1373 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 9 = 0 ∧
      (run Q s detTape 3).core.ptrs 60 = 1 ∧
      (∀ x, x ≠ 9 → x ≠ 60 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 4) hS1359 rfl rfl rfl, cw_exec_at (i := 4) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS1359 rfl rfl rfl, cw_exec_at (i := 12) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS1359 rfl rfl rfl, cw_exec_at (i := 13) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

end DetANN.Thm11

-- ===== T11_PreBL =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

lemma mm_loop (Lv : ℤ) (N8 : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h8 : s₀.core.ptrs 8 = N8) (h51 : s₀.core.ptrs 51 = Lv) :
    ∀ (m i : ℕ) (s : State), i + m = N8 → s.core.ptrs 9 = (i : ℤ) → s.core.ptrs 52 = (i : ℤ) * Lv →
      F11 {9, 52} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 1302 → s.halted = false →
      ∃ u, u ≤ m * 4 ∧ (run Q s detTape u).core.pc = 1302 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (N8 : ℤ) ∧ (run Q s detTape u).core.ptrs 52 = (N8 : ℤ) * Lv ∧
          F11 {9, 52} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i52 iF hpc hh
  refine loop11 (Q := Q) (H := 1302) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.ptrs 52 = (i : ℤ) * Lv ∧ F11 {9, 52} ∅ (fun _ => False) (fun _ => False) s₀ s) N8 4 ?_
      m i s hm ⟨i9, i52, iF⟩ hpc hh
  intro i s hi ⟨i9, i52, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ := mm_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i9, (iF.1 8 (by decide)).trans h8]; exact_mod_cast hi)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i9]; push_cast; ring,
    by rw [g4, i52, (iF.1 51 (by decide)).trans h51]; push_cast; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

lemma wlt_loop (Lv wLB : ℤ) (dp : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h5 : s₀.core.ptrs 5 = dp) (h40 : s₀.core.ptrs 40 = wLB)
    (h51 : s₀.core.ptrs 51 = Lv) :
    ∀ (m i : ℕ) (s : State), i + m = dp → s.core.ptrs 9 = (i : ℤ) → s.core.ptrs 16 = (i : ℤ) * Lv →
      (∀ j : ℕ, j < i → s.integerMemory (wLB + j) = (j : ℤ) * Lv) →
      F11 {9, 16, 20} ∅ (fun _ => False) (fun z => wLB ≤ z ∧ z < wLB + dp) s₀ s → s.core.pc = 1308 →
      s.halted = false →
      ∃ u, u ≤ m * 6 ∧ (run Q s detTape u).core.pc = 1308 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (dp : ℤ) ∧ (run Q s detTape u).core.ptrs 16 = (dp : ℤ) * Lv ∧
          (∀ j : ℕ, j < dp → (run Q s detTape u).integerMemory (wLB + j) = (j : ℤ) * Lv) ∧
          F11 {9, 16, 20} ∅ (fun _ => False) (fun z => wLB ≤ z ∧ z < wLB + dp) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i16 iT iF hpc hh
  refine loop11 (Q := Q) (H := 1308) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.ptrs 16 = (i : ℤ) * Lv ∧ (∀ j : ℕ, j < i → s.integerMemory (wLB + j) = (j : ℤ) * Lv) ∧
      F11 {9, 16, 20} ∅ (fun _ => False) (fun z => wLB ≤ z ∧ z < wLB + dp) s₀ s) dp 6 ?_
      m i s hm ⟨i9, i16, iT, iF⟩ hpc hh
  intro i s hi ⟨i9, i16, iT, iF⟩ hpc hh
  have q40 := (iF.1 40 (by decide)).trans h40
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, _⟩ := wlt_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i9, (iF.1 5 (by decide)).trans h5]; exact_mod_cast hi)
  refine ⟨6, le_rfl, g1, g2, g11, by rw [g3, i9]; push_cast; ring,
    by rw [g4, i16, (iF.1 51 (by decide)).trans h51]; push_cast; ring, fun j hj => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [g10 _ (by rw [q40, i9]; omega), iT j hj]
    · rw [show wLB + (j : ℤ) = s.core.ptrs 40 + s.core.ptrs 9 by rw [q40, i9], g9, i16]
  · exact f11_trans iF ⟨fun y hy => g6 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
      (by rintro rfl; simp at hy), fun y _ => by rw [g7], fun z _ => by rw [g8], fun z hz => g10 z (by
        rw [q40, i9]; rintro rfl; exact hz ⟨by omega, by omega⟩)⟩

lemma b3m_loop (a g : ℝ) (M : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h52 : s₀.core.ptrs 52 = M) (r19 : s₀.core.regs 19 = g) :
    ∀ (m j : ℕ) (s : State), j + m = M → s.core.ptrs 55 = (j : ℤ) → s.core.regs 13 = a * g ^ j →
      F11 {55} {13} (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 1331 → s.halted = false →
      ∃ u, u ≤ m * 4 ∧ (run Q s detTape u).core.pc = 1331 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 55 = (M : ℤ) ∧ (run Q s detTape u).core.regs 13 = a * g ^ M ∧
          F11 {55} {13} (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m j s hm i55 i13 iF hpc hh
  refine loop11 (Q := Q) (H := 1331) (fun (j : ℕ) (s : State) => s.core.ptrs 55 = (j : ℤ) ∧
      s.core.regs 13 = a * g ^ j ∧ F11 {55} {13} (fun _ => False) (fun _ => False) s₀ s) M 4 ?_
      m j s hm ⟨i55, i13, iF⟩ hpc hh
  intro j s hj ⟨i55, i13, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ := b3m_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i55, (iF.1 52 (by decide)).trans h52]; exact_mod_cast hj)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i55]; push_cast; ring,
    by rw [g5, i13, (iF.2.1 19 (by decide)).trans r19]; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g4 y (by rintro rfl; simp at hy), fun y hy => g6 y (by rintro rfl; simp at hy),
    fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

lemma b3k_loop (h g : ℝ) (M K' : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h52 : s₀.core.ptrs 52 = M) (h54 : s₀.core.ptrs 54 = K') (r19 : s₀.core.regs 19 = g)
    (r21 : s₀.core.regs 21 = h) :
    ∀ (m i : ℕ) (s : State), i + m = K' → s.core.ptrs 9 = (i : ℤ) → s.core.regs 13 = h ^ i * g ^ (M * i) →
      F11 {9, 55} {13} (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 1328 → s.halted = false →
      ∃ u, u ≤ m * (6 + 4 * M) ∧ (run Q s detTape u).core.pc = 1328 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (K' : ℤ) ∧
          (run Q s detTape u).core.regs 13 = h ^ K' * g ^ (M * K') ∧
          F11 {9, 55} {13} (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i13 iF hpc hh
  refine loop11 (Q := Q) (H := 1328) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.regs 13 = h ^ i * g ^ (M * i) ∧ F11 {9, 55} {13} (fun _ => False) (fun _ => False) s₀ s) K'
      (6 + 4 * M) ?_ m i s hm ⟨i9, i13, iF⟩ hpc hh
  intro i s hi ⟨i9, i13, iF⟩ hpc hh
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _⟩ := b3k_head Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2
    (by rw [i9, (iF.1 54 (by decide)).trans h54]; exact_mod_cast hi)
  set s1 := run Q s detTape 3 with hs1
  have F1 : F11 {9, 55} {13} (fun _ => False) (fun _ => False) s₀ s1 :=
    f11_trans iF ⟨fun y hy => a4 y (by rintro rfl; simp at hy), fun y hy => a6 y (by rintro rfl; simp at hy),
      fun z _ => by rw [a7], fun z _ => by rw [a8]⟩
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, bF⟩ := b3m_loop Q c0 Cb K Cp X3 hE (h ^ i * g ^ (M * i) * h) g M s1
    ((F1.1 0 (by decide)).trans h0) ((F1.1 1 (by decide)).trans h1) ((F1.1 2 (by decide)).trans h2)
    ((F1.1 52 (by decide)).trans h52) ((F1.2.1 19 (by decide)).trans r19) M 0 s1 (by omega) (by rw [a3]; simp)
    (by rw [a5, i13, (iF.2.1 21 (by decide)).trans r21]; ring) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have F2 : F11 {9, 55} {13} (fun _ => False) (fun _ => False) s₀ s2 :=
    f11_trans F1 (f11_mono bF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩ := b3m_exit Q c0 Cb K Cp X3 hE s2 b1 b2
    ((F2.1 0 (by decide)).trans h0) ((F2.1 1 (by decide)).trans h1) ((F2.1 2 (by decide)).trans h2)
    (by rw [b4, (F2.1 52 (by decide)).trans h52])
  refine ⟨3 + u2 + 3, by omega, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2]
  refine ⟨c1, c2, by rw [c8, b3, a9]; ring, ?_, ?_, ?_⟩
  · rw [c3, bF.1 9 (by decide), a4 9 (by decide), i9]; push_cast; ring
  · rw [c5, b5, show M * (i + 1) = M * i + M by ring, pow_add, pow_succ]; ring
  · exact f11_trans F2 ⟨fun y hy => c4 y (by rintro rfl; simp at hy), fun y _ => by rw [c5],
      fun z _ => by rw [c6], fun z _ => by rw [c7]⟩

lemma tb1_loop (B : ℝ) (J : ℕ) (hJ : ∀ j < J, ((2 ^ j : ℕ) : ℝ) < B) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h14 : s₀.core.regs 14 = B) :
    ∀ (m j : ℕ) (s : State), j + m = J → s.core.ptrs 44 = ((2 ^ j : ℕ) : ℤ) →
      F11 {44} {8, 12} (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 1345 → s.halted = false →
      ∃ u, u ≤ m * 5 ∧ (run Q s detTape u).core.pc = 1345 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 44 = ((2 ^ J : ℕ) : ℤ) ∧
          F11 {44} {8, 12} (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m j s hm i44 iF hpc hh
  refine loop11 (Q := Q) (H := 1345) (fun (j : ℕ) (s : State) => s.core.ptrs 44 = ((2 ^ j : ℕ) : ℤ) ∧
      F11 {44} {8, 12} (fun _ => False) (fun _ => False) s₀ s) J 5 ?_ m j s hm ⟨i44, iF⟩ hpc hh
  intro j s hj ⟨i44, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, -, -, g7, g8, g9, g10, _⟩ := tb1_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i44, (iF.2.1 14 (by decide)).trans h14]; have := hJ j hj; push_cast at this ⊢; linarith)
  refine ⟨5, le_rfl, g1, g2, g10, by rw [g3, i44]; push_cast; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g4 y (by rintro rfl; simp at hy), fun y hy => g7 y (by rintro rfl; simp at hy)
    (by rintro rfl; simp at hy), fun z _ => by rw [g8], fun z _ => by rw [g9]⟩

lemma rd1_loop (Y : ℤ) (T : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h44 : s₀.core.ptrs 44 = T) :
    ∀ (m i : ℕ) (s : State), i + m = T → s.core.ptrs 9 = (i : ℤ) → s.core.ptrs 56 = Y * 2 ^ i →
      F11 {9, 56} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 1352 → s.halted = false →
      ∃ u, u ≤ m * 4 ∧ (run Q s detTape u).core.pc = 1352 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (T : ℤ) ∧ (run Q s detTape u).core.ptrs 56 = Y * 2 ^ T ∧
          F11 {9, 56} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i56 iF hpc hh
  refine loop11 (Q := Q) (H := 1352) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.ptrs 56 = Y * 2 ^ i ∧ F11 {9, 56} ∅ (fun _ => False) (fun _ => False) s₀ s) T 4 ?_
      m i s hm ⟨i9, i56, iF⟩ hpc hh
  intro i s hi ⟨i9, i56, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ := rd1_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i9, (iF.1 44 (by decide)).trans h44]; exact_mod_cast hi)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i9]; push_cast; ring, by rw [g4, i56]; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

lemma hd_loop (n M dp : ℕ) (δ : ℝ) (b0 S : ℤ) (hS : 2 ≤ S) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h3 : s₀.core.ptrs 3 = n) (h5 : s₀.core.ptrs 5 = dp)
    (h52 : s₀.core.ptrs 52 = M) (h58 : s₀.core.ptrs 58 = S) (r4 : s₀.core.regs 4 = δ) :
    ∀ (m v : ℕ) (s : State), v + m = dp → s.core.ptrs 23 = (v : ℤ) → s.core.ptrs 59 = b0 + v * S →
      (∀ v' : ℕ, v' < v → s.core.mem (b0 + v' * S) = δ ∧ s.integerMemory (b0 + v' * S) = n ∧
        s.integerMemory (b0 + v' * S + 1) = M) →
      F11 {20, 23, 59} ∅ (HdMem b0 S dp) (HdIM b0 S dp) s₀ s → s.core.pc = 1363 → s.halted = false →
      ∃ u, u ≤ m * 8 ∧ (run Q s detTape u).core.pc = 1363 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 23 = (dp : ℤ) ∧ (run Q s detTape u).core.ptrs 59 = b0 + dp * S ∧
          (∀ v' : ℕ, v' < dp → (run Q s detTape u).core.mem (b0 + v' * S) = δ ∧
            (run Q s detTape u).integerMemory (b0 + v' * S) = n ∧
            (run Q s detTape u).integerMemory (b0 + v' * S + 1) = M) ∧
          F11 {20, 23, 59} ∅ (HdMem b0 S dp) (HdIM b0 S dp) s₀ (run Q s detTape u)) := by
  intro m v s hm i23 i59 iT iF hpc hh
  refine loop11 (Q := Q) (H := 1363) (fun (v : ℕ) (s : State) => s.core.ptrs 23 = (v : ℤ) ∧
      s.core.ptrs 59 = b0 + v * S ∧
      (∀ v' : ℕ, v' < v → s.core.mem (b0 + v' * S) = δ ∧ s.integerMemory (b0 + v' * S) = n ∧
        s.integerMemory (b0 + v' * S + 1) = M) ∧
      F11 {20, 23, 59} ∅ (HdMem b0 S dp) (HdIM b0 S dp) s₀ s) dp 8 ?_ m v s hm ⟨i23, i59, iT, iF⟩ hpc hh
  intro v s hv ⟨i23, i59, iT, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, _⟩ := hd_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i23, (iF.1 5 (by decide)).trans h5]; exact_mod_cast hv)
  refine ⟨8, le_rfl, g1, g2, g13, by rw [g4, i23]; push_cast; ring,
    by rw [g5, i59, (iF.1 58 (by decide)).trans h58]; push_cast; ring, fun v' hv' => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | rfl
    · have k1 : (v' : ℤ) * S + S ≤ v * S := by
        have := mul_le_mul_of_nonneg_right (show ((v' : ℤ) + 1) ≤ v by exact_mod_cast hv')
          (show (0 : ℤ) ≤ S by linarith)
        linarith
      obtain ⟨o1, o2, o3⟩ := iT v' hv'
      refine ⟨by rw [g9 _ (by rw [i59]; intro h; linarith), o1], by
        rw [g12 _ (by rw [i59]; intro h; linarith) (by rw [i59]; intro h; linarith), o2], by
        rw [g12 _ (by rw [i59]; intro h; linarith) (by rw [i59]; intro h; linarith), o3]⟩
    · refine ⟨by rw [← i59, g8, (iF.2.1 4 (by decide)).trans r4], by rw [← i59, g10, (iF.1 3 (by decide)).trans h3],
        by rw [← i59, g11, (iF.1 52 (by decide)).trans h52]⟩
  · exact f11_trans iF ⟨fun y hy => g6 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
      (by rintro rfl; simp at hy), fun y _ => by rw [g7],
      fun z hz => g9 z (by rintro rfl; exact hz ⟨v, hv, i59⟩),
      fun z hz => g12 z (by rintro rfl; exact hz ⟨v, hv, Or.inl i59⟩)
        (by rintro rfl; exact hz ⟨v, hv, Or.inr (by rw [i59])⟩)⟩

end DetANN.Thm11

-- ===== T11_PreB =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma le_clogR (B : ℝ) : B ≤ (2 ^ clogR B : ℕ) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈B⌉₊
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

lemma lt_clogR (B : ℝ) (j : ℕ) (hj : j < clogR B) : ((2 ^ j : ℕ) : ℝ) < B :=
  Nat.lt_ceil.1 ((Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).1 hj)

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- **B1** (1299 → 1308): `L := I[b_T]`, `m := 16^ℓ L`. -/
lemma phaseB1 (N8 : ℕ) (Lv : ℤ) (s : State) (hpc : s.core.pc = 1299) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h8 : s.core.ptrs 8 = N8)
    (hL : s.integerMemory (s.core.ptrs 46) = Lv) :
    ∃ u, u ≤ 6 + 4 * N8 ∧ (run Q s detTape u).core.pc = 1308 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 16 = 0 ∧ (run Q s detTape u).core.ptrs 51 = Lv ∧
      (run Q s detTape u).core.ptrs 52 = (N8 : ℤ) * Lv ∧
      F11 {9, 16, 51, 52} ∅ (fun _ => False) (fun _ => False) s (run Q s detTape u) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := mm_init Q c0 Cb K Cp X3 hE Lv s hpc hh h0 h1 h2 hL
  set s1 := run Q s detTape 3 with hs1
  have p1 : ∀ y, y ≠ 9 → y ≠ 51 → y ≠ 52 → s1.core.ptrs y = s.core.ptrs y := a6
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, bF⟩ := mm_loop Q c0 Cb K Cp X3 hE Lv N8 s1
    ((p1 0 (by decide) (by decide) (by decide)).trans h0) ((p1 1 (by decide) (by decide) (by decide)).trans h1)
    ((p1 2 (by decide) (by decide) (by decide)).trans h2) ((p1 8 (by decide) (by decide) (by decide)).trans h8)
    a4 N8 0 s1 (by omega) (by rw [a3]; simp) (by rw [a5]; simp) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have p2 : ∀ y, y ≠ 9 → y ≠ 52 → s2.core.ptrs y = s1.core.ptrs y := fun y a b => bF.1 y (by simp [a, b])
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _⟩ := mm_exit Q c0 Cb K Cp X3 hE s2 b1 b2
    ((p2 0 (by decide) (by decide)).trans ((p1 0 (by decide) (by decide) (by decide)).trans h0))
    ((p2 1 (by decide) (by decide)).trans ((p1 1 (by decide) (by decide) (by decide)).trans h1))
    ((p2 2 (by decide) (by decide)).trans ((p1 2 (by decide) (by decide) (by decide)).trans h2))
    (by rw [b4, p2 8 (by decide) (by decide), p1 8 (by decide) (by decide) (by decide), h8])
  refine ⟨3 + u2 + 3, by omega, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2]
  refine ⟨c1, c2, by rw [c9, b3, a10]; ring, c3, c4, by rw [c5 51 (by decide) (by decide), p2 51 (by decide)
    (by decide), a4], by rw [c5 52 (by decide) (by decide), b5], ?_⟩
  refine ⟨fun y hy => ?_, fun y _ => by rw [c6, bF.2.1 y (by simp), a7], fun z _ => by
    rw [c7, bF.2.2.1 z id, a8], fun z _ => by rw [c8, bF.2.2.2 z id, a9]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨y9, y16, y51, y52⟩ := hy
  rw [c5 y y9 y16, p2 y y9 y52, p1 y y9 y51 y52]

/-- **B2** (1308 → 1328): the multiples table `wLB + j ↦ j L`; `Y₃` and the reals of `B₃`. -/
lemma phaseB2 (n dp M : ℕ) (Lv wLB : ℤ) (δ : ℝ) (s : State) (hpc : s.core.pc = 1308) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n)
    (h5 : s.core.ptrs 5 = dp) (h9 : s.core.ptrs 9 = 0) (h16 : s.core.ptrs 16 = 0) (h40 : s.core.ptrs 40 = wLB)
    (h51 : s.core.ptrs 51 = Lv) (h52 : s.core.ptrs 52 = M) (r4 : s.core.regs 4 = δ) :
    ∃ u, u ≤ 15 + 6 * dp ∧ (run Q s detTape u).core.pc = 1328 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 53 = ((n + M + X3 + 1 : ℕ) : ℤ) ∧ (run Q s detTape u).core.ptrs 54 = K ∧
      (run Q s detTape u).core.regs 13 = 1 ∧ (run Q s detTape u).core.regs 17 = ((M : ℤ) : ℝ) ∧
      (run Q s detTape u).core.regs 19 = (Cb : ℝ) / δ ∧
      (run Q s detTape u).core.regs 20 = ((n : ℤ) : ℝ) / δ ∧
      (run Q s detTape u).core.regs 21 = (((n : ℤ) : ℝ) + ((M : ℤ) : ℝ)) * (((n : ℤ) : ℝ) / δ) ∧
      (∀ j : ℕ, j < dp → (run Q s detTape u).integerMemory (wLB + j) = (j : ℤ) * Lv) ∧
      F11 {9, 12, 16, 20, 53, 54} {3, 9, 13, 17, 18, 19, 20, 21} (fun _ => False)
        (fun z => wLB ≤ z ∧ z < wLB + dp) s (run Q s detTape u) := by
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, aT, aF⟩ := wlt_loop Q c0 Cb K Cp X3 hE Lv wLB dp s h0 h1 h2 h5 h40 h51
    dp 0 s (by omega) (by rw [h9]; simp) (by rw [h16]; simp) (fun j hj => absurd hj (by omega))
    (f11_refl _ _ _ _ _) hpc hh
  set s1 := run Q s detTape u1 with hs1
  have p1 : ∀ y, y ≠ 9 → y ≠ 16 → y ≠ 20 → s1.core.ptrs y = s.core.ptrs y := fun y a b c =>
    aF.1 y (by simp [a, b, c])
  have e3 := (p1 3 (by decide) (by decide) (by decide)).trans h3
  have e52 := (p1 52 (by decide) (by decide) (by decide)).trans h52
  have er4 : s1.core.regs 4 = δ := (aF.2.1 4 (by simp)).trans r4
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, _⟩ :=
    wlt_exit Q c0 Cb K Cp X3 hE s1 a1 a2 ((p1 0 (by decide) (by decide) (by decide)).trans h0)
    ((p1 1 (by decide) (by decide) (by decide)).trans h1) ((p1 2 (by decide) (by decide) (by decide)).trans h2)
    (by rw [a4, (p1 5 (by decide) (by decide) (by decide)).trans h5])
  refine ⟨u1 + 15, by omega, ?_⟩
  rw [run_add, ← hs1]
  refine ⟨b1, b2, by rw [b19, a3]; ring, b3, by rw [b5, e3, e52]; push_cast; ring, b6, b10, by rw [b11, e52],
    by rw [b13, er4], by rw [b14, e3, er4], by rw [b15, e3, e52, er4], fun j hj => by rw [b18]; exact aT j hj, ?_⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun z _ => by rw [b17, aF.2.2.1 z id], fun z hz => by
    rw [b18, aF.2.2.2 z hz]⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    obtain ⟨y9, y12, y16, y20, y53, y54⟩ := hy
    rw [b7 y y9 y12 y53 y54, p1 y y9 y16 y20]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    obtain ⟨y3, y9, y13, y17, y18, y19, y20, y21⟩ := hy
    rw [b16 y y3 y9 y13 y17 y18 y19 y20 y21, aF.2.1 y (by simp)]

/-- **B3** (1328 → 1352): `B₃ = C' h^K g^{MK} + m₁₇² r₂₀² C'`, `T₃ = 2^J` the least power of two `≥ B₃`. -/
lemma phaseB3 (M K' : ℕ) (Y : ℤ) (h g m17 w20 : ℝ) (s : State) (hpc : s.core.pc = 1328) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h9 : s.core.ptrs 9 = 0)
    (h52 : s.core.ptrs 52 = M) (h53 : s.core.ptrs 53 = Y) (h54 : s.core.ptrs 54 = K') (r13 : s.core.regs 13 = 1)
    (r17 : s.core.regs 17 = m17) (r19 : s.core.regs 19 = g) (r20 : s.core.regs 20 = w20)
    (r21 : s.core.regs 21 = h) :
    ∃ u, u ≤ K' * (6 + 4 * M) + 14 + 5 * clogR ((Cp : ℝ) * (h ^ K' * g ^ (M * K')) + m17 * m17 * w20 * w20 * (Cp : ℝ)) ∧
      (run Q s detTape u).core.pc = 1352 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 44 =
        ((2 ^ clogR ((Cp : ℝ) * (h ^ K' * g ^ (M * K')) + m17 * m17 * w20 * w20 * (Cp : ℝ)) : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 56 = Y ∧
      F11 {9, 44, 55, 56} {3, 8, 12, 13, 14, 15} (fun _ => False) (fun _ => False) s (run Q s detTape u) := by
  set B := (Cp : ℝ) * (h ^ K' * g ^ (M * K')) + m17 * m17 * w20 * w20 * (Cp : ℝ) with hBdef
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, aF⟩ := b3k_loop Q c0 Cb K Cp X3 hE h g M K' s h0 h1 h2 h52 h54 r19 r21
    K' 0 s (by omega) (by rw [h9]; simp) (by rw [r13]; simp) (f11_refl _ _ _ _ _) hpc hh
  set s1 := run Q s detTape u1 with hs1
  have p1 : ∀ y, y ≠ 9 → y ≠ 55 → s1.core.ptrs y = s.core.ptrs y := fun y a b => aF.1 y (by simp [a, b])
  have q1 : ∀ y, y ≠ 13 → s1.core.regs y = s.core.regs y := fun y a => aF.2.1 y (by simp [a])
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, _⟩ := b3k_exit Q c0 Cb K Cp X3 hE s1 a1 a2
    ((p1 0 (by decide) (by decide)).trans h0) ((p1 1 (by decide) (by decide)).trans h1)
    ((p1 2 (by decide) (by decide)).trans h2) (by rw [a4, p1 54 (by decide) (by decide), h54])
  set s2 := run Q s1 detTape 9 with hs2
  have e14 : s2.core.regs 14 = B := by
    rw [d6, a5, q1 17 (by decide), q1 20 (by decide), r17, r20]
  obtain ⟨u3, hu3, f1, f2, f3, f4, fF⟩ := tb1_loop Q c0 Cb K Cp X3 hE B (clogR B) (lt_clogR B) s2
    ((d4 0 (by decide)).trans ((p1 0 (by decide) (by decide)).trans h0))
    ((d4 1 (by decide)).trans ((p1 1 (by decide) (by decide)).trans h1))
    ((d4 2 (by decide)).trans ((p1 2 (by decide) (by decide)).trans h2)) e14 (clogR B) 0 s2 (by omega)
    (by rw [d3]; simp) (f11_refl _ _ _ _ _) d1 d2
  set s3 := run Q s2 detTape u3 with hs3
  have p3 : ∀ y, y ≠ 44 → s3.core.ptrs y = s2.core.ptrs y := fun y a => fF.1 y (by simp [a])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, _⟩ := tb1_exit Q c0 Cb K Cp X3 hE s3 f1 f2
    ((p3 0 (by decide)).trans ((d4 0 (by decide)).trans ((p1 0 (by decide) (by decide)).trans h0)))
    ((p3 1 (by decide)).trans ((d4 1 (by decide)).trans ((p1 1 (by decide) (by decide)).trans h1)))
    ((p3 2 (by decide)).trans ((d4 2 (by decide)).trans ((p1 2 (by decide) (by decide)).trans h2)))
    (by rw [f4, (fF.2.1 14 (by decide)).trans e14]; have := le_clogR B; push_cast at this ⊢; linarith)
  refine ⟨u1 + 9 + u3 + 5, by omega, ?_⟩
  rw [run_add, run_add, run_add, ← hs1, ← hs2, ← hs3]
  refine ⟨g1, g2, by rw [g11, f3, d11, a3]; ring, g3, by rw [g5 44 (by decide) (by decide), f4],
    by rw [g4, p3 53 (by decide), d4 53 (by decide), p1 53 (by decide) (by decide), h53], ?_⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun z _ => by rw [g9, fF.2.2.1 z id, d9, aF.2.2.1 z id],
    fun z _ => by rw [g10, fF.2.2.2 z id, d10, aF.2.2.2 z id]⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    obtain ⟨y9, y44, y55, y56⟩ := hy
    rw [g5 y y9 y56, p3 y y44, d4 y y44, p1 y y9 y55]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    obtain ⟨y3, y8, y12, y13, y14, y15⟩ := hy
    rw [g8 y y8 y12, fF.2.1 y (by simp [y8, y12]), d8 y y3 y14 y15, q1 y y13]

/-- **B4** (1352 → 1373): `R₃ = Y₃ 2^{T₃}`, `b₀ = b_T + R_T + R₃ + 1`, `S = 2R₃ + 1`, and the headers
`δ, n, m` of the windows `W_v`, `v < d'`. -/
lemma phaseB4 (n dp M T : ℕ) (Y bT RT : ℤ) (hY : 1 ≤ Y) (δ : ℝ) (s : State) (hpc : s.core.pc = 1352)
    (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2)
    (h3 : s.core.ptrs 3 = n) (h5 : s.core.ptrs 5 = dp) (h9 : s.core.ptrs 9 = 0) (h44 : s.core.ptrs 44 = T)
    (h45 : s.core.ptrs 45 = RT) (h46 : s.core.ptrs 46 = bT) (h52 : s.core.ptrs 52 = M) (h56 : s.core.ptrs 56 = Y)
    (r4 : s.core.regs 4 = δ) :
    ∃ u, u ≤ 4 * T + 11 + 8 * dp ∧ (run Q s detTape u).core.pc = 1373 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 23 = dp ∧ (run Q s detTape u).core.ptrs 56 = Y * 2 ^ T ∧
      (run Q s detTape u).core.ptrs 57 = bT + RT + Y * 2 ^ T + 1 ∧
      (run Q s detTape u).core.ptrs 58 = 2 * (Y * 2 ^ T) + 1 ∧
      (run Q s detTape u).core.ptrs 59 = bT + RT + Y * 2 ^ T + 1 + dp * (2 * (Y * 2 ^ T) + 1) ∧
      (run Q s detTape u).core.ptrs 60 = 1 ∧
      (∀ v' : ℕ, v' < dp →
        (run Q s detTape u).core.mem (bT + RT + Y * 2 ^ T + 1 + v' * (2 * (Y * 2 ^ T) + 1)) = δ ∧
        (run Q s detTape u).integerMemory (bT + RT + Y * 2 ^ T + 1 + v' * (2 * (Y * 2 ^ T) + 1)) = n ∧
        (run Q s detTape u).integerMemory (bT + RT + Y * 2 ^ T + 1 + v' * (2 * (Y * 2 ^ T) + 1) + 1) = M) ∧
      F11 {9, 20, 23, 56, 57, 58, 59, 60} ∅ (HdMem (bT + RT + Y * 2 ^ T + 1) (2 * (Y * 2 ^ T) + 1) dp)
        (HdIM (bT + RT + Y * 2 ^ T + 1) (2 * (Y * 2 ^ T) + 1) dp) s (run Q s detTape u) := by
  set b0 := bT + RT + Y * 2 ^ T + 1 with hb0
  set S := 2 * (Y * 2 ^ T) + 1 with hSdef
  have hS : 2 ≤ S := by
    have : (1 : ℤ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
    have : 1 ≤ Y * 2 ^ T := by nlinarith
    omega
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, aF⟩ := rd1_loop Q c0 Cb K Cp X3 hE Y T s h0 h1 h2 h44 T 0 s (by omega)
    (by rw [h9]; simp) (by rw [h56]; simp) (f11_refl _ _ _ _ _) hpc hh
  set s1 := run Q s detTape u1 with hs1
  have p1 : ∀ y, y ≠ 9 → y ≠ 56 → s1.core.ptrs y = s.core.ptrs y := fun y a b => aF.1 y (by simp [a, b])
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _⟩ := rd1_exit Q c0 Cb K Cp X3 hE s1 a1 a2
    ((p1 0 (by decide) (by decide)).trans h0) ((p1 1 (by decide) (by decide)).trans h1)
    ((p1 2 (by decide) (by decide)).trans h2) (by rw [a4, p1 44 (by decide) (by decide), h44])
  set s2 := run Q s1 detTape 8 with hs2
  have p2 : ∀ y, y ≠ 23 → y ≠ 57 → y ≠ 58 → y ≠ 59 → s2.core.ptrs y = s1.core.ptrs y := b7
  have P2 : ∀ y, y ≠ 9 → y ≠ 23 → y ≠ 56 → y ≠ 57 → y ≠ 58 → y ≠ 59 → s2.core.ptrs y = s.core.ptrs y :=
    fun y a b c d e f => by rw [p2 y b d e f, p1 y a c]
  have e58 : s2.core.ptrs 58 = S := by rw [b5, a5]
  have e59 : s2.core.ptrs 59 = b0 + (0 : ℕ) * S := by
    rw [b6, p1 46 (by decide) (by decide), h46, p1 45 (by decide) (by decide), h45, a5]; simp [hb0]
  obtain ⟨u3, hu3, c1, c2, c3, c4, c5, cT, cF⟩ := hd_loop Q c0 Cb K Cp X3 hE n M dp δ b0 S hS s2
    ((P2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((P2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((P2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2)
    ((P2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3)
    ((P2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5)
    ((P2 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h52) e58
    (by rw [b8, aF.2.1 4 (by simp), r4]) dp 0 s2 (by omega) (by rw [b3]; simp) e59
    (fun v' h => absurd h (by omega)) (f11_refl _ _ _ _ _) b1 b2
  set s3 := run Q s2 detTape u3 with hs3
  have p3 : ∀ y, y ≠ 20 → y ≠ 23 → y ≠ 59 → s3.core.ptrs y = s2.core.ptrs y := fun y a b c =>
    cF.1 y (by simp [a, b, c])
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, _⟩ := hd_exit Q c0 Cb K Cp X3 hE s3 c1 c2
    ((p3 0 (by decide) (by decide) (by decide)).trans
      ((P2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0))
    ((p3 1 (by decide) (by decide) (by decide)).trans
      ((P2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1))
    ((p3 2 (by decide) (by decide) (by decide)).trans
      ((P2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2))
    (by rw [c4, p3 5 (by decide) (by decide) (by decide),
      P2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5])
  refine ⟨u1 + 8 + u3 + 3, by omega, ?_⟩
  rw [run_add, run_add, run_add, ← hs1, ← hs2, ← hs3]
  refine ⟨d1, d2, by rw [d9, c3, b11, a3]; ring, d3, by rw [d5 23 (by decide) (by decide), c4],
    by rw [d5 56 (by decide) (by decide), p3 56 (by decide) (by decide) (by decide),
      p2 56 (by decide) (by decide) (by decide) (by decide), a5],
    by rw [d5 57 (by decide) (by decide), p3 57 (by decide) (by decide) (by decide), b4,
      p1 46 (by decide) (by decide), h46, p1 45 (by decide) (by decide), h45, a5],
    by rw [d5 58 (by decide) (by decide), p3 58 (by decide) (by decide) (by decide), e58],
    by rw [d5 59 (by decide) (by decide), c5], d4, fun v' hv' => by rw [d7, d8]; exact cT v' hv', ?_⟩
  refine ⟨fun y hy => ?_, fun y _ => by rw [d6, cF.2.1 y (by simp), b8, aF.2.1 y (by simp)],
    fun z hz => by rw [d7, cF.2.2.1 z hz, b9, aF.2.2.1 z id], fun z hz => by
      rw [d8, cF.2.2.2 z hz, b10, aF.2.2.2 z id]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨y9, y20, y23, y56, y57, y58, y59, y60⟩ := hy
  rw [d5 y y9 y60, p3 y y20 y23 y59, P2 y y9 y23 y56 y57 y58 y59]

end DetANN.Thm11

-- ===== T11_PreBF =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 2000000 in
/-- **Phase B.** -/
lemma outer_pre_phase_b (n dp W16 L : ℕ) (δ : ℝ) (bT RT wLB : ℤ) (hRT : 0 ≤ RT) (hwb : wLB + dp ≤ bT) (s : State)
    (hpc : s.core.pc = 1299) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1)
    (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n) (h5 : s.core.ptrs 5 = dp) (h8 : s.core.ptrs 8 = W16)
    (h40 : s.core.ptrs 40 = wLB) (h45 : s.core.ptrs 45 = RT) (h46 : s.core.ptrs 46 = bT)
    (hL : s.integerMemory bT = L) (r4 : s.core.regs 4 = δ) :
    ∃ u, u ≤ TB Cb K Cp n dp W16 L δ ∧ (run Q s detTape u).core.pc = 1373 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 23 = dp ∧
      (run Q s detTape u).core.ptrs 44 = ((2 ^ cB Cb K Cp n (W16 * L) δ : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 51 = L ∧ (run Q s detTape u).core.ptrs 52 = ((W16 * L : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 57 =
        bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 ∧
      (run Q s detTape u).core.ptrs 58 =
        2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1 ∧
      (run Q s detTape u).core.ptrs 60 = 1 ∧
      (∀ j : ℕ, j < dp → (run Q s detTape u).integerMemory (wLB + j) = (j : ℤ) * L) ∧
      (∀ v' : ℕ, v' < dp →
        (run Q s detTape u).core.mem (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 +
          v' * (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1)) = δ ∧
        (run Q s detTape u).integerMemory (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 +
          v' * (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1)) = n ∧
        (run Q s detTape u).integerMemory (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 +
          v' * (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1) + 1) = ((W16 * L : ℕ) : ℤ)) ∧
      F11 BP BR
        (HdMem (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1)
          (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1) dp)
        (fun z => (wLB ≤ z ∧ z < wLB + dp) ∨
          HdIM (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1)
            (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1) dp z)
        s (run Q s detTape u) := by
  set M := W16 * L with hM
  set c := cB Cb K Cp n M δ with hc
  set Y : ℤ := ((n + M + X3 + 1 : ℕ) : ℤ) with hY
  -- B1
  obtain ⟨u1, hu1, a1, a2, a3, a9, a16, a51, a52, aF⟩ := phaseB1 Q c0 Cb K Cp X3 hE W16 (L : ℤ) s hpc hh h0 h1 h2 h8
    (by rw [h46, hL])
  set s1 := run Q s detTape u1 with hs1
  have q1 : ∀ y, y ∉ ({9, 16, 51, 52} : Finset ℕ) → s1.core.ptrs y = s.core.ptrs y := aF.1
  -- B2
  obtain ⟨u2, hu2, b1, b2, b3, b9, b53, b54, br13, br17, br19, br20, br21, bLT, bF⟩ :=
    phaseB2 Q c0 Cb K Cp X3 hE n dp M (L : ℤ) wLB δ s1 a1 a2 ((q1 0 (by decide)).trans h0)
      ((q1 1 (by decide)).trans h1) ((q1 2 (by decide)).trans h2) ((q1 3 (by decide)).trans h3)
      ((q1 5 (by decide)).trans h5) a9 a16 ((q1 40 (by decide)).trans h40) a51 (by rw [a52, hM]; push_cast; ring)
      (by rw [aF.2.1 4 (by simp), r4])
  set s2 := run Q s1 detTape u2 with hs2
  have q2 : ∀ y, y ∉ ({9, 12, 16, 20, 53, 54} : Finset ℕ) → s2.core.ptrs y = s1.core.ptrs y := bF.1
  -- B3
  obtain ⟨u3, hu3, c1, c2, c3, c9, c44, c56, cF⟩ := phaseB3 Q c0 Cb K Cp X3 hE M K Y
    ((((n : ℤ) : ℝ) + ((M : ℤ) : ℝ)) * (((n : ℤ) : ℝ) / δ)) ((Cb : ℝ) / δ) ((M : ℤ) : ℝ) (((n : ℤ) : ℝ) / δ) s2 b1 b2
    ((q2 0 (by decide)).trans ((q1 0 (by decide)).trans h0)) ((q2 1 (by decide)).trans ((q1 1 (by decide)).trans h1))
    ((q2 2 (by decide)).trans ((q1 2 (by decide)).trans h2)) b9
    ((q2 52 (by decide)).trans (by rw [a52, hM]; push_cast; ring)) (by rw [b53]) b54 br13 br17 br19 br20 br21
  set s3 := run Q s2 detTape u3 with hs3
  have hu3' : u3 ≤ K * (6 + 4 * M) + 14 + 5 * c := hu3
  have c44' : s3.core.ptrs 44 = ((2 ^ c : ℕ) : ℤ) := c44
  have q3 : ∀ y, y ∉ ({9, 44, 55, 56} : Finset ℕ) → s3.core.ptrs y = s2.core.ptrs y := cF.1
  have v3 : ∀ y, y ∉ ({9, 12, 16, 20, 44, 51, 52, 53, 54, 55, 56} : Finset ℕ) → s3.core.ptrs y = s.core.ptrs y :=
    fun y hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [q3 y (by simp; omega), q2 y (by simp; omega), q1 y (by simp; omega)]
  have hY1 : (1 : ℤ) ≤ Y := by rw [hY]; push_cast; omega
  -- B4
  obtain ⟨u4, hu4, d1, d2, d3, d9, d23, d56, d57, d58, d59, d60, dH, dF⟩ := phaseB4 Q c0 Cb K Cp X3 hE n dp M
    (2 ^ c) Y bT RT hY1 δ s3 c1 c2 ((v3 0 (by decide)).trans h0) ((v3 1 (by decide)).trans h1)
    ((v3 2 (by decide)).trans h2) ((v3 3 (by decide)).trans h3) ((v3 5 (by decide)).trans h5) c9
    (by rw [c44']) ((v3 45 (by decide)).trans h45) ((v3 46 (by decide)).trans h46)
    ((q3 52 (by decide)).trans ((q2 52 (by decide)).trans (by rw [a52, hM]; push_cast; ring))) c56
    (by rw [cF.2.1 4 (by simp), bF.2.1 4 (by simp), aF.2.1 4 (by simp), r4])
  set s4 := run Q s3 detTape u4 with hs4
  have q4 : ∀ y, y ∉ ({9, 20, 23, 56, 57, 58, 59, 60} : Finset ℕ) → s4.core.ptrs y = s3.core.ptrs y := dF.1
  have hHd : ∀ j : ℕ, j < dp → ¬ HdIM (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp (wLB + j) := by
    rintro j hj ⟨v', -, h | h⟩ <;>
    · have : (0 : ℤ) ≤ Y * 2 ^ (2 ^ c) := by positivity
      have : (0 : ℤ) ≤ (v' : ℤ) * (2 * (Y * 2 ^ (2 ^ c)) + 1) := by positivity
      have : (j : ℤ) < dp := by exact_mod_cast hj
      linarith
  refine ⟨u1 + u2 + u3 + u4, ?_, ?_⟩
  · unfold TB; rw [← hM, ← hc]; clear hu3; omega
  rw [run_add, run_add, run_add, ← hs1, ← hs2, ← hs3, ← hs4]
  refine ⟨d1, d2, by rw [d3, c3, b3, a3]; ring, d9, d23, by rw [q4 44 (by decide), c44'], ?_, ?_, d57, d58, d60,
    fun j hj => ?_, dH, ?_⟩
  · rw [q4 51 (by decide), q3 51 (by decide), q2 51 (by decide), a51]
  · rw [q4 52 (by decide), q3 52 (by decide), q2 52 (by decide), a52, hM]; push_cast; ring
  · rw [dF.2.2.2 _ (hHd j hj), cF.2.2.2 _ id]; exact bLT j hj
  · have F1 := f11_mono aF (Wp' := BP) (Wr' := BR) (by decide) (by simp)
      (Wm' := HdMem (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp)
      (Wi' := fun z => (wLB ≤ z ∧ z < wLB + dp) ∨
        HdIM (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp z)
      (fun _ h => h.elim) (fun _ h => h.elim)
    have F2 := f11_mono bF (Wp' := BP) (Wr' := BR) (by decide) (by decide)
      (Wm' := HdMem (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp)
      (Wi' := fun z => (wLB ≤ z ∧ z < wLB + dp) ∨
        HdIM (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp z)
      (fun _ h => h.elim) (fun _ h => Or.inl (by push_cast at h ⊢; exact h))
    have F3 := f11_mono cF (Wp' := BP) (Wr' := BR) (by decide) (by decide)
      (Wm' := HdMem (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp)
      (Wi' := fun z => (wLB ≤ z ∧ z < wLB + dp) ∨
        HdIM (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp z)
      (fun _ h => h.elim) (fun _ h => h.elim)
    have F4 := f11_mono dF (Wp' := BP) (Wr' := BR) (by decide) (by simp)
      (Wm' := HdMem (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp)
      (Wi' := fun z => (wLB ≤ z ∧ z < wLB + dp) ∨
        HdIM (bT + RT + Y * 2 ^ (2 ^ c) + 1) (2 * (Y * 2 ^ (2 ^ c)) + 1) dp z)
      (fun _ h => h) (fun _ h => Or.inr h)
    exact f11_trans (f11_trans (f11_trans F1 F2) F3) F4

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_pre_phase_b := @DetANN.Thm11.outer_pre_phase_b
