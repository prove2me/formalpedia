-- Prove2me | solution 1 for DynApproxIdx.Main.native_branch_on_two_bounded_words
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:10:35.460678+00:00
-- url     : https://prove2.me/submissions/a0dcca00-a13d-43bb-a18c-edb5890961c6

import Definitions.hex_8c.hex_ff.Def_DynApproxIdx_Main_NativeBranchBoundedUnsigned
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeBranchBoundedUnsigned
set_option maxHeartbeats 2300000
private theorem subSign {w : ℕ} (a b : BitVec w) (ha : 2*a.toNat<2^w) (hb : 2*b.toNat<2^w) :
    (a-b).msb=decide (a.toNat<b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  by_cases lt : a.toNat<b.toNat
  · rw [BitVec.toNat_sub_of_lt lt];omega
  · rw [BitVec.toNat_sub_of_le (Nat.le_of_not_gt lt)];omega
private theorem stepOn {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n : ℕ) :
    run P ω s (n+1)=step P ω (run P ω s n) := Function.iterate_succ_apply' ..
private theorem assignAt {w : ℕ} (s : Config w) (i j : ℕ) (v : BitVec w) (h:j≠i) :
    (s.assign i v).mem j=s.mem j := by simp [Config.assign,Function.update_of_ne h]
private theorem assignCells {w : ℕ} (s : Config w) (i : ℕ) (v : BitVec w) :
    usedCells (s.assign i v) ≤ usedCells s+1 := by
  refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
  intro j hj
  by_cases eq:j=i
  · simp [eq]
  · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne eq] using hj

theorem solution : NativeBranchBoundedUnsigned.Spec := by
  intro w pc r a b x y yes no P ω s here pos ax by_ hx hy
  let u:=s.assign r (s.mem a-s.mem b)
  have i0 : P[pc]?=some (.sub r a b) := by simpa [code] using here 0 (by simp [code])
  have i1 : P[pc+1]?=some (.bltz r yes) := here 1 (by simp [code])
  have i2 : P[pc+2]?=some (.jmp no) := here 2 (by simp [code])
  have run0 : run P ω s 0=s := rfl
  have run1 : run P ω s 1=u := by rw [stepOn P ω s 0,run0];simp [step,pos,i0,u]
  have upc : u.pc=pc+1 := by simp [u,Config.assign,pos]
  have flag : (u.mem r).msb=decide (x < y) := by
    have eq : u.mem r=s.mem a-s.mem b := by simp [u,Config.assign]
    rw [eq]
    rw [subSign _ _ (by omega) (by omega),ax,by_]
  have alive0 : ¬IsCompleted P s := by simp [IsCompleted,pos,i0]
  have alive1 : ¬IsCompleted P u := by simp [IsCompleted,upc,i1]
  have sU : usedCells u ≤ usedCells s+1 := assignCells ..
  by_cases lt:x < y
  · let d:Config w:={u with pc:=yes}
    have run2 : run P ω s 2=d := by rw [stepOn P ω s 1,run1];simp [step,upc,i1,flag,lt,d]
    simp only [ticks,if_pos lt,target,run2]
    refine ⟨rfl,fun _ hi=>assignAt s r _ _ hi,rfl,rfl,?_,?_⟩
    · intro i hi;interval_cases i
      · rwa [run0]
      · rwa [run1]
    · intro i hi;interval_cases i
      · rw [run0];simp
      · rw [run1];exact ⟨rfl,sU⟩
      · rw [run2];exact ⟨rfl,sU⟩
  · let v:Config w:={u with pc:=pc+2}
    let d:Config w:={v with pc:=no}
    have run2 : run P ω s 2=v := by rw [stepOn P ω s 1,run1];simp [step,upc,i1,flag,lt,v]
    have run3 : run P ω s 3=d := by rw [stepOn P ω s 2,run2];simp [step,v,i2,d]
    simp only [ticks,if_neg lt,target,run3]
    refine ⟨rfl,fun _ hi=>assignAt s r _ _ hi,rfl,rfl,?_,?_⟩
    · intro i hi;interval_cases i
      · rwa [run0]
      · rwa [run1]
      · rw [run2];simp [IsCompleted,v,i2]
    · intro i hi;interval_cases i
      · rw [run0];simp
      · rw [run1];exact ⟨rfl,sU⟩
      · rw [run2];exact ⟨rfl,sU⟩
      · rw [run3];exact ⟨rfl,sU⟩
