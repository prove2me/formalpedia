-- Prove2me | solution 1 for DynApproxIdx.Main.native_access_suspended_build_word_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:26:17.301409+00:00
-- url     : https://prove2.me/submissions/9b2f8877-2cb5-40b5-811a-6254759689e9

import Definitions.hex_e3.hex_bb.Def_DynApproxIdx_Main_NativeSavedWordFrame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeSavedWordFrame

private theorem samePut {w : ℕ} (s : State w) (r i : ℕ) (v : BitVec w) (ne : i≠r) :
    (put s r v).mem i=s.mem i := by simp [put,Function.update_of_ne ne]
private theorem atPut {w : ℕ} (s : State w) (r : ℕ) (v : BitVec w) :
    (put s r v).mem r=v := by simp [put]

private theorem constRun {w : ℕ} (s : State w) (r n : ℕ) :
    ∃ (ticks : ℕ) (d : State w),ticks≤(constCode r n).size ∧ Exec (constCode r n) s ticks d ∧
      d.mem r=BitVec.ofNat w n ∧ Frame s d [r,r+1] := by
  rw [constCode]
  split
  next hz =>
    subst n
    exact ⟨1,put s r 0,le_rfl,.prim (by simp [Prim.eval]),by simp [atPut],rfl,rfl,
      fun i off=>samePut _ _ _ _ (fun h=>off (h ▸ List.Mem.head _))⟩
  split
  next ho =>
    subst n
    exact ⟨1,put s r 1,le_rfl,.prim rfl,by simp [atPut],rfl,rfl,
      fun i off=>samePut _ _ _ _ (fun h=>off (h ▸ List.Mem.head _))⟩
  next hz ho =>
    obtain ⟨ticks,u,bound,ran,result,ui,uo,heapU⟩:=constRun s r (n/2)
    let twice:=put u r (u.mem r+u.mem r)
    have hTwo : twice.mem r=BitVec.ofNat w (n/2+n/2) := by
      simp only [twice,atPut,result,BitVec.ofNat_add]
    have double : Exec (.prim (.add r r r)) u 1 twice := .prim rfl
    have heapTwo (i : ℕ) (off : i∉([r,r+1] : List ℕ)) : twice.mem i=s.mem i :=
      (samePut _ _ _ _ (fun h=>off (h ▸ List.Mem.head _))).trans (heapU i off)
    by_cases odd : n%2=1
    · simp only [odd,if_true]
      let one:=put twice (r+1) 1
      let d:=put one r (one.mem r+one.mem (r+1))
      have digit : Exec (.prim (.one (r+1))) twice 1 one := .prim rfl
      have appendBit : Exec (.prim (.add r r (r+1))) one 1 d := .prim rfl
      refine ⟨ticks+(1+(1+1)),d,?_,.seq ran (.seq double (.seq digit appendBit)),?_,ui,uo,?_⟩
      · simp only [Block.size];omega
      · have idx : r≠r+1 := by omega
        have addBit : n=n/2+n/2+1 := by omega
        change (put one r (one.mem r+one.mem (r+1))).mem r=_
        rw [atPut,show one.mem r=twice.mem r from samePut _ _ _ _ idx,
          show one.mem (r+1)=1 from atPut _ _ _,hTwo]
        change BitVec.ofNat w (n/2+n/2)+BitVec.ofNat w 1=BitVec.ofNat w n
        rw [←BitVec.ofNat_add,←addBit]
      · intro i off
        have p : i≠r := fun eq=>off (eq ▸ List.Mem.head _)
        have q : i≠r+1 := fun eq=>off (eq ▸ List.Mem.tail _ (List.Mem.head _))
        exact (samePut _ _ _ _ p).trans ((samePut _ _ _ _ q).trans (heapTwo i off))
    · simp only [odd,if_false]
      refine ⟨ticks+(1+0),twice,?_,.seq ran (.seq double (.skip _)),?_,ui,uo,heapTwo⟩
      · simp only [Block.size];omega
      · rw [hTwo]
        congr 1
        omega
termination_by n
decreasing_by omega

private theorem addressRun {w : ℕ} (base r : ℕ) (s : State w) (ok : Fits base r s) :
    ∃ (ticks : ℕ) (d : State w),ticks ≤ (NativeSavedWordFrame.address r).size ∧
      Exec (NativeSavedWordFrame.address r) s ticks d ∧
      (d.mem 6).toNat=slot base r ∧ Frame s d [6,7] := by
  obtain ⟨l,u,bound,ran,k,ui,uo,heapU⟩:=constRun s 6 (1+r)
  have f : u.mem 63=s.mem 63 := heapU _ (by decide)
  have fb : s.mem 63=BitVec.ofNat w base := by
    apply BitVec.eq_of_toNat_eq
    have low : base < 2^w := by have hi:=ok.2.1;unfold slot at hi;omega
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt low]
    exact ok.2.2
  let d:=put u 6 (u.mem 6+u.mem 63)
  have addr : (d.mem 6).toNat=slot base r := by
    change ((put u 6 (u.mem 6+u.mem 63)).mem 6).toNat=slot base r
    rw [atPut,k,f,fb,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    · unfold slot;omega
    · have h:=ok.2.1;unfold slot at h;omega
  refine ⟨l+1,d,by simpa [NativeSavedWordFrame.address,Block.size] using Nat.add_le_add_right bound 1,
    .seq ran (.prim rfl),addr,ui,uo,?_⟩
  intro i off
  have ne : i≠6 := by intro eq;subst i;exact off (by simp)
  exact (samePut u 6 i _ ne).trans (heapU i off)

theorem solution : NativeSavedWordFrame.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro w base r dst s room below
    obtain ⟨ticks,u,budget,run,addr,ui,uo,heap⟩:=addressRun base r s room
    let d:=put u dst (u.mem (u.mem 6).toNat)
    refine ⟨ticks+1,d,by simpa [fetch,Block.size] using Nat.add_le_add_right budget 1,
      .seq run (.prim rfl),?_,ui,uo,?_⟩
    · have lo := room.1
      rw [atPut,addr]
      apply heap
      simp [slot]
      omega
    · intro i off
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at off
      exact (samePut _ _ _ _ off.2.2).trans (heap i (by simp [off.1,off.2.1]))
  · intro w base r src s room below
    obtain ⟨ticks,u,budget,run,addr,ui,uo,heap⟩:=addressRun base r s room
    let d:=put u (u.mem 6).toNat (u.mem src)
    refine ⟨ticks+1,d,by simpa [save,Block.size] using Nat.add_le_add_right budget 1,
      .seq run (.prim rfl),?_,ui,uo,?_⟩
    · change (put u (u.mem 6).toNat (u.mem src)).mem (slot base r)=_
      simp only [addr,atPut]
      apply heap
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]
      omega
    · intro i off
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at off
      exact (samePut _ _ _ _ (by rw [addr];exact off.2.2)).trans (heap i (by simp [off.1,off.2.1]))
  · intro w base pc s floor atBase pcFit
    obtain ⟨ticks,u,budget,run,known,ui,uo,heap⟩:=constRun s 2 pc
    have keep : (u.mem 63).toNat=base := (congrArg BitVec.toNat (heap 63 (by decide))).trans atBase
    let d:=put u (u.mem 63).toNat (u.mem 2)
    refine ⟨ticks+1,d,by simpa [setPC,Block.size] using Nat.add_le_add_right budget 1,.seq run (.prim rfl),?_,ui,uo,?_⟩
    · change ((put u (u.mem 63).toNat (u.mem 2)).mem base).toNat=pc
      rw [keep,atPut,known,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pcFit]
    · intro i off
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at off
      exact (samePut _ _ _ _ (by rw [keep];exact off.2.2)).trans (heap i (by simp [off.1,off.2.1]))
