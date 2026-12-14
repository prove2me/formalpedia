-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_header_swap
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:41:58.989839+00:00
-- url     : https://prove2.me/submissions/6f75d5d6-6cfa-4bf9-b4d8-5a35a5432230

import Definitions.hex_0a.hex_2c.Def_DynApproxIdx_Main_NativeRawHeaderSwap
import Theorems.hex_ff.hex_09.Thm_DynApproxIdx_Main_native_link_modular_word_block

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRawHeaderSwap
open DynApproxIdx.Main.FixedScaleController (header directory)
set_option maxHeartbeats 1300000

private theorem asWord {w : ℕ} (a : BitVec w) : a = BitVec.ofNat w a.toNat :=
  by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]

private theorem setupRun {w h : ℕ} (s : State w)
    (bound : base h < 2^w) (d : (s.mem 132).toNat = directory) (levels : (s.mem 133).toNat=h) :
    ∃ t, Exec setup s 5 t ∧ (t.mem 61).toNat=base h ∧ t.mem 63=1 ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j, j≠61 → j≠63 → t.mem j=s.mem j := by
  let a := put s 61 (s.mem 133+s.mem 133)
  let b := put a 61 (a.mem 61+a.mem 61)
  let c := put b 61 (b.mem 61+b.mem 133)
  let x := put c 61 (c.mem 61+c.mem 132)
  let t := put x 63 1
  have ea : Exec (.prim (.add 61 133 133)) s 1 a := .prim rfl
  have eb : Exec (.prim (.add 61 61 61)) a 1 b := .prim rfl
  have ec : Exec (.prim (.add 61 61 133)) b 1 c := .prim rfl
  have ex : Exec (.prim (.add 61 61 132)) c 1 x := .prim rfl
  have et : Exec (.prim (.one 63)) x 1 t := .prim rfl
  refine ⟨t,.seq ea (.seq eb (.seq ec (.seq ex et))),?_,by simp [t,put],rfl,rfl,?_⟩
  · have hh : s.mem 133=BitVec.ofNat w h := by rw [←levels]; exact asWord _
    have hd : s.mem 132=BitVec.ofNat w directory := by rw [←d]; exact asWord _
    simp [t,x,c,b,a,put,hh,hd,← BitVec.ofNat_add]
    rw [show h+h+(h+h)+h+directory=base h by unfold base; omega,Nat.mod_eq_of_lt bound]
  · intro j h1 h2
    simp [t,x,c,b,a,put,Function.update_of_ne h1,Function.update_of_ne h2]

private structure Moves {w : ℕ} (p : ℕ) (xs : List ℕ) (s t : State w) : Prop where
  active : ∀ i (hi : i < xs.length), t.mem xs[i] = s.mem (p+i)
  saved : ∀ i (hi : i < xs.length), t.mem (p+i) = s.mem xs[i]
  frame : ∀ j, j ∉ xs → (j < p ∨ p+xs.length ≤ j) → j≠61 → j≠62 → t.mem j = s.mem j
  input : t.input=s.input
  output : t.output=s.output

private theorem exchangeRun {w p r : ℕ} (s : State w) (rlo : 128 ≤ r) (rhi : r < p)
    (bound : p+1 < 2^w) (ptr : (s.mem 61).toNat=p) (one : s.mem 63=1) :
    ∃ t, Exec (exchange r) s 4 t ∧ (t.mem 61).toNat=p+1 ∧ t.mem 63=1 ∧
      t.mem r=s.mem p ∧ t.mem p=s.mem r ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ j, j≠r → j≠p → j≠61 → j≠62 → t.mem j=s.mem j := by
  let a := put s 62 (s.mem (s.mem 61).toNat)
  let b := put a (a.mem 61).toNat (a.mem r)
  let c := put b r (b.mem 62)
  let t := put c 61 (c.mem 61 + c.mem 63)
  have ea : Exec (.prim (.load 62 61)) s 1 a := .prim rfl
  have eb : Exec (.prim (.store 61 r)) a 1 b := .prim rfl
  have ec : Exec (.prim (.copy r 62)) b 1 c := .prim rfl
  have et : Exec (.prim (.add 61 61 63)) c 1 t := .prim rfl
  have ap : (a.mem 61).toNat=p := by simp [a,put,ptr]
  have ar : a.mem r=s.mem r := by simp [a,put,show r≠62 by omega]
  have b62 : b.mem 62=s.mem p := by simp [b,put,show 62≠p by omega,a,ptr]
  have c61 : c.mem 61=s.mem 61 := by
    simp [c,put,show 61≠r by omega,b,show 61≠p by omega,a,ptr]
  have c63 : c.mem 63=1 := by
    simp [c,put,show 63≠r by omega,b,show 63≠p by omega,a,ptr,one]
  refine ⟨t,.seq ea (.seq eb (.seq ec et)),?_,?_,?_,?_,rfl,rfl,?_⟩
  · have eq : s.mem 61 = BitVec.ofNat w p := by rw [←ptr];exact asWord _
    change ((put c 61 _).mem 61).toNat=_
    simp only [put,Function.update_self,c61,c63,eq]
    change (BitVec.ofNat w p + BitVec.ofNat w 1).toNat=_
    rw [←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  · simp [t,put,c63]
  · simp [t,put,show r≠61 by omega,c,b62]
  · simp [t,put,show p≠61 by omega,c,show p≠r by omega,b,ap,ar]
  · intro j jr jp j1 j2
    simp only [t,c,b,put,ap,Function.update_of_ne j1,Function.update_of_ne jr,Function.update_of_ne jp]
    simp [a,put,j2]

private theorem walkRun {w : ℕ} (xs : List ℕ) (s : State w) (p : ℕ) (hp : 160 < p)
    (bound : p+xs.length < 2^w) (distinct : xs.Nodup) (valid : ∀ x∈xs,128≤x ∧ x≤160)
    (ptr : (s.mem 61).toNat=p) (one : s.mem 63=1) :
    ∃ t, Exec (walk xs) s (4*xs.length) t ∧ Moves p xs s t := by
  induction xs generalizing s p with
  | nil =>
    exact ⟨s,.skip _,by constructor <;> simp⟩
  | cons r rs ih =>
    obtain ⟨lo,hi⟩:=valid r (by simp)
    obtain ⟨nr,dist⟩:=List.nodup_cons.mp distinct
    simp only [List.length_cons] at bound
    obtain ⟨u,eu,pu,ou,active,saved,ui,uo,fr⟩:=exchangeRun s lo (by omega) (by omega) ptr one
    have vr (x : ℕ) (hx : x∈rs) := valid x (List.mem_cons_of_mem _ hx)
    obtain ⟨t,et,mt⟩:=ih u (p+1) (by omega) (by omega) dist vr pu ou
    refine ⟨t,?_,?_⟩
    · rw [List.length_cons,show 4*(rs.length+1)=4+4*rs.length by omega]
      exact .seq eu et
    refine ⟨?_,?_,?_,mt.input.trans ui,mt.output.trans uo⟩
    · intro i ix
      cases i with
      | zero => exact (mt.frame _ nr (Or.inl (by omega)) (by omega) (by omega)).trans active
      | succ i =>
        have h : i < rs.length := by simpa using ix
        rw [List.getElem_cons_succ, mt.active _ h, show p+i.succ=p+1+i by omega]
        exact fr _ (by omega) (by omega) (by omega) (by omega)
    · intro i ix
      cases i with
      | zero =>
        have hn : p∉rs := fun h=>by have := vr _ h;omega
        exact (mt.frame _ hn (Or.inl (by omega)) (by omega) (by omega)).trans saved
      | succ i =>
        have h : i < rs.length := by simpa using ix
        have mem := List.getElem_mem h
        have := vr _ mem
        rw [List.getElem_cons_succ,show p+i.succ=p+1+i by omega,mt.saved _ h]
        exact fr _ (fun eq=>nr (eq ▸ mem)) (by omega) (by omega) (by omega)
    · intro j nj range j1 j2
      simp only [List.mem_cons,not_or] at nj
      simp only [List.length_cons] at range
      exact (mt.frame j nj.2 (by omega) j1 j2).trans (fr _ nj.1 (by omega) j1 j2)

private theorem run_add {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (a b : ℕ) :
    run P η c (a+b)=run P η (run P η c a) b := by
  unfold run
  rw [add_comm, Function.iterate_add_apply]
set_option maxHeartbeats 1500000 in
private theorem next_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) :
    usedCells (step P ω s) ≤ usedCells s+1 := by
  have one (i : ℕ) (v : BitVec w) :
      usedCells (s.assign i v) ≤ usedCells s+1 := by
    refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
    intro j h
    by_cases e : j=i
    · simp [e]
    · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne e] using h
  have persist (t : Config w) (e : t.mem=s.mem) : usedCells t ≤ usedCells s+1 := by simp [usedCells,e]
  cases a : P[s.pc]? with
  | none => simpa [step,a] using persist s rfl
  | some op =>
    cases op <;> simp only [step,a]
    all_goals first | apply one | apply persist _ rfl | (split <;> first | apply one | exact persist _ rfl)

private theorem run_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    usedCells (run P ω s i) ≤ usedCells s+i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run_add]
    change usedCells (step P ω _) ≤ _
    exact (next_cells P ω _).trans (by simpa only [Nat.cast_succ,←add_assoc] using add_le_add_left ih 1)

theorem solution : NativeRawHeaderSwap.Spec := by
  have valid : ∀x∈fields,128≤x ∧ x≤160 := by decide
  have size : NativeRawHeaderSwap.program.size=65 := by decide
  refine ⟨size,?_,?_⟩
  · intro w h pc P η c pos bound d levels here code
    have high : 160 < base h := by unfold base directory;omega
    obtain ⟨s,es,ptr,one,si,so,fs⟩:=setupRun (h:=h) (view c) (by omega) d levels
    obtain ⟨t,et,mt⟩:=walkRun fields s (base h) high bound (by decide) valid ptr one
    have trace : Exec NativeRawHeaderSwap.program (view c) 65 t := .seq es et
    obtain ⟨exit,eq,early,coins⟩:=native_link_modular_word_block w _ _ _ _ trace P η pc c code here rfl
    rw [size] at exit
    have mem : (run P η c 65).mem=t.mem := congrArg State.mem eq
    refine ⟨exit,(congrArg State.input eq).trans (mt.input.trans si),
      (congrArg State.output eq).trans (mt.output.trans so),?_,fun i hi=>(early i hi).2.2,
      fun i hi=>⟨coins i hi,run_cells _ _ _ _⟩⟩
    change Swapped h c.mem (run P η c 65).mem
    rw [mem]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact (mt.active i hi).trans (fs _ (by omega) (by omega))
    · intro i hi
      have := valid _ (List.getElem_mem hi)
      exact (mt.saved i hi).trans (fs _ (by omega) (by omega))
    · intro j nj r off
      exact (mt.frame j nj r (by omega) (by omega)).trans (fs _ (by omega) (by omega))
  · intro w h a b c ab bc j off
    by_cases hj : j ∈ fields
    · obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hj
      exact (bc.active i hi).trans (ab.saved i hi)
    by_cases range : j < base h ∨ base h+fields.length ≤ j
    · exact (bc.frame j hj range off).trans (ab.frame j hj range off)
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : base h ≤ j)
    have hi : i < fields.length := by omega
    exact (bc.saved i hi).trans (ab.active i hi)
