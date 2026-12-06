-- Prove2me | solution 1 for Tile.Construction.Travel.AdjacentConsistent.travel_RS
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:30:06.051458+00:00
-- url     : https://prove2.me/submissions/9de15505-ace3-40e8-9b78-8bacffd30ae8

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Travel.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

theorem station_bounds_checked (p : Parity) (b w : Bool) :
    station_bounds_check p b w = true := by
  cases p <;> cases b <;> cases w <;> decide

/-- The checked source bounds apply to every actual native station entry. -/
theorem station_bounds (p : Parity) (b w : Bool) (a : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) :
    -1 ≤ a.c.2.1 ∧ a.c.2.1 ≤ 20 ∧ (16 ≤ a.c.2.1 → a.c.1 ≤ 5) ∧
      a.c ≠ (-1,18,0) ∧ (a.c.1 = 31 → a.c.2.1 ≤ 3 → a.c = (31,1,0)) := by
  have h := List.all_eq_true.mp (station_bounds_checked p b w) a ha
  simpa only [decide_eq_true_eq] using h

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC mem_segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

/-- Source-body decomposition, using the checked arbitrary-length mem_segsC. -/
theorem route_cases (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L - 1)) :
    q = headCell (L - 1) ∨
    (∃ t ∈ tailC, q = t + sh L) ∨
    (∃ a ∈ segC .first, q = a + sh L) ∨
    (∃ j : Nat, 1 ≤ j ∧ j < L ∧
      ∃ a ∈ segC .middle, q = a + sh j) ∨
    (∃ a ∈ headPiece.map Prod.fst, q = a + sh 0) := by
  have hsub : (L - 1) + 1 = L := by omega
  simp only [trvCells, Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,
    hsub, List.mem_cons, List.mem_append] at hq
  rcases hq with hhead | ht | hf | hm | hh
  · exact Or.inl hhead
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    exact Or.inr (Or.inl ⟨a, ha, he.symm⟩)
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hf
    exact Or.inr (Or.inr (Or.inl ⟨a, ha, he.symm⟩))
  · obtain ⟨j, hj1, hjm, a, ha, rfl⟩ := mem_segsC hm
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, hj1, by omega, a, ha, rfl⟩)))
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, he.symm⟩)))

theorem station_box (p : Parity) (b v : Bool) :
    ∀ e ∈ Tile.Construction.Travel.J.entsT p b v,
      -1 ≤ e.c.1 ∧ e.c.1 ≤ 31 ∧ -1 ≤ e.c.2.1 := by
  intro e he
  have hx := (Tile.Construction.Travel.J.allShapesT p b v).slab e he
  exact ⟨hx.1.1,hx.1.2,(station_bounds p b v e he).1⟩

theorem tail_y :
    ∀ a ∈ tailC, a.2.1 ≤ 8 := by decide

theorem seg_y (ph : Phase) :
    ∀ a ∈ segC ph,
      8 ≤ a.2.1 ∧ a.2.1 ≤ (if ph = .first then (18 : ℤ) else 19) := by
  cases ph <;> decide

theorem seg_high_x (ph : Phase) :
    ∀ a ∈ segC ph, 16 ≤ a.2.1 →
      -3 ≤ a.1 ∧ a.1 ≤ 2 := by
  cases ph <;> decide

theorem head_box :
    ∀ a ∈ headPiece.map Prod.fst,
      -2 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by
  decide

theorem rs_first_check (p : Parity) (b v : Bool) :
    rsLeaf .first 1 p b v = true := by
  cases p <;> cases b <;> cases v <;> decide

theorem rs_middle_check (p : Parity) (b v : Bool) :
    rsLeaf .middle 0 p b v = true ∧
    rsLeaf .middle 1 p b v = true := by
  cases p <;> cases b <;> cases v <;> decide

theorem rs_head_check (p : Parity) (b v : Bool) :
    rsHeadLeaf p b v = true := by
  cases p <;> cases b <;> cases v <;> decide

theorem rs_leaf_ne (ph : Phase) (delta : ℤ)
    (p : Parity) (b v : Bool) (h : rsLeaf ph delta p b v = true)
    (a : Pt) (ha : a ∈ segC ph)
    (e : Ent) (he : e ∈ Tile.Construction.Travel.J.entsT p b v) :
    (a.1 + 32 * delta - 1, a.2.1, a.2.2) ≠ up17 e.c := by
  intro hEq
  have hy := congrArg (fun q : Pt => q.2.1) hEq
  simp only [up17] at hy
  have eymin := (station_box p b v e he).2.2
  have aymax : a.2.1 ≤ 19 := by
    have hm := (seg_y ph a ha).2
    split_ifs at hm <;> omega
  have haY : 16 ≤ a.2.1 := by omega
  have heY : e.c.2.1 ≤ 2 := by omega
  have ha' : a ∈ (segC ph).filter (fun a => decide (16 ≤ a.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have he' : e ∈ (Tile.Construction.Travel.J.entsT p b v).filter
      (fun e => decide (e.c.2.1 ≤ 2)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro he heY
  exact (of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp h) a ha')) e he')) hEq

theorem rs_head_ne (p : Parity) (b v : Bool)
    (a : Pt) (ha : a ∈ headPiece.map Prod.fst)
    (e : Ent) (he : e ∈ Tile.Construction.Travel.J.entsT p b v) :
    (a.1 - 1, a.2.1, a.2.2) ≠ up17 e.c := by
  intro hEq
  have hy := congrArg (fun q : Pt => q.2.1) hEq
  simp only [up17] at hy
  have eymin := (station_box p b v e he).2.2
  have aymax := (head_box a ha).2.2.2
  have haY : 16 ≤ a.2.1 := by omega
  have heY : e.c.2.1 ≤ 8 := by omega
  have ha' : a ∈ (headPiece.map Prod.fst).filter (fun a => decide (16 ≤ a.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have he' : e ∈ (Tile.Construction.Travel.J.entsT p b v).filter
      (fun e => decide (e.c.2.1 ≤ 8)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro he heY
  exact (of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      (rs_head_check p b v)) a ha')) e he')) hEq

theorem rs_xyz (a e : Pt) (j c : Nat)
    (h : a + sh j = up17 (sx (32 * (c : ℤ)) e)) :
    a.1 + 32 * (j : ℤ) - 1 = e.1 + 32 * (c : ℤ) ∧
    a.2.1 = 17 + e.2.1 ∧ a.2.2 = e.2.2 := by
  have hx := congrArg (fun q : Pt => q.1) h
  have hy := congrArg (fun q : Pt => q.2.1) h
  have hz := congrArg (fun q : Pt => q.2.2) h
  simp [sh,sx,up17,Prod.fst_add,Prod.snd_add] at hx hy hz
  exact ⟨by omega,by omega,by omega⟩

theorem rs_local (a e : Pt) (j c : Nat) (delta : ℤ)
    (h : a + sh j = up17 (sx (32 * (c : ℤ)) e))
    (hd : (j : ℤ) = (c : ℤ) + delta) :
    (a.1 + 32 * delta - 1, a.2.1, a.2.2) = up17 e := by
  obtain ⟨hx, hy, hz⟩ := rs_xyz a e j c h
  apply Prod.ext
  · dsimp [up17]; omega
  · apply Prod.ext
    · dsimp [up17]; omega
    · dsimp [up17]; omega

/-- OLD emitted route / NEXT unsheared station. Every width L≥2 and
    every actual next station column c<L; station parity/read/written
    parameters are deliberately arbitrary, because no coupling is needed. -/
theorem travel_RS_proof (L : Nat) (hL : 2 ≤ L)
    (p : Parity) (b v : Bool) (c : Nat) (hc : c < L)
    (e : Ent) (he : e ∈ Tile.Construction.Travel.J.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L - 1)) :
    q ≠ up17 (sx (32 * (c : ℤ)) e.c) := by
  intro hEq
  obtain ⟨exlo, exhi, eylo⟩ := station_box p b v e he
  rcases route_cases L hL q hq with hhead | htail | hfirst | hmiddle | hlast
  · rw [hhead] at hEq
    have hy := congrArg (fun x : Pt => x.2.1) hEq
    simp [headCell, sh, up17, sx, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := htail
    have hy := (rs_xyz a e.c L c hEq).2.1
    have hbound := tail_y a ha
    omega
  · obtain ⟨a, ha, rfl⟩ := hfirst
    obtain ⟨hx, hy, hz⟩ := rs_xyz a e.c L c hEq
    have hu : 16 ≤ a.2.1 := by omega
    obtain ⟨axlo, axhi⟩ := seg_high_x .first a ha hu
    have hd : (L : ℤ) = (c : ℤ) + 1 := by
      have hcc : (c : ℤ) < L := by exact_mod_cast hc
      omega
    have heq : (a.1 + 32 * (1 : ℤ) - 1,
        a.2.1, a.2.2) = up17 e.c :=
      rs_local a e.c L c 1 hEq hd
    exact rs_leaf_ne .first 1 p b v (rs_first_check p b v)
      a ha e he heq
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hmiddle
    obtain ⟨hx, hy, hz⟩ := rs_xyz a e.c j c hEq
    have hu : 16 ≤ a.2.1 := by omega
    obtain ⟨axlo, axhi⟩ := seg_high_x .middle a ha hu
    have hdiff : (j : ℤ) = (c : ℤ) ∨
        (j : ℤ) = (c : ℤ) + 1 := by
      omega
    rcases hdiff with hd | hd
    · have heq : (a.1 + 32 * (0 : ℤ) - 1,
          a.2.1, a.2.2) = up17 e.c :=
        rs_local a e.c j c 0 hEq (by omega)
      exact rs_leaf_ne .middle 0 p b v (rs_middle_check p b v).1
        a ha e he heq
    · have heq : (a.1 + 32 * (1 : ℤ) - 1,
          a.2.1, a.2.2) = up17 e.c :=
        rs_local a e.c j c 1 hEq hd
      exact rs_leaf_ne .middle 1 p b v (rs_middle_check p b v).2
        a ha e he heq
  · obtain ⟨a, ha, rfl⟩ := hlast
    obtain ⟨hx, hy, hz⟩ := rs_xyz a e.c 0 c hEq
    obtain ⟨axlo, axhi, aylo, ayhi⟩ := head_box a ha
    have hc0 : c = 0 := by
      have hcn : (0 : ℤ) ≤ (c : ℤ) := by exact_mod_cast (Nat.zero_le c)
      omega
    subst c
    have heq : (a.1 - 1, a.2.1, a.2.2) = up17 e.c :=
      by simpa only [mul_zero,add_zero] using rs_local a e.c 0 0 0 hEq (by omega)
    exact rs_head_ne p b v a ha e he heq

end Tile.Construction.Travel.AdjacentConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.AdjacentConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv) in
open Tile.Construction.Travel.Word (stageVal stageWord) in
open Tile.Construction.Travel.RouteOK (modeAt) in
open Tile.Construction.Passes.Fan.StructuralWord (chainId) in
open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt) in
open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC) in
open Tile.Construction.Family.SelectKeyedRoute (Phase) in
open Tile.Construction.Chain.LiftOutBox (sx) in
theorem solution :
    ∀ (L : Nat) (hL : 2 ≤ L)
    (p : Parity) (b v : Bool) (c : Nat) (hc : c < L)
    (e : Ent) (he : e ∈ Tile.Construction.Travel.J.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L - 1)),
    q ≠ up17 (sx (32 * (c : ℤ)) e.c) :=
  @Tile.Construction.Travel.AdjacentConsistent.travel_RS_proof
end
