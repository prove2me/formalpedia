-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:17:54.435033+00:00
-- url     : https://prove2.me/submissions/88cb2d1d-fb82-4b30-af71-7df593f30f48

import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevelsInit
open DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.NativeParseLevels (arenaAt doneAt)

theorem solution : NativeParseLevelsInit.Spec := by
  intro b power k s before after R B jobs ops decs names U H
  have hUdef : arenaSize b power s=U := rfl
  have hHdef : levels b s=H := rfl
  clear_value U H
  intro init zero kinds hB hU hJ hJR hH hF hR
  obtain ⟨_,_,_,dir,frame⟩:=init
  rw [hUdef] at dir
  simp only [hHdef] at frame
  have hFs : firstSource b s=directory+5*H+32 := by rw [← hHdef];rfl
  have keep (i : ℕ) (hi : U ≤ i) : after.mem i=0 := by
    rw [frame i (Or.inr (by unfold directory at hFs;omega)) (by unfold directory at hFs;omega)
      (Or.inr (by unfold header directory at *;omega)) (Or.inr (by unfold directory at *;omega))];exact zero i
  have rowL : ∀ l<H,rowAt after.mem directory l (rows U l) := by
    intro l hl
    have hr : l/2 < rounds b s := by rw [← hHdef] at hl;change l < 2*rounds b s at hl;omega
    rcases Nat.even_or_odd l with ⟨m,hm⟩|⟨m,hm⟩
    · have e : l=2*(l/2) := by omega
      have := (dir (l/2) hr).1;rw [← e] at this
      simpa [rows,show l%2=0 by omega] using this
    · have e : l=2*(l/2)+1 := by omega
      have := (dir (l/2) hr).2;rw [← e] at this
      simpa [rows,show l%2=1 by omega] using this
  refine ⟨by unfold directory;omega,by simp [DirectoryParseRepair.minSource,hFs],fun l hl=>?_⟩
  have src0 : after.mem (rowAddress directory l)=0 := by
    have := rowL l hl ⟨0,by norm_num⟩
    simp [PassRow.words] at this;rw [this]
    unfold rows;split_ifs <;> rfl
  have hk := kinds l
  have hU0 : U≠0 := by omega
  have hHR : 2 ≤ H+0 ∨ True := Or.inr trivial
  by_cases ev : l%2=0
  · rw [if_pos ev] at hk
    have aEq : arenaAt ops (arenas R B jobs U H) l=⟨R,B,U,U,jobs,H⟩ := by unfold arenaAt;rw [hk];rfl
    rw [aEq];dsimp only
    refine ⟨⟨hB,hU,le_rfl,by (try dsimp only);unfold MeasuredSpliceCompanion.base;omega,hJR,hH⟩,hF,rfl,rfl,
      by unfold DualPatchFringes.scratch;nlinarith,by unfold MeasuredSpliceCompanion.base DualPatchFringes.scratch;omega,
      by simp [rows,ev,emptyRun,runCompanion],?_,?_,rowL l hl,src0,?_,trivial,src0,fun t ht=>by simp at ht⟩
    · simp [rows,ev,emptyRun,DirectoryParseRepair.sideBase,DirectoryParseRepair.zeroPlane];exact hR
    · simp [rows,ev,emptyRun,DirectoryParseRepair.sideBase,DirectoryParseRepair.zeroPlane,DualPatchFringes.scratch];nlinarith
    · refine ⟨by simp [doneAt],fun p hp=>?_,fun p _ _=>?_⟩
      · simp [doneAt,NativeCompanionSchedule.bit];exact keep _ (by (try dsimp only);unfold MeasuredSpliceCompanion.base;omega)
      · exact keep _ (by (try dsimp only);unfold MeasuredSpliceCompanion.base;omega)
  · rw [if_neg ev] at hk
    have aEq : arenaAt ops (arenas R B jobs U H) l=⟨R,B,U,34*U,jobs,H⟩ := by unfold arenaAt;rw [hk];rfl
    rw [aEq];dsimp only
    have hr : l/2 < rounds b s := by rw [← hHdef] at hl;change l < 2*rounds b s at hl;omega
    have Hr : H=2*rounds b s := by rw [← hHdef];rfl
    have side : (70*U+2*U*(l/2)) < R := by
      have : 2*U*(l/2) ≤ U*H := by rw [Hr];nlinarith
      nlinarith
    refine ⟨⟨hB,hU,by (try dsimp only);omega,by (try dsimp only);unfold MeasuredSpliceCompanion.base;omega,hJR,hH⟩,hF,rfl,rfl,
      by unfold DualPatchFringes.scratch;nlinarith,by unfold MeasuredSpliceCompanion.base DualPatchFringes.scratch;omega,
      by simp [rows,ev,emptyHalf,halfCompanion],?_,?_,rowL l hl,src0,?_,trivial,src0,fun t ht=>by simp at ht⟩
    · have : (70*U+2*U*(l/2))≠0 := by omega
      simp [rows,ev,emptyHalf,DirectoryParseRepair.sideBase,sidePlane,this,hU0];exact side
    · have : (70*U+2*U*(l/2))≠0 := by omega
      simp [rows,ev,emptyHalf,DirectoryParseRepair.sideBase,sidePlane,this,DualPatchFringes.scratch,hU0];omega
    · refine ⟨by simp [doneAt],fun p hp=>?_,fun p _ _=>?_⟩
      · simp [doneAt,NativeCompanionSchedule.bit];exact keep _ (by (try dsimp only);unfold MeasuredSpliceCompanion.base;omega)
      · exact keep _ (by (try dsimp only);unfold MeasuredSpliceCompanion.base;omega)
