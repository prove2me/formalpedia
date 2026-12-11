-- Prove2me | solution 1 for DynApproxIdx.Main.fixed_scale_query_arena_geometry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:13:35.46728+00:00
-- url     : https://prove2.me/submissions/409ef92d-3af7-49ac-912a-e6ed5f7d483b

import Definitions.hex_38.hex_b7.Def_DynApproxIdx_Main_FixedScaleQueryArena

open DynApproxIdx.Main DynApproxIdx.Main.FixedScaleQueryArena
open DynApproxIdx.Main.NativePermanentEditLayout (inverse start)
open DynApproxIdx.Main.FixedScaleController (sidePlane)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)
open DynApproxIdx.Main.NativeMeasuredSplice (Enough)

theorem solution : FixedScaleQueryArena.Spec := by
  intro R B U H N depth level round uLarge capacity levelFit roundFit fit radix height p
  have levelWords : level*N ≤ (H+1)*N := Nat.mul_le_mul_right _ (by omega)
  have quota : N ≤ (H+1)*N := by
    simpa using Nat.mul_le_mul_right N (show 1 ≤ H+1 by omega)
  have shift : round*U ≤ H*U := Nat.mul_le_mul_right _ roundFit
  have invVal : inverse U H=(104+2*H)*U := by unfold inverse start;ring
  have invFloor : 104*U ≤ inverse U H := by rw [invVal];exact Nat.mul_le_mul_right _ (by omega)
  have lines : 5*(H+1) ≤ limit U H := by
    calc
      _ ≤ (104+2*H)*4 := by omega
      _ ≤ (104+2*H)*U := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by unfold limit;rw [invVal];omega
  have unit : U ≤ limit U H := by unfold limit;omega
  have normCap : 16*((H+1)*N) ≤ U := by simpa only [Nat.mul_assoc] using capacity
  have sideLow : 128 ≤ p.persistentSide := by
    simp [p,planes,sidePlane];omega
  have flag : p.persistentSide+N ≤ p.persistentFlag := by simp [p,planes];omega
  have persistentThenTemp : p.persistentFlag+N ≤ p.querySide := by
    simp only [p,planes,sidePlane,tempSide]
    rw [invVal]
    ring_nf at shift ⊢
    omega
  have tempFlags : p.querySide+N ≤ p.queryFlag := by simp [p,planes]
  have logStart : p.queryFlag+N ≤ journal U H := by
    simp only [p,planes,tempSide,journal]
    rw [Nat.mul_assoc]
    omega
  have logRoom : journal U H < R := by unfold journal frame limit at *;omega
  have workLow : 128 ≤ work U N level := by unfold work;omega
  have workBefore : work U N level+N ≤ packets U N H := by
    unfold packets work
    rw [Nat.add_mul,Nat.one_mul]
    have used := Nat.mul_le_mul_right N levelFit
    omega
  have packetEnd : packets U N H+3*N ≤ p.persistentSide := by
    simp only [packets,work,p,planes,sidePlane]
    omega
  have journalEnd : journal U H+2*(H+1)*N ≤ top U H := by
    unfold journal top
    simp only [Nat.mul_assoc]
    omega
  have beforeQuery : p.queryFlag+N ≤ top U H := logStart.trans (by omega)
  have permanentBefore : p.persistentFlag+N ≤ top U H :=
    persistentThenTemp.trans ((Nat.le_add_right p.querySide N).trans (tempFlags.trans ((Nat.le_add_right _ _).trans beforeQuery)))
  have permanentSideBefore : p.persistentSide+N ≤ top U H :=
    flag.trans ((Nat.le_add_right p.persistentFlag N).trans permanentBefore)
  have tempSideBefore : p.querySide+N ≤ top U H := tempFlags.trans ((Nat.le_add_right _ _).trans beforeQuery)
  refine ⟨⟨sideLow,flag,persistentThenTemp,tempFlags,logStart,logRoom⟩,workLow,workBefore,packetEnd,journalEnd,
    ⟨permanentSideBefore,permanentBefore,tempSideBefore,beforeQuery⟩,?_,?_,?_,?_,?_,?_⟩
  · intro next
    unfold Enough arena
    have k : 256 ≤ limit U H := by omega
    cases next <;> simp only [companion,base,jobs] <;> unfold frame at fit <;>
      exact ⟨radix,by omega,by omega,by omega,by omega,height⟩
  · unfold jobs directory;omega
  · unfold directory widthPlane;omega
  · unfold widthPlane sourceA;omega
  · unfold sourceA sourceB;omega
  · unfold sourceB frame;omega
