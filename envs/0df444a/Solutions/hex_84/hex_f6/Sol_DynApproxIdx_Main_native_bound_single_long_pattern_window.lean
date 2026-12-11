-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_single_long_pattern_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:58:18.142121+00:00
-- url     : https://prove2.me/submissions/8a063459-0da9-4ba0-9375-76cd083f303a

import Definitions.hex_31.hex_cb.Def_DynApproxIdx_Main_NativeOverhangWindowCost

open DynApproxIdx.Main DynApproxIdx.Main.NativeOverhangWindowCost
open DynApproxIdx.Main.NativeLiteralSliceEqual (Round)
open DynApproxIdx.Main.NativeFragmentEndpoint (depth)

private theorem compareBound (D : ℕ) (rs : List Round) (bounded : ∀r∈rs,depth r.a.tree ≤ D ∧ depth r.b.tree ≤ D) :
    NativeLiteralSliceEqual.work rs ≤ 546*(D+1)*(rs.length+1) := by
  induction rs with
  | nil => simp [NativeLiteralSliceEqual.work];omega
  | cons h rs ih =>
    obtain ⟨da,db⟩:=bounded h (by simp)
    have tail := ih (fun r hr=>bounded r (List.mem_cons_of_mem _ hr))
    simp only [NativeLiteralSliceEqual.work,List.length_cons]
    rw [Nat.mul_succ (546*(D+1)) (rs.length+1)]
    exact Nat.add_le_add (by omega) tail |>.trans_eq (Nat.add_comm ..)

theorem solution : NativeOverhangWindowCost.Spec := by
  intro D m k rows κ bounded
  let U:=scale D m rows.length
  let A:=546*(D+1)*(rows.length+1)
  let L:=Nat.clog 2 (m+1)
  let S:=NativeApproximatePath.paths (ShortWindow.canEdit κ) k
  have lead : 600 ≤ 600*(D+1)*(rows.length+1) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have U₀ : 600 ≤ U := lead.trans (Nat.le_mul_of_pos_right _ (by omega))
  have L₀ : (NativeLiteralSliceEqual.work rows+14)*L+17 ≤ U := by
    have old := compareBound D rows bounded
    change NativeLiteralSliceEqual.work rows ≤ A at old
    have k1 : A+14 ≤ 600*(D+1)*(rows.length+1) := by dsimp [A];nlinarith
    have k2 : 17 ≤ 600*(D+1)*(rows.length+1) := by nlinarith
    calc
      (NativeLiteralSliceEqual.work rows+14)*L+17 ≤ (A+14)*L+17 := by gcongr
      _ ≤ (600*(D+1)*(rows.length+1))*L+600*(D+1)*(rows.length+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right L k1) k2
      _ = U := by simp [U,scale,L,Nat.mul_add]
  have onePow : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
  have pLow : 1 ≤ S := by unfold S NativeApproximatePath.paths;split <;> first | exact onePow | exact le_rfl
  have pHi : S ≤ 3^k := by unfold S NativeApproximatePath.paths;split <;> first | exact onePow | exact le_rfl
  have path : NativeApproximatePath.work m k rows+10 ≤ 2*U*(k+1) := by
    change (NativePersistentLCE.work m rows+14)*(k+1)+2+10 ≤ _
    change NativePersistentLCE.work m rows+14 ≤ U at L₀
    calc
      _ ≤ U*(k+1)+12 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right (k+1) L₀) 12
      _ ≤ 2*U*(k+1) := by nlinarith
  have start : NativeApproximateStart.work m k rows (ShortWindow.canEdit κ)+15 ≤ 3*U*(k+1)*S := by
    change (NativeApproximatePath.work m k rows+10)*S+3*k+16+15 ≤ _
    have aux : 3*k+31 ≤ U*(k+1)*S := by
      have prior : 3*k+31 ≤ U*(k+1) := by nlinarith
      exact prior.trans (Nat.le_mul_of_pos_right _ (by omega))
    calc
      _ ≤ 2*U*(k+1)*S+U*(k+1)*S := by
        simpa [Nat.add_assoc] using Nat.add_le_add (Nat.mul_le_mul_right S path) aux
      _ = _ := by ring
  have scan : (4*k+1)*(NativeApproximateStart.work m k rows (ShortWindow.canEdit κ)+15)≤12*U*(k+1)^2*S := by
    calc
      _ ≤ (4*(k+1))*(3*U*(k+1)*S) := Nat.mul_le_mul (by omega) start
      _ = _ := by ring
  have base : 9+3*k+4 ≤ 4*U*(k+1)^2*S := by
    have qual : (k+1)≤(k+1)^2 := by nlinarith
    have begin : 9+3*k+4≤(4*U)*(k+1) := by nlinarith
    exact begin.trans ((Nat.mul_le_mul_left (4*U) qual).trans (Nat.le_mul_of_pos_right _ (by omega)))
  change (4*k+1)*(NativeApproximateStart.work m k rows (ShortWindow.canEdit κ)+15)+9+3*k+4 ≤ _
  calc
    _ ≤ 12*U*(k+1)^2*S+4*U*(k+1)^2*S := by
      simpa [Nat.add_assoc] using Nat.add_le_add scan base
    _ = 16*U*(k+1)^2*S := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ pHi
