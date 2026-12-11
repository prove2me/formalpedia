-- Prove2me | solution 1 for DynApproxIdx.Main.native_refresh_permanent_inverse_register
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:24:09.35932+00:00
-- url     : https://prove2.me/submissions/6a5388a6-b3b8-4bf1-beb3-e08f3c005f0b

import Definitions.hex_c5.hex_39.Def_DynApproxIdx_Main_NativeRefreshInverseRegister
open DynApproxIdx.Main DynApproxIdx.Main.NativeRefreshInverseRegister DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePermanentEditLayout (inverse start)
open DynApproxIdx.Main.NativeSealPermanentEdit (restoreInverse)
open DynApproxIdx.Main.FixedScaleController (header)

theorem solution : NativeRefreshInverseRegister.Spec := by
  constructor
  · intro R U H s cap uLower invFit physicalH physicalU
    have startGe : 96*U ≤ start U H := by unfold start;exact Nat.mul_le_mul_right _ (by omega)
    have heightGe : H ≤ start U H := by
      unfold start
      exact (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
    have bounds : H < R ∧ U < R := by unfold inverse at invFit;omega
    let code : Expr:=(104+2*Expr.load (.lit (header+5)))*Expr.load (.lit (header+7))
    have expr : code.eval s.mem=inverse U H := by
      change (104+2*s.mem (header+5))*s.mem (header+7)=_
      rw [physicalH,physicalU]
      unfold inverse start
      ring
    change BEval R (.set 48 code) s 1 (s.put 48 (inverse U H))
    rw [←expr]
    exact .set ⟨⟨by change 104 < R;omega,by change 2 < R;omega,
      by change 133 < R;omega,Or.inr (by change 128 ≤ 133;decide),physicalH.symm ▸ bounds.1⟩,
      by change 135 < R;omega,Or.inr (by change 128 ≤ 135;decide),physicalU.symm ▸ bounds.2⟩
  · dsimp [restoreInverse,Cmd.room,Expr.need]
    decide
