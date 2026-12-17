-- Prove2me | solution 1 for XClr.B.effs_eq_xclr
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T16:52:28.792427+00:00
-- url     : https://prove2.me/submissions/5d448d91-b147-4e7b-91ee-d2f9a7f2f52d

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000

section
-- module Solutions.XClr.B0
/-!
# B0: concrete steps, then `Reach`

`run n s` executes `n` instructions of `s` (fetched as every program fetches them); `goodR s₀ n s`
checks that none of them is a supervisor call and that no state before the last is an `NStop s₀`
(and the last has `sp` at or below `s₀`'s); `effs n s` are the effects of the `n` steps. Then a
lockstep `Reach` from the states after the steps gives one from the states before
(`reach_run`), when both runs emit the same, clean, effects.

The 78-step run equations (`B1K4`, `B1K5`) are closed by `rfl` (about 20 s each); the effect
checks by `decide +kernel`.
-/

open Arm64 ChachaPolyCt Arm64Ct

namespace XClr.B

theorem effEq_eq {e f : Effect} (h : effEq e f = true) : e = f := by
  cases e <;> cases f <;> simp_all [effEq]

theorem listEqB_eq : ∀ {l m : List Effect}, listEqB l m = true → l = m
  | [], [], _ => rfl
  | e :: l, f :: m, h => by
    simp only [listEqB, Bool.and_eq_true] at h
    rw [effEq_eq h.1, listEqB_eq h.2]
  | [], _ :: _, h => by simp [listEqB] at h
  | _ :: _, [], h => by simp [listEqB] at h

end XClr.B
end

section
-- module Solutions.XClr.B1K2
/-! # One kernel evaluation of the prefix (about 12 s per 78-step run): `effs_eqB` -/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

theorem effs_eqB : listEqB (effs 78 (st k2)) (effs 78 (st k1)) = true := by decide +kernel

end XClr.B
end

section
-- module Solutions.XClr.B1K
/-! # B1K: the kernel evaluations of the prefix, one per file (each about 12 s; several in one
file were much slower) -/

open Arm64 ChachaPolyCt Arm64Ct

namespace XClr.B

open Conc

theorem effs_eq_xclr_oai : effs 78 (st k2) = effs 78 (st k1) := listEqB_eq effs_eqB

end XClr.B
end

theorem solution : type_of% @XClr.B.effs_eq_xclr_oai := @XClr.B.effs_eq_xclr_oai
